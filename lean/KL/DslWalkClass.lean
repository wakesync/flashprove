-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkClass.lean: from the bounds of a class to its frame, and the lines that narrow it. -/
import KL.DslWalkBudget
import KL.SchemeTables
import KL.Lineup
import KL.MenuNeat
import KL.MenuUses
namespace KL.Dsl
open Walk
/-- The frame has one mask for each of these sizes, with the most that is offered. -/
def Scheme.single : Scheme → List (String × List String × ℕ)
  | .transformer => [("Attention", ["heads"], 255), ("Attention", ["kv_heads"], 32), ("MoE", ["experts"], 512), ("MoE", ["expert", "hidden"], 8192)]
  | .hybrid => [("Attention", ["heads"], 256), ("Attention", ["kv_heads"], 32), ("MoE", ["experts"], 512), ("MoE", ["top_k"], 24), ("MoE", ["expert", "hidden"], 8192), ("MoE", ["shared", "hidden"], 8192),
      ("Mamba2", ["heads"], 128), ("Mamba2", ["groups"], 8)]
  | _ => [("Attention", ["heads"], 128), ("TiledMLP", ["experts"], 256), ("TiledMLP", ["expert_tiles"], 64)]
/-- Words that only experts read are private where there may be none. -/
def Model.routed (family : Model) : Bool := family.layers.parts.all fun x => x.isNode "TiledMLP" → (x.field "top_k").parts.any (· matches .int 0 | .upTo 0 .. | .size _ 0 ..) →
  ([x.field "expert_gate_scale", (x.field "expert_act").field "coefs", x.field "expert_tile_scale"] ++ ["logit_bias", "logit_offset", "sigmoid_rank_weight", "selection_bias", "routing_coefs"].map (x.field "router").field).all (· = .secret)
/-- Block, field, a field of that, and the least, most and step that the frame takes. -/
abbrev Grain := String × String × Option String × ℕ × ℕ × ℕ
def Scheme.grains (far : Bool) : Scheme → List Grain
  | .transformer => [("Attention", "kv_heads", none, 1, 32, 4), ("MoE", "experts", none, 1, 512, 32)]
  | .hybrid => [("MoE", "experts", none, 1, 512, 8), ("MoE", "shared", some "hidden", 1, 8192, 256)] ++ if far then [("Mamba2", "groups", none, 8, 8, 1)] else []
  | _ => [("Attention", "heads", none, 1, 128, 4), ("TiledMLP", "experts", none, 1, 256, 8)]
def Grain.of (q : Grain) (b : Value) : Value := q.2.2.1.elim (b.field q.2.1) (b.field q.2.1).field
def Model.grained (family : Model) (q : Grain) : Bool := Narrow.piles 64 (fun b => b.isNode q.1 → (q.2.2.1.isSome → b.field q.2.1 matches .node ..) ∧ Narrow.among q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 (q.of b)) family
def Value.title : Value → Option String | .node n _ | .word n => some n | _ => none
def Model.marked (family : Model) (name key word : String) (yes : Bool) : Bool := Narrow.piles 64 (fun b => b.isNode name → (b.field key).title.any fun t => decide (t = word) = yes) family
/-- Fields that the frame has by the context. -/
def Model.cased (family : Model) (far : Bool) : Bool := let by' (key : String) (short long : ℕ) := let n := if family.context ≤ 1024 then short else long; family.grained ("Attention", key, none, n, n, 1)
  (family.marked "Attention" "softmax" "blockwise" far ∧ family.marked "Mamba2" "scan" "extended" far) ∧ (family.scheme ≠ .hybrid → by' "pv_shift" 40 43 ∧ by' "min_reciprocal" 0 18)
def Model.stepped (family : Model) (far : Bool) : Except String Unit := do
  need (Narrow.among 1 8192 512 family.width) "d_model" "offered: multiples of 512, as numbers or by a step"
  (family.scheme.grains far).forM fun q => need (family.grained q) (".".intercalate (q.1 :: q.2.1 :: q.2.2.1.toList)) s!"offered: multiples of {q.2.2.2.2.2} from {q.2.2.2.1} to {q.2.2.2.2.1}, as numbers or by a step"
def Model.hosted (family : Model) (far : Bool) : Except String Unit := do
  let widest := if family.scheme = .hybrid then 5120 else 5632
  need family.scheme.whole "numerics" s!"{family.scheme.word} isn't offered in a union; offered: the int schemes"
  need (family.scheme = .transformer → (family.field "range_check").isWord "commit_proof") "range_check" "keygen isn't offered in a union; offered: commit_proof"
  need (family.scheme = .general → !far) "context" "int_general is offered up to 8191"
  need (family.width matches .int _ | .size .. ∧ family.width.most ≤ widest) "d_model" s!"{family.width.gist} isn't offered; offered: up to {widest}"
  need family.routed "TiledMLP" "public numbers of experts or router aren't offered beside a top_k that may be 0; offered: private"
  family.stepped far
  need (family.cased far) "Attention" "offered: pv_shift 40 and min_reciprocal 0 at context 1024, else 43 and 18; blockwise softmax and extended scan just past 8191"
  let once (l : List Value) : Bool := l.length ≤ 1 ∧ l.all fun x => x matches .once .. ∨ x.isPublic ∧ !x matches .byLayer _
  let heads := family.valuesOf "Attention" []; let turns := ((heads.flatMap (·.field "pos" |>.alternatives)).filter (!·.isWord "none")).eraseDups
  let least := match family.width with | .size _ low .. => low | x => x.most
  need (once (family.valuesOf "Mamba2" ["norm_eps"])) "Mamba2.norm_eps" "one number or one variable for the model is due"
  need (once ((heads.filter fun x => far ∧ (x.field "pos").alternatives.any (·.isWord "none")).map (·.field "temperature")).eraseDups) "Attention.temperature" "one value or one variable is due for all layers with pos = none"
  need (family.scheme = .general ∨ once turns) "RoPE" "one value or one variable for the model is due"
  need (family.scheme = .general → heads.all fun x => x.field "heads" = x.field "kv_heads") "Attention.kv_heads" "offered: the value of heads"
  need (512 * (family.field "bias_block").number < least) "bias_block" "a block within the least d_model is due"
  [("Attention", "kv_heads", if family.scheme = .hybrid then 4 else 1), ("Mamba2", "groups", 2)].forM fun (name, key, step) => (family.valuesOf name []).forM fun x => match x.field "heads", x.field key with
    | .int a, .int b => need (step * b ∣ a ∧ a ≤ 16 * b) s!"{name}.heads" s!"{a} isn't offered; offered: {key} times a multiple of {step} up to 16" | _, _ => pure ()
  family.scheme.single.forM fun (name, path, most) => let place := ".".intercalate (name :: path); match family.valuesOf name path with
    | [] => pure ()
    | [x@(.int _)] | [x@(.size ..)] | [x@(.once ..)] => need (x.most ≤ most) place s!"{x.gist} isn't offered; offered: up to {most}"
    | _ => refuse place "one number or one variable for the model is due"
def Value.unfolded : Value → List Value | .choice a b => a.unfolded ++ b.unfolded | .once _ x => x.unfolded | x => [x]
def Value.may (n : ℕ) : Value → Bool | .int k => k = n | .upTo a b _ | .size _ a b _ => a ≤ n ∧ n ≤ b | x => x = .secret
/-- Some block of this name may have such a value at the path. -/
def mayHave (forms : List Value) (name : String) (path : List String := []) (p : Value → Bool := fun _ => true) : Bool :=
  (forms.flatMap (·.items.flatMap (·.alternatives))).any fun x => x.isNode name ∧ (path.foldl (fun l key => l.flatMap (·.field key |>.unfolded)) [x]).any p
/-- The first place of a scheme's kinds, and which of them these forms of a layer have. -/
def Scheme.kinds (far : Bool) (forms : List Value) : Scheme → ℕ × List Bool := let has := @mayHave forms; let any name := mayHave forms name; fun
  | .transformer => (1, [forms ≠ [], any "MLP", any "MoE", far ∧ has "Attention" ["mask"] (·.isNode "chunked"), far ∧ has "Attention" ["mask"] (·.isWord "causal")])
  | .hybrid => (6, [forms ≠ [], any "Mamba2", forms.any (·.items.length = 1), has "Mamba2" ["precision"] (·.isWord "low"), has "Mamba2" ["precision"] (·.isWord "high"), any "Attention", any "MoE",
      has "MoE" ["expert", "up", "bytes"] (·.may 2), has "MoE" ["expert", "up", "bytes"] (·.may 3)])
  | _ => (15, [forms ≠ [], has "TiledMLP" ["top_k"] (·.may 0), has "TiledMLP" ["top_k"] fun x => 0 < x.most ∨ x = .secret, has "Attention" ["q_norm"] (·.isNode "HeadNorm"),
      has "Attention" ["k_norm"] (·.isNode "HeadNorm"), has "Attention" ["out_norm"] (·.isNode "OutNorm"), has "TiledMLP" ["out_norm"] (·.isNode "OutNorm")])
def Model.layerForms (family : Model) (i : ℕ) : List Value := (family.layers.alternatives.filter (i < ·.most)).flatMap fun | .times _ _ _ _ x => (x.inLayer i).alternatives | x => ((x.entry [i]).inLayer i).alternatives
/-- The kinds of the frame that the family may have on in layer i, by their places in Menu.kindNames. -/
def Model.laid (family : Model) (far : Bool) (i : ℕ) : List ℕ := let k := family.scheme.kinds far (family.layerForms i); (k.2.zipIdx k.1).filterMap fun q => if q.1 then some q.2 else none
namespace Spec
variable (spec : Spec)
def far : Bool := 8192 < spec.context
def names (scheme : Scheme) : Bool := spec.families.any (·.scheme = scheme)
def shallowest : ℕ := ((spec.families.flatMap (·.layers.alternatives)).map fun | .times _ low .. => low | x => x.most).min?.getD 0
/-- By layer, the kinds that are laid; none if these are all, and past a chunk those of two families. -/
def kinds : List ℕ := let bits (l : List ℕ) := l.foldr (2 ^ · ||| ·) 0
  let all := bits (0 :: ([(.transformer, List.range' 1 (if spec.far then 5 else 3)), (.hybrid, List.range' 6 9), (.general, List.range' 15 7)].filter (spec.names ·.1)).flatMap (·.2))
  let own := (List.range spec.depth).map fun i => bits ((if i = 0 ∨ spec.shallowest ≤ i then [0] else []) ++ spec.families.flatMap (·.laid spec.far i))
  if (spec.far → spec.names .transformer ∧ spec.names .hybrid) ∧ own.all (· = all) then [] else own
/-- **The frame**: as deep as the deepest member, with the families that the text names. -/
def host (budgets : List (List ℕ)) : Menu.Host := let latent path := (spec.families.filter (·.scheme = .hybrid)).flatMap (·.valuesOf "MoE" path)
  { layers := spec.depth, ints := spec.names .transformer, super := spec.names .hybrid, wide := spec.names .general
    picks := if spec.names .hybrid then ((latent ["top_k"]).map (·.most)).foldl max 2 else 1
    grain := spec.step, blocks := spec.vocab / 4096, context := spec.context, kinds := spec.kinds, budgets }
@[reducible] def graded (budgets : List (List ℕ)) (lines : String) : Menu.Depth := ⟨if spec.far then .far (spec.host budgets) lines else .made (spec.host budgets) lines⟩
@[reducible] def dial : Llama.Dial := ⟨some (Ints.exp16 17 true)⟩
/-- What all frames ask of the text. -/
def hosted : Except String Unit := do
  ["vocab", "used_tokens", "context"].forM fun key => need ((spec.families.map (·.field key)).eraseDups.length = 1) key "the families of a union share it"
  need (spec.vocab ∈ [2 ^ 15, 2 ^ 16, 2 ^ 17, 2 ^ 18]) "vocab" s!"{spec.vocab} isn't offered; offered: a power of two from 32768 to 262144"
  need (spec.context ∈ [1024, 8191, 2 ^ 14, 2 ^ 15, 2 ^ 16, 2 ^ 17]) "context" s!"{spec.context} isn't offered; offered: 1024, 8191, 16384, 32768, 65536, 131072"
  need (0 < spec.depth ∧ if spec.far then spec.depth ≤ 48 ∧ 4 ∣ spec.depth else spec.depth ≤ 64) "layers" s!"{spec.depth} aren't offered; offered: 1 to 64, and past 8191 tokens a multiple of 4 up to 48"
  spec.families.forM (·.hosted spec.far)
def compile (P : Menu.Depth) : Except String (List Narrow.Line) := @Menu.compile P dial spec
/-- Under these tests each member has weights in the frame's format. -/
def neat (P : Menu.Depth) (lines : List Narrow.Line) : Except String Unit := do
  need (spec.plainly dial) "layers" "offered: choices of lists of blocks; top_k and hidden within the frame's steps; a RoPE of int_general as a variable in pos alone; past a chunk a causal layer in each four"
  need (Narrow.tidy (Menu.Views.tools dial) (Menu.Views.hosts dial) spec.families) "MLP" "a public array by group isn't offered beside require lines at 66, 72, 78, 84, 90 or 96 groups"
  need (Narrow.more (Menu.levers dial) lines).held "model" "a public number past 2^126 isn't offered"
  need (Menu.cutFits dial) "layers" "the frame lacks a part of a kind that it has"
/-- **A class's line-up.** The frame serves each family and each choice, and its lines read back as compiled. -/
def framed : Except String Ends.Lineup := do
  spec.hosted
  let budgets ← spec.budgets; let bare := spec.graded budgets ""
  let P := spec.graded budgets (";".intercalate ((← spec.compile bare).map (fun x => .ofList (x.shown.toList.map fun c => if c = ' ' then '~' else c))))
  let lines ← spec.compile P
  need (@Menu.narrowing P dial = some lines) "model" "its lines don't read back"
  spec.neat P lines
  return .menu P dial
theorem hosted_ok {spec : Spec} (h : spec.hosted = .ok ()) : (spec.vocab ∈ [2 ^ 15, 2 ^ 16, 2 ^ 17, 2 ^ 18] ∧ spec.context ∈ [1024, 8191, 2 ^ 14, 2 ^ 15, 2 ^ 16, 2 ^ 17]) ∧
    (0 < spec.depth ∧ spec.depth ≤ 64) ∧ ∀ family ∈ spec.families, family.scheme.whole ∧ (family.scheme = .general → !spec.far) ∧ family.width matches .int _ | .size .. ∧ family.width.most ≤ if family.scheme = .hybrid then 5120 else 5632 := by
  obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h
  refine ⟨⟨of_decide_eq_true (need_ok a), of_decide_eq_true (need_ok b)⟩, (of_decide_eq_true (need_ok d)).imp_right fun k => by split at k <;> omega, fun x m => ?_⟩
  obtain ⟨_, a, h⟩ := bind_ok (forM_ok h x m); obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, -⟩ := bind_ok h
  exact ⟨need_ok a, of_decide_eq_true (need_ok b), of_decide_eq_true (need_ok c)⟩
theorem hosted_routed {spec : Spec} (h : spec.hosted = .ok ()) : ∀ family ∈ spec.families, family.routed := fun x m => by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  replace h := forM_ok h x m; iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, a, -⟩ := bind_ok h; exact need_ok a
theorem hosted_stepped {spec : Spec} (h : spec.hosted = .ok ()) : ∀ family ∈ spec.families, Narrow.among 1 8192 512 family.width ∧ ∀ q ∈ family.scheme.grains spec.far, family.grained q := fun x m => by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  replace h := forM_ok h x m; iterate 5 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, h, -⟩ := bind_ok h; obtain ⟨_, a, h⟩ := bind_ok h; exact ⟨need_ok a, fun q k => need_ok (forM_ok h q k)⟩
theorem hosted_cased {spec : Spec} (h : spec.hosted = .ok ()) : ∀ family ∈ spec.families, family.cased spec.far := fun x m => by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  replace h := forM_ok h x m; iterate 6 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, a, -⟩ := bind_ok h; exact need_ok a
theorem framed_ok {spec : Spec} {U} (h : spec.framed = .ok U) : ∃ budgets text lines, let P := spec.graded budgets text
    U = .menu P dial ∧ spec.hosted = .ok () ∧ spec.budgets = .ok budgets ∧ spec.compile P = .ok lines ∧ @Menu.narrowing P dial = some lines := by
  obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h
  exact ⟨_, _, _, (Except.ok.inj h).symm, a, b, c, of_decide_eq_true (need_ok d)⟩
theorem framed_neat {spec : Spec} {P : Menu.Depth} {D} (h : spec.framed = .ok (.menu P D)) : D = dial ∧ ∃ lines, (Menu.compile D spec = .ok lines ∧ Menu.narrowing D = some lines) ∧ (spec.plainly D ∧ Narrow.tidy (Menu.Views.tools D) (Menu.Views.hosts D) spec.families) ∧
    (Narrow.more (Menu.levers D) lines).held ∧ Menu.cutFits D := by
  obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h; obtain ⟨_, n, h⟩ := bind_ok h; cases Except.ok.inj h
  obtain ⟨_, p, n⟩ := bind_ok n; obtain ⟨_, q, n⟩ := bind_ok n; obtain ⟨_, r, n⟩ := bind_ok n
  exact ⟨rfl, _, ⟨c, of_decide_eq_true (need_ok d)⟩, ⟨need_ok p, need_ok q⟩, need_ok r, need_ok n⟩
end Spec
end KL.Dsl
