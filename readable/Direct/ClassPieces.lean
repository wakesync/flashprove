-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The setting in which the parts of a class's format are stated, and tools for their proofs. -/
import Direct.ClassKnown
import KL.MenuNarrow
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "𝔽" => Direct.F
theorem parts_ex {K K' : KL.Menu.Parts} (h : (K.own, K.data, K.axis, K.mask, K.less) = (K'.own, K'.data, K'.axis, K'.mask, K'.less)) : K.rules = K'.rules := by
  obtain ⟨⟩ := K; obtain ⟨⟩ := K'; cases h
  funext R; unfold KL.Menu.Parts.rules; congr 2; funext a
  induction a <;> simp only [KL.Menu.Parts.ex, *] <;> rfl
/-- Data that some world has beside any weights. -/
def Coherent (D : Data) : Prop := (∀ q ∈ D, q.1.kind = .data) ∧ ∃ V, Based D V
theorem Coherent.world {D W} (h : Coherent D) (b : Based [] W) : ∃ U, Twin D W U := let ⟨kinds, V, v⟩ := h
  ⟨fun n => if n.kind = .weight then W n else V n, ⟨fun n l => by split_ifs; exacts [b.small .., v.small ..],
    fun q m l hl => by rw [if_neg (by simp [kinds q m]), v.data q m l hl]⟩, rfl⟩
variable [Setting] [Depth]
/-- The layers' sizes. Short classes have slots of 32 spans. -/
@[reducible] def outlined (terms : KL.Ends.Terms) (slots spans : ℕ) : Outline :=
  { terms, slots, spans, cards := 8, layers := KL.Menu.layers, channels := boundedOf "d0" 16 :: channelTail, embeddingLines := cutLines (2 ^ 18) 8 11 }
@[reducible] def reached : Menu.Reach := { Depth.reach with }
/-- The frames that the text serves. -/
structure Usual (c : KL.Ints.Cells) (spans : ℕ) : Prop where
  (families : Depth.ints ∧ Depth.super ∧ Depth.broad = !Depth.far) (made : Depth.parted ∧ Depth.kinds = [] ∧ Depth.blocks = 64)
  (picks : Depth.picks = (24, 24)) (grain : Depth.grain = 256 ∨ Depth.grain = 384) (spans : Depth.reach.long = false → spans = 32)
  cells : c.most = 8110096 ∧ @KL.Sized.crest Depth.reach ⟨some c⟩ = 8110096
/-- What is known: data, words, and facts H on the committed tensors. -/
def knows (H : Tabs 𝔽 → Tensors → Prop) (D : Data) : Knows := fun θ W => Based D W ∧ Told W.weights ∧ H θ W.weights
variable {H : Tabs 𝔽 → Tensors → Prop} {D : Data} [M : Outline] [Stating]
/-- m states C of the weights. -/
abbrev States (H : Tabs 𝔽 → Tensors → Prop) {α} (m : GV α) (C : Tensors → Prop) : Prop := Says (knows H []) m (C ·.weights)
omit M [Stating] in
theorem knows.less {θ W} (h : knows H D θ W) : knows H [] θ W := ⟨h.1.mono nofun, h.2⟩
omit M [Stating] in
theorem knows.twin {θ W U D'} (h : knows H D θ W) (t : Twin D' W U) : knows H D' θ U := ⟨t.1, t.2 ▸ h.2⟩
/-- It holds in some world with these weights. -/
def Somewhere (D : Data) (C : KL.Spec.World → Prop) (w : Tensors) : Prop := ∃ U, Based D U ∧ U.weights = w ∧ C U
theorem States.of {α} {m : GV α} {C} (d : Coherent D) (h : Says (knows H D) m C) : States H m (Somewhere D C) :=
  h.pull (Twin D) (fun _ _ _ => knows.twin) (fun _ _ k => let ⟨U, t⟩ := d.world k.1; ⟨U, t, fun c => ⟨U, t.1, t.2, c⟩⟩) fun _ _ _ ⟨U, a, b, c⟩ => ⟨U, ⟨a, b⟩, c⟩
variable (H) (weight : String → Atom.V)
/-- The weights of a family's layer, which are those of layer j in the rules. -/
def Weighed (i : ℕ) (family lead : String) (j : ℕ) (l : Listing) (bits : String → ℕ) : Prop := ∀ q ∈ l, let name := s!"{s!"layer{i}"}/{family}/{q.1}"
  Weighs (knows H []) (weight name) name (bits q.1) (laidOn (viewOf s!"layer{i}" family q.2.1) q.2.2.2) ⟨.weight, j, lead ++ q.1⟩ (q.2.2.1.map bare)
def superBits (key : String) : ℕ := if key ∈ ["x_bias", "bc_bias", "step_bias", "rate", "skip", "bonus", "wide_out"] ∨ key.endsWith "_least" then 24
  else if key ∈ ["x", "bc", "z", "z_scale", "step", "step_scale", "floor", "q", "router_scale", "grade", "down", "shared_up", "up"] then 8 else 16
/-- **The committed tensors.** -/
structure Given : Prop where
  filing : Filing
  ints : ∀ i < KL.Menu.layers, ∃ bits, Weighed H weight i "ints" "" (i + 1) (intsWeights s!"layer{i}") bits
  wide : ∀ i < KL.Menu.layers, ∃ bits, Weighed H weight i "wide" "wide/" (i + 1) (wideWeights s!"layer{i}") bits
  super : ∀ i < KL.Menu.layers, Weighed H weight i "super" "" (256 + (i + 1)) (superWeights (B := superBounds) s!"layer{i}") superBits
  ends : ∀ q ∈ [("embedding/lines", 24, [ownedLines, channels]), ("head/lines", 16, [embeddingLines, boundedOf "head_byte" 3 :: channels]),
    ("head/unused", 8, [embeddingLines])], Weighs (knows H []) (weight q.1) q.1 q.2.1 q.2.2.flatten ⟨.weight, 0, q.1⟩ (q.2.2.map bare)
/-- **The setting.** -/
structure Ready [R : Menu.Reach] [B : Hybrid.Bounds] (c : KL.Ints.Cells) : Prop extends Given H weight where
  (sizes : ∃ terms slots spans, M = outlined terms slots spans ∧ Usual c spans) (reach : R = reached) (bounds : B = superBounds)
variable [Menu.Reach] (i : ℕ)
def named (family : String) (keys : List String) : List (String × Atom.V) := keys.map fun key => (key, weight s!"{s!"layer{i}"}/{family}/{key}")
def blockKeys := ["q", "k", "v", "first_k", "first_v", "o", "gate", "up", "down"]
def expertKeys := ["router", "routed_gate", "routed_up", "routed_down"]
def intsScope : Scope.V :=
  { scope.V weight intsAxles i [] (intsDense s!"layer{i}" ++ inGroup) intsRouted [] with weights := named weight i "ints" (blockKeys ++ expertKeys) }
def wideScope : Scope.V := let A := wideAxles; let H := A.heads
  { scope.V weight A i [] (wideDense s!"layer{i}" ++ inGroup) [boundedOf "wide_group" 64]
    [(keys! "o q_squared k_squared q_most k_most", H), (["join"], H ++ [axis "partner" 2]), (keys! "q_weights k_weights q_least k_least", A.keys),
      (keys! "q_together k_together", H ++ H.map fun a => { a with name := "other_" ++ a.name }), (["pick"], [Broad.angles]),
      (["far"], [axis "spans_apart" allSpans.size, axis "keys_apart" 64]), (keys! "bias bonus", share :: A.experts),
      (["rule"], [axis "eight" 8, Broad.rank]), (["largest"], [Broad.rank])] with
    weights := named weight i "wide" (blockKeys ++ ["second_o", "second_down"] ++ expertKeys) }
/-- The hybrid family's weights, with the number of axes of their lines. -/
def superLines : List (String × Atom.V × ℕ) :=
  let cut (key : String) := [(key ++ "_keep", 1), (key ++ "_least", 1)]
  ([("x", 7), ("x_taps", 6), ("x_bias", 5), ("bc", 7), ("bc_taps", 6), ("bc_bias", 5), ("z", 7), ("z_scale", 5), ("step", 7), ("step_scale", 3),
    ("step_bias", 3), ("rate", 3), ("skip", 3), ("floor", 3), ("q", 7), ("k", 6), ("v", 6), ("o", 5)] ++ cut "o" ++
    [("router", 6), ("router_scale", 2), ("bonus", 2), ("expert_scale", 2), ("latent", 6), ("grade", 4), ("down", 4), ("routed_out", 6),
      ("shared_up", 7), ("shared_down", 4), ("shared_down_scale", 6)] ++ cut "shared_down" ++ ("up", 6) :: ("out", 5) :: cut "out" ++
    ("wide_out", 5) :: cut "wide_out").map fun q : String × ℕ => (q.1, weight s!"{s!"layer{i}"}/{"super"}/{q.1}", q.2)
section
variable {weight i} [Fact Sane]
theorem mapM_shapes {α} {l : List α} {m : α → View} {path : α → String} {rows columns : α → Axes} {bytes : α → ℕ} : l.mapM (fun x => View.shape.V (m x) (path x) (rows x) (columns x) (bytes x)) =
    pure (l.map fun x => shapeOf (m x) (path x) (rows x) (columns x) (bytes x)) := List.mapM_pure
theorem named_eq {l : List Model.Shape} {family keys} (h : l.map (·.name) = keys.map (s!"{s!"layer{i}"}/{family}/{·}")) (k : keys.all fun x => backwards x = [x]) :
    l.map (fun x => (x.key, weight x.name)) = named weight i family keys :=
  (List.map_map (g := fun x => ((backwards x).head!, weight x)) (f := Model.Shape.name)).symm.trans (h ▸ List.map_map.trans (List.map_congr_left fun x m =>
    congrArg (·.head!, _) ((backwards_append _ x).trans (congrArg (· ++ _) (of_decide_eq_true (List.all_eq_true.1 k x m))))))
theorem makes_declared {A : Axles} {layer dense routed further} : Makes (Axles.declared.V A layer dense routed further) fun l =>
    l.map (·.name) = (blockKeys ++ further.map (·.2.1) ++ expertKeys).map (s!"{layer}/{A.family}/{·}") :=
  makes_view.bind fun _ _ => makes_view.bind fun _ _ => by
    simp only [mapM_shapes]; exact .pure (by simp only [List.map_map, List.map_append]; rfl)
variable (weight i) (eight : M.cards = 8)
include eight
theorem makes_intsDeclared : Makes (Integer.declared.V i) fun l => l.map (fun x => (x.key, weight x.name)) = (intsScope weight i).weights :=
  (makes_intsAxles eight).bind fun _ e => makes_intsDense.bind fun _ _ => makes_intsRouted.bind fun _ _ =>
    makes_declared.mono fun _ h => named_eq (by subst e; exact h) (by decide +kernel)
theorem makes_general : Makes (general.V weight i) (· = wideScope weight i) := by
  refine (makes_wideAxles eight).bind ?_; rintro _ rfl
  refine Makes.bind ((makes_wideAxles eight).bind fun _ e => makes_wideDense.bind fun _ _ => makes_wideChosen.bind fun _ _ => makes_wideRouted.bind fun _ _ => makes_view.bind fun _ _ =>
    makes_view.bind fun _ _ => makes_declared.mono fun _ h => named_eq (weight := weight) (i := i) (family := "wide")
      (keys := blockKeys ++ ["second_o", "second_down"] ++ expertKeys) (by subst e; exact h) (by decide +kernel)) fun l h => makes_wideDense.bind ?_
  rintro _ rfl; refine makes_wideRouted.bind ?_; rintro _ rfl
  exact .pure (by rw [wideScope, ← h]; rfl)
end

/-! ## Tools -/
open Lean Meta Elab Tactic
def spelling (s : String) : ℕ := List.rec 0 (fun b _ n => Nat.add (Nat.mul n 256) b.toNat) s.toByteArray.data.toList
/-- The value of a term of the rules, as far as the kernel finds it. Numbers that it can't compute stay. -/
partial def valueOf (e : Expr) : MetaM Expr := do
  let t ← whnf (← inferType e); let run (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  if t.isConstOf ``Nat then
    if let some n ← (evalNat (← run e)).run then return toExpr n
    let mut x ← run e
    for k in [0:9] do
      if x.isFVar then return if k = 0 then x else mkNatAdd x (toExpr k)
      let_expr Nat.succ y := x | break
      x ← run y
    return ← whnfR e
  if t.isConstOf ``Int then
    match_expr ← run e with
    | Int.ofNat n => if let some n ← (evalNat (← run n)).run then return toExpr (n : ℤ) else return e
    | Int.negSucc n => if let some n ← (evalNat (← run n)).run then return toExpr (-(n + 1 : ℕ) : ℤ) else return e
    | _ => return e
  if t.isConstOf ``String then
    if e.isStringLit then return e
    let some n ← (evalNat (← run (mkApp (mkConst ``spelling) e))).run | return e
    return toExpr (String.ofList ((Nat.digits 256 n).map Char.ofNat))
  let v ← run e
  let some c ← isConstructorApp? v | return e
  let args := v.getAppArgs
  return mkAppN v.getAppFn (args[:c.numParams].toArray ++ (← args[c.numParams:].toArray.mapM valueOf))
/-- Writes out all terms of the rules whose values the goal names. -/
elab "spell_out" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Meta.transform (← instantiateMVars (← g.getType)) (pre := fun e => do
    let_expr KL.Spec.Ex.val W a x := e | return .continue
    if a.hasLooseBVars then return .continue
    return .done (mkApp3 e.getAppFn W (← valueOf a) x))
  let n ← mkFreshExprSyntheticOpaqueMVar t
  g.assign (← mkExpectedTypeHint n (← g.getType)); replaceMainGoal [n.mvarId!]
end Readable.Menu.Said
