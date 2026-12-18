-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRunBf16.lean: bf16 runs. Blocks are causal, tables are computed ahead, and networks are read from files. -/
import KL.EvalBf16
import KL.EvalBf16Turns
import KL.EvalShow
namespace KL.Eval.Bf16
open Finset
theorem dotQ_same {x y v w : ℕ → ℚ} {n m} (e : n = m) (h : ∀ i, i < m → x i = y i) (k : ∀ i, i < m → v i = w i) : dotQ n x v = dotQ m y w :=
  e ▸ sum_congr rfl fun i l => by rw [h i (e ▸ mem_range.1 l), k i (e ▸ mem_range.1 l)]
theorem total_same {α} [AddCommMonoid α] {x y : ℕ → α} {n m} (e : n = m) (h : ∀ i, i < m → x i = y i) : total n x = total m y := e ▸ sum_congr rfl fun i l => h i (e ▸ mem_range.1 l)
theorem top_same {α} [LinearOrder α] {x y : ℕ → α} {n} (h : ∀ i, i < n + 1 → x i = y i) : (range (n + 1)).sup' nonempty_range_add_one x = (range (n + 1)).sup' nonempty_range_add_one y :=
  sup'_congr _ rfl fun i l => h i (mem_range.1 l)
attribute [local congr] dotQ_same total_same top_same
variable {width : ℕ}
theorem shares_same (b : Softmax) {n q} {k k' : ℕ → Vec ℚ} (h : ∀ j ≤ n, k j = k' j) : let f := if b = .rounded_scores then softmaxRounded else softmaxExact
    (∀ j, j < n + 1 → (f n q k).1 j = (f n q k').1 j) ∧ (f n q k).2 = (f n q k').2 := by
  cases b <;> refine ⟨fun j l => ?_, ?_⟩ <;> simp (disch := omega) only [reduceCtorEq, if_true, if_false, softmaxExact, softmaxRounded, vec_get, h]
theorem Attention.causal (A : Attention) (T b) : Causal (A.apply T b width) := fun x y t h => by
  obtain ⟨Tq, Tk⟩ := T; unfold apply; dsimp -zeta only; extract_lets lines k v lines' k' v'
  have ek (j) (l : j ≤ t) : k j = k' j := by simp only [k, k', lines, lines', rows_get, h j l]
  have ev (j) (l : j ≤ t) : v j = v' j := by simp only [v, v', lines, lines', rows_get, h j l]
  have el (W) : lines W t = lines' W t := by simp only [lines, lines', h t le_rfl]
  clear_value k v k' v' lines lines'; simp only [rows_get, vec_get, el]
  generalize e : A.mask.elim 0 (fun n => t - t % n) = s; have : s ≤ t := by rw [← e]; cases A.mask <;> simp
  refine congrArg _ (funext fun d => total_same rfl fun n _ => dotQ_same rfl (fun c _ => ?_) fun _ _ => rfl)
  obtain ⟨p, f⟩ := shares_same b (n := t - s) (k := fun j => k (s + j) _) (k' := fun j => k' (s + j) _) fun j l => by rw [ek _ (by omega)]
  rw [f, dotQ_same rfl p fun j l => by rw [ev _ (by omega)]]
theorem Conv.causal (C : Conv) (g n) : Causal (C.apply g n width) := fun x y t h => by
  simp (disch := omega) only [apply, causalConv, rows_get, vec_get, h]
theorem Mamba2.causal (M : Mamba2) : Causal (M.apply width) := fun x y t h => by
  have c (C : Conv) (n) := (C.causal (width := width) M.groups n).upTo h
  have l (i) (m : i ≤ t) : M.logSteps width x i = M.logSteps width y i := by simp only [logSteps, rows_get, h i m]
  have w (g k i) (m : i ≤ t) : M.cumulativeDecay (M.logSteps width x) g k i = M.cumulativeDecay (M.logSteps width y) g k i := scan_congr fun j o => by rw [l _ (by omega)]
  simp (disch := omega) only [apply, vec_get, rows_get, mat_get, cube_get, h, c, l, w]
theorem causalWith (f) : (schemeWith f).Causal where
  embed E x y t h := by simp only [schemeWith, vec_get, h t le_rfl]
  norm _ _ _ _ t h := by simp only [schemeWith, rows_get, h t le_rfl]
  finalNorm _ _ _ _ t h := by simp only [schemeWith, lazy_get, h t le_rfl]
  block E b x y t h := by
    obtain ⟨_, A | M | M | M | M⟩ := b <;> simp only [schemeWith, Sublayer.apply, rows_get, h t le_rfl]
    exacts [by rw [A.causal _ _ x y t h], by rw [M.causal x y t h]]

/-! ## Tables ahead -/
/-- All tables are given. -/
def given : Position → RotaryTable × RotaryTable | .secret q k => (q, k) | _ => 0
def runnable : Scheme := schemeWith fun _ => given
theorem causal : runnable.Causal := causalWith _
def Block.ready (context : ℕ) (known : List (RoPE × Option (RotaryTable × RotaryTable))) : Block → Option Block
  | ⟨n, .attention A⟩ => (A.pos.made context known).map fun T => ⟨n, .attention { A with pos := .secret T.1 T.2 }⟩
  | b => some b
def ropes (layers : List (List Block)) : List RoPE := layers.flatten.filterMap fun | ⟨_, .attention { pos := .rope R, .. }⟩ => some R | _ => none
/-- The network with its tables, if no entry is too near a tie. -/
def ready (N : Network scheme) : Option (Network runnable) := let E : Ends := N.ends; let known := ahead E.context (ropes N.layers)
  (N.layers.mapM fun l : List Block => l.mapM (Block.ready E.context known)).map (⟨E, ·⟩)
def AddAlike (f g : Position → RotaryTable × RotaryTable) (E : Ends) (a b : Block) : Prop := a.norm = b.norm ∧ ∀ X, a.sublayer.apply f E X = b.sublayer.apply g E X
theorem Block.ready_ok {E : Ends} {l a b} (h : Block.ready E.context (ahead E.context l) a = some b) : AddAlike (Position.rotaryTables E.context) given E a b := by
  obtain ⟨n, A | M | M | M | M⟩ := a
  · obtain ⟨T, e, rfl⟩ := Option.map_eq_some_iff.1 h; cases Position.made_ok e; exact ⟨rfl, fun _ => rfl⟩
  all_goals cases h; exact ⟨rfl, fun _ => rfl⟩
theorem each {α β} {f : α → Option β} {R : α → β → Prop} (h : ∀ a b, f a = some b → R a b) : ∀ {l m}, l.mapM f = some m → List.Forall₂ R l m
  | [], _, e => by cases e; exact .nil
  | a :: l, _, e => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨b, u, m, v, rfl⟩ := e; exact .cons (h _ _ u) (each h v)
theorem tap_is {f} {E : Ends} {L : List (List Block)} {greatest text i} : Network.tap (S := schemeWith f) ⟨E, L⟩ greatest text i = let s := Network.streams (S := schemeWith f) ⟨E, L⟩ text i (text.length - 1)
    ((((L[i]?.bind (·.head?)).map (·.norm)).getD E.norm).apply E.d_model s.1, s.2) := by
  unfold Network.tap; dsimp only; split <;> rename_i h <;> rw [show L[i]?.bind (·.head?) = _ from h]; exacts [rfl, Prod.ext rfl (Bool.or_false _)]
theorem run_same {f g} {E : Ends} {L K : List (List Block)} (e : List.Forall₂ (List.Forall₂ (AddAlike (f E.context) (g E.context) E)) L K) (greatest) :
    Network.run (S := schemeWith g) ⟨E, K⟩ greatest = Network.run (S := schemeWith f) ⟨E, L⟩ greatest := by
  have fold {a b} (r : List.Forall₂ (AddAlike (f E.context) (g E.context) E) a b) (s : Vec (Vec ℚ × Bool)) : b.foldl (Network.step (S := schemeWith g) ⟨E, K⟩) s = a.foldl (Network.step (S := schemeWith f) ⟨E, L⟩) s := by
    induction r generalizing s with
    | nil => exact Eq.refl s
    | cons r _ ih => exact (ih _).trans (congrArg (List.foldl _ · _) (by simp only [Network.step, schemeWith, r.1, r.2]))
  have tap (text i) : Network.tap (S := schemeWith g) ⟨E, K⟩ greatest text i = Network.tap (S := schemeWith f) ⟨E, L⟩ greatest text i := by
    have s : Network.streams (S := schemeWith g) ⟨E, K⟩ text i = Network.streams (S := schemeWith f) ⟨E, L⟩ text i := fold (List.rel_flatten (List.forall₂_take i e)) _
    have n := e.length_eq; rw [tap_is, tap_is, s]
    have k : (K[i]?.bind (·.head?)).map (·.norm) = (L[i]?.bind (·.head?)).map (·.norm) := by
      by_cases lt : i < K.length; swap; · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (l := L) (by omega)]
      have r := e.get (n ▸ lt) lt; rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (n ▸ lt)]; simp only [List.get_eq_getElem, Option.bind_some] at r ⊢
      generalize L[i]'_ = a, K[i] = b at r ⊢; cases r with | nil => rfl | cons r => exact congrArg some r.1.symm
    rw [k]
  simp only [Network.run, tap]; simp only [schemeWith, e.length_eq]
/-- **It runs as the network does.** -/
theorem ready_run {N M} (h : ready N = some M) (greatest) : M.run greatest = N.run greatest := by
  obtain ⟨K, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact run_same (f := Position.rotaryTables) (g := fun _ => given) (each (fun _ _ => each fun _ _ => Block.ready_ok) e) greatest

/-! ## From files (untrusted) -/
open Lean (Json)
abbrev Reads (α : Type) := Store → Json → Except String α
section
variable {α : Type} (s : Store) (j : Json)
def kind : String := (j.getStr? <|> j.getObjValAs? String "is").toOption.getD ""
def part (name : String) (f : Reads α) : Except String α := j.getObjVal? name >>= fun x => within name (f s x)
def unless' (word name : String) (f : Reads α) : Except String (Option α) := part s j name fun s x => if x == .str word then pure none else some <$> f s x
def either (name no yes : String) : Except String Bool := part s j name fun _ x => if x == .str no then pure false else if x == .str yes then pure true else throw "no such word"
def weights [Load α] (name : String) : Except String α := part s j "W" (field · · name)
end
def readDecimal : Reads Dsl.Decimal := fun _ j => do
  let some [m, e] := ((← j.getStr?).splitOn "e").mapM String.toInt? | throw "no decimal"
  pure (.of (m < 0) m.natAbs e)
/-- Numbers in pieces. A word that isn't finite gives a third, which no range admits. -/
def summed (x : Mat ℚ) : Vec ℚ := vec x.size fun i => have y := x i; if ∀ j < y.size, |y j| < 2 ^ 128 then total y.size y else 1 / 3
def RMSNorm.load : Reads RMSNorm := fun s j => .mk <$> field s j "eps" <*> unless' s j "width" "dim" Load.load <*> weights s j "gain"
def RoPE.load : Reads RoPE := fun s j => .mk <$> part s j "theta" readDecimal <*> unless' s j "none" "scaling" (fun s j => .mk <$> part s j "factor" readDecimal <*> part s j "low_freq_factor" readDecimal <*>
  part s j "high_freq_factor" readDecimal <*> field s j "original_context") <*> unless' s j "none" "period" Load.load
def LogPosition.load : Reads LogPosition := fun s j => .mk <$> part s j "scale" readDecimal <*> field s j "floor" <*> field s j "offset" <*> (cond · .apart .joint) <$> either s j "rounding" "joint" "apart"
def Position.load : Reads Position := fun s j => let own (name) := (fun x : Vec (Cube ℚ) => (⟨x.size, fun t => vec 64 fun i => let y := summed (x t i); (y 0, y 1)⟩ : RotaryTable)) <$> weights s j name
  match kind (j.getObjValD "pos") with
  | "private" => .secret <$> own "turn_q" <*> own "turn_k"
  | "none" => .none <$> unless' s j "none" "temperature" LogPosition.load
  | _ => either s j "temperature" "none" "none" *> .rope <$> part s j "pos" RoPE.load
def Attention.load : Reads Attention := fun s j => .mk <$> field s j "heads" <*> field s j "kv_heads" <*> Position.load s j <*> unless' s j "causal" "mask" (field · · "length") <*>
  unless' s j "grouped" "kv_map" Load.load <*> weights s j "q" <*> weights s j "k" <*> weights s j "v" <*> weights s j "o"
def MLP.load : Reads MLP := fun s j => .mk <$> field s j "hidden" <*> weights s j "gate" <*> weights s j "up" <*> weights s j "down"
def MoE.load : Reads MoE := fun s j => let e := j.getObjValD "expert"
  .mk <$> field s j "experts" <*> field s e "hidden" <*> either s j "normalize" "none" "unit" <*> weights s j "router" <*> weights s e "gate" <*> weights s e "up" <*> weights s e "down" <*> part s j "shared" MLP.load
def Mamba2.load : Reads Mamba2 := fun s j => let conv (x : String) := Conv.mk <$> weights s j x <*> weights s j (x ++ "_taps") <*> weights s j (x ++ "_bias")
  .mk <$> field s j "heads" <*> field s j "groups" <*> part s j "norm" RMSNorm.load <*> conv "x" <*> conv "b" <*> conv "c" <*> weights s j "z" <*> weights s j "step" <*> weights s j "out" <*>
    weights s j "step_bias" <*> (fun x : Cube ℚ => vec x.size fun g => summed (x g)) <$> weights s j "rate" <*> weights s j "skip"
def LatentMoE.load : Reads LatentMoE := fun s j => let e := j.getObjValD "expert"; let o := j.getObjValD "shared"
  .mk <$> field s j "experts" <*> field s j "top_k" <*> field s j "latent" <*> field s e "hidden" <*> field s o "hidden" <*> field s j "gain" <*> field s j "shared_gain" <*>
    summed <$> weights s j "bias" <*> weights s j "latent_gain" <*> weights s j "shared_gain" <*> weights s j "router" <*> weights s j "latent_in" <*> weights s j "latent_out" <*>
    weights s o "up" <*> weights s o "down" <*> weights s e "up" <*> weights s e "down"
def Block.load : Reads Block := fun s j => .mk <$> part s j "pre_norm" RMSNorm.load <*> match kind j with
  | "Attention" => .attention <$> Attention.load s j | "MLP" => .mlp <$> MLP.load s j | "Mamba2" => .mamba2 <$> Mamba2.load s j
  | "MoE" => do if ← either s j "router" "sigmoid" "sigmoid_lut" then .latentMoE <$> LatentMoE.load s j else .moe <$> MoE.load s j
  | x => throw s!"no block in bf16: {x}"
def Ends.load : Reads Ends := fun s j => .mk <$> field s j "vocab" <*> field s j "context" <*> field s j "d_model" <*> (field s j "used_tokens" <|> field s j "vocab") <*>
  (cond · .rounded_scores .exact_scores) <$> either s j "softmax" "exact_scores" "rounded_scores" <*> weights s j "embedding" <*> weights s j "head" <*> part s j "norm" RMSNorm.load
instance : Load Block := ⟨Block.load, ⟨⟨0, none, 0⟩, .mlp ⟨0, 0, 0, 0⟩⟩, none⟩
def load : Reads (Network scheme) := fun s j => (fun (E : Ends) (L : List (List Block)) => ⟨E, L⟩) <$> Ends.load s j <*> field s j "layers"
def functions : Functions := let one (name : String) (f : ℚ → ℚ) : String × (List ℚ → List ℚ) := ("bf16_" ++ name, fun x => [f (x.headD 0)])
  let decimal (x : List ℚ) (i : ℕ) := Dsl.Decimal.of false (x.getD i 0).num.toNat (x.getD (i + 1) 0).num; let nat (x : List ℚ) (i : ℕ) := (x.getD i 0).num.toNat
  let laid (n pairs : ℕ) (p : Position) := (p.made n []).elim [] fun T => [T.2, T.1].flatMap fun U => (List.range n).flatMap fun t => (List.range pairs).flatMap fun i => [(U t i).1, (U t i).2]
  [one "round" roundBf16, one "near" (roundHalfAway ·), one "exp2" exp2Neg, one "exp2_bin" (exp2NegBin ·.num), one "sigmoid" sigmoid, one "silu" silu, ("bf16_root", fun x => [sqrtRatio (x.getD 0 0) (x.getD 1 0)]),
   one "word" (words.getD ·.num.toNat 0), one "relu2" relu2, one "score" sigmoidLut, one "step" (logSoftplus ·), one "decay" (decayStep ·.num), one "gate" roundGate,
   ("bf16_powers", fun x => [exp2Bits18, exp2NegBits12, exp2Bits13, exp2NegBits14].map (hornerFraction · (x.headD 0).num)), ("bf16_block", fun x => let y := blockQuantize ⟨128, (x.getD · 0)⟩; (List.range 128).map y),
   ("bf16_rope", fun x => laid (nat x 0) 64 (.rope ⟨decimal x 2, if x.length ≤ 4 then none else some ⟨decimal x 4, decimal x 6, decimal x 8, nat x 10⟩, if nat x 1 = 0 then none else some (nat x 1)⟩)),
   ("bf16_late", fun x => laid (nat x 0) 1 (.none (if x.length ≤ 1 then none else some ⟨decimal x 1, nat x 3, nat x 4, if nat x 5 = 0 then .joint else .apart⟩)))]
/-- MEMBER TOKEN .. -/
def main (arguments : List String) : IO UInt32 := do
  let (s, j) ← readJson (arguments.headD "")
  let some N := ready (← IO.ofExcept (load s j)) | throw (.userError "a table has an entry near a tie")
  N.show (← IO.ofExcept (field s j "depth")) (arguments.tail.map String.toNat!); return 0
end KL.Eval.Bf16
