-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRunTransformer.lean: int_transformer is causal, and its networks are read from files. -/
import KL.EvalBoundsKeygen
import KL.EvalLoadInt
import KL.EvalShow
import KL.SaysCurveTurn
namespace KL.Eval
open Finset
theorem largest_congr {f g : ℕ → ℤ} {n} (h : ∀ i ≤ n, f i = g i) : largest f n = largest g n := by
  induction n with | zero => exact h 0 le_rfl | succ n ih => rw [largest, largest, ih fun i l => h i (by omega), h _ le_rfl]
namespace Int
theorem Softmax.weights_congr (S : Softmax) (t m) {x y : Vec ℤ} (h : ∀ r ≤ m, x r = y r) : (S.weights t m x).2 = (S.weights t m y).2 ∧ ∀ r ≤ m, (S.weights t m x).1 r = (S.weights t m y).1 r := by
  unfold weights; rw [largest_congr h]; split <;> refine ⟨rfl, fun r l => ?_⟩ <;> simp only [vec_get, h r l]
  rename_i B _; rw [largest_congr fun i k => h _ (by have := Nat.mul_div_le r B.block; omega)]
theorem mix_congr {S : Softmax} {t m k} {c : ℤ} {x y : Vec ℤ} {v w : ℕ → ℤ} (h : ∀ r ≤ m, x r = y r) (g : ∀ r ≤ m, v r = w r) :
    let mix (x : Vec ℤ) v := let P := S.weights t m x; round ((2 * (c * 2 ^ P.2) + total (m + 1) P.1) / (2 * total (m + 1) P.1) * dot (m + 1) P.1 v) (k + P.2); mix x v = mix y w := by
  obtain ⟨a, b⟩ := S.weights_congr t m h; have u r (l : r ∈ range (m + 1)) := Nat.le_of_lt_succ (mem_range.1 l)
  simp only [total, dot, a]; rw [sum_congr rfl fun r l => b r (u r l), sum_congr rfl fun r l => congrArg₂ (· * ·) (b r (u r l)) (g r (u r l))]
theorem RoPE.rotate_size (R : Option RoPE) (T n m) : rotate (R.map (·.angles T n)) = rotate (R.map (·.angles T m)) := by
  funext t y i; rcases R with _ | ⟨_ | _, _⟩ <;> rfl
theorem Attention.mix_causal (A : Attention) (t q) {k k' v v' : ℕ → Vec ℤ} (a : ∀ r ≤ t, k r = k' r) (b : ∀ r ≤ t, v r = v' r) : A.mix t q k v = A.mix t q k' v' := by
  have s : A.mask.elim 0 (fun N => t - t % N) ≤ t := by cases A.mask <;> simp
  funext h; simp only [mix]; generalize A.mask.elim 0 (fun N => t - t % N) = o at s ⊢
  exact congrArg (vec _) (funext fun e => mix_congr (fun r l => by simp only [vec_get, a (o + r) (by omega)]) fun r l => by simp only [b (o + r) (by omega)])
theorem Attention.causal (A : Attention) (W E) : Causal (A.apply W E) := fun X Y t h => by
  have a := RoPE.rotate_size A.pos E.nearestAngles X.size Y.size
  have v (r) (l : r ≤ t) : A.value W X r = A.value W Y r := by simp only [value, h r l]
  simp only [apply, rows_get, v t le_rfl, h t le_rfl]
  rw [A.mix_causal t _ (k' := A.key W (A.pos.map (·.angles E.nearestAngles Y.size)) Y) (v' := fun r => (A.value W Y r).1) (fun r l => by simp only [key, h r l, a]) fun r l => by rw [v r l]]
  simp only [query, h t le_rfl, a]
def MLPWeights.read : Reads MLPWeights := fun s j => .mk <$> weights s j "gate" <*> weights s j "up" <*> weights s j "down"
def Block.read : Reads Block := fun s j => match kind j with
  | "Attention" => .attention <$> Attention.read s j <*> (.mk <$> weights s j "q" <*> weights s j "k" <*> weights s j "v" <*> weights s j "o" <*> weights s j "first_k" <*> weights s j "first_v")
  | "MLP" => (.feedForward · · 0 ⟨0, fun _ => ⟨0, 0, 0⟩⟩) <$> FeedForward.read s j <*> MLPWeights.read s j
  | "MoE" => .feedForward <$> FeedForward.read s j <*> part s j "shared" MLPWeights.read <*> weights s j "router" <*> part s j "expert" fun s j =>
      (fun gate up down : Cube ℤ => ⟨gate.size, fun e => ⟨gate e, up e, down e⟩⟩) <$> weights s j "gate" <*> weights s j "up" <*> weights s j "down"
  | other => throw s!"no block {other}"
open Says in
/-- A guess at the nearest integers, by pair and position. -/
def RoPE.guess (R : RoPE) (context : ℕ) : Mat (ℤ × ℤ) := let base := R.theta.elim 1 fun θ => θ.mantissa * 10 ^ θ.exponent.toNat; let n := R.period.getD context; let a : ℤ := R.amplitude.elim (↑) fun _ => 0
  Eval.rows 64 fun p => let z := Turn.of (Nat.sqrt^[6] ((2 ^ 80) ^ 64 / base ^ p)); let w := scan n (⟨Says.one, 0, 0⟩ : Turn) fun _ w => w.mul z
    vec n fun t => (round (a * (w t).re) 128, round (a * (w t).im) 128)
def WeightedEnds.read : Reads WeightedEnds := fun s j => do
  let E ← Ends.read s j; let marks : Vec ℤ ← field s j "unused"
  let blocks := (← (← (← j.getObjVal? "layers").getArr?).mapM (·.getArr?)).flatten.toList.map (·.getObjValD "pos")
  let used := if (j.getObjVal? "used_tokens").isOk then E.usedTokens else match Eval.usedTokens E.vocab (marks · ≠ 0) with | .int n => .first n.toNat | .secret => .marked | _ => .all
  .mk { E with usedTokens := used } <$> part s j "embedding" (weights · · "lines") <*> part s j "head" (weights · · "lines") <*> pure ⟨marks.size, (marks · ≠ 0)⟩ <*>
    match blocks.find? (fun x => kind (x.getObjValD "table") = "nearest") with | some R => (·.guess E.context) <$> RoPE.read s R | none => pure 0
end Int
namespace Transformer
open KL.Eval.Int
theorem causal : scheme.Causal where
  embed E x y t h := congrArg (E.embedding.norm.apply E.dModel <| E.embeddingWeights ·) (h t le_rfl)
  norm _ _ _ _ t h := h t le_rfl
  block E b x y t h := by
    cases b <;> simp only [scheme, vec_get, rows_get, h t le_rfl]; exact congrArg (fun z : Row × Bool => (z.1, _ || _ && (_ || z.2))) (Attention.causal _ _ E x y t h)
  finalNorm E d x y t h := by simp only [scheme, vec_get, h t le_rfl]
open Says in
/-- The test of a table, for a whole theta. -/
def tabled (E : WeightedEnds) (R : RoPE) : Bool := match R.table with
  | .nearest θ a => let base := θ.mantissa * 10 ^ θ.exponent.toNat
    let all := Eval.rows 64 fun p => let m := Nat.sqrt^[6] ((2 ^ 80) ^ 64 / base ^ p); let T := E.nearestAngles p
      decide (m ^ 64 * base ^ p ≤ (2 ^ 80) ^ 64 ∧ (2 ^ 80) ^ 64 ≤ (m + 1) ^ 64 * base ^ p) &&
        column a (T · |>.1) (T · |>.2) (Turn.of m) (R.period.getD E.context) 0 ⟨Says.one, 0, 0⟩
    decide (1 ≤ base ∧ 0 ≤ θ.exponent) && (List.range 64).all all
  | _ => false
def anglesOk (N : Network scheme) : Bool := (N.layers.flatten.filterMap fun | .attention A _ => A.pos.filter (·.nearest) | _ => none).dedup.all (tabled N.ends)
theorem angles_of {N : Network scheme} (h : anglesOk N) : HasNearestAngles N := fun layer m A W k θ a period r p hp t ht => by
  have := List.all_eq_true.1 h _ (List.mem_dedup.2 (List.mem_filterMap.2 ⟨_, List.mem_flatten.2 ⟨_, m, k⟩, Option.filter_eq_some_iff.2 ⟨r, rfl⟩⟩))
  simp only [tabled, rows_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
  have c := Says.column_of (Int.natCast_nonneg a) (Says.angle_near this.1.1 (this.2 p hp).1) _ 0 _ (by simp [Says.Turn.Near]) (this.2 p hp).2 t t.zero_le (by omega)
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le this.1.2
  rw [hx] at c ⊢; simp only [Int.toNat_natCast, zpow_natCast] at c ⊢; push_cast at c; simp only [round_eq] at c; exact Prod.ext c.1 c.2
instance : Load scheme.Ends := ⟨WeightedEnds.read, ⟨⟨false, 0, .all, 0, 0, default, ⟨.inr default, none, 0, 0, 0⟩⟩, 0, 0, Load.blank, 0⟩, none⟩
instance : Load scheme.Block := ⟨Block.read, .feedForward ⟨⟨0, default, [], default, 0, default, []⟩, none, 0, default⟩ ⟨0, 0, 0⟩ 0 ⟨0, fun _ => ⟨0, 0, 0⟩⟩, none⟩
/-- Lists stand behind their lengths. -/
def lists : ℕ → List ℤ → List (List ℤ) | 0, _ | _, [] => [] | k + 1, n :: more => more.take n.toNat :: lists k (more.drop n.toNat)
def functions : Functions := let codes : List ByteCode := [.code10x2, .code9x3, .code11x2, .code11x3]; let steps (l : List ℤ) := l.map fun x => (x.toNat / 64, x.toNat % 64)
  let whole (name : String) (f : List ℤ → List ℤ) : String × (List ℚ → List ℚ) := (name, fun x => (f (x.map (·.num))).map (↑))
  let shifted name (f : ℕ → ℤ → ℤ) := whole name fun x => [f (x.getD 0 0).toNat (x.getD 1 0)]
  [shifted "exp16" (ExpTable.exp16 · |>.at), shifted "exp18" (ExpTable.exp18 · |>.at), shifted "sigmoid10" (SigmoidTable.sigmoid10 · |>.at), shifted "sigmoid11" (SigmoidTable.sigmoid11 · |>.at),
   shifted "round" fun k x => round x k, shifted "log_position" fun floor t => LogPosition.at ⟨floor, 1⟩ t.toNat,
   whole "byte_code" fun x => let code := codes.getD (x.headD 0).toNat default; listed (code.bytes x.tail.length (x.tail.getD · 0)),
   whole "gauge" fun x => let G := (codes.getD (x.headD 0).toNat default).gauge; G.2 :: G.1.flatten,
   whole "clamped" fun | [b, h, flag, y] => let f : Clamped := ⟨b.toNat, h.toNat, [.none, .signed, .symmetric].getD flag.toNat .none⟩; [f.clamp y, (f.saturates y).toNat] | _ => [],
   whole "recurrence" fun | [c, s, a, t] => let z := (RoPE.angles ⟨.recurrence [(c, s)] (.inr [a]), none⟩ 0 (t.toNat + 1)) 0 t.toNat; [z.1, z.2] | _ => [],
   whole "nearest" fun | [m, e, a, n, t] => if h : m.toNat % 10 ≠ 0 then let T := RoPE.guess ⟨.nearest ⟨false, m.toNat, e, .inl h⟩ a.toNat, none⟩ n.toNat; (List.range 64).flatMap fun p => [(T p t.toNat).1, (T p t.toNat).2] else [] | _ => [],
   whole "piecewise" fun | x :: cut :: more => (match lists 5 more with | [s, a, b, c, d] => [Activation.at (.piecewise (steps s) [⟨cut.toNat, a, b, c, d⟩]) 0 x] | _ => []) | _ => [],
   whole "piecewise_bits" fun | x :: more => (match lists 4 more with | s :: coefs => [Activation.at (.piecewiseBits (steps s) [coefs]) 0 x] | _ => []) | _ => []]
def main : List String → IO UInt32 | ["apply"] => functions.main | given => showMain scheme given
end Transformer
end KL.Eval
