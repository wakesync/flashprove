-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Kit.lean: the blocks that a bf16 program and its numbers stand for. -/
import KL.EvalBf16Blocks
import KL.SaysStrict
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Block Decimal Position
open KL.Bf16 (Layer line)
open Says Says.Floats
def vecOf (n : ℕ) (w : List ℕ → ℚ) (l : List ℕ := []) : Vec ℚ := ⟨n, fun c => w (l ++ [c])⟩
def matOf (m n : ℕ) (w : List ℕ → ℚ) (l : List ℕ := []) : Mat ℚ := ⟨m, fun r => vecOf n w (l ++ [r])⟩
def cubeOf (k m n : ℕ) (w : List ℕ → ℚ) : Cube ℚ := ⟨k, fun i => matOf m n w [i]⟩
def decimalOf (x : StatementLanguage.Decimal) : Dsl.Decimal := ⟨x.negative, x.mantissa, x.exponent, x.normal⟩
def units (x : ℚ) : ℕ := ⌊2 ^ 64 * x⌋₊
def RMSNorm.read (width : ℕ) (rule : Norm) (own last gain : List ℕ → ℚ) : RMSNorm :=
  if rule.bind (·.count) = none then ⟨units (Floats.held last 1), none, vecOf width gain⟩ else ⟨units (Floats.held own 1), some (units (Floats.held own 0)), vecOf width gain⟩
def chunkOf : StatementLanguage.Span → Option ℕ | .chunk n => some n | _ => none
def pieces (rows : ℕ) (turn : List ℕ → ℚ) : RotaryTable := table rows fun t p => (turn [t, p, 0, 0] + turn [t, p, 0, 1], turn [t, p, 1, 0] + turn [t, p, 1, 1])
/-- apart: the frame serves long requests too. -/
def Position.read (rows : ℕ) (apart : Bool) (x : Words) (w : Layer) : Position := match x.position with
  | .rotary base _ _ _ _ s => .rope ⟨decimalOf base, match s with | .llama3 k l h n => some ⟨decimalOf k, decimalOf l, decimalOf h, n⟩ | _ => Option.none, chunkOf x.span⟩
  | .none => .none (x.factor.map fun q => ⟨match q.slope with | .value s => decimalOf s | _ => .of false 0, q.step, q.offset, if apart then .apart else .joint⟩)
  | _ => .secret (pieces rows (w "turn_q")) (pieces rows (w "turn_k"))
/-- A head without a key head has no lines in o. -/
def Attention.read (width rows : ℕ) (apart : Bool) (A : StatementLanguage.Attention) (w : Layer) : Attention := let group := A.grouping.group A.heads A.keyHeads
  { heads := A.heads, kv_heads := A.keyHeads, pos := .read rows apart (.of A) w, mask := chunkOf A.mask.span, kv_map := if A.grouping = .even then none else some ⟨A.heads, (group · |>.getD 0)⟩
    q := cubeOf A.heads 128 width (w "q"), k := cubeOf A.keyHeads 128 width (w "k"), v := cubeOf A.keyHeads 128 width (w "v")
    o := cubeOf width A.heads 128 fun l => if (group (l.getD 1 0)).isSome then w "o" l else 0 }
def MLP.read (width n : ℕ) (w : Layer) : MLP := ⟨n, matOf n width (w "gate"), matOf n width (w "up"), matOf width n (w "down")⟩
def MoE.read (width n : ℕ) (E : Experts) (w : Layer) : MoE := let e := E.router.experts; let k := E.expert.count; let swap key (l : List ℕ) := w key [l.getD 0 0, l.getD 2 0, l.getD 1 0]
  ⟨e, k, E.router.divisor = .chosen, matOf e width (w "router"), cubeOf e k width (swap "routed_gate"), cubeOf e k width (swap "routed_up"), cubeOf e width k (swap "routed_down"), .read width n w⟩

/-! ## The same numbers -/
/-- Whole numbers of 2 ^ -64. -/
def Whole (x : ℚ) : Prop := ∃ n : ℕ, x = n / 2 ^ 64
theorem Whole.units {x} (h : Whole x) : (units x : ℚ) / 2 ^ 64 = x := by obtain ⟨n, rfl⟩ := h; rw [Bf16.units, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
/-- The inputs are alike. -/
structure Alike (a : Input) (b : Floats.Input) : Prop where
  (x : a.x.get = b.x) (normed : a.normed.get = b.normed)
theorem norm_eq {width rule own last gain} {x : Vec ℚ} (h : Whole (divisor width rule own last).2 ∧ (rule.bind (·.count) ≠ none → Whole (Floats.held own 0))) : let y := (RMSNorm.read width rule own last gain).apply width x; let u := divisor width rule own last
    Alike y (normed width u gain x) ∧ y.invRms = KL.Bf16.inverseRoot u.1 (∑ d ∈ range width, x d * x d + u.2) := by
  unfold RMSNorm.read divisor at *; split <;> rename_i z <;> simp only [z, if_true, if_false] at h <;> simp only [RMSNorm.apply, h.1.units]
  exacts [⟨⟨rfl, rfl⟩, rfl⟩, by rw [(h.2 z).units]; exact ⟨⟨rfl, rfl⟩, rfl⟩]
variable {width : ℕ} {w : Layer}
theorem mlp_eq {n : Neurons} {x y} (h : Alike x y) (d) : (MLP.read width n.count w).apply width x.normed d = dense width w n y d := by
  simp only [MLP.apply, MLP.read, linear, vec_get, dotQ, h.normed, silu_eq]; rfl
theorem moe_eq {n : Neurons} {E x y} (h : Alike x y) (d) : (MoE.read width n.count E w).apply width x.normed d = dense width w n y d + experts width w E y d := by
  simp only [MoE.apply, vec_get]; rw [show (MoE.read width n.count E w).shared = .read width n.count w from rfl, mlp_eq h]
  simp only [MLP.apply, MoE.read, linear, vec_get, dotQ, h.normed, silu_eq, sigmoid_eq, decide_eq_true_eq]; rfl
theorem turn_eq {T : Vec (ℚ × ℚ)} {u : List ℕ → ℚ} {t} (h : ∀ p < 64, T p = (u [t, p, 0, 0] + u [t, p, 0, 1], u [t, p, 1, 0] + u [t, p, 1, 1])) (y : Vec ℚ) {c} (m : c ∈ range 128) : rotate T y c = roundBf16 (KL.Bf16.turned u t y c) := by
  simp only [rotate, vec_get, h (c / 2) (by have := mem_range.1 m; omega)]; rfl
variable {rows : ℕ} {apart : Bool} {A : StatementLanguage.Attention} {T : RotaryTable × RotaryTable} {X : Vec Input} {Y : ℕ → Floats.Input} {t : ℕ}
theorem group_eq {h} (_ : h ∈ range A.heads) : let B := Attention.read width rows apart A w; B.kv_map.elim (h / (B.heads / B.kv_heads)) (· h) = (A.grouping.group A.heads A.keyHeads h).getD 0 := by
  simp only [Attention.read]; split <;> rename_i z; exacts [by rw [z]; rfl, rfl]
theorem rounded_mul {a b c e : ℚ} (x : a = b) (y : c = e) : roundBf16 a * c = KL.Bf16.nearest b * e := by subst x y; rfl
theorem exact_eq (h : ∀ r ≤ t, Alike (X r) (Y r)) (size : A.size = 128) (heard : ∀ h < A.heads, (A.grouping.group A.heads A.keyHeads h).isSome) (near : ∀ n ∈ chunkOf A.mask.span, t < n)
    (q : ∀ p < 64, T.1 t p = (w "turn_q" [t, p, 0, 0] + w "turn_q" [t, p, 0, 1], w "turn_q" [t, p, 1, 0] + w "turn_q" [t, p, 1, 1]))
    (k : ∀ j ≤ t, ∀ p < 64, T.2 j p = (w "turn_k" [j, p, 0, 0] + w "turn_k" [j, p, 0, 1], w "turn_k" [j, p, 1, 0] + w "turn_k" [j, p, 1, 1])) (d) :
    (Attention.read width rows apart A w).apply T .exact_scores width X t d = attention width w A Y t d := by
  have start : (Attention.read width rows apart A w).mask.elim 0 (fun n => t - t % n) = 0 := by
    show (chunkOf _).elim _ _ = _; cases e : chunkOf A.mask.span; exacts [rfl, by simp [Nat.mod_eq_of_lt (near _ e)]]
  simp only [Attention.apply, rows_get, vec_get, start, total, attention, size, Nat.sub_zero, zero_add]
  refine sum_congr rfl fun i m => ?_; rw [group_eq m]; generalize e : (A.grouping.group A.heads A.keyHeads i).getD 0 = g
  have s (j) (o : j ∈ range (t + 1)) : dotQ 128 (rotate (T.1 t) (linear 128 width ((Attention.read width rows apart A w).q i) (X t).normed)) (rotate (T.2 j) (linear 128 width ((Attention.read width rows apart A w).k g) (X j).normed)) =
      ∑ c ∈ range 128, KL.Bf16.nearest (KL.Bf16.turned (w ("turn_" ++ "q")) t (line width (Y t).normed (w "q") [i, ·]) c) * KL.Bf16.nearest (KL.Bf16.turned (w ("turn_" ++ "k")) j (line width (Y j).normed (w "k") [g, ·]) c) :=
    have o := Nat.le_of_lt_succ (mem_range.1 o); sum_congr rfl fun c u => by rw [turn_eq q _ u, turn_eq (k j o) _ u, ← (h t le_rfl).normed, ← (h j o).normed]; rfl
  refine sum_congr rfl fun c u => rounded_mul ?_ (if_pos (heard i (mem_range.1 m)))
  simp only [reduceCtorEq, if_false, softmaxExact, vec_get, total, dotQ] at s ⊢
  rw [sup'_congr _ rfl fun j o => by rw [s j o], sum_congr rfl fun j o => by rw [s j o], sum_congr (f := fun j => _ * roundBf16 _) rfl fun j o => by rw [s j o, linear, vec_get, dotQ, (h j (Nat.le_of_lt_succ (mem_range.1 o))).normed]]; rfl
end KL.Eval.Bf16
