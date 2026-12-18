-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRangeKit.lean: tests for the range rules that the integer schemes share, at given helpers, and the best helpers. -/
import KL.EvalBoundsKit
import KL.EvalShared
namespace KL.Eval
open Finset
instance (b x) : Decidable (IsSigned b x) := by unfold IsSigned; infer_instance
instance (b x) : Decidable (IsUnsigned b x) := by unfold IsUnsigned; infer_instance
instance (b x) : Decidable (InBytes b x) := decidable_of_iff ((-128) * ((256 ^ b - 1) / 255) ≤ x ∧ x ≤ 127 * ((256 ^ b - 1) / 255)) .rfl
instance (d a b) : Decidable (RootsFit d a b) := by unfold RootsFit; infer_instance
/-- For all numbers under n, on threads or not. -/
def each (n : ℕ) (p : ℕ → Bool) : Bool := let x := rows n p; (List.range n).all x
@[specialize] def upTo (n : ℕ) (p : ℕ → Bool) : Bool := match n with | 0 => true | n + 1 => p n && upTo n p
@[simp] theorem each_iff {n p} : each n p ↔ ∀ i < n, p i := by simp [each]
@[simp] theorem upTo_iff {n p} : upTo n p ↔ ∀ i < n, p i := by
  induction n with | zero => simp [upTo] | succ n ih => rw [upTo, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-! ## Gauges -/
def gauged (G : List (List ℤ)) (b n : ℕ) (x : ℕ → ℤ) : Mat ℤ := vec b fun a => let g := vec b ((G.getD a []).getD · 0); vec n fun c => dot b g fun j => x (n * j + c)
def inner (b n : ℕ) (u v : Mat ℤ) : ℤ := total b fun a => dot n (u a) (v a)
theorem inner_gauged (G n u v) : inner G.length n (gauged G G.length n u) (gauged G G.length n v) = gaugedInner G n u v := rfl
def squared (G : List (List ℤ)) (n : ℕ) (u : ℕ → ℤ) : ℤ := let y := gauged G G.length n u; inner G.length n y y
theorem squared_eq (G n u) : squared G n u = gaugedInner G n u u := rfl
/-- Of 128 lines from the first on. -/
def gram (G : List (List ℤ)) (b n : ℕ) (M : Mat ℤ) (first : ℕ) : Mat ℤ := let y := vec 128 fun x => gauged G b n (M (first + x)); mat 128 128 fun x z => inner b n (y x) (y z)

/-! ## Roots of matrices -/
/-- The rounded lower root of A, or 0 from where it has none. Untrusted. -/
def cholesky (n : ℕ) (A : Mat ℤ) : Mat ℤ := let k := 48
  let L := (List.range n).foldl (init := (#[] : Array (Array ℤ))) fun L i => L.push <| (List.range (i + 1)).foldl (init := #[]) fun row j =>
    let other := if j = i then row else L[j]!; let left := A i j <<< (2 * k) - dot j (row.getD · 0) (other.getD · 0)
    row.push (if j = i then Int.sqrt left else left / other[j]!)
  mat n n fun i j => round ((L.getD i #[]).getD j 0) k
def radiusOk (A : Mat ℤ) (r : ℤ) (R : Mat ℤ) : Bool := upTo 128 fun x => upTo 128 fun y =>
  (-2 ^ 40 ≤ R x y ∧ R x y < 3 * 2 ^ 40) ∧ |(if x = y then r ^ 2 - 2048 * r else 0) - A x y - dot 128 (R x) (R y)| ≤ 16 * r
def radiusRoot (A : Mat ℤ) (r : ℤ) : Mat ℤ := cholesky 128 (mat 128 128 fun x y => (if x = y then r ^ 2 - 2047 * r else 0) - A x y)
theorem halves (f : ℕ → ℤ) : ∑ z ∈ range 2 ×ˢ range 64, f (64 * z.1 + z.2) = ∑ z ∈ range 128, f z := by
  rw [sum_product, show 128 = 64 + 64 from rfl, sum_range_add]; simp [sum_range_succ]
theorem radius_of {A : Mat ℤ} {B : ℕ × ℕ → ℕ × ℕ → ℤ} {r R} (e : ∀ x ∈ range 2 ×ˢ range 64, ∀ y ∈ range 2 ×ˢ range 64, B x y = A (64 * x.1 + x.2) (64 * y.1 + y.2)) (h : radiusOk A r R) : HasRadius B r := by
  refine ⟨fun x y => R (64 * x.1 + x.2) (64 * y.1 + y.2), fun x a y b => ?_⟩
  rw [e x a y b]; simp only [mem_product, mem_range] at a b
  have := of_decide_eq_true (upTo_iff.1 (upTo_iff.1 h (64 * x.1 + x.2) (by omega)) (64 * y.1 + y.2) (by omega))
  rw [halves fun z => R _ z * R _ z]; simpa only [dot, show 64 * x.1 + x.2 = 64 * y.1 + y.2 ↔ x = y from ⟨fun k => Prod.ext (by omega) (by omega), (· ▸ rfl)⟩] using this

/-! ## Curves, norms, ends and rotations -/
def curveEnds (c : ℕ → ℕ → ℤ) (u N : ℤ) : List ℤ := let φ := piecewiseBits fixedSteps ⟨3, fun j => ⟨43, c j⟩⟩; let f₁ := piecewiseBits fixedSteps ⟨3, fun j => ⟨43, if j = 2 then c 1 else 0⟩⟩; let z : ℤ := 85 * 2 ^ 15
  |φ z + (f₁ z + u) * N| :: |φ (-z - 1) - (f₁ (-z - 1) + u) * N| ::
    [(0 : ℤ), 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 21, 29, 37, 45, 53, 69, 85].flatMap fun s => [2 ^ 15 * s, -2 ^ 15 * s].flatMap fun x => [|φ x|, |φ (x - 1)|]
def activationOk (c : ℕ → ℕ → ℤ) (a M u w N : ℤ) : Bool :=
  (∀ j < 3, (∀ k < 43, IsSigned 25 (c j k)) ∧ 43 * ∑ k ∈ range 43, c j k ^ 2 ≤ 2 ^ [38, 20, 52].getD j 0) ∧ (0 < a ∧ a ≤ 16 ∧ a ∣ 96 ∧ 0 ≤ M ∧ M * maxSum < 2 ^ 45) ∧
  (IsSigned 22 u ∧ IsUnsigned 22 w ∧ IsUnsigned 27 N) ∧ (∀ k < 27, 0 ≤ c 0 (k + 1) ∧ c 0 (k + 1) * w ≤ 2 ^ k ∧ c 1 (k + 1) = 0 ∧ c 2 (k + 1) = u * c 0 (k + 1)) ∧
  (∀ x ∈ curveEnds c u N, x ≤ M) ∧ 1 ≤ (N + 1) * w - (a * maxSum - 85 * 2 ^ 15) ∧ (N + 1) * w - (a * maxSum - 85 * 2 ^ 15) ≤ 2 ^ 28
theorem activation_of {c a M u w N} (h : activationOk c a M u w N) : ActivationFits c a M := by
  obtain ⟨a, b, d, e, f, g⟩ := of_decide_eq_true h
  rw [curveEnds, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_flatMap] at f
  exact ⟨a, b, u, w, N, d, e, fun s m x k => let y := List.forall_mem_flatMap.1 (f.2.2 s m) x k; ⟨y _ (.head _), y _ (.tail _ (.head _))⟩, g, f.1, f.2.1⟩
/-- u, w, N and the least M at them. With no slope, u is free, and lies between the two ends. Untrusted. -/
def bestCurve (c : ℕ → ℕ → ℤ) (a : ℤ) : ℤ × ℤ × ℤ × ℤ := let live := (List.range 27).filter fun k => 0 < c 0 (k + 1)
  let w := live.foldl (fun w k => min w (2 ^ k / c 0 (k + 1))) (2 ^ 22 - 1); let N := max 0 ((a * maxSum - 85 * 2 ^ 15) / w); let most u := (curveEnds c u N).foldl max 0
  let u := match live with
    | k :: _ => c 2 (k + 1) / c 0 (k + 1)
    | [] => ((List.range 24).foldl (fun (l, h) _ => let m := (l + h) / 2; if most m ≤ most (m + 1) then (l, m) else (m + 1, h)) (-2 ^ 21, 2 ^ 21 - 1)).1
  (u, w, N, most u)
def normOk (ε g e : ℤ) (b c : ℕ) (ℓ L : ℤ) : Bool := IsUnsigned 90 ε ∧ IsUnsigned 44 g ∧ e ^ 2 ≤ ε ∧ IsUnsigned b L ∧ ℓ ^ 2 + ε < L ^ 2 ∧ g * L < 2 ^ 32 * (2 ^ c - 1)
theorem norm_of {ε g e b c ℓ L} (h : normOk ε g e b c ℓ L) : NormTakes ε g e b c ℓ := by obtain ⟨a, b, d, e⟩ := of_decide_eq_true h; exact ⟨a, b, d, L, e⟩
def bestLength (ε ℓ : ℤ) : ℤ := Int.sqrt (ℓ ^ 2 + ε) + 1
def endsOk (vocab width inputs : ℕ) (embedding head : Mat ℤ) (unused : ℕ → Bool) (scale Q K : ℤ) : Bool :=
  decide (width ∈ Icc 1 8192 ∧ IsUnsigned 7 scale ∧ ¬unused 0 ∧ IsUnsigned 44 K ∧ scale ^ 2 * K * Q ≤ 4096 * 2078277632 ^ 2) && each vocab fun v => have e := embedding v; have h := head v
    (upTo width fun c => -4227200 ≤ e c ∧ e c ≤ 4226943) && (upTo inputs fun c => IsSigned 15 (h c)) && decide (dot inputs h h ≤ if unused v then 0 else K)
theorem ends_of {vocab width inputs} {e h : Mat ℤ} {unused scale Q K} (k : endsOk vocab width inputs e h unused scale Q K) : EndsFit vocab width inputs (e · ·) (h · ·) unused scale Q := by
  simp only [endsOk, Bool.and_eq_true, decide_eq_true_eq, each_iff, upTo_iff, dot, ← sq] at k
  obtain ⟨⟨a, b, c, d, f⟩, g⟩ := k; exact ⟨a, b, c, K, d, f, fun v l => ⟨(g v l).1.1, (g v l).1.2, (g v l).2⟩⟩
def bestHead (vocab inputs : ℕ) (head : Mat ℤ) : ℤ := let x := rows vocab fun v => dot inputs (head v) (head v); (List.range vocab).foldl (max · <| x ·) 0
/-- With a bound τ on the entries' lengths. -/
def turnOk (m : ℕ) (z : ℤ × ℤ) (a τ : ℤ) : Bool := have T := angles m z a
  decide (IsUnsigned 46 a ∧ (z = 0 ∨ 2 ^ 40 ≤ a ∧ IsSigned 49 (z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92))) && upTo m fun t => have x := T t; (IsSigned 14 x.1 ∧ IsSigned 14 x.2) ∧ x.1 ^ 2 + x.2 ^ 2 ≤ τ ^ 2
theorem turn_of {m z a τ} (h : turnOk m z a τ) : RotationFits m z a ∧ ∀ t < m, (angles m z a t).1 ^ 2 + (angles m z a t).2 ^ 2 ≤ τ ^ 2 := by
  simp only [turnOk, Bool.and_eq_true, decide_eq_true_eq, upTo_iff] at h; exact ⟨⟨h.1.1, h.1.2, fun t l => (h.2 t l).1⟩, fun t l => (h.2 t l).2⟩
/-- The least root that is not under the number. -/
def rootUp (x : ℤ) : ℤ := if x ≤ 0 then 0 else Int.sqrt (x - 1) + 1
def bestTurn (m : ℕ) (z : ℤ × ℤ) (a : ℤ) : ℤ := have T := angles m z a; rootUp ((List.range m).foldl (fun s t => max s ((T t).1 ^ 2 + (T t).2 ^ 2)) 0)
end KL.Eval
