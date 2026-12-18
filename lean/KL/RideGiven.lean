-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideGiven.lean: the premises of KL/Ride for a system with a string and its bond and twin. -/
import KL.RideSpun
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
/-- Neither text begins the other. -/
def Unrelated (a b : Bytes) : Prop := ¬ a <+: b ∧ ¬ b <+: a
theorem Unrelated.ne {a b : Bytes} (h : Unrelated a b) (u v) : a ++ u ≠ b ++ v := fun e => (List.append_eq_append_iff.1 e).elim (fun ⟨_, k, _⟩ => h.1 ⟨_, k.symm⟩) fun ⟨_, k, _⟩ => h.2 ⟨_, k.symm⟩
theorem clash {a b u v} (e : chainInput zeros a u = chainInput zeros b v) (m : a ∈ ["weights", "safeguard", "sample", "sample2", "batch"] := by simp) (m' : b ∈ ["weights", "safeguard", "sample", "sample2", "batch"] := by simp) : a = b ∧ u = v :=
  have fit : ∀ a ∈ ["weights", "safeguard", "sample", "sample2", "batch"], Ride.Fit a := by simp [Ride.Fit] <;> decide
  (chainInput_inj length_zeros length_zeros (fit a m) (fit b m') e).2
namespace Spun
open _root_.KL.Guarded
variable (S : Spun p) (H : PairPlans) (W : S.Witnesses) (first : S.Mode) {ι : Type} (D : ι → Ridden p S.Secrets (S.Both H))
/-- The copy that a bond or twin reads, with a true index. -/
def Shares (front : Bool) (x : S.Secrets) (s : List Bytes) (r : S.Both H) (w : ℕ × Iop.Size × (ℕ → Bytes)) (v : Bytes) : Prop := let y := W.load s x
  ((S.at s).copies H y r)[front.toNat]? = some w ∧ bif front then (S.at s).safe.CpIndex y.2 (S.safe.tailOf _ r.2 1) v else S.model.CpIndex y.1 (S.model.tailOf _ r.1 1) v
/-- At most one bond and one twin; no first bytes of one proof begin another's; so many places of a copy are read. -/
structure Beside (opens : ℕ) (guess : ℝ≥0∞) : Prop where
  one : Injective fun i => (D i).front
  batches : ∀ i, (∀ m, Unrelated ((D i).B.describe (D i).mode) (S.describe m)) ∧ ∀ j ≠ i, Unrelated ((D i).B.describe (D i).mode) ((D j).B.describe (D j).mode)
  roots : ∀ i, let C := bif (D i).front then S.model else S.safe; (D i).A.frame ≠ C.frame ∧ Unrelated ((D i).A.bound ++ (D i).A.frame) (C.bound ++ C.frame)
  sizes : ∀ i, (D i).H.opens ≤ opens ∧ (D i).B.guess (D i).H ≤ guess ∧
    ((bif (D i).front then S.guard else S.toPrograms).codeAt true).n = ((bif (D i).front then (D i).B.guard else (D i).B.toPrograms).codeAt true).n
variable {S H W D} {certs tails} {V : ∀ i, (D i).B.Secrets → Prop} {certs' : ι → _} {tails' : ι → _} {ε guess moves asks wide serves} (yes : S.passes) (one : S.Settled) (h : S.Planned H W certs tails) (small : S.guess H ≤ guess) (few : S.toPair.batchEffort ≤ asks)
  (fits : ∀ i, (D i).Fits (S.Shares H W (D i).front) (V i) (certs' i) (tails' i) ε moves asks) (beside : S.Beside H D wide guess)
theorem opens {i k y} (o : (D i).rider.Opens k y) : ∃ d : Bytes, match (generalizing := false) k with
  | 0 => d.length = 32 ∧ y = chainInput zeros (bif (D i).front then "sample" else "sample2") (d ++ (D i).A.frame)
  | 1 => y = chainInput zeros (bif (D i).front then "weights" else "safeguard") ((D i).A.bound ++ (D i).A.frame ++ d)
  | 2 => y = chainInput zeros "batch" ((D i).B.describe (D i).mode ++ d) := match k, o with | 0, o | 1, o | 2, o => o
include beside in
theorem apart (i j k k' y) (o : (D i).rider.Opens k y) (o' : (D j).rider.Opens k' y) : i = j ∧ k = k' := by
  obtain ⟨d, a⟩ := opens o; obtain ⟨d', b⟩ := opens o'
  have e : (D i).front = (D j).front → i = j := @beside.one i j; have u := (beside.batches i).2 j
  revert a b e; match k, k' with
  | 2, 2 => exact fun a b _ => ⟨by_contra fun n => (u (Ne.symm n)).ne _ _ (clash (a.symm.trans b)).2, rfl⟩
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 =>
    cases (D i).front <;> cases (D j).front <;> intro a b e <;> (try replace a := a.2) <;> (try replace b := b.2) <;> first | exact ⟨e rfl, rfl⟩ | exact absurd (clash (a.symm.trans b)).1 (by simp)
include beside in
theorem unlike {g : Bool} (C : System p) (e : C = bif g then S.model else S.safe) (d) :
    (¬ ∃ i k, (D i).rider.Opens k (chainInput zeros (bif g then "weights" else "safeguard") (C.bound ++ C.frame ++ d))) ∧
    (d.length = 32 → ¬ ∃ i k, (D i).rider.Opens k (chainInput zeros (bif g then "sample" else "sample2") (d ++ C.frame))) := by
  refine ⟨?_, fun l => ?_⟩ <;> rintro ⟨i, k, o⟩ <;> obtain ⟨d', a⟩ := opens o <;> have r := beside.roots i <;> subst e <;> revert a r <;> match k with
  | 0 | 1 | 2 => cases g <;> cases (D i).front <;> intro r a <;> first
    | exact r.2.ne _ _ (clash a).2.symm | exact r.1 (List.append_inj (clash a.2).2 (l.trans a.1.symm)).2.symm | simpa using (clash a).1 | simpa using (clash a.2).1
include beside in
theorem unlike' (m d) : ¬ ∃ i k, (D i).rider.Opens k (chainInput zeros "batch" (S.describe m ++ d)) := fun ⟨i, k, o⟩ => by
  obtain ⟨d', a⟩ := opens o
  revert a; match k with
  | 2 => exact fun a => ((beside.batches i).1 m).ne _ _ (clash a).2.symm
  | 0 | 1 => cases (D i).front <;> intro a <;> first | exact absurd (clash a).1 (by simp) | exact absurd (clash a.2).1 (by simp)
omit h in
include yes one in
theorem side_drops {V} (plans : H.passes S.toPair) (total : Valid.Meets S H W V) (ok : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (first : S.Mode) (x s) (point : Digest) :
    ∑' d, PMF.uniformOfFintype _ d * (S.model.attemptOnce (S.plansOf H false) W.model false x.1 d false (digestBytes point)).dropped +
      ∑' d, PMF.uniformOfFintype _ d * ((S.at s).safe.attemptOnce (S.plansOf H true) (W.safe s) false (W.load s x).2 d false (digestBytes point)).dropped ≤ up tails.count :=
  (mean_pair _ _).symm.trans_le ((ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (add_le_add_right le_self_add _) _).trans ((Valid.seldom S H W S.bareKinds id id first yes plans one total ok far).1 x s fun _ => (point, default)))
end Spun
end KL
