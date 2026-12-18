-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecFew.lean: more of SpecFlat, on weights that go by their first index: rules on few places are gone through, and others made plainer. -/
import KL.SpecFlat
namespace KL.Spec
open Finset Function
variable (K : Nm → Option (List ℕ × Level))
def headed : World := fun m l => ((K m).map (·.2.at [l.headD 0])).getD 0
def listed (m : Nm) (ixs : List Ix) : Bool := m.kind = .weight ∧ ∃ q ∈ K m, List.Forall₂ (· ≤ ·) (ixs.map Ix.top) q.1
def Ex.listed : Ex → Bool | .leaf m ixs => Spec.listed K m ixs | .add a b | .mul a b => a.listed ∧ b.listed | .sum _ a => a.listed | _ => true
def every (p : Env → Bool) : List Var → Env → Bool | [], e => p e | v :: vs, e => ∀ k ≤ v.top, every p vs (update e v k)
def Ex.tried (a : Ex) (lo hi : ℤ) : Bool := a.listed K ∧ every (fun e => let x := a.val (headed K) e; lo ≤ x ∧ x ≤ hi) a.free.dedup 0
/-- A row is read as its number, and a factor leaves a sum that it doesn't depend on. -/
def Ex.eased : Ex → Ex
  | .leaf m (.num k :: x :: l) => if Spec.listed K m (.num k :: x :: l) then .num (headed K m [k]) else .leaf m (.num k :: x :: l)
  | .add a b => .add a.eased b.eased | .mul a b => .mul a.eased b.eased
  | .sum v (.mul (.mul p g) a) => if v ∈ p.free then .sum v (.mul (.mul p.eased g.eased) a.eased) else .mul p.eased (.sum v (.mul g.eased a.eased))
  | .sum v a => .sum v a.eased | a => a
def Rules.eased (hard : Nm → Bool) (R : Rules) : Rules := ⟨(R.zero.filter fun a => ¬(a.names.any hard ∧ a.tried K 0 0)).map (·.eased K), R.bits, R.within.filter fun q => ¬(hard q.1 ∧ (Ex.leaf q.1 q.2.1).tried K q.2.2.1 q.2.2.2)⟩
variable {K} {W : World}
theorem every_at {p} {e : Env} (he : Ok e) : ∀ {vs e'}, vs.Nodup → every p vs e' → ∃ x, p x ∧ ∀ v, x v = if v ∈ vs then e v else e' v
  | [], _, _, h => ⟨_, h, fun _ => rfl⟩
  | v :: _, _, n, h => let ⟨x, a, b⟩ := every_at he n.of_cons (of_decide_eq_true h _ (he v)); ⟨x, a, fun u => by rw [b]; by_cases c : u = v <;> simp [c]⟩
variable (h : ∀ m q, K m = some q → m.kind = .weight → ∀ l, List.Forall₂ (· ≤ ·) l q.1 → W m l = q.2.at [l.headD 0])
include h
theorem listed_eq {m ixs e} (c : listed K m ixs) (he : Ok e) : W m (vals e ixs) = headed K m (vals e ixs) := by
  obtain ⟨k, q, f, c⟩ := of_decide_eq_true c; rw [headed, h m q f k _ (vals_le he c), show K m = some q from f]; rfl
theorem Ex.listed_eq : ∀ (a : Ex) {e}, a.listed K → Ok e → a.val W e = a.val (headed K) e
  | .num _, _, _, _ | .tie .., _, _, _ => rfl
  | .leaf .., _, c, he => Spec.listed_eq h c he
  | .add a b, _, c, he | .mul a b, _, c, he => by simp only [val, a.listed_eq (of_decide_eq_true c).1 he, b.listed_eq (of_decide_eq_true c).2 he]
  | .sum _ a, _, c, he => sum_congr rfl fun _ m => a.listed_eq c (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
theorem Ex.tried_le {a : Ex} {lo hi e} (c : a.tried K lo hi) (he : Ok e) : lo ≤ a.val W e ∧ a.val W e ≤ hi := by
  obtain ⟨x, p, q⟩ := every_at he (List.nodup_dedup _) (of_decide_eq_true c).2
  rw [a.listed_eq h (of_decide_eq_true c).1 he, a.val_free (e' := x) fun v m => by rw [q, if_pos (List.mem_dedup.2 m)]]; exact of_decide_eq_true p
theorem Ex.val_eased (a : Ex) : ∀ {e}, Ok e → (a.eased K).val W e = a.val W e := by
  fun_induction eased K a with intro e he
  | case1 _ _ _ _ c => exact (Spec.listed_eq h c he).symm
  | case3 _ _ a b | case4 _ _ a b => simp only [val, a he, b he]
  | case5 _ _ _ _ _ a b c => exact sum_congr rfl fun _ m => have k := he.update (Nat.le_of_lt_succ (mem_range.1 m)); by simp only [val, a k, b k, c k]
  | case6 v p _ _ n a b c =>
    simp only [val, mul_sum, a he]
    exact sum_congr rfl fun i m => have k := he.update (Nat.le_of_lt_succ (mem_range.1 m)); by simp only [b k, c k, mul_assoc, p.val_free (e := update e v i) (e' := e) fun u x => update_of_ne (ne_of_mem_of_not_mem x n) ..]
  | case7 _ _ _ a => exact sum_congr rfl fun _ m => a (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
  | _ => rfl
theorem Rules.of_eased {hard} {R : Rules} (H : (R.eased K hard).Hold W) : R.Hold W := fun e he => by
  refine ⟨fun a m => ?_, (H e he).bits, fun q m => ?_⟩
  · by_cases c : a.names.any hard ∧ a.tried K 0 0
    exacts [have := Ex.tried_le h c.2 he; this.1.antisymm this.2 ▸ dvd_zero _, a.val_eased h he ▸ (H e he).zero _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true c⟩))]
  · by_cases c : hard q.1 ∧ (Ex.leaf q.1 q.2.1).tried K q.2.2.1 q.2.2.2
    exacts [Ex.tried_le h c.2 he, (H e he).within _ (List.mem_filter.2 ⟨m, decide_eq_true c⟩)]
end KL.Spec
