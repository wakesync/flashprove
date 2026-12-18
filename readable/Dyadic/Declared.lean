-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch in bf16 declares its weights. -/
import Dyadic.Weights
import Dyadic.Twins.Schedule
noncomputable section
namespace Readable.Direct.Dy
open List
variable [Setting] [Bfloat] {s : Bfloat.Sites.V} {r₀ r : Relation.V} {n : ℕ}
abbrev filedOf (l : List (ℕ × Kept × List Readable.Model.Shape)) := l.map fun q => ((q.2.2, q.2.1), q.1)
theorem gives_all {l done} {width : _ → ℕ} (sub : l ⊆ Readable.Bfloat.stock) (h : Filed done r₀ r n) :
    Gives ((l.mapM fun x => StateT.lift (declare.V x.1 (width x)) >>= fun o => pure (o, x.2, x.1) : XV _) s r) n fun y n' =>
      Filed (done ++ filedOf y.1.1) r₀ y.2 n' ∧ (filedOf y.1.1).map (·.1) = l ∧ (∀ q ∈ y.1.1, n ≤ q.1) ∧ y.1.2 = s := by
  induction l generalizing done r n with
  | nil => exact .pure ⟨by simpa using h, rfl, nofun, rfl⟩
  | cons x l ih =>
    rw [mapM_cons]; rw [cons_subset] at sub
    exact (h.declare sub.1).bind fun _ _ le ⟨p, k⟩ => (ih sub.2 k).bind fun _ _ _ ⟨a, b, c, d⟩ => .pure
      ⟨(append_assoc .. ▸ a :), congrArg (x :: ·) b, forall_mem_cons.2 ⟨p, fun q m => le.trans (c q m)⟩, d⟩
theorem gives_declareAll (e : r.weights = []) : Gives (Bfloat.declareAll.V Readable.Bfloat.oracles s r) n fun y n' =>
    Filed (filedOf y.1.1) r y.2 n' ∧ ((filedOf y.1.1).map (·.1)).Perm Readable.Bfloat.stock ∧ (∀ q ∈ y.1.1, n ≤ q.1) ∧
      y.1.2 = { s with named := y.2.weights.filter (·.bits = 0) } := by
  unfold Bfloat.declareAll.V
  dsimp only; generalize u : _ ++ _ :: _ = l
  have perm : l.Perm Readable.Bfloat.stock := u ▸ perm_middle.trans (.cons _ (by
    rw [append_assoc, splitAt_eq]; exact (perm_append_comm.append_left _).trans (by rw [take_append_drop, take_append_drop])))
  refine (gives_all perm.subset (done := []) (.start e)).bind fun y _ _ ⟨a, b, c, d⟩ => .pure ⟨a, b ▸ perm, c, by rw [← d]⟩
end Readable.Direct.Dy
