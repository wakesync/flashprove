-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the steps with houses. -/
import Prover.Mixed
noncomputable section
namespace Readable.Direct
section
variable [Setting] {ω : World} {α β : Type} [Sem α β] {l : List α} {m : List β}
@[den] theorem den_sublists : den ω l m → den ω l.sublists m.sublists := fun h => by
  induction h with
  | nil => exact .cons .nil .nil
  | cons e _ ih => rw [List.sublists_cons, List.sublists_cons]; exact List.rel_flatMap ih fun _ _ x => .cons x (.cons (.cons e x) .nil)
@[den] theorem den_argmax {f : α → ℚ} {g} : den ω f g → den ω l m → den ω (l.argmax f) (m.argmax g) := fun k h => by
  unfold List.argmax; have z : den ω (none : Option α) (none : Option β) := .none; revert z; generalize (none : Option α) = o, (none : Option β) = u
  induction h generalizing o u with
  | nil => exact id
  | cons e _ ih =>
    refine fun o => ih _ _ ?_
    cases o; swap; · exact .some e
    rename_i d; simp only [List.argAux, den_eq (den_app k e), den_eq (den_app k d)]; exact den_ite (.some e) (.some d)
end
twin newHouse newHouses Tenant.entries House.entryConstraints pointOn settle
twin giveBits Housed.await houseOf Housed.begin Housed.openOn Housed.beginRootC Housed.rootC Housed.closeBits
end Readable.Direct
