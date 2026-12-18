-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeRead.lean: texts fix no part of the weights. -/
import KL.FinalWholeCheck
namespace KL.Final
/-- **What klv read fixes no part.** -/
theorem unfixed_ofRead [Intake] {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) (branch) : files.Unfixed branch := fun x m => by
  have k := read.stated; split_ifs at k with y; · rw [k] at m; cases m
  rw [k.2] at m; obtain ⟨a, -, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
  unfold Says.Further.fixesAt; split <;> rfl
/-- klr beside's yes holds for any part of the kits. -/
theorem beside_sublist {l l' : List (Klp.Rooms.Line × ℕ)} (part : l'.Sublist l) (yes : Klp.Rooms.beside l) : Klp.Rooms.beside l' := by
  obtain ⟨a, b⟩ := of_decide_eq_true yes
  exact decide_eq_true ⟨((part.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans a, fun x m => let k := b x (part.subset m); ⟨k.1, fun g => ⟨(k.2 g).1,
    (Nat.add_le_add_right ((part.map _).sum_le_sum fun _ _ => Nat.zero_le _) 2).trans (k.2 g).2.1, fun y n => (k.2 g).2.2 y (part.subset n)⟩⟩⟩
end KL.Final
