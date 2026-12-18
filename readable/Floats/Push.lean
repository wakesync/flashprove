-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on advised arrays move through their definitions, and the claim keeps its worth. -/
import Direct.Advice
import Protocol.Floats.Advice
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {ω : World}
theorem den_pushFrom (n) : den ω (pushFrom n) (pure ()) := by
  induction n generalizing ω with
  | zero => exact den_pure rfl
  | succ n ih =>
  intro ω _ s st y s' k last result m run go
  rw [pushFrom, ok_lift, W.run_bind, W.run_get] at run; replace run := ok_lift.2 run; dsimp only at run
  split at run; swap; · cases run; exact go _ le_rfl _ _ rfl m
  rename_i id a e
  obtain ⟨i, p, q⟩ := List.mem_filterMap.1 (List.argmax_mem e)
  obtain ⟨_, q, ⟨⟩⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨pos, b, d, x⟩ := m.advised _ a (Option.join_eq_some_iff.1 q)
  have := of_decide_eq_true (List.mem_filter.1 (List.mem_eraseDups.1 p)).2
  rw [show 2 ^ 41 + 8 * ((id - 2 ^ 41) / 8) = id by omega] at x
  obtain ⟨w, c, e, t, z, u, same, v, r⟩ := m.weighed (name := "weights on") x
  have box {l} : In l (tops b.shape) ↔ List.Forall₂ (· < ·) l b.shape := List.forall₂_map_right_iff.trans <| by
    simp only [List.forall₂_iff_zip]
    exact and_congr_right' (forall₃_congr fun _ n o => by have : n ≠ 0 := fun h => pos (d.1 ▸ h ▸ (List.of_mem_zip o).2); omega)
  replace e := (e fun l h => box.1 (by_contra fun o => h (if_neg o))).trans (overAll_within fun l h => congrArg _ (if_pos (box.2 h)))
  have := den_bind (M := W) (g := fun w => V.addKnown (overAll a.shape fun l => w l * b l) >>= fun _ => pure ()) (den_define v)
    (fun _ l _ _ g => den_bind (den_addKnown (den_overAll fun _ o _ _ j => den_mul (den_leaf g _ o _ _ j) (d.2 _ (l.trans o) _ _ j))) fun _ _ _ _ _ => ih)
    _ le_rfl _ _ _ _ k _ _ u ((r ..).symm.trans run) go
  rw [d.1, same] at this
  exact (congrArg (fun c => Acted _ _ _ _ (k () { st with known := c })) (e ▸ sub_add_cancel ..)).mp this
@[den] theorem den_pushAdvised : den ω pushAdvised (pure ()) := fun _ l s => den_pushFrom s.advised.size _ l s
end Readable.Direct
