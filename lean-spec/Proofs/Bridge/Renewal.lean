-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.JointSame
import Proofs.Extra.CanHold
/-! Only renewal steps change the states of provers. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Proofs Proofs.Extra.Hold
attribute [local irreducible] drawSalts withWorkFallback
theorem batch_stays {P : Surface.HolographicIOP} {V H b h keys state x u y} (m : y ∈ (((P.batchProver V H b).prove keys state (some x) u).run h).support) : y.2 = state := by
  obtain ⟨_, -, m⟩ := mem_then m
  cases mem_pure m; rfl
theorem batch_same {P : Surface.HolographicIOP} {V H b keys state p d d' u} : discard ((P.batchProver V H b).prove keys state (some (p, d)) u) = discard ((P.batchProver V H b).prove keys state (some (p, d')) u) :=
  discard_congr fun _ => rfl
theorem renewal_new : Surface.New.onlyRenewalStepsChangeProverStates := by
  refine ⟨fun P H R _ _ _ b => ⟨?_, fun _ _ _ _ _ _ => discard_congr fun _ => rfl, fun t ⟨x, y, z, v⟩ => ?_⟩,
    fun P V H b => ⟨?_, fun _ _ _ _ _ _ => batch_same⟩, fun n P V b J s => ⟨?_, fun keys state i p d d' u => ?_⟩⟩
  · rintro h keys state (_ | x) ne u proof next k; · exact (ne rfl).elim
    obtain ⟨y, a, k⟩ := mem_then k
    obtain ⟨_, -, a⟩ := mem_then a
    cases mem_pure a; cases mem_pure k; rfl
  · exact ⟨fun _ _ => Keys.bound_mono (Keys.bound_bind (x ..) fun _ => Keys.bound_before (y ..) fun _ => Keys.bound_pure ..) (two_mul t).ge,
      fun _ _ => fun | none, _ => Keys.bound_before (z ..) fun _ => Keys.bound_pure .. | some _, _ => Keys.bound_before (v ..) fun _ => Keys.bound_pure ..⟩
  · rintro h keys state (_ | x) ne u proof next k; · exact (ne rfl).elim
    exact batch_stays k
  · rintro h keys state ⟨i, _ | x⟩ ne u proof next k; · exact (ne rfl).elim
    obtain ⟨y, a, k⟩ := mem_then k
    cases mem_pure k; exact Function.update_eq_self_iff.2 (batch_stays a)
  · have e (d) : discard ((Surface.jointProver P V b J s).prove keys state ⟨i, some (p, d)⟩ u) = discard (((P i).batchProver (V i) (J.provers i) (b i)).prove (keys i) (state i) (some (p, d)) u) :=
      (discard_then ..).trans rfl
    rw [e, e, batch_same]
/-- The rows on batch provers are for any state, also for those with values in the fields that the page's record has dropped: they are read off the definitions. -/
theorem old_stays {P : HolographicProtocol} {V H b s h keys state x u y} (m : y ∈ (((P.batchProver V H b s).prove keys state (some x) u).run h).support) : y.2 = state := by
  obtain ⟨_, -, m⟩ := mem_then m; obtain ⟨_, -, m⟩ := mem_then m; obtain ⟨_, -, m⟩ := mem_then m
  cases mem_pure m; rfl
theorem old_same {P : HolographicProtocol} {V H b s keys state p d d' u} : discard ((P.batchProver V H b s).prove keys state (some (p, d)) u) = discard ((P.batchProver V H b s).prove keys state (some (p, d')) u) :=
  discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => rfl
theorem renewal_old : Stated.onlyRenewalStepsChangeProverStates := by
  refine ⟨fun P R s m c q H j bound => ?_, fun P V H bound x => ?_, fun n P V bound J x => ?_⟩
  · refine ⟨?_, fun _ _ _ _ _ _ => discard_congr fun _ => rfl, fun t ⟨x, y, z, v⟩ => ?_⟩
    · rintro h keys ⟨_, ⟨_, _⟩, _, _⟩ (_ | x) ne u proof next k; · exact (ne rfl).elim
      obtain ⟨y, a, k⟩ := mem_then k
      obtain ⟨_, -, a⟩ := mem_then a; obtain ⟨_, -, a⟩ := mem_then a; obtain ⟨_, -, a⟩ := mem_then a
      cases mem_pure a; cases mem_pure k; rfl
    · exact ⟨fun _ _ => Keys.bound_mono (Keys.bound_bind (x ..) fun _ => Keys.bound_before (y ..) fun _ => Keys.bound_pure ..) (two_mul t).ge,
        fun _ _ => fun | none, _ => Keys.bound_before (z ..) fun _ => Keys.bound_pure .. | some _, _ => Keys.bound_before (v ..) fun _ => Keys.bound_pure ..⟩
  · exact ⟨fun h keys => by rintro st (_ | y) ne u proof next k; exacts [(ne rfl).elim, old_stays k], fun _ _ _ _ _ _ => old_same⟩
  · refine ⟨?_, fun keys state i p d d' u => ?_⟩
    · rintro h keys state ⟨i, _ | y⟩ ne u proof next k; · exact (ne rfl).elim
      obtain ⟨y, a, k⟩ := mem_then k
      cases mem_pure k; exact Function.update_eq_self_iff.2 (old_stays a)
    · exact discard_pure _ _ _ _ old_same
end Statements.Bridge
