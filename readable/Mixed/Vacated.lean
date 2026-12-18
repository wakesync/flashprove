-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's tables rest where their side is off. -/
import Mixed.Billed
import Mixed.HonestRun
import Mixed.Quieted
noncomputable section
namespace Readable.Mixed
open KL hiding State Ledger
open Spec List Direct Dy Dy.Mixed Model
open Readable.Bfloat hiding weightsIn stock
variable [Setting] [Unclassed] [M : Mixed] {L : Direct.Ledger}
theorem vacant {kept : Shelves} {oracle part m plans S n θ p} {τ : Hid → Tabs Direct.F} (bits : Bits kept oracle part m) (s : Suited)
    (stock : ∀ q ∈ kept, (q.2.2, q.2.1) ∈ stock) (good : ∀ x ∈ S.all, x.Good) (h : have := s.blends; ∀ z, L.path z → kept.Hold (z.leaves wts) (z.leaves guardWts) (τ z) ∧
      mix.Format (weightsIn (z.leaves wts)) ∧ Homes S.all (weightsIn (z.leaves wts)) (up S.named (τ z))) :
    Ho.Vacant (kept.bill plans S n θ p) sides (fun z => .read (some (oracle, part)) (τ z)) τ L := fun y _ q e own z u off => by
  have K := s.blends; obtain ⟨hold, F, homes⟩ := h z u; have m := mem_of_find?_eq_some e
  refine homes.quiet good m (by simpa using find?_some e) own ?_
  obtain ⟨i, lt, k, l, _, a, rfl, -⟩ := sides_filled m
  have : k < 4 := by simpa [tenantSites] using (List.getElem?_eq_some_iff.1 a).1
  have := bits.spelled s.fit s.even stock hold F (2 * i + k / 2) (by
    obtain ⟨_, _, _, _, rfl⟩ := bits; simp [tenants, axis, roundUp, ceilDiv, layers, Readable.volume, Outline.cards, K.cards]; omega)
  simp only [Sides.at, Sides.read, Option.mem_def, Option.some.injEq, exists_eq_left'] at off
  unfold Off; obtain ⟨a, b⟩ | ⟨a, b⟩ := this <;> rw [a] at off <;> split at off <;> simp_all
end Readable.Mixed
