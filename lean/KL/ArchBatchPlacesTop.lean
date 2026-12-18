-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPlacesTop.lean: one request at each place, for a setup and for rooms, with any provider, indexer and simulator. -/
import KL.ArchBatchPlaces
import KL.OnceSchemeRooms
import KL.OnceSchemeSetup
noncomputable section
namespace KL.Keyed.InBatches
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
theorem slotted (setup : Setup) (mode) : Slotted (setup.tagged.at mode) :=
  ⟨rfl, (show setup.kernel.slots < _ from (of_decide_eq_true (Final.Proof.checked setup.accepted).1.passes).2.1).le, fun _ _ _ _ _ _ h => (of_decide_eq_true (of_decide_eq_true h).1).2.2⟩
theorem fewBatch (setup : Setup) (formed : setup.Formed) (mode sealed cs files kept) : Few ((setup.sealing.key mode sealed).batch cs files kept) (2 ^ 50) Any := by
  have c := Final.Proof.checked setup.accepted; have calls : setup.kernel.calls ≤ 2 ^ 48 := c.2.1
  obtain ⟨a, n, le, light, -, small, y⟩ := Guarded.Formed.few_parts formed setup.schedules.describe.length setup.indexFrame setup.kernel.bareKinds id c.1.passes mode sealed
  rw [Paths.Key.batch, map_eq_pure_bind]
  refine Counted.step (a := n + 2 ^ 47) (P := Any) (few_le (Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => done trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  exact e ▸ Costs.few' z (List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 small⟩)
/-- **For a setup.** -/
theorem OneSetup.places (setup : Setup) (formed : setup.FormedOnce) {Key Fits provider} {key : Key → setup.Places} {index model safeguard inner turns} (short : FewAlg index (2 ^ 53) Any) :
    let X := (batched (modes := setup.tagged) (place := id) setup.outer setup.safeguardPart Fits provider key index model safeguard inner turns).byKey; let ε a b := indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε :=
  sameAtPlaces (modes := setup.tagged) (place := id) (Y := setup.outer) (slotted setup) (Once.Proof.few_both short (Once.Proof.fewOnce formed.2.1 setup.onceFrame).1) (fewBatch setup formed.1) ⟨by norm_num, le_rfl⟩
section
open Indexed.Rooms (place modes)
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds}
theorem Rooms.slotted (mode) : Slotted ((modes rooms).at (place rooms mode)) := let k := InBatches.slotted (rooms.setup mode.1.1) (mode.1.2, mode.2); ⟨k.form, k.slots, k.words⟩
theorem Rooms.fewBatch (formed : rooms.Formed) (m sealed cs files kept) : Few ((rooms.sealing.key m sealed).batch cs files kept) (2 ^ 50) Any := by
  have := InBatches.fewBatch (rooms.setup m.1.1) (formed m.1.1).1 (m.1.2, m.2) sealed cs files kept
  let S := (rooms.setup m.1.1).taggedKernel; let K := (rooms.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  exact (Rooms.Proof.once rooms (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Few (Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs files kept) (2 ^ 50) Any) m.1.1).mp this
/-- **For rooms.** -/
theorem Rooms.places (formed : rooms.FormedOnce) {Key Fits provider} {key : Key → rooms.Places} {index model safeguard inner turns} (short : FewAlg index (2 ^ 53) Any) :
    let X := (batched (modes := modes rooms) (place := place rooms) rooms.outer (rooms.setup 0).safeguardPart Fits provider key index model safeguard inner turns).byKey; let ε a b := indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε :=
  sameAtPlaces (modes := modes rooms) (place := place rooms) (Y := rooms.outer) Rooms.slotted (Once.Proof.few_both short (Once.Proof.fewOnce (formed.2 0).1.2.1 _).1) (Rooms.fewBatch formed.1) ⟨by norm_num, le_rfl⟩
end
end KL.Keyed.InBatches
