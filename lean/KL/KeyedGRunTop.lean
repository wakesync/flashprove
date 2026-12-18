-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunTop.lean: the single theorem (KL/FinalTop) for a prover closer to «fp prove»: drawn tables, keys, fillers, a drawn slot; for one setup and for rooms. Indexer, verifiers, openings and extractor are those of KL.Final.Top.isPreprocessingArgument (sameVerifier); so are its limits, but for these.
The provider draws its tables from a list, hashes all draws of commitments, batches and links from keys (KL/KeyPlan), and proves the request in a batch among other texts, at a slot that it draws. A proof shows key, request, link and slot.
Limits. The law of the slot is public and follows places and request alone, so nothing more is shown (Shown is Unit); a slot that follows the secrets, other clients or earlier batches isn't covered. The other texts may follow the secrets and the draw, not the hash function or earlier turns; nobody sees their files or reports.
One request of the verifier in a proof; several in one batch aren't covered. Places stay in the key's name: who asks names them, by any rule or by the verifier's coins, and they show. fp prove draws shared places itself; that its law ignores the secrets, the filler's length too, is a reading of the code.
The key schedule reads its draws and, from the first turn on, secrets, requests and the provider's hash answers. The slot's draw is fresh, and so are seeds and lasting keys. That the programs' PRF keys follow such a schedule, and that the program that fills batches is such a dealer, are readings of the code; not for sites that share PRF keys or a copy, nor for the published key. Rejection of field elements, 512-bit keyed blocks and names aren't modelled. That this provider is the service of the other statements, with keys, isn't stated.
Not covered: trials, a proof made twice or held back, a batch given up, first programs, kits, roots (any keys: KL/KeyedGRunAny). The verifier gets the opening of its own slot alone. Each run on GPUs has trials and withheld batches, so none is an instance; no program is tied to this prover. -/
import KL.KeyedGRunSecure
noncomputable section
namespace KL.Keyed.AsRun
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable [Lifetime]
omit [Lifetime] in
/-- **The relation is that of the single theorem**, and a key takes all that it took there. With Top.notEmpty, right and wrong requests exist behind the programs' yeses. -/
theorem sameRelation : (∀ pp : Keyed.OneSetup.PublicParameters, (OneSetup.relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (OneSetup.relation pp).takes key request) ∧
    ∀ pp : Keyed.Rooms.PublicParameters, (Rooms.relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (Rooms.relation pp).takes key request :=
  Proof.sameRelation
/-- **The simulator follows the law of the slot alone**: not rules, keys or dealer. -/
theorem oneSimulator : let Same {Key W S} (own other : Named 256 Key W S Request Unit) := let S := own.simulator; let S' := other.simulator
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew
    (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) seating (run other : OneSetup.Run passes seating), Same (OneSetup.keyed run) (OneSetup.keyed other)) ∧
    ∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) seating (run other : Rooms.Run passes seating), Same (Rooms.keyed run) (Rooms.keyed other) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩, fun _ _ _ _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩⟩
/-- **Not empty.** There are runs, under a law that reaches each slot with room for the request. -/
theorem notEmpty : let Reaches {Mode} (Admits : Mode → List ClientRequest → Prop) (seating : Seating Mode) := ∀ mode batch slot x, Admits mode batch → batch[slot]? = some x → ∃ r ≤ seating.bound mode x, seating.slot mode x r = slot
    (∃ seatings, Nonempty (OneSetup.Runs seatings) ∧ ∀ pp, Reaches pp.files.Admitted (seatings pp)) ∧ ∃ seatings, Nonempty (Rooms.Runs seatings) ∧ ∀ pp, Reaches pp.Admitted (seatings pp) :=
  Proof.notEmpty
omit [Lifetime] in
/-- **Fillers make a dealer.** Take admitted batches of fillers, which may follow the secrets, and a law that names filled slots with room for the request. Then the request in place of the filler at the drawn slot is a dealer. With whole slots and no classifier, a text admitted alone, in all slots, is such a batch. -/
theorem fillersDeal (files : PublicFiles) : (∀ {W S} (fill : W → S → files.Places → List ClientRequest), (∀ w s places, files.Admitted places (fill w s places)) → ∀ seating : Seating files.Places,
      (∀ places x, HasRoom files.Admitted places [x] → ∀ r ≤ seating.bound places x, let slot := seating.slot places x r; (∀ w s, slot < (fill w s places).length) ∧ ∃ batch, files.Admitted places batch ∧ batch[slot]? = some x) →
      ∃ dealer : Dealer files.Admitted seating W S, ∀ w s places x r, dealer.batch w s places x r = (fill w s places).set (seating.slot places x r) x) ∧
    (¬files.shared → ∀ places filler, files.Admitted places [filler] → files.Admitted places (List.replicate files.schedules.slots filler) ∧
      ∀ x, HasRoom files.Admitted places [x] → ∀ slot < files.schedules.slots, ∃ batch, files.Admitted places batch ∧ batch[slot]? = some x) :=
  Proof.fillersDeal files
end KL.Keyed.AsRun
