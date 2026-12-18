-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The guarantee for twins: whenever the Rust passes a twin, so does the Lean check. A twin shows that the weights under a plan's own commitment
   have the rows of a root, which is the commitment that clients were told.

   Top.lean's lists of what is trusted and what isn't claimed hold here too, with "klo keep", "klo seal" and Exe/Lower.lean for the premises.
   "klo keep" has to be given the texts that "klv keep" was, of which the pin is a digest.
   Under a root, bits without texts are right for texts whose own check passes at that slot of the same proof, at the same own commitment. KL has this
   for one key or set, and its game doesn't show the provider the outcomes of checks without texts.
   The caller of fv.twin.verify has two duties, of which nothing is proved. main does them, but its caller picks the own commitment:
   * to take the twin of the plan whose batches it checks, by the first of the pins in the twin's note, and under the same own commitment;
   * to tell a root that names its function (klo's exit code 0) from one of rows alone (2), by the note's end.
     A root of rows alone may leave tensors out. -/
import FV.Top
import FV.Proof.Twin
import KL.FinalRequestRootExit
namespace FV
open KL.Final
open KL (Tag)
open KL.Entry (noteOf)
open KL.Hash (blake)
open Quick.Run (L)
open fv.files (Committed Batch)

/-- The Rust's arguments as klo's. -/
def twinFiles (own root : Committed) (twin : Batch) (client : fv.files.Client) : KL.Cards.Rooted.Files :=
  ⟨twin.shared own root, (own.link.map file, root.link.map file), client.asked.client, [file client.opening]⟩

variable {setup : Setup} {pin twinPin kept stamp sealed : ByteArray} {texts twinTexts : KL.Main.Sources} {certificates : KL.Run.Proofs}
  {statement : Option String} {tokens note : String} {programs : fv.files.Programs} {own root : Committed} {twin : Batch}

/-- Whatever twin the Rust passes, the function that "klo kept" runs on the sealed file (KL/BondMain.lean) passes. -/
theorem klo_agrees (lowers : lowerTwin sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (yes : fv.twin.verify programs own root twin = .ok ()) : ∃ client, twin.clients.val = [client] ∧
      KL.Bond.onKept false false root.commitment own.commitment (twinFiles own root twin client) (blake false sealed) sealed = true :=
  Twin.agrees lowers yes

/-- **The guarantee for twins.** Take a setup that was read from a plan's texts, as verify_sound gives one. Suppose that "klo keep" has accepted
a twin's texts beside them, under any statement, that "klo seal" has written the file sealed, and that lowerTwin has made the programs from that. Then a twin that the
Rust passes has passed in the sense of KL/FinalRootOnceExit.lean, with the exit code that the note's end gives, and the note tells the setup's ending. -/
theorem twin_sound {statement' tokens'} (read : setup.Read pin texts statement tokens)
    (keeps : KL.Bond.keepTold statement' tokens' certificates pin twinPin texts twinTexts note = some kept)
    (takes : KL.Bond.sealing (blake false kept) kept stamp = some sealed)
    (lowers : lowerTwin sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (yes : fv.twin.verify programs own root twin = .ok ()) : ∃ client, twin.clients.val = [client] ∧
      Once.TwinPassed setup twinPin twinTexts certificates root.commitment own.commitment (twinFiles own root twin client) stamp
        (if (noteOf sealed).endsWith ". " then 0 else 2) ∧ KL.Bond.farNoted (noteOf sealed) = setup.ending := by
  obtain ⟨client, single, passes⟩ := klo_agrees lowers yes
  have exits := (Once.twinExits setup twinPin twinTexts certificates root.commitment own.commitment (twinFiles own root twin client) stamp read false note).1
    kept (Twin.other_words read keeps) sealed takes
  simp only [passes, KL.Bond.exit, Bool.not_true, Bool.false_eq_true, if_false] at exits
  exact ⟨client, single, exits.1 (by split <;> decide), exits.2⟩

example := @OnRequests.soundnessUnderRoot
example := @OnRequests.committedBitsUnderRoot

/-- **A twin and a batch together.** If the twin has passed and the batch is accepted under the same own commitment, then the root has the form that
KL's theorems ask for, and under BLAKE2b the twin passes their test, whatever requests are given. With this very twin, the verifier of
KL.Final.OnRequests.soundnessUnderRoot accepts each request that is given in full, with its bits. Of one without texts, the bits pass at its slot and the
own commitment. With the twin's test, that is all of committedBitsUnderRoot's verifier but the check of the texts. -/
theorem accepted_under_root {told files code seals tag safeguard batch} (formed : setup.FormedOnce)
    (passed : Once.TwinPassed setup twinPin twinTexts certificates told own.commitment files stamp code)
    (accepts : LeanAccepts setup seals tag own safeguard batch) :
    ∃ (plan : KL.Bond.Root) (first : Tag) (places : _), (KL.Main.papers twinTexts = .ok (plan.papers, true) ∧ plan = KL.Bond.rootOf plan.papers (KL.Main.laidOf twinTexts).1 certificates) ∧
      TwinFormed setup plan ∧ (code = 0 ↔ ¬plan.alone) ∧ setup.readPlaces batch.places = some places ∧ (setup.kernel.hasIndex false → first.1 = (L stamp).take 64) ∧
      let given := (files.given false told own.commitment, first, (L stamp).drop 64); let proof := proofOf setup places seals tag own safeguard batch
      (twinToOnce setup plan told own.commitment given).evaluate FlashProve.blake2b = true ∧
      (∀ c ∈ batch.clients.val, verifiesUnderRoot setup plan (told, safeguard.commitment) c.request own.commitment given (proof (file c.receipt)) (L (file c.opening)) = true) ∧
      ∀ x ∈ batch.veiled.val, verifiesCommitted setup (own.commitment, safeguard.commitment) x.slot.val x.bits.val (proof .empty) (L (file x.opening)) = true := by
  obtain ⟨plan, ⟨-, read, same, unindexed, bare, -⟩, taken, ⟨first, tagged, yes⟩, named⟩ := passed
  obtain ⟨-, places, placed, all, veiled⟩ := accepts
  refine ⟨plan, first, places, ⟨read, same⟩, Proof.twinFormed formed taken ⟨bare, by rw [unindexed]⟩, named, placed, tagged, ?_, fun c listed => ?_, veiled⟩
  · unfold twinToOnce; exact yes
  rw [verifiesUnderRoot_eq, all c listed, Bool.and_true]; unfold twinToOnce; exact yes
end FV
