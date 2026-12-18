-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import RustSpec.Checks
import Statements.Code.FlashProveEqualityInterpreter
import Statements.Code.Slots
import FV.Lower
import FV.Lower.Twin
import Proofs.Earlier.Core
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
namespace Statements
open FV (file lower lowerTwin)
open Quick.Run (L)

def Goal.rustAcceptsOnlyWhatPasses : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (version : String)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (weights safeguard batch),
    let T := pp.description.raw (.ofNat _ i)
    KL.Entry.keep T.pin T.texts T.certificates T.oneTimeNames
      T.batchNames T.statement T.tokens version = some kept →
    KL.Entry.sealingAll version (KL.Hash.blake false kept) kept
      T.indexCommitments = some sealed →
    lower sealed = .ok ⟨file programs.weights,
      file programs.safeguard, file programs.batch⟩ →
    (fv.verifier.verify programs weights safeguard batch = .ok () ∨
      ∃ head head' last,
        fv.once.check programs.weights.deref weights = .ok head ∧
        fv.once.check programs.safeguard.deref safeguard =
          .ok head' ∧
        fv.batch.check programs.batch.deref head.deref
          head'.deref batch = .ok last) →
    PassesChecks pp i weights safeguard batch ∧
      (batch.veiled.val = [] → batch.clients.val ≠ [])

def Goal.rustAcceptsOnlySameWeightsProofsThatPass : Prop :=
  ∀
    (pp : SameWeightsParameters
      (K := flashProveChecker) (L := flashProveSameWeightsChecker)
      flashProveTranslator flashProveSameWeightsTranslator)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (own root twin),
    let T := pp.description.raw 0
    let T₀ := pp.sameWeights.raw
    KL.Bond.keepTold T.statement T.tokens T₀.certificates T.pin T₀.pin
      T.texts T₀.texts pp.sameWeights.note = some kept →
    KL.Bond.sealing (KL.Hash.blake false kept) kept
      T₀.indexCommitments = some sealed →
    lowerTwin sealed = .ok ⟨file programs.weights,
      file programs.safeguard, file programs.batch⟩ →
    fv.twin.verify programs own root twin = .ok () →
    ∃ c score prompt, twin.clients.val = [c] ∧
      c.request.prompt = score :: prompt ∧
      pp.published.translatedComparison.answer 0 none own.commitment
        (stringsOf own root twin)
        [({ score, prompt, output := c.request.reply, bits := 0 },
          L (file c.receipt), L (file c.opening))] = [true] ∧
      ((KL.Entry.noteOf sealed).endsWith ". " ↔ pp.compared = none)

def Goal.rustAcceptsOnlyBitsThatPass : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (version : String)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (weights safeguard batch),
    let T := pp.description.raw (.ofNat _ i)
    KL.Entry.keep T.pin T.texts T.certificates T.oneTimeNames
      T.batchNames T.statement T.tokens version = some kept →
    KL.Entry.sealingAll version (KL.Hash.blake false kept) kept
      T.indexCommitments = some sealed →
    lower sealed = .ok ⟨file programs.weights,
      file programs.safeguard, file programs.batch⟩ →
    (fv.verifier.verify programs weights safeguard batch = .ok () ∨
      ∃ head head' last,
        fv.once.check programs.weights.deref weights = .ok head ∧
        fv.once.check programs.safeguard.deref safeguard =
          .ok head' ∧
        fv.batch.check programs.batch.deref head.deref
          head'.deref batch = .ok last) →
    let bySlot := batch.veiled.val.map fun x =>
      ⟨x.slot.val, x.bits.val, L (file x.opening)⟩
    ∃ layout ∈ [batch.layout.map file, some batch.places],
      pp.published.translated.answerWithSlots i (layout.map L)
          weights.commitment (stringsOf weights safeguard batch)
          (requestsOf batch) bySlot =
        ((requestsOf batch).map fun _ => true,
          bySlot.map fun _ => true)

end Statements
