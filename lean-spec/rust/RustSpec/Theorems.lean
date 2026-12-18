-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import RustSpec.Checks
import Statements.Code.FlashProveEqualityInterpreter
import Statements.Code.Slots
import FV.Lower
import FV.Lower.Twin
import RustProofs.Front
import RustProofs.Twin
set_option autoImplicit false
namespace Statements
open FV (file lower lowerTwin)
open Quick.Run (L)

/-! **Requests with prompt and output that the Rust verifier accepts pass the checks of STATEMENTS.html.** Take separated parameters (`SeparatedParameters`) for FlashProve's validity checker and translator ("Protocol validity checkers" of RUST.html, "Description-to-IOP translators" of RUST.html) and a length variant $i$. Their verifier description (`VerifierDescription`) has for $i$ raw description files $T$ with a string $\sigma$ (`RawVerifierDescription`).
Suppose that, at any one version, the description-caching function turns $T$ into a description cache ("Raw description files and their protocol setup" of RUST.html), that the key-caching function turns this cache and $\sigma$ into a key cache ("Indices and index commitments" of RUST.html), and that the lowering function turns the key cache into the verifier bytecode $P$ ("The lowering functions" of RUST.html).
Suppose also that the Rust verifier ("The Rust verifier" of RUST.html) accepts $(P, C, C', B)$, or that it does so in steps: with $P$, its checks of $C$ and $C'$ return two checked-commitment records, and its check of $B$ with these accepts.
Then $(C, C', B)$ passes the checks at $i$ (`PassesChecks`). Also, $B$ has a client entry or a request by slot ("7. Safeguard bits without prompt and output (optional)" of RUST.html). -/
theorem rustAcceptsOnlyWhatPasses
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (version : String)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (weights safeguard batch) :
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
      (batch.veiled.val = [] → batch.clients.val ≠ []) := by
  exact @Proved.rustAcceptsOnlyWhatPasses pp i version kept sealed programs weights safeguard batch

/-! **A same-weights proof that passes in Rust passes the checks of STATEMENTS.html.** Take same-weights parameters (`SameWeightsParameters`) for FlashProve's validity checkers and translators ("Protocol validity checkers" of RUST.html, "Description-to-IOP translators" of RUST.html). They have raw description files $T$ for length variant $0$, and raw same-weights description files $T_0$ with a string $\tau$ and the start of a cache note (`SameWeightsDescription`).
Suppose that the same-weights description-caching function turns $T$, $T_0$ and this start into a description cache, and that the same-weights key-caching function turns this cache and $\tau$ into a key cache ("The same-weights verifier program" of RUST.html). Suppose that the same-weights lowering function turns the key cache into the verifier bytecode $P$ ("The lowering functions" of RUST.html).
Suppose also that the Rust same-weights check ("The Rust verifier" of RUST.html) accepts $(P, C, C_0, B_0)$.
Then $B_0$ has exactly one client entry, and its prompt is nonempty. Take the first number as the score, and the safeguard bits $0$. On this request, the full request check with BLAKE2b (`KeyedIOP.answer`) decides yes, for the translated protocol of the parameters under the published separators (`SameWeightsParameters.translatedComparison`, `SameWeightsParameters.published`). It runs at length variant $0$, without bytes for a batch layout, on the commitment of $C$ and the proof-string tuple of $(C, C_0, B_0)$ (`stringsOf`).
The cache note of the key cache ("Parsers of files" of RUST.html) ends with a full stop and a space if and only if the tensor selection in the parameters is all tensors. -/
theorem rustAcceptsOnlySameWeightsProofsThatPass
    (pp : SameWeightsParameters
      (K := flashProveChecker) (L := flashProveSameWeightsChecker)
      flashProveTranslator flashProveSameWeightsTranslator)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (own root twin) :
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
      ((KL.Entry.noteOf sealed).endsWith ". " ↔ pp.compared = none) := by
  exact @Proved.rustAcceptsOnlySameWeightsProofsThatPass pp kept sealed programs own root twin

/-! **Requests by slot that the Rust verifier accepts pass their check too.** Let the premises of `rustAcceptsOnlyWhatPasses` hold.
Read each request by slot of $B$ (`fv.files.Veiled`) as one of STATEMENTS.html (`SlotRequest`). Then the checks of requests and of requests by slot (`KeyedIOP.answerWithSlots`) decide yes on all requests. They run as in `PassesChecks`, both at the same batch layout. -/
theorem rustAcceptsOnlyBitsThatPass
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (version : String)
    (kept sealed : ByteArray) (programs : fv.files.Programs)
    (weights safeguard batch) :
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
          bySlot.map fun _ => true) := by
  exact @Proved.rustAcceptsOnlyBitsThatPass pp i version kept sealed programs weights safeguard batch

end Statements
