-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Programs.lean. -/
import Statements.Surface.Code.Programs
import Statements.Surface.Code.TwinsBoxes

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.verifierProgramDecidesAsExplicit : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName) (i : ℕ),
    ∃ read, ReadsKeyStrings (explicitVerifier files n) i read ∧
    ∀ build, let L := verifierProgram files n build
    (∀ x, ∃ line, L.requestIn line = some x) ∧
    ∀ keys keyCache, L.IsKeyCache i keys keyCache → ∀ logging printed,
      let (key, weightsKey, safeguardKey) := read keys
      let Fits := ∀ text ∈ printed,
        fileDigest text = fileDigest (L.classText i)
      let NoCollision x y := concreteHash x = concreteHash y → x = y
      (∀ layout C C' (shared : SharedProof) lines bySlot,
        let keyed := { shared with
          weights.key := weightsKey, safeguard.key := safeguardKey }
        let V := explicitVerifier files n i layout key C C' keyed
        let accepted (line : L.Line) : Bool :=
          ∃ x ∈ L.requestIn line, V [x] [] = ([true], [])
        let (_, opened) := V [] bySlot
        ∀ onCommitmentCache written C₀ C₀',
          (if onCommitmentCache
            then L.IsCommitmentCache keyCache C₀ C₀' shared written
            else written = keyCache ∧ (C₀, C₀') = (C, C')) →
        ∀ file, NoCollision file written →
          L.verify onCommitmentCache logging printed (concreteHash written)
              file layout C C' shared lines bySlot =
            if file = written ∧ Fits ∧ (C₀, C₀') = (C, C')
            then (lines.map accepted, opened)
            else (.replicate lines.length false,
              .replicate bySlot.length false)) ∧
      ∀ written, L.AreCommitCaches keyCache written →
      ∀ given, List.Forall₂ NoCollision given written →
      ∀ role C string,
        L.commit logging printed (written.map concreteHash) given role
          C string →
        let P := (publishedProtocols files n).iop
        let check := match role with
          | .weights => P.acceptsCommitString P.weights C (weightsKey, string)
          | .safeguard =>
            P.acceptsCommitString P.safeguard C (safeguardKey, string)
        Fits ∧ check.evaluate blake2bHash = true

def New.verifierProgramComparesAsExplicit : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ),
    let L := verifierProgram files n build
    let V := sameWeightsVerifier files n
    ∃ read : Bytes → IndexKey,
      (∀ C C₀ r shared part, V C C₀ r shared part →
        read (keyString {} shared.weights.key {}) = shared.weights.key) ∧
      ∀ keys file, L.IsSameWeightsCache keys file →
      ∀ logging C C₀ r shared part,
        L.sameWeights logging file C C₀ r shared part =
          V C C₀ { r with bits := 0 }
            { shared with weights.key := read keys, safeguard.key := {} }
            part

def New.exitCodeTellsPass : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ),
    let L := verifierProgram files n build
    let Asks response (record : KL.Entry.Own) (x : ProofRequest) :=
      ∃ part, L.requestIn (L.lineOf response record) = some (x, part)
    (∀ record, (∀ score < 42, record.listed.testBit score →
        ∃ response x, Asks response record x) ∧
      ∀ response x, Asks response record x → record.listed.testBit x.score ∧
        x.output = record.reply ∧ (x.output ≠ [] → ∃ score, x.Carries
          ⟨record.prompt, record.reply, number (record.seed.toList.take 32),
            record.temperature, score⟩)) ∧
    (∀ response records bySlot answers,
      let code := L.exitCode records (records.map (L.lineOf response)) bySlot
        answers
      let calls := records.length + bySlot.length
      code ∈ [0, 1, 2] ∧
      (code ≠ 1 ↔ calls ≠ 0 ∧ answers = .replicate calls true) ∧
      (code = 0 → bySlot = [] ∧
        ∀ record ∈ records, ∀ x, Asks response record x →
        (∃ y, x.Carries y ∧ PassesThreshold y) ∧ record.cut = false ∧
        if record.ending = "finished" then 7 ∣ x.score ∨ 21 ≤ x.score
        else record.ending ∉ ["", "closed"] ∧
          ∃ limit ∈ record.limit, limit ≤ x.output.length) ∧
      (code ≠ 1 → bySlot = [] → (∀ record ∈ records,
        record.ending = "finished" ∧ record.cut = false ∧
          ∃ x, Asks response record x ∧ x.output ≠ [] ∧ 7 ∣ x.score) →
        code = 0)) ∧
    ∀ codes, (L.combinedCode codes = 1 ↔ codes = [] ∨ 1 ∈ codes) ∧
      (L.combinedCode codes = 0 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 0)

end Statements.Surface
