-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Programs
import Statements.Surface.Code.Boxes
import Statements.Code.CompareBoxes
import Statements.Code.VerifierCallWithSlots
set_option autoImplicit false
namespace Statements.Surface

/-- The stored verifier without labels, and those of both commitments alone, as emit hashes them. -/
def textOf (K : Readable.Key) (N : Readable.Labels) : VerifierText :=
  let f (K : Readable.Key) s := (KL.Klv.writeKept (K.unlabelled N.files s)).toList
  ⟨f K N.states, f K.weights.alone [], f K.safeguard.alone []⟩

open KL.Entry in
/-- The black box of the Lean verifier program: the calls of klv and klo, for a build number, on the files that emit writes. -/
def verifierProgram (files : AuxiliaryFiles) (name : ProtocolName) (build : ℕ) : VerifierProgram :=
  let b := List.toByteArray
  let hash := KL.Hash.blake false
  let S := flashProveCachingVerifier build
  { Line := KL.Klv.Asked, Response := List Sent
    requestIn a := match a.client.1 with
      | [] => none
      | score :: prompt => some (⟨prompt, a.client.2.1, score, a.bits⟩, a.client.2.2.toList, a.opening.toList)
    lineOf := asked
    IsKeyCache i keys file := ∃ first ∈ firstFile files name.old i,
      file ∈ (sealingAll (toString build) (hash first) first (b keys)).map (·.toList)
    IsCommitmentCache keyCache C C' shared file := ∃ batch slotString, let π : ProofStrings := ⟨shared.weights, shared.safeguard, C', batch, slotString⟩
      S.IsCommitmentCache keyCache C π file ∨ ∃ o own common held, S.Parts keyCache own common ∧
        S.IsCommitmentCache common C π held ∧ file ∈ S.joinParts o own held C C'
    AreCommitCaches keyCache l := l = [keyCache] ∨ ∃ own common, l = [own, common] ∧ S.Parts keyCache own common
    IsSameWeightsCache keys file := ∃ x ∈ ((name.old.rooms.2 0).written files FV.Note.mark FV.Note.twinMark).toOption, ∃ first ∈ x.2,
      b file ∈ KL.Bond.sealing (hash first) first (b keys)
    text i := (((List.ofFn name.old.rooms.2)[i]?.bind fun r => (r.key files.circuits).toOption.map fun K => textOf K (r.labels files.circuits K))).getD ⟨[], [], []⟩
    sameWeightsText := (((name.old.rooms.2 0).twinning files.circuits).toOption.map fun x => textOf x.1 x.2).getD ⟨[], [], []⟩
    classText i := (List.ofFn name.old.rooms.2)[i]?.elim "" (·.text)
    verify second logging printed digest file layout C C' shared lines bySlot :=
      let π : ProofStrings := ⟨shared.weights, shared.safeguard, C', shared.batch, []⟩
      (if second
        then KL.Klv.verifyHeld logging (held printed C π.safeguardCommitment (toString build) (b digest) (b file))
        else KL.Klv.verifyKept logging (opening printed logging C π.safeguardCommitment { π with batch := [] }.shared π.links (toString build) (b digest) (b file)))
        (b π.batch) (layout.map b) lines (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩)
    commit logging printed
      | [digest], [file] => (S.commitOnKeyCache ⟨logging, printed⟩ digest file ·.flag)
      | [digest, digest'], [own, common] => (S.commitOnParts ⟨logging, printed⟩ digest own digest' common ·.flag)
      | _, _ => fun _ _ _ => false
    sameWeights logging file C C₀ r shared part :=
      let π : ProofStrings := ⟨shared.weights, shared.safeguard, C₀, shared.batch, part.1⟩
      KL.Bond.onKept false logging C₀ C ⟨π.shared, π.links, (r.score :: r.prompt, r.output, b part.1), [b part.2]⟩ (hash (b file)) (b file)
    exitCode records lines bySlot answers := exit lines (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩) records (answers.splitAt records.length)
    combinedCode := worst }

end Statements.Surface
