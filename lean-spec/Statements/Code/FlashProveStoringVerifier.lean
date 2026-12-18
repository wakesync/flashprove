-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
import Statements.Code.StoredCalls
set_option autoImplicit false
namespace Statements

/-! **The functions behind the calls on files.** These are the functions that the commands keep, seal, pair, commit, join and split of the verifier program call, for the number of a build and a further list that these functions take, whose answers follow those for the records. Each runs under the number of the build as its version. Calls that write files are given the hashes of their files. The program is given one table of tokens, so inputs with another than the description's are refused, as is a description without a printed class definition. On a printed class definition that describes a judge model, keep calls another function. -/
def cachingCalls (build : ℕ) (veiled : List KL.Klv.Veiled) :
    CachingVerifier flashProveChecker :=
  open KL.Entry in
  let b := List.toByteArray
  let hash (file : Bytes) := KL.Hash.blake false (b file)
  let version := toString build
  let out (file : Option ByteArray) := file.map (·.toList)
  let answers (B : ClientBatch)
      (run : List KL.Klv.Asked → List KL.Klv.Veiled → KL.Klv.Verdicts) :=
    let said := run (B.records.map (asked B.sent)) veiled
    said.1 ++ said.2
  { cacheDescription d i files parameters :=
      let raw := d.raw (.ofNat _ i)
      out <| Option.filter sealableAll <| (raw.statement.filter fun _ =>
          (KL.Dsl.inputsOf files parameters).all (·.tokens = raw.tokens)).bind
        fun text =>
        keepSpecified raw.pin raw.texts raw.certificates raw.oneTimeNames
          raw.batchNames text raw.tokens version files parameters
    cacheKeys d i first := out <| sealingAll version
      (hash first) (b first) (d.raw (.ofNat _ i)).indexCommitments
    cacheCommitments o file C π := out <|
      holding o.printedSpec o.logging C π.safeguardCommitment
        { π with batch := [] }.shared π.links version
        (hash file) (b file)
    cacheOneCommitment o file g C own := out <|
      holdSide g o.printedSpec o.logging C version version
        (hash file) (b file) (b own.commitString) (own.link.map b) (b own.copy)
    joinEntries o file C C' outcome := out <|
      joinSides o.printedSpec C C' version version
        (hash file) (b file) (hash (outcome false)) (b (outcome false))
        (hash (outcome true)) (b (outcome true))
    read file g := (KL.Klv.readKept (b file)).elim [] fun k =>
      (KL.Klv.writeKept (k.side g)).toList
    split file := (split version (hash file) (b file)).map
      fun parts => (parts.1.toList, parts.2.toList)
    joinParts o own second C C' := out <|
      join o.printedSpec C C' version (hash own) (b own)
        (hash second) (b second)
    onDescription logging d i B :=
      let raw := d.raw (.ofNat _ i)
      answers B <|
        verifyFile version raw.statement logging B.commitment
          B.proof.safeguardCommitment B.proof.shared (B.batchLayout.map b)
          B.proof.links (raw.cached version)
    onKeyCache o digest file B := answers B <|
      KL.Klv.verifyKept o.logging (opening o.printedSpec o.logging
          B.commitment B.proof.safeguardCommitment
          { B.proof with batch := [] }.shared B.proof.links
          version (b digest) (b file))
        (b B.proof.batch) (B.batchLayout.map b)
    onCommitmentCache o digest file B := answers B <|
      KL.Klv.verifyHeld o.logging (held o.printedSpec B.commitment
          B.proof.safeguardCommitment version (b digest) (b file))
        (b B.proof.batch) (B.batchLayout.map b)
    commitOnKeyCache o digest file g C string :=
      committing g o.printedSpec o.logging C version
        (b digest) (b file) (b string)
    commitOnParts o digest own digest' common g C string :=
      committingBase g o.printedSpec o.logging C
        version (b digest) (b own) (b digest') (b common) (b string)
    exitCode B answers :=
      exit (B.records.map (asked B.sent)) veiled B.records
        (answers.splitAt B.records.length)
    combinedCode := worst }

/-! **The calls of the verifier program on files.** These are the calls of the caching verifier (`cachingCalls`) with an empty further list. -/
def flashProveCachingVerifier (build : ℕ) :
    CachingVerifier flashProveChecker :=
  cachingCalls build []

end Statements
