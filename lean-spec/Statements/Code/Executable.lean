-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.NamedStrings
import Statements.Code.ProgramFiles
import Statements.Code.VerifierDescription
import Statements.Steps
import KL.FinalOnceEntry
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Raw verifier descriptions.** The verifier program starts from a _raw verifier description_, which nobody has validated. It consists of one length variant of an unvalidated verifier description as named byte strings, the hash that these should have, possibly a printed class definition, a table of tokens, hints for the validity checks, and the index commitments of the indices (`IndexKey`) in one string, which may come from anyone if the author of the description is trusted. The program joins this string from up to three files. Here the _printed class definition_ is meant to be the canonical text of a class definition and of protocol parameters with a single key. -/
structure RawVerifierDescription where
  texts : (name : String) → Option ByteArray
  pin : ByteArray
  statement : Option String
  tokens : String
  certificates : KL.Run.Proofs
  (oneTimeNames batchNames : List KL.Bridge.Named)
  indexCommitments : ByteArray

/-! **The length variant read from a raw verifier description.** A raw verifier description is _read as_ a length variant if the implementation's parser gives this length variant, with a format for a safeguard, and finds no fault on the way, further validity checks of its digests and printed class definition pass, the length variant has the raw verifier description's hints, and the strings have the right hash (`hashOfStrings`). -/
def RawVerifierDescription.ReadAs [KL.Final.Intake] (raw : RawVerifierDescription)
    (F : KL.Final.PublicFiles) : Prop :=
  F.Read raw.pin raw.texts raw.statement raw.tokens ∧
    F.certificates = raw.certificates ∧
    F.oneTimeNames = raw.oneTimeNames ∧
    F.batchNames = raw.batchNames ∧ hashOfStrings raw.texts = raw.pin

/-! **The cached check of a raw verifier description.** A _version_ of the program is a string that names the build. It is written into _cache files_, which later calls read, and compared, and the functions called are the same for all versions. A version can validate a raw verifier description and check its index commitments once, and if both pass, write the result to a file, the _cached check_. The implementation defines this file. -/
def RawVerifierDescription.cached (raw : RawVerifierDescription)
    (version : String) :
    Option ByteArray :=
  KL.Entry.keptSealedAll version raw.pin raw.texts
    raw.certificates raw.oneTimeNames raw.batchNames raw.statement
    raw.tokens fun _ => raw.indexCommitments

/-! **The length of an index commitment.** An index commitment has a root, a point and an answer of the length that the indexer, the key generator, writes. -/
def PublicIndex.commitmentLength (I : PublicIndex) : ℕ :=
  64 + (I.answer [] []).length

/-! **The index key of a raw verifier description.** At a batch layout of a protocol, the string of index commitments begins with the commitment to the batch layout's index. With its identifier under BLAKE2b (`PublicIndex.identifier`), this is an index key. -/
def RawVerifierDescription.key (raw : RawVerifierDescription)
    {P : HolographicProtocol} (p : P.BatchLayout) : IndexKey :=
  (P.index p).elim {} fun I =>
    let committed := raw.indexCommitments.toList.take I.commitmentLength
    ⟨((I.identifier committed).underOverride workFallback).evaluate blake2bHash,
      committed⟩

/-! **The commit keys of a raw verifier description.** For the weights and then the safeguard, if their encoding has an index, the string goes on with a tag (`IndexKey.tagBytes`) and an index commitment. The tag's identifier and the index commitment are the commit key. Without an index it is empty. -/
def RawVerifierDescription.commitKey (raw : RawVerifierDescription)
    {P : HolographicProtocol} (p : P.BatchLayout) (ofSafeguard : Bool) :
    IndexKey :=
  let length (I : Option PublicIndex) := I.elim 0 (64 + ·.commitmentLength)
  let rest := raw.indexCommitments.toList.drop
    ((P.index p).elim 0 (·.commitmentLength))
  let part := if ofSafeguard
    then (rest.drop (length P.weights.index)).take
      (length P.safeguard.index)
    else rest.take (length P.weights.index)
  ⟨part.take 32, part.drop 64⟩

end Statements
