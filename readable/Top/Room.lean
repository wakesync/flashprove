-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key as a closed term, with its labels. -/
import Top.Blinded
import Direct.Papers
import KL.DslTie
import KL.KeptText
import Protocol.Listed
import Protocol.TwinKey
namespace Readable
open KL KL.Klv KL.Says
open Bridge (hex)
/-- The root of linked commitments: the length of its code, and the number of its programs. -/
structure Rooted where
  (symbols number : ℕ)
/-- All that fixes a key, but for its files. -/
structure Room where
  inputs : Inputs
  /-- The canonical text of spec and parameters at this key. -/
  text : String
  /-- The number of the safeguard's proofs. Other programs and the indexes have the numbers of their circuits. -/
  safeguard : ℕ
  root : Option Rooted
  /-- Where the tensors of a class lie. -/
  laid : Bridge.Layout := ⟨[], []⟩
variable (files : ℕ → ByteArray)
/-- All that the verifier holds, with the circuits and the digest of the text, but without labels. -/
def Key.unlabelled (K : Key) (states : List UInt8) : Klv.Kept := K.kept ⟨fun _ => [], fun _ => [], fun _ => [], [], states, [], files⟩ {}
def Key.digest (K : Key) (states : List UInt8 := []) : List UInt8 := hex (Quick.Run.L (Hash.blake false (writeKept (K.unlabelled files states))))
/-- A key that has this commitment's programs and no other. -/
def Committed.alone (C : Committed) : Key :=
  ⟨C, C, { steps := [], tosses := [], checks := [], data := [], names := #[] }, [], [], 0, 0, 0, 0, 0, ⟨{ question := 0 }, 0, 0, 0⟩⟩
/-- Tells programs apart. No digest has a capital F. -/
def serial (n : ℕ) : List UInt8 := .replicate 48 70 ++ hex (FlashProve.Compiler.littleEndian 8 n)
/-- Any 32 bytes, from file 10000 + n. Published keys have the digests that klv keep tests here: of the planner's schedules or indexes. -/
def freePart (n k : ℕ) : List UInt8 := hex (((files (10000 + n)).toList.drop (32 * k)).takeD 32 0)
def proofNamed (n : ℕ) (digest : List UInt8) : List UInt8 := serial n ++ digest ++ freePart files n 0
def indexNamed (n : ℕ) (digest : List UInt8) : List UInt8 := serial n ++ digest ++ "; indexed as ".toUTF8.toList ++ freePart files n 1
namespace Room
variable (r : Room)
def setup : Bridge.Setup := ⟨(r.inputs.texts.toOption.bind (·.layout)).getD r.laid, r.inputs.lineup⟩
def laidAs (C : Committed) (guard : Bool) : List UInt8 :=
  Bridge.hexDigest (r.setup.reading guard (C.code C.symbols) (C.rows + C.spare) C.tails 1 r.inputs.terms.toManner C.spare)
/-- **The labels.** Commitments hash spec and layout, proofs their programs. A batch does so by the label of its index. -/
def labels (K : Key) : Labels := let bytes (s : String) := s.toUTF8.toList; let model := digest (bytes (Dsl.modelText r.text))
  let commitment := Dsl.tag ++ (Dsl.readKey r.text).toOption.elim "" (Dsl.commitmentText ·.2.1)
  let x := r.inputs; let states := digest (bytes r.text); let a := K.weights.alone.digest files; let b := K.safeguard.alone.digest files
  { files, states, batchLabel := proofNamed files x.batchFile [], batchIndexLabel := indexNamed files x.batchFile (K.digest files states)
    proofLabel g := bif g then proofNamed files r.safeguard b else proofNamed files x.modelFile a
    indexLabel g := bif g then indexNamed files x.guardFile b else indexNamed files x.modelFile a
    label g := (bif g then bytes "constraints, for " ++ model else bytes "model") ++ Says.made commitment [49] ++
      ((bytes ", states " ++ (bif g then digest (bytes (Dsl.guardText r.text)) else model) ++ bytes ", laid as ") ++ r.laidAs (K.side g) g) }
/-- A class's programs go without what rests on the words. -/
def shown (K : Key) : Key := if r.inputs.lineup matches .menu .. then K.listing.blinded else K.listing
def twin (R : Rooted) (K : Key) : Except String Key := (twinKey r.inputs K.weights R.symbols r.inputs.choices).map ({ · with kinds := listedKinds })
def twinLabels (R : Rooted) (K J : Key) : Labels := let N := r.labels files K; let root := proofNamed files R.number (J.safeguard.alone.digest files)
  { N with label g := bif g then "root: form of the weights, laid as ".toUTF8.toList ++ r.laidAs J.safeguard false else N.label false
           proofLabel g := bif g then root else N.proofLabel false
           batchLabel := J.digest files ++ freePart files R.number 1, states := [], batchIndexLabel := [] }
def circuits : List ℕ := [r.inputs.batchFile, r.inputs.modelFile, r.inputs.guardFile]
def lists (P : Program) : Bool := P.oneFile && P.circuit.all (·.file ∈ r.circuits)
end Room
end Readable
