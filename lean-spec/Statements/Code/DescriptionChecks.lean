-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Checkers
import Statements.Code.FlashProveSpecReader
import Statements.Code.PickedDescriptions
import Statements.Code.StoredDescriptions
import Statements.Compiled
import Statements.SpecOnTensors
import KL.Derive
set_option autoImplicit false
namespace Statements
variable [intake : KL.Final.Intake]

/-! **Parsing a length variant.** This program parses a raw length variant by the implementation's parser, as in `RawVerifierDescription.ReadAs`. -/
def RawVerifierDescription.parsed (raw : RawVerifierDescription) :
    Option KL.Final.PublicFiles :=
  (intake.parse raw.texts).bind fun (T, L) =>
    (KL.Klp.settings T L raw.statement raw.tokens).map fun further =>
      ⟨⟨T, raw.certificates, L, raw.oneTimeNames, raw.batchNames⟩,
        further, !T.lists.isEmpty⟩

/-! **The parsed length variants.** This program parses each length variant once. -/
def VerifierDescription.parsed (description : VerifierDescription) :
    Option (Fin (description.last + 1) → KL.Final.PublicFiles) :=
  let parsed := Vector.ofFn fun i => (description.raw i).parsed
  if all : ∀ i : Fin (description.last + 1), parsed[i].isSome
  then some fun i => parsed[i].get (all i) else none

/-! **Strings without collisions.** This program tests that no two different strings in a list have the same hash under BLAKE2b. -/
def haveNoCollision (strings : List ByteArray) : Bool :=
  let hashed := strings.map fun x => (KL.Hash.blake false x, x)
  hashed.all fun x => hashed.all fun y => x.1 ≠ y.1 ∨ x.2 = y.2

/-! **The tie of a length variant to a key.** A length variant is _tied_ to a key if it has the table of tokens of the model class and a printed class definition, its strings have the right hash, and the implementation's test against model class, protocol parameters, key and files passes (`KL.Dsl.Inputs.ties`). -/
def tiesKey (spec : Spec) (par : ProtocolParameters)
    (description : VerifierDescription) (i : Fin (description.last + 1))
    (key : KL.Dsl.Value) : Bool :=
  let raw := description.raw i
  let x : KL.Dsl.Inputs := ⟨spec.toSpec, par.value, key, description.data,
    bif intake.door.lets True then some spec.contents else none⟩
  raw.tokens = x.tokens ∧ raw.statement.any fun own =>
    intake.door.or (∀ y ∈ intake.parse raw.texts, x.Ties y.1 y.2 own) <|
    KL.Main.pinned false (fun T laid => x.ties T (KL.Bridge.laidBy laid) own)
      raw.pin raw.texts

/-! **Further tests on the text.** This program tests the inner class definition (`KL.Dsl.Spec.inner`) as follows.

- After resolving (`KL.Dsl.Spec.resolved`), all items of constraint blocks are constructors. The number of tokens, which is at most $2^{32}$, the first token and the decoding rule are unchanged.
- The positions that keys reserve for the tokens of questions and classifiers exceed the added tokens (`KL.Eval.ConstraintSet.addedTokens`) by at most one.
- Some score is permitted.
- No model block has variants, or the model class names variant $0$ or $1$. Then these are the short and the long function of one model in bf16, with the same sizes of the safeguard's rows. -/
def readsPlainly (spec : Spec) : Bool :=
  let own := spec.inner
  let at' k := KL.Dsl.Spec.resolved { own with proves := k } spec.contents
  let text := at' spec.proves
  ((∀ t ∈ text.blocks, ∀ y ∈ t.items, y.2 matches .node ..) ∧
    (text.vocab = own.vocab ∧ own.vocab ≤ 2 ^ 32 ∧ text.start = own.start ∧
      text.decoding = own.decoding) ∧
    own.guards.asked + own.guards.ahead ≤
      ((text.blocksIn 0).map (·.addedTokens)).sum + 1 ∧
    ∃ c < 42, own.decoding.lists c) ∧
  ((∀ x ∈ spec.families, x.variants = []) ∨
    spec.proves ∈ [some 0, some 1] ∧
    (at' (some 0)).shelf = (at' (some 1)).shelf ∧
    (at' (some 0)).walk.toOption.any fun a =>
      (at' (some 1)).walk.toOption.any fun b =>
        ¬ a.afar ∧ b.afar ∧ a.framed.bytes = b.framed.bytes)

/-! **The check against the model class.** This program tests the following.

- Attaching the files of the description to the parsed class definition gives the contents of the model class (`attachFiles`).
- The model class passes further tests (`readsPlainly`), and isn't that of a judge model's keys (`judging`). Such a model class has one constraint block, which has a judge model as its only item, reveals it and has no flag or tokenizer.
- Each length variant is tied to a key of the protocol parameters (`tiesKey`). -/
def checkSpec (spec : Spec) (par : ProtocolParameters)
    (description : VerifierDescription) : Bool :=
  (intake.door.or (spec.blocks.length ≤ 1)
      ((attachFiles spec.toSpec description.data).any
      (·.contents = spec.contents)) ∧ readsPlainly spec) ∧
    spec.judging = none ∧
    (List.finRange (description.last + 1)).all fun i =>
      (par.value.field "keys").items.any (tiesKey spec par description i)

/-! **The check that all keys have a length variant.** Each key of the protocol parameters is tied to a length variant (`tiesKey`). -/
def coversKeys (spec : Spec) (par : ProtocolParameters)
    (description : VerifierDescription) : Bool :=
  (par.value.field "keys").items.all fun key =>
    (List.finRange (description.last + 1)).any
      (tiesKey spec par description · key)

/-! **Agreement in the reading of length variants.** This program tests that the length variants are _read alike_: all have the same files for the commit proofs and the same titles for both parts of their printed class definitions (`partTitle`). A description that doesn't parse passes. -/
def readAlike (description : VerifierDescription) : Bool :=
  description.parsed.all fun F =>
    let item i := let raw := description.raw i
      ([0, 1].map fun secret => (KL.Bridge.rolesOf secret).map raw.texts,
        [false, true].map fun ofSafeguard =>
          raw.statement.map (partTitle (F i).toFiles ofSafeguard))
    (List.finRange (description.last + 1)).all fun i => item i = item 0

/-! **The size of the description cache.** This is the number of bytes of the description cache, the file that the verifier program makes for a length variant before it checks the index commitments (`KL.Entry.keep`), at the version that the description names. -/
def descriptionCacheSize (description : VerifierDescription)
    (i : Fin (description.last + 1)) : ℕ :=
  let raw := description.raw i
  (KL.Entry.keep raw.pin raw.texts raw.certificates raw.oneTimeNames
    raw.batchNames raw.statement raw.tokens description.version).elim 0 (·.size)

/-! **The check of a verifier description.** This program accepts a description if it parses (`VerifierDescription.parsed`) and the following holds. The verifier program writes a cached check for each length variant (`RawVerifierDescription.cached`), from a description cache of fewer than $2^{64}$ bytes (`descriptionCacheSize`), and each length variant has exactly one function (`constrainedModelOf`). Several length variants have summaries that agree (`RawVerifierDescription.summary`), and the data that these and their index labels hash have no collision.
The description passes the check against model class and protocol parameters (`checkSpec`), its length variants are read alike (`readAlike`), and their index labels pass a further check (`KL.Bridge.plainIndexes`). -/
def checkVerifierDescription (spec : Spec)
    (par : ProtocolParameters)
    (description : VerifierDescription) : Bool :=
  intake.door.or (checkSpec spec par description ∧
    ∃ V : ParsedVerifierDescription, V.last = description.last ∧
      ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i))) <|
  description.parsed.any fun F =>
    let all := List.finRange (description.last + 1)
    let each := all.all fun i => (F i).functions.length = 1 &&
      ((description.raw i).cached description.version).isSome &&
      descriptionCacheSize description i < 2 ^ 64
    let together := description.last = 0 ||
      (all.mapM fun i => (description.raw i).summary none false).any
        KL.Klp.Rooms.alike &&
      haveNoCollision (all.flatMap fun i => let T := (F i).schedules
        KL.Klp.Rooms.write (KL.Klp.Rooms.ground T (F i).layout
          ((F i).further.map (·.1))) ::
        (KL.Bridge.indexBytes T).toByteArray :: KL.Bridge.dataOf T)
    (each ∧ together) ∧ checkSpec spec par description ∧
      readAlike description ∧ all.all fun i =>
        KL.Bridge.plainIndexes (F i).schedules

/-! **The shapes of a description.** These are the number of length variants and the shapes of their batches (`batchShapeOf`). A description that doesn't parse has no length variants. -/
def shapesOf (description : VerifierDescription) : BatchShapes :=
  description.parsed.elim ⟨0, fun _ => ⟨0, 0, 0, 0, id, 0, none, 0, none, none⟩⟩ fun F =>
    ⟨description.last + 1, fun i => batchShapeOf
      (F (.ofNat _ i)).schedules (F (.ofNat _ i)).shared⟩

/-! **The commit part of a description.** It is the implementation's data on the commitment to the given secret in length variant $0$ (`KL.Derive.commitPart`), or none if the description doesn't parse. -/
def commitPartOf (description : VerifierDescription)
    (kind : SecretKind) : Option KL.Derive.CommitPart :=
  let raw := description.raw 0
  description.parsed.map fun F => KL.Derive.commitPart
    ⟨raw.pin, raw.texts, raw.statement.getD "", raw.tokens⟩ (F 0)
    (match kind with | .model => none | .constraints => some 0)

/-! **The test of a free tensor.** This tests, with the implementation's check on layouts, that one tensor exists with the indices that are read, and that matrices hold any small entries in it: the factor on the logits for a class in integers, and otherwise the embedding. -/
def hasFreeTensor (F : KL.Final.PublicFiles) : Bool :=
  let (name, index) : String × List ℕ := match F.layout.lineup with
    | .menu .. => ("model/gain", [0])
    | .ten _ | .every .. => ("embedding/lines", [0, 0])
    | _ => ("embedding/lines", [0, 0, 3])
  let shape := F.schedules.pair.shape
  ((F.layout.laid.headD []).find? (·.n = ⟨.weight, 0, name⟩)).any fun x =>
    List.Forall₂ (· ≤ ·) index (x.axes.map (·.top)) ∧
    KL.Bridge.ontoBy F.schedules.part.door F.schedules.pair.modulus shape
      [x] [] 0 [] = []

/-! **What the check of a prover description shows.** For a description that isn't read from files. -/
def ParsedProverDescription.Shown {V : ParsedVerifierDescription}
    (X : ParsedProverDescription V) : Prop :=
  let T := (V.contents 0).schedules
  let L := (V.contents 0).layout
  X.Passes ∧ KL.Klv.honestLinks T (X 0) ∧
    0 < (X 0).spare T.pair / KL.Klv.Scrolls.reads T.pair ∧
    (∀ i, KL.Klp.roomy (V.contents i).schedules (V.contents i).layout) ∧
    (∀ i, (X i).signed (V.contents i).schedules.pair) ∧
    (L.lineup matches .menu .. ∨ KL.Bridge.pairOnto T L = [])

/-! **The check of a prover description.** This program tests that the verifier description parses and that length variant $0$ has a free tensor (`hasFreeTensor`). The test `idle` always passes (`KL.Says.Fix.Fixes.idle`). A single length variant has to pass the check of its data for the prover, with the optional test of its tensor layout (`KL.Klp.checks`). Several length variants need summaries that agree and fit (`RawVerifierDescription.summary`), with all marked as unrestricted, and the first has to read the most places of the commitments. It returns the numbers that these checks print, with at most $2^{15}$ links. -/
def checkProverDescription (description : VerifierDescription)
    (data : ProverDescription) :
    Option ProofBound :=
  if ¬ description.parsed.any fun F =>
    (F 0).further.all (·.1.fixes.idle) && hasFreeTensor (F 0)
  then none
  else if intake.door.lets True then
    let X i := if description.last = 0 then data.programs i
      else withCommonTape (data.programs i)
    (description.parsed.filter fun _ => intake.door.lets
      (∀ V : ParsedVerifierDescription, (V.last = description.last ∧
        ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i))) →
        ParsedProverDescription.Shown (V := V) (X ·))).map fun F =>
      let S := (F 0).schedules.pair
      ⟨(X 0).serves S,
        min ((X 0).spare S / KL.Klv.Scrolls.reads S) (2 ^ 15)⟩
  else if description.last = 0 then
    let raw := description.raw 0
    ((KL.Klp.checks raw.certificates raw.oneTimeNames raw.batchNames
      (data.programs 0) true raw.statement raw.tokens raw.pin
      raw.texts).filter (·.yes)).map fun report =>
        ⟨report.serves, min report.links (2 ^ 15)⟩
  else
    (((List.finRange (description.last + 1)).mapM fun i =>
      (description.raw i).summary (data.programs i) false).filter fun summaries =>
        KL.Klp.Rooms.alike summaries && KL.Klp.Rooms.fit summaries).bind
      fun summaries => summaries.head?.map fun first =>
        ⟨first.serves, min first.links (2 ^ 15)⟩

/-! **The published separators.** This program reads the domain separators that stand in a description, or empty strings if it doesn't parse. -/
def publishedSeparators (description : VerifierDescription) :
    DomainSeparators :=
  match description.parsed with
  | none => ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩
  | some F =>
    let T (i : ℕ) := (F (.ofNat _ i)).schedules
    ⟨(T 0).model.frame, (T 0).guard.frame, (T 0).model.bound,
      (T 0).guard.bound, (T · |>.describe), (T · |>.indexFrame),
      (T · |>.states), none⟩

end Statements
