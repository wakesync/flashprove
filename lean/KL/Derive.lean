-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Derive.lean: step 2. A generator writes programs and plans, a program checks them, and what fails is an error with a name. The files of a commit program follow its block and the commitment's parameters alone. Definitions. -/
import KL.KeyedRooms
import KL.FinalOnceEntry
import KL.FinalIndexFixed
import KL.ArchNotion
import KL.FinalExit
namespace KL.Derive
open KL.Klv KL.Main KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup Files
open Keyed.OneSetup (Spec Par Pinned)
/-- The model (none) and the committed constraints. -/
abbrev Part : Type := CommitAndProve.Architecture.Part 1

/-! ## What a generator writes -/

/-- One program for requests, with the commit programs, and the prover's plans. -/
structure Program where
  texts : Sources
  certificates : Run.Proofs
  (oneTimeNames batchNames : List Named)
  plans : Scrolls
  /-- It may refuse a valid batch. -/
  first : Bool
  /-- The key's text, and the tokenizer's bytes. The check holds both to the inputs. -/
  (statement tokens : String)
structure Description where
  last : ℕ
  programs : Fin (last + 1) → Program
/-- **The files of a commit program**: its texts; programs, data, code, sizes, commit text and first bytes as read; kinds of matrices; the layout; the block's text; and, for constraints, what else fixes the format. -/
structure CommitPart where
  texts : List (Option ByteArray)
  half : Half
  kinds : List (ℕ × Option Run.MatKind × Option Run.MatKind)
  layout : List UInt8
  states : Option String
  format : Option Klp.Rooms.Ground
deriving DecidableEq
def commitPart (own : Pinned) (files : PublicFiles) : Part → CommitPart := let T := files.schedules; fun
  | none => ⟨(rolesOf 0).map own.texts, T.model, drawnKinds T.kinds (Bridge.movesOf T.model), reading T files.layout false, files.modelPart own.statement, none⟩
  | some _ => ⟨(rolesOf 1).map own.texts, T.guard, drawnKinds T.kinds (Bridge.movesOf T.guard), reading T files.layout true, files.part own.statement, second T files.layout (files.further.map (·.1))⟩
/-- **What a commit key may read**: the model block with all its variants, the files that it names, and the commitment's parameters; for the constraints also their block, without a judge, and its files. -/
structure Block where
  model : Dsl.Spec
  constraints : Option (List Dsl.Constraints)
  files : List (Option String)
  commitment : Dsl.Value
deriving DecidableEq
def block (spec : Spec) (par : Par) (part : Part) : Block := let read := (Dsl.readTied spec par.text).toOption.getD ({ families := [] }, []); let own := part.map fun _ => read.1.inner.blocks
  let named := (read.1.families.flatMap fun x => (x.fields ++ x.variants.flatten).flatMap (·.2.files)) ++ (own.getD []).flatMap (·.tokenizer.files)
  ⟨read.1.modelAlone, own, named.map fun digits => spec.data.find? (Dsl.fileDigest · = digits), (Dsl.Value.node "protocol" read.2).field "commitment"⟩
def Block.proofs (B : Block) : ℕ := (B.commitment.field "proofs").number
/-- **A generator**: any two functions, fixed before the hash function. The first reads a block alone. -/
structure Generator where
  commit : Block → CommitPart
  programs : Spec → Par → Option Description

/-! ## The check -/

def need (holds : Prop) [Decidable holds] (why : String) : Except String Unit := if holds then .ok () else .error why
def some? {α : Type} (x : Option α) (why : String) : Except String α := x.elim (.error why) .ok
def each {n : ℕ} {α : Type} (f : Fin n → Except String α) : Except String (Fin n → α) :=
  if all : ∀ i, (f i).toOption.isSome then .ok fun i => (f i).toOption.get (all i) else .error (((List.finRange n).findSome? fun i => match f i with | .error why => some s!"program {i}: {why}" | _ => none).getD "")
namespace Program
variable (p : Program)
def pinned : Pinned := ⟨pinOf p.texts, p.texts, p.statement, p.tokens⟩
/-- The files that the texts are read as. -/
def files : Option PublicFiles := match papers p.texts with
  | .ok (T, true) => let Y := laidBy (laidOf p.texts); (Klp.settings T Y p.statement p.tokens).map (⟨⟨T, p.certificates, Y, p.oneTimeNames, p.batchNames⟩, ·, !T.lists.isEmpty⟩)
  | _ => none
instance {T R} : Decidable (Once.Proof.BatchFits T R) := by unfold Once.Proof.BatchFits; infer_instance
/-- **The verifier's part**: the tests of klv keep and the test of form of klv seal. It reads no plan, and soundness needs no more. -/
def kept (spec : Spec) (par : Par) : Except String PublicFiles := do
  let files ← some? p.files "the texts can't be read, or state another spec"
  let inputs ← some? (Dsl.tiedKey p.pinned.pin p.texts p.statement spec par.text) (Dsl.whyUntied p.pinned.pin p.texts p.statement spec par.text)
  need (p.tokens = inputs.tokens) "another tokenizer than the spec's"
  need (Entry.listed files.certificates files.schedules files.layout) "a check matrix isn't listed, or the index or a class's shapes fail"
  need (Entry.hashed p.texts files.schedules) "a proof doesn't hash its program first"
  let ready ← some? (files.ahead ()) "the schedules don't prove the rules of the function at 128 bits"
  need (Once.Proof.BatchFits files.schedules ready ∧ (keptOf files.schedules ready).formedOnce) "an index hasn't the form that a key asks"
  return files
/-- With klr room's test of the plans. -/
def check (spec : Spec) (par : Par) : Except String (PublicFiles × Line) := do
  return (← p.kept spec par, ← some? (room p.certificates p.oneTimeNames p.batchNames p.plans p.first p.statement p.tokens p.pinned.pin p.texts) "the prover's plans fail")
end Program
/-- Equal digests stand for equal indexes. -/
def Apart (T U : Papers) : Prop := (hexDigest (indexBytes T) = hexDigest (indexBytes U) → indexBytes T = indexBytes U) ∧ (digests (dataOf T) = digests (dataOf U) → dataOf T = dataOf U)
instance {T U} : Decidable (Apart T U) := by unfold Apart; infer_instance
def shared (files : PublicFiles) : Klp.Rooms.Ground := ground files.schedules files.layout (files.further.map (·.1))
def Description.part (d : Description) (files : Fin (d.last + 1) → PublicFiles) (i : Fin (d.last + 1)) : Part → CommitPart := commitPart (d.programs i).pinned (files i)
/-- **The check**: each program's, then klr roster's with the parameters. Where klr compares digests, it compares the files. -/
def Description.check (d : Description) (spec : Spec) (par : Par) : Except String (Fin (d.last + 1) → PublicFiles) := do
  let all ← each fun i => (d.programs i).check spec par
  let lines := List.ofFn fun i => (all i).2
  need (Klp.Rooms.alike lines ∧ ∀ i, shared (all i).1 = shared (all 0).1 ∧ ∀ part ∈ [none, some 0], d.part (all · |>.1) i part = d.part (all · |>.1) 0 part) "the programs don't share their commit programs and function"
  need (Klp.Rooms.fit lines) "the plans don't fit each other, or a length has no total program"
  need (∀ i j, Apart (all i).1.schedules (all j).1.schedules) "two indexes have one digest"
  let want ← some? (wanted par.text) "the parameters can't be read"
  need (Klp.Rooms.covers lines want ∧ par.requests = want.1) "a commitment serves fewer proofs than the parameters ask, or a key has no program"
  need (par.links ≤ min (all 0).2.links (2 ^ 15)) "too many links"
  return fun i => (all i).1
def Description.passes (d : Description) (spec : Spec) (par : Par) : Bool := (d.check spec par).toBool
def Description.planned (d : Description) (files : Fin (d.last + 1) → PublicFiles) : Keyed.Rooms.Planned :=
  ⟨d.last, fun i => if lt : i < d.last + 1 then (files ⟨i, lt⟩).shared else false, (d.programs · |>.pinned), (files · |>.toFiles), (files · |>.further), (Klp.Rooms.wide <| d.programs · |>.plans), (d.programs · |>.first)⟩
/-- **Derive**: the generator, then the check, else an error. -/
def Generator.derive (G : Generator) (spec : Spec) (par : Par) : Except String Keyed.Rooms.PublicParameters := do
  let d ← some? (G.programs spec par) "the generator has no programs for these inputs"
  let files ← d.check spec par
  need (d.part files 0 none = G.commit (block spec par none)) "the model's commit files aren't those of its block"
  need (d.part files 0 (some 0) = G.commit (block spec par (some 0))) "the constraints' commit files aren't those of their block"
  return ⟨d.planned files, spec, par⟩
def Generator.Accepts (G : Generator) (spec : Spec) (par : Par) : Prop := ∃ pp, G.derive spec par = .ok pp
instance : Nonempty Door := ⟨.shut⟩
deriving instance Nonempty for Code, KL.Part, KL.Tie, Half, Ends.Terms, Index, Papers, Run.Proofs, View, Claim, Scroll, Scrolls
/-- Files that get no keys. -/
noncomputable def nothing : Keyed.Rooms.Planned := ⟨0, fun _ => false, fun _ => ⟨(pinOf fun _ => none).push 0, fun _ => none, "", ""⟩, fun _ => ⟨Classical.ofNonempty, Classical.ofNonempty, laidBy (.empty, .empty), [], []⟩, fun _ => none, fun _ => Classical.ofNonempty, fun _ => false⟩
/-- Derive as a planner of the schemes. -/
noncomputable def Generator.planner (G : Generator) : Keyed.Rooms.Planner := fun spec par => match G.derive spec par with | .ok pp => pp.toPlanned | .error _ => nothing
end KL.Derive
