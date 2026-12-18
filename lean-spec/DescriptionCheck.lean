-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program that runs the checks of descriptions. It reads files as klv and klq do, and runs the checks of flashProveChecker in forms that are proved equal here. Length variants and batch provers are checked side by side, so their memory adds up.
   spec-check [only=spec|verifier|prover|shared|tests] PROVER [++ PROVER ..], where several batch provers share the commitment to weights. A PROVER is
   written= par= [links=] [wide=] [part] TEXT pin= seal= oseal= gseal= TEXTS spec= [files=] [-- TEXT pin= ..]: one group of words for each length variant, as for klv keep. The files that the spec and the model texts of its judges name are read from the first folder files=.
   Each key of the parameters needs a length variant, unless the word part is given. The verifier check takes at most wide= length variants at a time.
   With only=spec it tests and prints the spec alone: written= par= [files=]. With only=tests it prints some parts of the checks that need no plans, passes no check and exits with 1. With only=prover or shared, written= and par= aren't read, so the number of proofs in par= has to be compared with the printed bound.
   With links=, the chosen number of renewals, or with several batch provers, they are also checked together, unless only= names another check. A spec with a judge model needs this with links=0.
   Exit: 0 if every check that was asked passes, 1 if one fails, 3 without an answer. Reading and printing aren't proved. -/
import Statements.Code.FlashProveChecks
import KL.Main
import KL.KlpPair
open Statements KL KL.Main KL.Run KL.Klv KL.Shell

def component (plans : Bool) (words : List String) : IO (RawVerifierDescription × Option KL.Klv.Scrolls) := do
  let (words, [file]) := parted words | Shell.wrong "a component takes one text"
  let l ← Shell.keyed (["pin", "spec", "files"] ++ sealKeys ++ textKeys) words; let opt := (l.lookup ·)
  let (statement, tokens) ← statementOf opt
  let (plans, certificates) ← if plans then Prod.map some id <$> KL.Klp.whole file opt else (none, ·) <$> proofsOf file opt
  let src ← sources file opt; let seals ← onceSeals opt; let stamp (k : String) (x : Option ByteArray) := x.elim .empty (stamped (keyedIn (src k)).2)
  let some own ← sealAt (opt "seal") file | Shell.wrong "seal= is needed"
  IO.println s!"{file}: pin {← needed opt "pin"}"
  pure (⟨src, ← digest opt "pin", statement, tokens, certificates, ← namedOnce opt, ← named file, own ++ stamp "once.keyed" seals.1 ++ stamp "gonce.keyed" seals.2⟩, plans)

/-! The checks with the length variants and batch provers side by side, which the compiler puts in their places. -/
def across {ι α : Type} (l : List ι) (f : ι → α) : List α := (l.map fun i => Task.spawn (prio := .dedicated) fun _ => f i).map Task.get
@[simp] theorem across_eq {ι α : Type} (l : List ι) (f : ι → α) : across l f = l.map f := List.map_map ..
def parsing [KL.Final.Intake] (d : VerifierDescription) : Option (Fin (d.last + 1) → KL.Final.PublicFiles) :=
  let parsed := (Vector.ofFn fun i => Task.spawn (prio := .dedicated) fun _ => (d.raw i).parsed).map Task.get
  if all : ∀ i : Fin (d.last + 1), parsed[i].isSome then some fun i => parsed[i].get (all i) else none
@[csimp] theorem parsed_eq : @VerifierDescription.parsed = @parsing := by
  funext _ d; simp [VerifierDescription.parsed, parsing, Task.spawn]
/-- Programs are parsed only for the key whose text they state. -/
def tying (s : Statements.Spec) (par : ProtocolParameters) (d : VerifierDescription) (i : Fin (d.last + 1)) (key : Dsl.Value) : Bool :=
  (d.raw i).statement.any (fun own => Dsl.Inputs.whole ⟨s.toSpec, par.value, key, d.data, none⟩ own) && tiesKey s par d i key
attribute [local irreducible] Dsl.Inputs.ties Dsl.Inputs.whole Dsl.Inputs.tokens pinned papers in
theorem tying_eq : tying = tiesKey := by
  funext s par d i key; unfold tying tiesKey; rw [Bool.and_eq_right_iff_imp]; dsimp only
  cases (d.raw i).statement with
  | none => simp
  | some own =>
    simp only [Option.any_some, decide_eq_true_eq]; rintro ⟨-, h⟩
    replace h := ((KL.Door.or_iff.1 h).resolve_left fun y => nomatch y.1).2; rw [KL.Final.shut_cond] at h
    rcases pinned_eq false _ _ _ with e | ⟨-, _, -, e⟩ <;> rw [e] at h
    · cases h
    · exact (Dsl.Inputs.ties_sound _ h).whole
def apart (d : VerifierDescription) (F : Fin (d.last + 1) → KL.Final.PublicFiles) : Bool :=
  haveNoCollision ((List.finRange (d.last + 1)).flatMap fun i => let T := (F i).schedules
    KL.Klp.Rooms.write (KL.Klp.Rooms.ground T (F i).layout ((F i).further.map (·.1))) :: (KL.Bridge.indexBytes T).toByteArray :: KL.Bridge.dataOf T)
def alike (d : VerifierDescription) (F : Fin (d.last + 1) → KL.Final.PublicFiles) : Bool :=
  let item i := let raw := d.raw i
    ([0, 1].map fun secret => (KL.Bridge.rolesOf secret).map raw.texts, [false, true].map fun ofSafeguard => raw.statement.map (partTitle (F i).toFiles ofSafeguard))
  (List.finRange (d.last + 1)).all fun i => item i = item 0
/-- The tests on the spec alone: the check of a spec without length variants to tie. -/
def specPasses (s : Statements.Spec) (files : List String) : Bool :=
  ((attachFiles s.toSpec files).any (·.contents = s.contents) ∧ readsPlainly s) ∧ s.judging = none
/-- So many more than one at a time. -/
def inGroups {ι α : Type} (wide : ℕ) (f : ι → α) : ℕ → List ι → List α
  | 0, l => l.map f
  | n + 1, l => let first := across (l.take (wide + 1)) f; first ++ inGroups wide f n (l.drop (wide + 1))
@[simp] theorem inGroups_eq {ι α : Type} (wide : ℕ) (f : ι → α) (n : ℕ) (l : List ι) : inGroups wide f n l = l.map f := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [inGroups, across_eq, ih, ← List.map_append, List.take_append_drop]
/-- The verifier check, and whether the keys are covered. -/
def checkingVerifier (wide : ℕ) (s : Statements.Spec) (par : ProtocolParameters) (d : VerifierDescription) : Bool × Bool :=
  let all := List.finRange (d.last + 1); let keys := (par.value.field "keys").items
  let each := (inGroups wide · all.length all) fun i => let raw := d.raw i
    (((KL.Entry.keep raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens d.version).any fun a =>
      (KL.Entry.sealingAll d.version (Hash.blake false a) a raw.indexCommitments).isSome && a.size < 2 ^ 64),
      keys.filter (tying s par d i), if d.last = 0 then none else raw.summary none false)
  (specPasses s d.data && each.all (fun x => x.1 && !x.2.1.isEmpty) && (d.last = 0 || (each.mapM (Prod.snd ∘ Prod.snd)).any KL.Klp.Rooms.alike) &&
    d.parsed.any fun F => all.all (fun i => (F i).functions.length = 1 && KL.Bridge.plainIndexes (F i).schedules) && (d.last = 0 || apart d F) && alike d F,
    keys.all fun key => each.any fun x => key ∈ x.2.1)
theorem keeps_once (o : Option ByteArray) (f : ByteArray → Option ByteArray) :
    (o.any fun a => (f a).isSome && a.size < 2 ^ 64) = ((o.bind f).isSome && o.elim 0 (·.size) < 2 ^ 64) := by cases o <;> rfl
theorem some_left {α : Type} (l : List α) (p : α → Bool) : (!(l.filter p).isEmpty) = l.any p := by
  rw [Bool.eq_iff_iff]; simp [List.filter_eq_nil_iff]
theorem checkingVerifier_eq (wide s par d) : checkingVerifier wide s par d = (checkVerifierDescription s par d, coversKeys s par d) := by
  unfold checkingVerifier; rw [tying_eq]; refine Prod.ext ?_ ?_
  · unfold checkVerifierDescription readAlike checkSpec descriptionCacheSize RawVerifierDescription.cached KL.Entry.keptSealedAll specPasses _root_.apart _root_.alike
    simp only [show ∀ P b, KL.Final.fromTexts.door.or P b = b from fun _ _ => rfl]
    cases d.parsed with
    | none => simp
    | some F =>
      rw [Bool.eq_iff_iff]
      by_cases h : d.last = 0 <;> simp only [Option.any_some, Option.all_some, inGroups_eq, List.mapM_map, List.all_map, keeps_once, some_left, h, List.all_eq_true, Function.comp_def, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, forall_and, imp_and, true_or, false_or, if_false, if_true, and_true, decide_true, decide_false, Bool.false_eq_true] <;>
      constructor <;> intro h <;> casesm* _ ∧ _ <;> (repeat' apply And.intro) <;> with_reducible_and_instances assumption
  · rw [Bool.eq_iff_iff]; simp +contextual [coversKeys]
def checkingProver (d : VerifierDescription) (data : ProverDescription) : Option ProofBound :=
  if ¬ d.parsed.any fun F => (F 0).further.all (·.1.fixes.idle) && hasFreeTensor (F 0) then none
  else if d.last = 0 then let raw := d.raw 0
    ((KL.Klp.checks raw.certificates raw.oneTimeNames raw.batchNames (data.programs 0) true raw.statement raw.tokens raw.pin raw.texts).filter (·.yes)).map fun report => ⟨report.serves, min report.links (2 ^ 15)⟩
  else
    (((across (List.finRange (d.last + 1)) fun i => (d.raw i).summary (data.programs i) false).mapM id).filter fun summaries => KL.Klp.Rooms.alike summaries && KL.Klp.Rooms.fit summaries).bind
      fun summaries => summaries.head?.map fun first => ⟨first.serves, min first.links (2 ^ 15)⟩
theorem checkProverDescription_eq : checkProverDescription = checkingProver := by
  funext d data; simp only [checkProverDescription, checkingProver, across_eq, List.mapM_map, Function.comp_def, id]; rfl
def checkingShared (services : List (VerifierDescription × ProverDescription × ℕ)) : Bool :=
  let each := across services fun x => let F := x.1.parsed
    ((F.elim [] fun F => writtenForm (F 0).toFiles false, F.map fun F => (x.1.raw 0).statement.map (partTitle (F 0).toFiles false)), ((x.1.raw 0).summary (x.2.1.programs 0) false).map (·, x.2.2))
  (each.mapM Prod.snd).any KL.Klp.Rooms.beside && each.all fun x => each.all fun y => x.1.1 = y.1.1 ∧ x.1.2 = y.1.2
theorem checkShared_eq : checkShared = checkingShared := by
  funext services; simp only [checkShared, checkingShared, checkBeside, firstSummary, KL.Final.shut_cond, writtenForms, across_eq, List.mapM_map, List.all_map, Function.comp_def]; rfl
theorem runs_checks : (∀ wide s par d, checkingVerifier wide s par d = (flashProveChecker.checkVerifierDescription s par d, flashProveChecker.coversKeys s par d)) ∧
    flashProveChecker.checkProverDescription = checkingProver ∧ flashProveChecker.checkShared = checkingShared :=
  ⟨checkingVerifier_eq, checkProverDescription_eq, checkShared_eq⟩

def shown (par : BatchShapes) : String :=
  String.join ((List.range par.variants).map fun i => let B := par.shape i
    s!"length variant {i}: slots {B.slots}, clients {B.usableSlots}, track {B.track}, positions {B.positions}, limit {B.limit}, longest request {par.longest i}, tokens {B.tokens}, first token {B.firstToken}, question {B.question}, classifier {B.classifier}, earliest starts {(List.range B.track).map B.earliest}\n")

/-- The model text of each judge, behind the tag with which it is hashed, and the files that it names. -/
def judgeFiles (opt : String → Option String) (text : Dsl.Spec) : IO (List String) := do
  let models ← text.judges.mapM fun ((_, judge) : String × Dsl.Judge) => do let own ← filed opt judge.model; pure (if own.startsWith Dsl.tag then own else Dsl.tag ++ own)
  pure (models ++ (← (models.flatMap fun own => (parseTexts [(own.drop 7).toString]).elim [] (·.modelAlone.files)).mapM (filed opt)))

/-- Spec, protocol parameters and named files, which are printed in the canonical form and by digest. -/
def inputs (opt : String → Option String) : IO (Option (Statements.Spec × ProtocolParameters) × List String) := do
  let _ ← needed opt "written"; let (files, parameters) ← specFiles opt ""
  let files := { files with data := (files.data ++ (← (parseTexts files.texts).elim (pure []) (judgeFiles opt))).eraseDups }
  let read := (parseTexts files.texts).bind (attachFiles · files.data); let fields := (Dsl.readProtocol parameters).toOption
  IO.println s!"spec:\n{(read.bind (printText ·.toSpec)).getD "none"}\nfiles {files.data.map Dsl.fileDigest}\nprotocol parameters:\n{(fields.bind (Dsl.protocolText · |>.toOption)).getD "none"}"
  pure (read.bind fun s => fields.map (s, ⟨.node "protocol" ·⟩), files.data)

/-- The checks for one batch prover. It returns whether they pass, and what the check together reads. -/
def service (asked : String → Bool) (args : List String) : IO (Bool × Option ℕ × VerifierDescription × Option ProverDescription) := do
  let keys := ["written", "par", "links", "wide"]; let part := "part" ∈ args; let args := args.erase "part"
  let (source, args) := args.partition fun w => keys.any fun k => w.startsWith (k ++ "=")
  let l ← Shell.keyed ("files" :: keys) (source ++ (args.find? (·.startsWith "files=")).toList); let opt := (l.lookup ·)
  let links ← (opt "links").mapM fun s => s.toNat?.elim (Shell.wrong "links= takes a number") pure
  let reads ← (args.splitOn "--").mapM fun words => IO.asTask (component (asked "prover" ∨ asked "shared") words) .dedicated
  let all := (← reads.mapM fun r => IO.ofExcept r.get).toArray; let t ← IO.monoMsNow
  let some first := all[0]? | Shell.wrong "no length variant"
  let given ← if asked "verifier" ∨ asked "tests" then some <$> inputs opt else pure none
  let files : VerifierDescription := { version := "spec", last := all.size - 1, raw i := (all.getD i first).1, data := given.elim [] (·.2) }
  let data : Option ProverDescription := first.2.map fun own => { programs i := (all.getD i first).2.getD own }
  if asked "tests" ∧ ¬asked "verifier" then
    let tests := files.parsed.map fun F => let each (f : Final.PublicFiles → Bool) := (List.ofFn F).map f
      s!"one function {each (·.functions.length = 1)}, plain indexes {each (Bridge.plainIndexes ·.schedules)}, free tensor {each hasFreeTensor}, no collision {apart files F}, read alike {alike files F}"
    let tied := (given.bind (·.1)).map fun (s, par) => (specPasses s files.data, across (List.finRange _) fun i => (par.value.field "keys").items.map (tying s par files i))
    IO.println s!"tests: {tests}\nplain spec, tied keys: {tied}, {← since t}"; return (false, links, files, data)
  let prover := Task.spawn (prio := .dedicated) fun _ => if asked "prover" then data.map (checkingProver files) else none
  let said ← IO.lazyPure fun _ => given.map (·.1.elim (false, false) fun (s, par) => checkingVerifier (((opt "wide").bind String.toNat?).getD 64 - 1) s par files)
  IO.println s!"checkVerifierDescription, coversKeys: {said.elim "not asked" toString}, {← since t}"
  IO.println s!"checkProverDescription: {prover.get.elim "not asked" fun x => toString (x.map fun A => (A.batches, A.links))} (batches a copy, links), {← since t}"
  let within := (given.bind (·.1)).bind fun (_, par) => prover.get.join.map fun A => decide (par.proofs ≤ min A.batches (2 ^ 15))
  IO.println s!"the proofs in the parameters are within the bound: {within.elim "no answer" toString}"
  if said.any (·.1) then IO.print (shown (shapesOf files))
  return (said.all (fun x => x.1 ∧ (x.2 ∨ part)) ∧ within.all id ∧ prover.get.all (·.isSome), links, files, data)

def check (args : List String) : IO UInt32 := do
  let (only, args) := args.partition (·.startsWith "only=")
  let l ← Shell.keyed ["only"] only; let asked (s : String) := (l.lookup "only").all (· == s)
  if l.lookup "only" = some "spec" then
    let l ← Shell.keyed ["written", "par", "files"] args; let (given, files) ← inputs (l.lookup ·)
    let said := given.any (specPasses ·.1 files); IO.println s!"tests on the spec alone: {said}"; return if said then 0 else 1
  unless ["verifier", "prover", "shared", "tests"].any asked do Shell.wrong "only= takes spec, verifier, prover, shared or tests"
  let all ← (args.splitOn "++").mapM (service asked); let t ← IO.monoMsNow
  let together ← if asked "shared" ∧ (only ≠ [] ∨ 1 < all.length ∨ all.any (·.2.1.isSome)) then do
      let listed ← all.mapM fun (_, links, files, data) => (links.bind fun n => data.map (files, ·, n)).elim (Shell.wrong "each batch prover needs links=") pure
      some <$> IO.lazyPure fun _ => checkingShared listed
    else pure none
  IO.println s!"checkShared: {together.elim "not asked" toString}, {← since t}"
  return if all.all (·.1) ∧ together.all id then 0 else 1

def started : List String → IO UInt32 := Shell.start check
def main (args : List String) : IO UInt32 := do
  let code ← started args
  (← IO.getStdout).flush
  IO.Process.forceExit code.toUInt8
