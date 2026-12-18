-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program that runs the further checks of published descriptions. It reads files as spec-check does, and runs each check in a form that is proved equal here, with the length variants side by side.
   extra-check partial marks=I,J,.. TEXT pin= seal= oseal= gseal= TEXTS spec= [files=] [-- TEXT pin= ..]: flashProveExtendedProverCheck, where the length variants with these numbers, from 0, are marked as partial (marks=- for none). With several words marks=, the check runs for each.
   extra-check equality EQUALITY b.pin= b.TEXTS TEXT pin= ..: both checks of flashProveSameWeightsChecker. The words are as for klo plans, with seals. Only length variant 0 is read.
   extra-check judge TEXT pin= ..: both checks of judgeModelChecker, for the spec and the protocol parameters in the key's text. With written=, the texts of a spec, also whether this judge model is the one that it names.
   extra-check public written= par= files=: testPublicNumbers on the resolved text of a spec without a judge model.
   extra-check blocks written= par= files=: testModelBlocks on the resolved text.
   extra-check tables: testFixedTables.
   extra-check deployment SERVICE [++ SERVICE ..]: flashProveCompatibilityCheck. A SERVICE is w= g= batches= links= [tie=EQUALITY master= b.pin= b.TEXTS] TEXT pin= .., where w and g number its two commitments and master its master, from 0. The first tie to a master makes it. With the word judge, a SERVICE is a judge, whose w and g don't count, and checkJudgeBesideSameWeights runs too. The answer some true means uniform. It counts only beside the yeses of the other checks on the same files, whose proof bounds have to cover batches and links.
   extra-check count TEXT pin= ..: countErrors at each length variant, and countQueries. They count only beside a yes of spec-check.
   Exit: 0 if every check passes, 1 if one fails, 3 without an answer. Reading and printing aren't proved. -/
import Statements.Code.FlashProvePartialCheck
import Statements.Code.FlashProveEqualityChecks
import Statements.Code.FlashProveJudges
import Statements.Code.BlockTest
import Statements.Code.FlashProveDeploymentCheck
import Statements.Code.FlashProveErrorCount
import Statements.Code.FlashProveJudgeBesideTies
import Statements.Code.TableTest
import KL.EvalOuter
import KL.EvalResolve
import KL.MemberKit
import KL.ReadWire
import Mathlib
import Statements.Argument
import Statements.Batches
import Statements.Code.Checkers
import Statements.Code.Executable
import Statements.Code.FlashProveSpecReader
import Statements.Code.Framings
import Statements.Code.Integers
import Statements.Code.JudgePrograms
import Statements.Code.PickedDescriptions
import Statements.Code.Placements
import Statements.Code.Provider
import Statements.Compiled
import Statements.Compiler
import Statements.Core
import Statements.DescriptionTools
import Statements.Honest
import Statements.HonestService
import Statements.InteractiveProof
import Statements.Iop
import Statements.JudgeRelation
import Statements.Notion
import Statements.Oracle
import Statements.Preprocessing
import Statements.RarelyFooled
import Statements.Renewals
import Statements.Repeated
import Statements.Service
import Statements.SoundOnRequests
import Statements.SpecOnTensors
import Statements.SpecRelation
import Statements.Specs
import Statements.Stable
import Statements.Steps
import Statements.Watching
import Statements.Code.PublicTest
import Statements.Code.FlashProveSpecTools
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

def descriptions (args : List String) : IO (VerifierDescription × ProverDescription) := do
  let reads ← (args.splitOn "--").mapM fun words => IO.asTask (component true words) .dedicated
  let all := (← reads.mapM fun r => IO.ofExcept r.get).toArray
  let some first := all[0]? | Shell.wrong "no length variant"
  let some own := first.2 | Shell.wrong "no plans"
  pure ({ version := "spec", last := all.size - 1, raw i := (all.getD i first).1, data := [] }, { programs i := (all.getD i first).2.getD own })

def equality (file : String) (own args : List String) (d : VerifierDescription) : IO (SameWeightsDescription × KL.Klv.Scrolls) := do
  let l ← Shell.keyed (["pin", "spec", "files", "b.pin"] ++ sealKeys ++ textKeys ++ textKeys.map ("b." ++ ·)) (own ++ (parted (args.takeWhile (· ≠ "--"))).1); let opt := (l.lookup ·)
  let theirs (k : String) := opt ("b." ++ k) <|> if k ∈ programs ∧ !k.startsWith "g" then opt k else none
  let (plans, certificates) ← KL.Klp.whole file theirs; let raw := d.raw 0
  pure (⟨⟨← sources file theirs, ← digest opt "b.pin", none, "", certificates, [], [], (← onceSeals opt).1.elim .empty (stamped (keyedIn (raw.texts "once.keyed")).2)⟩,
    s!"twin, build extra, {if Entry.farIn raw.texts then "far, " else ""}pins {← needed opt "pin"} {← needed opt "b.pin"}. "⟩, plans)

/-- A service with the numbers of its commitments, and its tie with the number of its master. -/
def member (args : List String) : IO ((VerifierDescription × ProverDescription × ChosenProofBound) × (ℕ × ℕ) × Option (ℕ × SameWeightsDescription × KL.Klv.Scrolls)) := do
  let keys := ["w", "g", "batches", "links", "tie", "master"]
  let (head, args) := args.partition fun w => keys.any fun k => w.startsWith (k ++ "="); let (own, args) := args.partition (·.startsWith "b.")
  let l ← Shell.keyed keys head; let n (k : String) : IO ℕ := ((l.lookup k).bind String.toNat?).elim (Shell.wrong s!"{k}= takes a number") pure
  if (l.lookup "tie").isNone ∧ ((l.lookup "master").isSome ∨ own ≠ []) then Shell.wrong "master= and b. come with tie="
  let (d, data) ← descriptions args
  pure ((d, data, { batches := ← n "batches", links := ← n "links" }), (← n "w", ← n "g"), ← (l.lookup "tie").mapM fun file => do pure (← n "master", ← equality file own args d))

def across {ι α : Type} (l : List ι) (f : ι → α) : List α := (l.map fun i => Task.spawn (prio := .dedicated) fun _ => f i).map Task.get
@[simp] theorem across_eq {ι α : Type} (l : List ι) (f : ι → α) : across l f = l.map f := List.map_map ..
def parsing [KL.Final.Intake] (d : VerifierDescription) : Option (Fin (d.last + 1) → KL.Final.PublicFiles) :=
  let parsed := (Vector.ofFn fun i => Task.spawn (prio := .dedicated) fun _ => (d.raw i).parsed).map Task.get
  if all : ∀ i : Fin (d.last + 1), parsed[i].isSome then some fun i => parsed[i].get (all i) else none
@[csimp] theorem parsed_eq : @VerifierDescription.parsed = @parsing := by
  funext _ d; simp [VerifierDescription.parsed, parsing, Task.spawn]
def counts (d : VerifierDescription) : List (Option CountedErrors) × ℕ := let parsed := d.parsed
  (across (List.range (d.last + 1)) fun i => parsed.bind fun F => (KL.Klv.counts (F (.ofNat _ i)).schedules).map fun ((round, total), credited, links) =>
      ⟨credited + 65 / 2 ^ 132, max round (1 / 2 ^ 128), total + links + 65 / 2 ^ 132⟩,
    (parsed.filter fun _ => d.last = 0).elim (2 ^ 51) fun F => KL.Klv.tier (F 0).schedules.pair)
theorem runs_counts (d : VerifierDescription) : _root_.counts d = ((List.range (d.last + 1)).map (countErrors d), countQueries d) := by
  unfold _root_.counts; simp only [across_eq]; rfl
def checkingPartial (d : VerifierDescription) (data : ProverDescription) (isPartial : ℕ → Bool) : Option ProofBound :=
  (((across (List.finRange (d.last + 1)) fun i => (d.raw i).summary (data.programs i) (isPartial i)).mapM id).filter fun summaries => KL.Klp.Rooms.alike summaries && KL.Klp.Rooms.fit summaries).bind
    fun summaries => summaries.head?.map fun first => ⟨first.serves, min first.links (2 ^ 15)⟩
theorem runs_checks : flashProveExtendedProverCheck = checkingPartial := by
  funext d data marks; simp only [flashProveExtendedProverCheck, KL.Final.shut_cond, checkingPartial, across_eq, List.mapM_map, Function.comp_def, id]
/-- With several length variants, a yes of spec-check on the prover description is a yes of this check without marks. -/
theorem partial_of_prover {d : VerifierDescription} {data bound} (several : d.last ≠ 0) (h : checkProverDescription d data = some bound) : flashProveExtendedProverCheck d data (fun _ => false) = some bound := by
  unfold checkProverDescription at h; split at h; · cases h
  rw [if_neg nofun] at h
  simpa only [several, if_false, flashProveExtendedProverCheck, KL.Final.shut_cond] using h

/-- The parts of the test of public numbers, with the layers side by side. -/
def publicParts (s : Dsl.Spec) : Option (Bool × List (List Bool)) :=
  match s.families with
  | [model] => model.numbers.toOption.map fun x => (x.dims.toBool, across x.layers fun (A, B) => let silu (M : Eval.Int.MLP) := Says.siluOk M.ten M.gateUp.maxSum
      [testAttention A x.ends.context, A.norm.ten.ok (A.norm.code.bits + 3), silu B.mlp, B.routed.all (testGate ·.gate), B.routed.all (silu ·.expert)])
  | _ => none
theorem runs_public (s : Dsl.Spec) : testPublicNumbers s = (publicParts s).any fun (dims, layers) => dims && layers.all (·.all id) := by
  unfold testPublicNumbers publicParts; split; swap; · split <;> simp_all
  rename_i e; simp only [e, across_eq, Option.any_map, List.all_map]; congr; funext x; congr; funext (A, B)
  cases h : B.routed <;> simp [h, Bool.and_assoc]
/-- It answers only where the rotations are settled. -/
def judging (s t : Statements.Spec) (name : String) (judge : Dsl.Judge) : Option (Decidable (s.IsJudgedBy t (name, judge))) :=
  if h : (t.inner.filled t.contents).turnsFound ∧ (((s.models.lookup judge.model).getD { families := [] }).modelAlone.filled s.contents).turnsFound then some (by
    unfold Spec.IsJudgedBy Spec.resolvedText Spec.judgeModel
    simp only [← Eval.resolved_eq h.1, ← Eval.resolved_eq h.2]; infer_instance) else none

/-- The model text of each judge, behind the tag with which it is hashed, and the files that it names. -/
def judgeFiles (opt : String → Option String) (text : Dsl.Spec) : IO (List String) := do
  let models ← text.judges.mapM fun ((_, judge) : String × Dsl.Judge) => do let own ← filed opt judge.model; pure (if own.startsWith Dsl.tag then own else Dsl.tag ++ own)
  pure (models ++ (← (models.flatMap fun own => (parseTexts [(own.drop 7).toString]).elim [] (·.modelAlone.files)).mapM (filed opt)))

def check : List String → IO UInt32
  | "partial" :: args => do
    let (marks, args) := args.partition (·.startsWith "marks=")
    let marks ← marks.mapM fun w => (((w.drop 6).toString.splitOn ",").filter (· ≠ "-")).mapM fun s => s.toNat?.elim (Shell.wrong "marks= takes numbers") pure
    if marks = [] then Shell.wrong "marks= is needed"
    let (d, data) ← descriptions args
    if marks.flatten.any (d.last < ·) then Shell.wrong "no such length variant"
    let all ← marks.mapM fun l => do
      let t ← IO.monoMsNow; let bound ← IO.lazyPure fun _ => checkingPartial d data l.contains
      IO.println s!"flashProveExtendedProverCheck, marks {l}: {bound.map fun A => (A.batches, A.links)} (batches a copy, links), {← since t}"; pure bound.isSome
    return if all.all id then 0 else 1
  | "equality" :: file :: args => do
    let (own, args) := args.partition (·.startsWith "b."); let (d, data) ← descriptions args; let (e, plans) ← equality file own args d
    let prover := Task.spawn (prio := .dedicated) fun _ => flashProveSameWeightsChecker.checkProver d data e plans
    let compared ← IO.lazyPure fun _ => flashProveSameWeightsChecker.check d e
    IO.println s!"{if compared.isSome then e.note else "none"}\ncheckSameWeights: {compared.map (·.elim "all tensors" fun l => s!"{l.length} tensors {l}")}\ncheckSameWeightsProver: {prover.get} (proofs a copy)"
    return if compared.isSome ∧ prover.get.isSome then 0 else 1
  | "judge" :: args => do
    let (served, args) := args.partition (·.startsWith "written=")
    let (d, data) ← descriptions args
    let prover := Task.spawn (prio := .dedicated) fun _ => checkJudgeProverDescription d data
    let some own := (d.raw 0).statement | Shell.wrong "spec= is needed"
    let l ← Shell.keyed ["files"] (args.filter (·.startsWith "files=")); let (files, _) ← specFiles (l.lookup ·) own; let d := { d with data := files.data }
    let said ← IO.lazyPure fun _ => (Dsl.readKey own).toOption.any fun (s, par, _) => checkJudgeDescription ⟨s, Dsl.readFiles d.data, []⟩ ⟨par⟩ d
    IO.println s!"{if said then own else "none"}\nfiles {d.data.map Dsl.fileDigest}\ncheckJudgeDescription: {said}\ncheckJudgeProverDescription: {prover.get.map fun A => (A.batches, A.links)} (batches a copy, links)"
    let judged ← served.mapM fun w => do
      let some text := parseTexts (← ((w.drop 8).toString.splitOn ",").mapM Shell.text) | pure false
      let s := attachFiles text ((← text.files.mapM (filed (l.lookup ·))) ++ (← judgeFiles (l.lookup ·) text)).eraseDups
      pure (s.any fun s => (Dsl.readKey own).toOption.any fun (t, _) => s.judges.any fun (name, judge) => (judging s ⟨t, Dsl.readFiles d.data, []⟩ name judge).any (@decide _ ·))
    unless served.isEmpty do IO.println s!"IsJudgedBy: {judged}"
    return if said ∧ prover.get.isSome ∧ judged.all id then 0 else 1
  | "public" :: args => do
    let l ← Shell.keyed ["written", "par", "files"] args; let (files, _) ← specFiles (l.lookup ·) ""
    let parts ← IO.lazyPure fun _ => (((parseTexts files.texts).bind (attachFiles · files.data)).bind resolveText).bind publicParts
    let said := parts.any fun (dims, layers) => dims && layers.all (·.all id)
    IO.println s!"{((parseTexts files.texts).bind printText).getD "none"}\nfiles {files.data.map Dsl.fileDigest}\nsizes, and by layer softmax, normalization, activation, gate, experts: {parts}\ntestPublicNumbers: {said}"; return if said then 0 else 1
  | "blocks" :: args => do
    let l ← Shell.keyed ["written", "par", "files"] args; let (files, _) ← specFiles (l.lookup ·) ""
    let said ← IO.lazyPure fun _ => (((parseTexts files.texts).bind (attachFiles · files.data)).bind resolveText).any testModelBlocks
    IO.println s!"testModelBlocks: {said}"; return if said then 0 else 1
  | ["tables"] => do
    let said ← IO.lazyPure testFixedTables; IO.println s!"testFixedTables: {said}"; return if said then 0 else 1
  | "deployment" :: args => do
    let (judges, services) := (args.splitOn "++").partition ("judge" ∈ ·)
    let reads ← services.mapM fun words => IO.asTask (member words) .dedicated
    if judges.flatten.any (·.startsWith "tie=") then Shell.wrong "a judge takes no tie"
    let judges ← judges.mapM fun words => (·.1) <$> member (words.erase "judge")
    let all ← reads.mapM fun r => IO.ofExcept r.get; let t ← IO.monoMsNow
    let ties := (List.finRange all.length).filterMap fun i => all[i].2.2.map (i, ·)
    let (commitments, masters) := (all.foldl (fun m x => max m (max x.2.1.1 x.2.1.2)) 0, ties.foldl (fun m x => max m (x.2.1 + 1)) 0)
    let some masterOf := allResults fun e : Fin ties.length => (List.finRange masters)[ties[e].2.1]? | Shell.wrong "no such master"
    let some maker := allResults fun j => (List.finRange ties.length).find? (masterOf · = j) | Shell.wrong "a master has no tie"
    let w : SharingMap := ⟨all.length, judges.length, commitments + 1, masters, ties.length, fun i g => .ofNat _ (bif g then all[i].2.1.2 else all[i].2.1.1), (ties[·].1), masterOf, maker⟩
    let (service, judge, tie) := (fun i : Fin all.length => all[i].1, fun j : Fin judges.length => judges[j], fun e : Fin ties.length => ties[e].2.2)
    let beside := Task.spawn (prio := .dedicated) fun _ => judges.map fun (d, data, bound) => checkJudgeBesideSameWeights d data bound.links (ties.map (·.2.2.1))
    let said ← IO.lazyPure fun _ => flashProveCompatibilityCheck w service judge tie
    unless judges.isEmpty do IO.println s!"judges (batches, links): {judges.map fun x => (x.2.2.batches, x.2.2.links)}\ncheckJudgeBesideSameWeights: {beside.get}"
    IO.println s!"services (weights, safeguard, batches, links, master): {all.map fun x => (x.2.1.1, x.2.1.2, x.1.2.2.batches, x.1.2.2.links, x.2.2.map (·.1))}\nflashProveCompatibilityCheck: {said}, {← since t}"
    return if said.isSome ∧ beside.get.all id then 0 else 1
  | "count" :: args => do
    let all := (← (args.splitOn "--").mapM (component false)).toArray
    let some first := all[0]? | Shell.wrong "no length variant"
    let d : VerifierDescription := { version := "spec", last := all.size - 1, raw i := (all.getD i first).1, data := [] }
    let (counted, queries) := _root_.counts d
    for (x, i) in counted.zipIdx do IO.println s!"countErrors, length variant {i}: {x.map fun e => s!"with work {Entry.inBits e.withWork}, a round without work {Entry.inBits e.roundWithoutWork}, without work {Entry.inBits e.withoutWork}"}"
    IO.println s!"countQueries: {queries}"; return if counted.all (·.isSome) then 0 else 1
  | _ => Shell.wrong "the first word names a check"

def started : List String → IO UInt32 := Shell.start check
def main (args : List String) : IO UInt32 := do
  let code ← started args
  (← IO.getStdout).flush
  IO.Process.forceExit code.toUInt8
