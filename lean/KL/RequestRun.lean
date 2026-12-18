-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestRun.lean: klv pair is the verifier of requests with bits. -/
import KL.RequestSound
import KL.RequestEntry
import KL.FinalOnceRun
namespace KL.Final.OnRequests
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
def _root_.KL.Klv.Asked.request (x : Asked) : OnRequest.Request := ⟨x.client.1, x.client.2.1, x.bits⟩
/-- **The answer is that of the Lean verifier**, request by request. Places that don't fit get no to all. -/
def Answer (files : PublicFiles) (tag : Tag) (sealed : ByteArray) (commitments : Commitment × Commitment) (bytes : ByteArray) (shared : Shared) (links : Links)
    (asked : List Asked) (veiled : List Veiled) (answer : Verdicts) : Prop := match files.readPlaces bytes with
  | some chosen => let proof file : files.KeyedProof := ((chosen, tag), L sealed, shared.files commitments.2 file, links.files)
    answer = (asked.map fun x => verifies files commitments x.request (proof x.client.2.2) (L x.opening), veiled.map fun x => verifiesCommitted files commitments x.slot x.bits (proof .empty) (L x.opening))
  | none => answer = noToAll asked veiled
theorem _root_.KL.Final.Proof.zipped {α} {f : α → Bool} {l : List α} {x} (m : (x, true) ∈ l.zip (l.map f)) : f x = true := by
  rw [← List.map_id l, List.map_map, List.zip_map'] at m; obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases (Prod.mk.inj e).1; exact (Prod.mk.inj e).2
namespace Proof
attribute [local irreducible] verifies verifiesCommitted onceVerifier DeterministicOracleAlgorithm.evaluate in
theorem ofCalls {files tag sealed c bytes shared links run} (k : ∀ clients evidence, @Once.Answer ⟨false⟩ files tag sealed (Prod.fst c) c.2 bytes shared links clients evidence (run clients evidence)) (asked veiled) :
    Answer files tag sealed c bytes shared links asked veiled (byCalls files.allows run asked veiled) := by
  unfold Answer; unfold Once.Answer at k
  cases e : files.readPlaces bytes <;> simp only [e] at k ⊢
  · rw [show run = fun all _ => (all.map fun _ => false, none) from funext₂ k]; exact byCalls_no ..
  rename_i chosen
  have one all (x : Veiled) : ((run all [x.opening]).2.bind (·.lookup x.slot) = some x.bits) ↔
      Once.bitsReadOfSome files c ((chosen, tag), L sealed, shared.files c.2 .empty, links.files) [L x.opening] x.slot = some (chosen, x.bits) := by
    have z := congrFun (k all [x.opening]).2 x.slot; simp only [cond, List.map_cons, List.map_nil, Prod.mk.eta] at z; rw [← z]
    cases (run all [x.opening]).2.bind (·.lookup x.slot) <;> simp
  refine Prod.ext (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_) (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_)
  · rw [verifies_iff, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, one, (k [x.client] [x.opening]).1, and_assoc]
    refine and_congr_right' (and_congr (and_iff_left rfl).symm ?_)
    rw [Once.bitsReadOfSome, show files.onceBitCheckSome.shared ((chosen, tag), L sealed, shared.files c.2 x.client.2.2, links.files) = files.onceBitCheckSome.shared ((chosen, tag), L sealed, shared.files c.2 .empty, links.files) from rfl]; rfl
  · rw [verifiesCommitted_iff, decide_eq_true_iff, one, Once.bitsReadOfSome]; rfl
theorem listed {α} {o : Option α} {f : α → List Token → Bool} {allows run} (same : ∀ q ∈ o, f q = allows) (no : o = none → run = fun all _ => (List.map (fun _ => false) all, none)) :
    byCalls (fun x => o.any (f · x)) run = byCalls allows run := by
  cases o; swap; · rw [← same _ rfl]; rfl
  funext a v; rw [no rfl, byCalls_no, byCalls_no]
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept readThin writeThin Kept.heads Entry.keep Entry.sealingAll onSealed onSealedHeld in
/-- Behind keep and seal the program is its two steps, at the scores that the setup lists. -/
theorem steps {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) (log c c' f links given proof places) :
    let o := Entry.opening given log c c' f links build (blake false out) out
    verifyKept log o proof places = byCalls setup.allows (@onSealed ⟨false⟩ log o proof places) ∧ ∀ atHold log', ∀ held ∈ Entry.holding atHold log' c c' f links build (blake false out) out,
      let t := Entry.held given c c' build (blake false held) held; verifyHeld log t proof places = byCalls setup.allows (@onSealedHeld ⟨false⟩ log t proof places) := by
  obtain ⟨_, _, _, _, read, keeps⟩ := keeps
  have open' := fun log => (Once.indexNeedsSeal keeps log c c' f links).2 sealed out seals
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Final.Proof.kept_ready keeps
  obtain rfl := Final.Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ read'.listed.1⟩) read read' beside
  obtain ⟨-, k, a, k', s, back, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  have same : k'.papers.allows = path.allows := by
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; rfl
  intro o
  refine ⟨?_, fun atHold log' held m => ?_⟩
  · rw [verifyKept_eq, ((open' log).1 given).1]
    refine listed (o := o) (f := fun q => q.1.papers.allows) (fun q m => ?_) fun e => ?_; swap; · show @onSealed ⟨false⟩ log o proof places = _; rw [e]; unfold onSealed; rfl
    simp only [o, Entry.opening, Klv.opened, back, if_true] at m; split at m <;> cases m; exact same
  intro t; rw [verifyHeld_eq, (open' log').2 atHold log' held m given (c, c')]
  refine listed (o := t) (f := fun q => q.papers.allows) (fun q u => ?_) fun e => ?_; swap; · show @onSealedHeld ⟨false⟩ log t proof places = _; rw [e]; unfold onSealedHeld; rfl
  simp only [Entry.holding, hold, Entry.opening, Klv.opened, back, Option.mem_def, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff] at m
  obtain ⟨⟨_, ⟨-, _, ⟨-, rfl⟩, rfl⟩, heads, -, b, w⟩, -⟩ := m; rw [w] at b
  simp only [t, Entry.held, unheld, b, if_true, Option.mem_def, Option.ite_none_right_eq_some, Option.filter_eq_some_iff, Option.some.injEq] at u
  obtain ⟨-, rfl, -⟩ := u; exact same
theorem either {files tag sealed c bytes shared links run} {P : Prop} [Decidable P] (k : ∀ clients evidence, if P then @Once.Answer ⟨false⟩ files tag sealed (Prod.fst c) c.2 bytes shared links clients evidence (run clients evidence) else run clients evidence = Entry.no clients) (asked veiled) :
    if P then Answer files tag sealed c bytes shared links asked veiled (byCalls files.allows run asked veiled) else byCalls files.allows run asked veiled = noToAll asked veiled := by
  split <;> rename_i p
  · exact ofCalls (fun a e => (if_pos p).mp (k a e)) ..
  · rw [show run = fun all _ => (all.map fun _ => false, none) from funext₂ fun a e => (if_neg p).mp (k a e)]; exact byCalls_no ..
end Proof
attribute [local irreducible] Entry.keep Entry.sealingAll Entry.opening Entry.holding Entry.held Entry.noteOf Entry.fits blake onSealed onSealedHeld Once.Answer Answer verifyKept verifyHeld byCalls in
/-- **Behind one's own keep and seal, and hold after them, klv pair is the Lean verifier of requests** at the setup that keep read, if the file is this build's, a statement that is given fits its note, and places come just with shared slots. Else it says no to all. -/
theorem program_isTheVerifier {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ log (commitments : Commitment × Commitment) shared links,
      let Answers (run : Option String → ByteArray → Option ByteArray → List Asked → List Veiled → Verdicts) := ∀ given batch places asked veiled,
        if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then Answer setup tag sealed commitments (places.getD .empty) { shared with batch } links asked veiled (run given batch places asked veiled)
        else run given batch places asked veiled = noToAll asked veiled
      Answers (fun given => verifyKept log (Entry.opening given log commitments.1 commitments.2 shared links build (blake false out) out)) ∧
      ∀ given logAtHold, ∀ held ∈ Entry.holding given logAtHold commitments.1 commitments.2 shared links build (blake false out) out,
        Answers fun given => verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) := by
  obtain ⟨setup, read, beside, formed, tag, named, k⟩ := @Once.sealedAndHeld_eq_verifier ⟨false⟩ _ _ _ _ _ _ _ _ _ _ _ keeps seals
  refine ⟨setup, read, beside, formed, tag, named, fun log c f links => ?_⟩
  have s := Proof.steps (setup := setup) ⟨_, _, _, _, read, by rw [beside.1, beside.2.1, beside.2.2]; exact keeps⟩ seals log c.1 c.2 f links; have k := k log c.1 c.2 f links
  refine ⟨fun given batch places asked veiled => ?_, fun g l held m given batch places asked veiled => ?_⟩ <;> dsimp only
  · rw [(s given batch places).1]; exact Proof.either (k.1 given batch places) ..
  · rw [(s given batch places).2 g l held m]; exact Proof.either ((k.2.2 g l held m).1 given batch places) ..
/-- The Lean verifier accepts each request with its bits; the class is under the bar, and the reply has ended. -/
def Passed (files : PublicFiles) (tag : Tag) (sealed : ByteArray) (commitments : Commitment × Commitment) (bytes : ByteArray) (shared : Shared) (links : Links) (owns : List Entry.Own) (sent : List Entry.Sent) : Prop :=
  ∃ chosen ∈ files.readPlaces bytes, let proof file : files.KeyedProof := ((chosen, tag), L sealed, shared.files commitments.2 file, links.files)
    ∀ own ∈ owns, let x := Entry.asked sent own; let claimed := Ends.request x.client.1 x.client.2.1
      verifies files commitments x.request (proof x.client.2.2) (L x.opening) = true ∧ Entry.Bar claimed ∧ Ended own claimed
theorem Proof.passed {files tag sealed c bytes f links owns sent veiled s} {P : Prop} [Decidable P] (k : if P then Answer files tag sealed c bytes f links (List.map (Entry.asked sent) owns) veiled s else s = noToAll (owns.map (Entry.asked sent)) veiled)
    (zero : Entry.exit (List.map (Entry.asked sent) owns) veiled owns s = 0) : P ∧ Passed files tag sealed c bytes f links owns sent := by
  obtain ⟨y, bar⟩ := Entry.exit_zero zero
  split at k; swap; · exact absurd (k ▸ y) (Entry.refused_no _ _)
  refine ⟨‹_›, ?_⟩; unfold Answer at k; unfold Passed
  cases e : files.readPlaces bytes <;> rw [e] at k; · exact absurd ((show s = _ from k) ▸ y) (Entry.refused_no _ _)
  obtain ⟨a, -⟩ := Prod.mk.inj ((show s = _ from k).symm.trans y.1)
  exact ⟨_, rfl, fun o m => ⟨List.map_inj_left.1 a _ (List.mem_map_of_mem m), (Entry.seen_bar (bar o m)).2, Final.Proof.ended (Entry.client_own ..).1 (bar o m)⟩⟩
attribute [local irreducible] Entry.keep Entry.sealingAll Entry.opening Entry.noteOf Entry.checked Entry.label blake Answer verifyKept in
/-- **On the texts with seals**, packed in any way, every answer but "no to all" is the verifier's at a setup. -/
theorem yes_givesSetup (pin texts certificates oneTimeNames batchNames statement tokens log) (commitments : Commitment × Commitment) (shared : Shared) (places : Option ByteArray) (links asked veiled build) (pack : ByteArray → ByteArray) :
    let sealed := pack ((Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build).getD .empty)
    let answer := Entry.verifyFile build statement log commitments.1 commitments.2 shared places links (Entry.keptSealedAll build pin texts certificates oneTimeNames batchNames statement tokens pack) asked veiled
    answer = noToAll asked veiled ∨ ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ setup.shared = places.isSome ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧
      Answer setup tag sealed commitments (places.getD .empty) shared links asked veiled answer := by
  intro sealed answer
  cases e : Entry.keptSealedAll build pin texts certificates oneTimeNames batchNames statement tokens pack
  · left; simp only [answer, e, Entry.verifyFile]; unfold verifyKept; exact verdicts_none ..
  rename_i out; obtain ⟨kept, a, b⟩ := Option.bind_eq_some_iff.1 e
  rw [show pack kept = sealed by simp only [sealed, a, Option.getD_some]] at b
  obtain ⟨setup, r, s, t, tag, u, k⟩ := program_isTheVerifier a b
  have := (k log commitments shared links).1 statement shared.batch places asked veiled
  simp only [answer, e, Entry.verifyFile, Option.bind_some]
  split at this; exacts [.inr ⟨setup, r, s, t, ‹_ ∧ _›.2, tag, u, this⟩, .inl this]
attribute [local irreducible] Entry.keep Entry.sealingAll Entry.opening Entry.holding Entry.held Entry.noteOf Entry.fits blake Answer Passed verifyKept verifyHeld Entry.verifyFile in
/-- **Exit code 0**, on the texts or behind keep, seal and hold. -/
theorem exitZero (pin texts certificates oneTimeNames batchNames statement tokens log) (commitments : Commitment × Commitment) (shared : Shared) (places : Option ByteArray) (links owns sent veiled build) (pack : ByteArray → ByteArray) :
    let asked := List.map (Entry.asked sent) owns
    let Means sealed answer shared := Entry.exit asked veiled owns answer = 0 → ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ setup.shared = places.isSome ∧
      ∃ tag, setup.OnceTags (L sealed) tag ∧ Passed setup tag sealed commitments (places.getD .empty) shared links owns sent
    Means (pack ((Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build).getD .empty))
      (Entry.verifyFile build statement log commitments.1 commitments.2 shared places links (Entry.keptSealedAll build pin texts certificates oneTimeNames batchNames statement tokens pack) asked veiled) shared ∧
    ∀ kept ∈ Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build, ∀ sealed, ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ given batch,
      Means sealed (verifyKept log (Entry.opening given log commitments.1 commitments.2 shared links build (blake false out) out) batch places asked veiled) { shared with batch } ∧
      ∀ givenAtHold logAtHold, ∀ held ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 shared links build (blake false out) out,
        Means sealed (verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places asked veiled) { shared with batch } := by
  intro asked Means
  refine ⟨fun zero => ?_, fun kept a sealed out b given batch => ?_⟩
  · obtain e | ⟨setup, r, s, t, p, tag, u, k⟩ := yes_givesSetup pin texts certificates oneTimeNames batchNames statement tokens log commitments shared places links asked veiled build pack
    · exact absurd (e ▸ (Entry.exit_zero zero).1) (Entry.refused_no _ _)
    exact ⟨setup, r, s, t, p, tag, u, (Proof.passed (P := True) ((if_pos trivial).mpr k) zero).2⟩
  obtain ⟨setup, r, s, t, tag, u, k⟩ := program_isTheVerifier a b; have k := k log commitments shared links
  exact ⟨fun zero => have z := Proof.passed (k.1 given batch places asked veiled) zero; ⟨setup, r, s, t, z.1.2, tag, u, z.2⟩,
    fun g l held m zero => have z := Proof.passed (k.2 g l held m given batch places asked veiled) zero; ⟨setup, r, s, t, z.1.2, tag, u, z.2⟩⟩
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll blake Entry.noteOf Answer Passed verifyHeld in
/-- **Behind keep, seal and hold, for rooms with split and join**, every answer of klv pair is the verifier's, on the held one-time files and links and the room's seals, or no to all. -/
theorem joined_isTheVerifier {build file givenAtHold logAtHold} {commitments : Commitment × Commitment} {oneTime links heads}
    (holds : heads ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 oneTime links build (blake false file) file)
    (setup : Setup) {kept} (keeps : setup.KeptAs build kept) (sealed) : ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ held, Reached build file heads commitments out held →
      setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ given log batch (places : Option ByteArray) veiled,
        let answer asked := verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places asked veiled; let shared := { oneTime with batch }
        (∀ asked, if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then Answer setup tag sealed commitments (places.getD .empty) shared links asked veiled (answer asked)
          else answer asked = noToAll asked veiled) ∧
        ∀ owns sent, let asked := List.map (Entry.asked sent) owns; Entry.exit asked veiled owns (answer asked) = 0 → Passed setup tag sealed commitments (places.getD .empty) shared links owns sent := fun out seals held road => by
  obtain ⟨_, _, _, _, r, k⟩ := keeps
  obtain ⟨t', m⟩ := Final.Proof.reached holds road
  obtain ⟨_, r', e, formed, tag, tags, y⟩ := program_isTheVerifier k seals; obtain rfl := Final.Proof.sameSetup r r' e
  refine ⟨formed, tag, tags, fun given log batch places veiled => ?_⟩
  have one asked := (y log commitments oneTime links).2 t' logAtHold held m given batch places asked veiled
  exact ⟨one, fun owns sent zero => (Proof.passed (one _) zero).2⟩
/-- **On any file**, with or without an index, klv pair runs the two steps on each request, or says no to all; files that wait for a seal are refused. On files that ask no seal the steps are the direct verifier's (keptWithoutSeal_isPlain, keptAndHeld_eq_executableVerifier). -/
theorem program_runsTheSteps (log proof places) : letI : SlotsRead := ⟨false⟩
    (∀ opened, verifyKept log opened proof places = noToAll ∨ ∃ file ∈ opened, (¬file.1.papers.open ∧ ¬file.1.papers.openOnce) ∧ verifyKept log opened proof places = byCalls file.1.papers.allows (onSealed log opened proof places)) ∧
    ∀ read, verifyHeld log read proof places = noToAll ∨ ∃ file ∈ read, ¬file.papers.open ∧ verifyHeld log read proof places = byCalls file.papers.allows (onSealedHeld log read proof places) := by
  refine ⟨fun o => ?_, fun o => ?_⟩
  · rcases e : shutAll o with _ | q; · left; funext a v; rw [verifyKept, e]; exact verdicts_none ..
    obtain ⟨u, x⟩ := Option.filter_eq_some_iff.1 e; obtain ⟨rfl, y⟩ := Option.filter_eq_some_iff.1 u
    exact .inr ⟨q, rfl, ⟨by simpa using x, by simpa using y⟩, by rw [verifyKept_eq, e]; rfl⟩
  · rcases e : shutHeld o with _ | q; · left; funext a v; rw [verifyHeld, e]; exact verdicts_none ..
    obtain ⟨rfl, x⟩ := Option.filter_eq_some_iff.1 e
    exact .inr ⟨q, rfl, by simpa using x, by rw [verifyHeld_eq, e]; rfl⟩
end KL.Final.OnRequests
