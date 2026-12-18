-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexZk.lean: the bit-checked service with its string is sound, serves clients and answers bit checks, and hides. -/
import KL.IndexHides
import KL.GuardSeeds
set_option linter.unusedSectionVars false
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference Counted
open _root_.KL.Guarded (sides spun_client thin_binds thin_bound client)
open scoped ENNReal NNRat
theorem few_release {A : Type} (part : Committed ℕ A) (x : Small 35 part.anchor.2) (y : Small 35 part.copy.2) (form : part.anchor.2.fours = false ∧ part.copy.2.fours = false ∧ part.copies = 1 ∧ part.publicFiles = [])
    (string) (prover : part.Prover) {a b} (h : ∀ root point, Runs (prover.attempts string root point false).2 (1 + a) ∧ Runs (prover.attempts string root point true).2 (1 + b)) :
    Few (part.release string prover) (41 * (part.anchor.2.leaves + part.copy.2.leaves) + a + b + 64) fun r => ∀ c, Few (r.statement c) 2 Any := by
  have files : part.publicFiles.length ≤ 2 := by simp [form]
  unfold Committed.release
  rw [form.2.2.1]
  refine Counted.step (build_few x form.1 _) (fun _ _ => Counted.step (few_mapM (c := part.copy.2.leaves * 41) fun _ _ => build_few y form.2.1 _)
    (fun copies long => Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := 1) _ _ (long'.trans long).le)
    (fun _ _ => Counted.step (few_point _ _) (fun _ _ => Counted.step (build_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (a := 3) (P := Any)
      (Counted.step (few_files _ files) (fun _ _ => few_digest _) (by omega)) (fun _ _ =>
    Counted.step (few_files _ files) (fun _ _ => Counted.step (few_write (h _ _).1 (h _ _).2 _ _ _ _)
      (fun _ _ => done fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (by omega)
  all_goals simp only [*, Committed.sealShape, List.length_range, Nat.clog_one_right]; omega
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} (first : S.Mode) {ε : ℝ≥0∞} (batches queries bitChecks : ℕ) {round all : ℚ≥0}
theorem papersFit : (S.papers H W).Fit (S.terms H W batches queries bitChecks) := ⟨fun _ _ _ _ => rfl, fun _ long => ⟨long, rfl⟩⟩
theorem bitCheckingFits (yes : S.passes) (s w) : (S.bitChecking H W).Fits (S.terms H W batches queries bitChecks) s ((S.bitCheckedService H W batches queries bitChecks).service s w) :=
  ⟨fun _ => ⟨le_rfl, (show S.slots < _ from (of_decide_eq_true yes).2.1).le⟩, Nat.one_pos, fun _ _ _ => rfl, fun run hash view seen _ _ part asked => by
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (bitChecks_given (S.terms H W batches queries bitChecks) _ s w run hash view seen _ asked)
    cases e; rfl⟩

variable (yes : S.passes) (small : 0 < S.slots) (plans : H.passes S.toPair) (one : S.Settled) (total : S.Meets H W)
  (c : S.Vouched round all) (rare : S.Seldom H W S.bareKinds id id first ε)

include yes plans one total in
theorem staffComplete (forcing : S.Rights) (s w) : (S.staff H W).Complete (S.terms H W batches queries bitChecks) s w
    (Iop.Reads (S.terms H W batches queries bitChecks) w fun mode w => S.IsRight mode w.1 s.1) := fun mode sent ok drawn tape => by
  obtain ⟨-, -, batch, seated⟩ := S.complete H W S.bareKinds id id mode yes plans one total forcing (w, s) mode drawn.1 tape.1 sent ok
  have e : sent.map ((S.terms H W batches queries bitChecks).claimed () w mode) = sent := List.map_id _
  dsimp only
  rw [show (S.terms H W batches queries bitChecks).claimChoice s = () from rfl, e]
  exact ⟨batch, fun i request entry => ⟨(List.getElem?_eq_some_iff.1 entry).1.trans_le (total.few _ _ ok), seated i request entry⟩⟩

include c in
theorem serviceRounds (mode) : Nonempty ((S.spoken (S.bitCheckKinds H) id mode).RoundByRound ((S.spoken (S.bitCheckKinds H) id mode).replyGoal fun w => S.relation w mode) S.odds) :=
  c.rounds (S.bitCheckKinds H) id mode fun _ _ outcome slot entry h prompt a b => by
      have c : S.client mode outcome slot entry.masks prompt entry.output := b
      simp only [client, System.input, decide_eq_true_eq] at c
      refine ⟨(h prompt a b).1, c.1, fun _ _ => ?_⟩
      cases e : S.inputs mode prompt entry.output <;> simp_all [System.input]
include yes in
theorem serviceFew (n mode commitment prompt output proof) : ((S.bitCheckedService H W batches queries bitChecks).verify mode commitment prompt output proof).asExperimentStep.QueryBound (S.calls + n) :=
  FewAlg.queryBound (Q := Any) (FewAlg.bind (few_le (spun_client (S.bitCheckKinds H) id mode yes ..) (Nat.le_add_right _ _)) (fun _ _ => trivial) le_rfl)
include c in
theorem isSoundWith : (S.bitCheckedService H W batches queries bitChecks).IsSoundWith (S.extractors H W batches queries bitChecks) (Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69)) :=
  have yes := c.passes; have rounds mode := serviceRounds (H := H) c mode
  have few := serviceFew (H := H) (W := W) batches queries bitChecks yes
  have more q : Compiler.collisionError (q + S.calls) ≤ Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) q :=
    le_add_left (by unfold Compiler.collisionError; gcongr <;> omega)
  { claimsAVariant := fun _ _ _ _ => ⟨rfl, rfl, List.mem_singleton_self _, fun ⟨_, m, h⟩ => List.mem_singleton.1 m ▸ h⟩
    sound := fun provider mode => let ⟨s⟩ := rounds mode
      Iop.compile_sound (T := S.bitCheckKinds H) _ _ _ _ _ provider s (c.regular (S.bitCheckKinds H) id mode) (few 69 mode)
    soundAtEachVariant := fun provider mode => let ⟨s⟩ := rounds mode
      Iop.compile_soundAtEach (T := S.bitCheckKinds H) _ _ _ _ _ provider s (c.regular (S.bitCheckKinds H) id mode) (few 34 mode)
        (show S.slots < _ from (of_decide_eq_true yes).2.1).le _ 1 fun _ => le_rfl
    binds := fun provider mode a b State committer x opener y => (thin_bound (S.bitCheckKinds H) id mode (S.staff H W) (S.lots H) _ (S.terms H W batches queries bitChecks) (S.papers H W) provider yes a b State committer x opener y).trans (more _)
    bindsSafeguard := fun _ mode sample a b State committer x opener y => (thin_binds (S.bitCheckKinds H) id mode (S.staff H W) (S.lots H) (fun _ _ _ => none) (S.terms H W batches queries bitChecks) (S.papers H W) (S.bitChecking H W) yes sample a b State committer x opener y).trans (more _)
    verdictsSound := fun mode light => (c.sound (S.bitCheckKinds H) id mode (S.staff H W) (S.lots H) _ (S.terms H W batches queries bitChecks) (S.papers H W) W.blank (S.bitChecking H W) light).2
    rightAtEachVariant := fun _ _ _ _ _ _ _ m => List.mem_singleton.1 m ▸ Iff.rfl }

include yes small plans one total rare
theorem hidesShowing (asks s w) : ZeroKnowledgeBy (S.forBits H W first) (((S.bitCheckedService H W batches queries bitChecks).service s w).showing id) (S.tells W (w, s))
    ⟨W.admits, batches, queries, asks⟩ (S.leakError H ε batches (queries + (1 + batches))) := by
  obtain ⟨kept⟩ := Iop.Proof.compiledProversHide (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (S.manners H W first) S.spun (S.lots H) (S.evenly H W first)
    (hides_salted _ _ _ _ (S.hides H W S.bareKinds id id first yes plans total rare))
    (unguessable_salted _ _ _ _ (S.noGuess H W S.bareKinds id id first yes plans total _)) (apart_salted _ _ _ _ (S.setApart H W S.bareKinds id id first yes))
  have unchanged {I : Interface} (service : Service I) : service.onRequests (fun _ => id) = service := by
    simp only [Service.onRequests, List.map_id]
  have core := bitCheckedHides (guarded := rfl) (back := fun _ _ => rfl) ((S.manners H W first).laidOut S.spun (S.lots H) (S.evenly H W first)) (S.terms H W batches queries bitChecks)
    ⟨W.admits, batches, queries, asks⟩ kept (form_salted _ _ _ _ (S.cladSmall H W S.bareKinds id id first yes small _) (S.cladWithin H W S.bareKinds id id first yes))
    rfl rfl rfl (fun _ _ => trivial) s w rfl fun mode requests ok _ _ lt => lt.trans_le (total.few mode requests ok)
  rw [← unchanged (Protocols.served ..)] at core
  exact core
/-- **Zero knowledge towards clients**, who learn no verdict, **and with bit checks**, at all weights and safeguards. -/
theorem hidesFromClients (s w) : let service := S.bitCheckedService H W batches queries bitChecks
    ZeroKnowledgeBy ((S.simulators H W first batches queries bitChecks).forClients ()) ((service.service s w).showing (service.posted (announced := ()))) (service.clientLeak () w)
      { service.limits with parts := 0 } (S.leakError H ε batches (queries + (1 + batches))) := by
  have := withoutParts rfl [] (hidesShowing first batches queries bitChecks yes small plans one total rare 0 s w)
  rw [show (fun batch => (S.tells W (w, s) batch).map fun told => (told.1, ())) = fun batch => (S.leak w batch).map fun told => (told.1, ()) from
    funext fun _ => by rw [tells, System.leak, PMF.pure_map, PMF.pure_map]] at this
  exact this
theorem hidesWithBits (s w) : let service := S.bitCheckedService H W batches queries bitChecks
    ZeroKnowledgeBy ((S.simulators H W first batches queries bitChecks).forBits ()) (service.service s w) (service.leakWithBits s w) service.limits
      (S.leakError H ε batches (queries + (1 + batches))) := by
  have same {I : Interface} (service : Service I) : service.showing id = service := Final.Proof.showing_id service
  exact Eq.mp (congrArg (ZeroKnowledgeBy _ · _ _ _) (same _)) (hidesShowing first batches queries bitChecks yes small plans one total rare bitChecks s w)

theorem servesFound (forcing : S.Rights) (light : ∀ second, S.toils second 32) :
    ServesFound (S.bitCheckedService H W batches queries bitChecks) (S.simulators H W first batches queries bitChecks) (S.leakError H ε batches (queries + (1 + batches))) :=
  have fit : (S.staff H W).FitFound S.spun := fun mode secrets r tape texts slot le =>
    let f := S.fitsFound H W S.bareKinds id id yes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
  have complete := staffComplete batches queries bitChecks yes plans one total forcing
  ⟨fun s w => Iop.Proof.completeFound (T := S.bitCheckKinds H) _ _ _ _ _ s (complete s w) fit (papersFit batches queries bitChecks), hidesFromClients first batches queries bitChecks yes small plans one total rare,
    fun s w => Iop.Proof.bitsReadFound (T := S.bitCheckKinds H) _ _ _ _ _ s (S.bitChecking H W) (complete s w) fit (bitCheckingFits batches queries bitChecks yes s w),
    hidesWithBits first batches queries bitChecks yes small plans one total rare⟩
omit small plans one total rare
noncomputable abbrev laidStaff (S : Spun p) (H : PairPlans) (W : S.Witnesses) := (S.staff H W).laidOut (T := S.bitCheckKinds H) S.strings S.spun (S.lots H)
theorem few_both (mode x r) : Few (Protocol.release _ ((S.laidStaff H W).committers mode x r)) S.toPair.sizes.start
    fun r : Release ℕ × Release ℕ => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  refine Counted.step (S.few_string yes) (fun string _ => ?_) (Nat.le_add_left _ _)
  have runs (R : System p) (P V) (y : R.accepts) (w t point second) := (((R.once_follows P V y w t second point).runs
    (work := (R.layoutOf false (R.offline second).moves).work) (i := 0) (j := 0) (k := 0) (found := true) fun x => by rw [Nat.zero_add]; rfl).answer (names := [dom]) (places := [0])).salted
  have a := (sides yes).1; have b := (sides yes).2
  exact Counted.step (few_release _ (small_salted (S.model.sizes a).1) (small_salted (S.model.sizes a true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨runs _ _ _ a _ _ point false _, runs _ _ _ a _ _ point true _⟩)
    (fun _ h => Counted.step (few_release _ (small_salted (S.safe.sizes b).1) (small_salted (S.safe.sizes b true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point =>
      ⟨runs (S.at string).safe _ _ b _ _ point false _, runs (S.at string).safe _ _ b _ _ point true _⟩)
    (fun _ h' => And.intro h h') shares.2) shares.1
theorem few_prove (mode x r tape texts names) : Few ((S.laidStaff H W).prove mode x r tape texts names) (S.toPair.batchEffort - 1) Any := by
  have runs (string index index' second) : Runs (((S.laidStaff H W).strategy mode x r tape texts).attempts string index index' second).2 (effort (S.online second)) := by
    refine (((S.at string).both_follows H (W.at string x) yes mode (W.load string x) r.1 tape.1 texts index.1 index'.1 second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  have high := Nat.mul_le_mul_left S.slots ((Nat.clog_le_iff_le_pow one_lt_two).2 (show S.slots < 2 ^ 32 from (of_decide_eq_true yes).2.1).le)
  rw [show S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 from rfl]
  unfold Strategies.prove Protocol.prove Protocol.writeBatch
  refine Counted.step (a := S.slots * 4) (P := (·.length = S.slots)) ?_ (fun seals long => Counted.step (P := Any) ?_ (fun _ _ => done trivial) le_rfl) (by omega)
  · have := few_mapM (c := 4) (l := List.range S.slots) (f := fun slot => ((Iop.laidOut (T := S.bitCheckKinds H) S.strings S.spun (S.staff H W) (S.lots H)).protocol mode).seals
      (((S.laidStaff H W).strategy mode x r tape texts).seat slot) (names slot)) fun _ _ => ⟨four_pos, fun _ => ⟨three_pos, fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩⟩⟩
    rwa [List.length_range] at this
  refine Counted.step (few_both yes mode x r) ?_ (by omega)
  rintro ⟨model, guard⟩ ⟨few, few'⟩
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := S.slots) _ _ (by simp [long', long])) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few _) (fun _ _ =>
      Counted.step (few' _) (fun _ _ => Counted.step (S.few_string yes) (fun _ _ => ?_) ?_) ?_) ?_) ?_) ?_) ?_
  refine Counted.step (few_write (runs _ _ _ false) (runs _ _ _ true) _ _ _ _) (fun _ _ => done trivial) ?_
  all_goals simp only [*, List.length_map]; omega
include first in
theorem asksAtMost (s w) : ((S.bitCheckedService H W batches queries bitChecks).service s w).AsksAtMost S.toPair.sizes.start S.toPair.batchEffort 0 := by
  have none {α : Type} [Fintype α] [Nonempty α] first : (withSalts (CodeToy.uniform α) S.forest (2 ^ 35) first).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  refine ⟨fun _ => True, ?_, always_true _, fun state _ => ⟨fun mode requests => ⟨?_, always_true _⟩, fun _ ask => ⟨trivial, always_true _⟩⟩⟩
  · refine QueryBound.bind' (fun r => FewAlg.then (m := 0) (Counted.step (m := DeterministicOracleAlgorithm) (few_both (W := W) yes first (w, s) r) (fun _ _ => ?_) le_rfl) fun _ => ?_) _ (none _)
    exacts [trivial, trivial]
  · refine QueryBound.bind' (fun tape => FewAlg.then (m := 1) (few_prove (W := W) yes mode (w, s) state.1 tape _ _) fun _ => ?_) _ (none _)
    exact fun _ => trivial
end KL.Spun
