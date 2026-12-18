-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Alone.Plain
import Proofs.Blind.Source
import Proofs.Blind.Steps
import Proofs.Keyed.Reframed

/-! The implementation's completeness and hiding of an equality proof alone, with the page's table of salts. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Alone
open KL KL.Klv KL.Bond KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Serves Proofs.Blind

theorem valid_cross {p} [Big p] (S : Spun p) (H : PairPlans) (W₀ W : S.Witnesses) (first : S.Mode) {V trees certs tails}
    (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (m₀ : Valid.Meets S H W₀ V) (m : Valid.Meets S H W V)
    (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (small : 0 < S.slots) (big : S.forest ≤ trees) (x) (valid : V x) (k q parts n) :
    Sealed.FromTables n ((S.dressed H W₀ first trees).simulator ·) ((S.dressed H W first trees).service x) (S.tells W x) ⟨W.admits, k, q, parts⟩
      (S.leakError H (up tails.count) k (q + n)) := by
  have fit (W : S.Witnesses) (m : Valid.Meets S H W V) : Fit (Valid.customs S H W S.bareKinds id id first V).honest (S.laidAll H S.bareKinds id)
      (Valid.even S H W first V) W.admits (S.guess H) S.toPair.sizes trees (2 ^ 35) :=
    ⟨Valid.noGuess S H W S.bareKinds id id first yes plans m _, Valid.apart S H W first V yes,
      Valid.small S H W first V yes small, within_mono (Valid.within S H W first V yes) big⟩
  have z := crossHides (bounds := ⟨H.opens, H.serves, H.spare, up tails.count, S.guess H⟩)
    (Valid.hides S H W₀ S.bareKinds id id first yes plans m₀ (Valid.seldom S H W₀ S.bareKinds id id first yes plans one m₀ hopes far))
    (Valid.hides S H W S.bareKinds id id first yes plans m (Valid.seldom S H W S.bareKinds id id first yes plans one m hopes far))
    (fit W₀ m₀) (fit W m) rfl ⟨rfl, rfl⟩ ⟨HEq.rfl, rfl, rfl, rfl⟩ rfl rfl x valid k q parts n
  exact z

open Counted CodeToy.Argument in
set_option maxHeartbeats 1000000 in
/-- The implementation's `written_first`, at valid secrets. -/
theorem written_valid {p} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} (first : S.Mode) (trees : ℕ) {V x}
    (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (m : Valid.Meets S H W V) (valid : V x) (right : S.Rights) (light : ∀ second, S.toils second 32)
    (hash) (finds : SearchesFind hash) (mode) (r : S.Both H × Salts) (tape : S.Reel H × Salts) (full : r.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : W.admits mode requests) (names setup) :
    let honest := S.dressed H W first trees; let files := (honest.prove mode x r tape (System.texts requests) names).evaluate hash
    (files 0).1.safeguardCommitment = setup.safeguardCommitment → Written honest (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) hash
      ((S.firstAt H mode).commitment hash (honest.committers mode x r)) setup mode requests id files := by
  intro honest files same
  obtain ⟨-, -, batch, seated⟩ := Valid.complete S H W S.bareKinds id id first yes plans one m right x valid mode r.1 tape.1 requests admits
  have fit slot := S.fitsFound H W S.bareKinds id id yes light mode x r.1 tape.1 (System.texts requests) slot
  have few : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have marks (i) : (files i).1.weights.head? = some 0 ∧ (files i).1.safeguardWeights.head? = some 0 := ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩
  obtain ⟨outcome, holds, reads⟩ := (Iop.Proof.laidOutFoundBatch batch (fit 0 (Nat.zero_le _)) full fun _ => id).bitCheck hash finds rfl few.le
    (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) names 0
  choose! v hv using fun slot lt => (holds slot lt).2
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [beside_zero (f := { (files 0).1 with client := [] }) (marks 0).1, Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { (files 0).1 with client := [] } (marks 0).1 (marks 0).2, Option.bind_some, ← same]
    have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    exact Eq.trans (by exact reads) (this _ _ fun i m => (hv i (List.mem_range.1 m)).1)
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    refine ⟨lt, ⟨lt.trans few, Spun.Own.reportIsRight yes plans ⟨Spun.Totals.owes ⟨m.1, m.2.1⟩ x, fun s mode l => m.2.2.2 s x mode l valid⟩ right admits entry rel⟩, a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel), ?_⟩
    have := (Iop.Proof.laidOutFound ⟨lt, d⟩ (fit i lt.le) full).checkClient hash finds names
    rw [id, beside_zero (marks i).1, Protocol.checkLinked, Check.at_bind, resolve_none _ _ (marks i).1 (marks i).2, Option.bind_some, ← a, ← b]
    exact this

def behind {M : Type} {first : RandomizedOracleAlgorithm Stamps} (more : Stamps → Proofs.Keyed.More) (sim : Stamps → VerifiableInference.Table → ServiceSimulator (Plain.face M) (List Bool × List ℕ) (List ℕ)) :=
  (Recast.each (fun made => Plain.adding M (more made)) (fun _ => ⟨someTag, [], default, default⟩) fun _ => rfl).simulator (ServiceSimulator.after first sim)

attribute [local irreducible] Sealed.FromTables ZeroKnowledgeBy in
theorem behind_hides {M : Type} {make : DeterministicOracleAlgorithm Stamps} {more : Stamps → Proofs.Keyed.More} {sim} {s : Stamps → Service (Plain.face M)} {leak : Batch M → PMF _} {admits : M → _} {k q parts ε n u} (short : make.asExperimentStep.QueryBound n)
    (few : ∀ made c l, (more made c l).asExperimentStep.QueryBound u) (z : ∀ made, Sealed.FromTables (I := Plain.face M) n (sim made) (s made) leak ⟨admits, k, q + k * 0 + u, parts⟩ ε) :
    ZeroKnowledgeBy (I := (Plain.shown M).also Stamps) (behind (M := M) (first := make.asExperimentStep) more sim)
      (.after (make.underRule endRule).asExperimentStep fun made => ((s made).recast (Plain.adding M (more made))).underRule endRule) leak ⟨admits, k, q, parts⟩ (ε + 1 / 2 ^ 250) :=
  Sharp.recastFrom (I := Plain.face M) ⟨short, fun h e => by rw [Statements.Src.run_step, Statements.Src.run_step, Statements.Src.evaluate_endRuled]; exact congrArg (fun h => PMF.pure (make.evaluate h)) e⟩
    (fun made => Plain.adding _ (more made)) _ (fun _ => rfl) (fun _ => rfl) (fun made => ⟨fun _ _ => few .., fun _ _ _ => by exact trivial⟩) (fun _ _ _ _ => id) (fun _ _ _ => rfl) z

theorem settled_named {S : Spun HashCore.F128.p128} (k : S.Settled) (y) : (S.named y).Settled := fun s => ⟨⟨⟨(k s).1.1.1, (k s).1.1.2⟩, (k s).1.2.1, (k s).1.2.2⟩, ⟨(k s).2.1⟩⟩

attribute [local irreducible] Sealed.FromTables ZeroKnowledgeBy in
theorem cross_behind {S : Spun HashCore.F128.p128} {H : PairPlans} {W₀ W : S.Witnesses} (first : S.Mode) {V certs tails} (frames)
    (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (m₀ : Valid.Meets S H W₀ V) (m : Valid.Meets S H W V)
    (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (small : 0 < S.slots) (big : S.forest ≤ 2 ^ 26) (formed : S.FormedOnce) (calls : S.calls ≤ 2 ^ 48) {x} (valid : V x) (k q parts) :
    let U made := S.named (S.ownNames.stamped (S.tagsOf made)); let more made := Proofs.Keyed.pasting (S.outer frames 0 [] S.bareKinds id) S.hasIndex made
    ZeroKnowledgeBy (I := (Plain.shown S.Mode).also Stamps) (behind (first := (S.makeOnce frames).asExperimentStep) more fun made T => ((U made).dressed H (W₀.named _) first (2 ^ 26)).simulator T)
      (.after ((S.makeOnce frames).underRule endRule).asExperimentStep fun made => ((((U made).dressed H (W.named _) first (2 ^ 26)).service x).recast (Plain.adding _ (more made))).underRule endRule)
      (S.tells W x) ⟨W.admits, k, q, parts⟩ (S.leakError H (up tails.count) k (q + k * 0 + 2 ^ 49 + 2 ^ 42) + 1 / 2 ^ 250) := by
  intro U more
  have long : S.index.pieces.length ≤ 2 ^ 47 := by have : S.asks + 2 * S.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  have few made c l : (more made c l).asExperimentStep.QueryBound (2 ^ 49) := Sharp.pasting_cheap (fun _ _ =>
    (few_le (formed.few_paste frames 0 [] S.bareKinds id yes ..) (show S.index.pieces.length + _ ≤ _ by omega)).queryBound) ..
  have z made : Sealed.FromTables (2 ^ 42) (((U made).dressed H (W₀.named _) first (2 ^ 26)).simulator ·) (((U made).dressed H (W.named _) first (2 ^ 26)).service x) (S.tells W x)
      ⟨W.admits, k, q + k * 0 + 2 ^ 49, parts⟩ (S.leakError H (up tails.count) k (q + k * 0 + 2 ^ 49 + 2 ^ 42)) := by
    have same y : (S.named y).tells (W.named y) = S.tells W ∧ (S.named y).leakError H = S.leakError H := ⟨rfl, rfl⟩
    obtain ⟨a, b⟩ := same (S.ownNames.stamped (S.tagsOf made))
    rw [← a, ← b]
    exact valid_cross (U made) H (W₀.named _) (W.named _) first (Pair.passes_named _ _ yes) (PairPlans.passes_named _ _ plans) (settled_named one _) (byKernel% m₀) (byKernel% m)
      (PairPlans.hopeful_named _ _ hopes) far small big x valid k _ parts _
  exact behind_hides (formed.few_make frames).queryBound few z

variable (setup : Final.Setup) (R : Bond.Root) (g : Bool) (X Z : Scrolls)

abbrev kernel := R.spun setup.schedules g setup.meaning
abbrev planned := (scrolls g X Z).plans (R.on setup.schedules g).pair
abbrev Meets (W : (kernel setup R g).Witnesses) := Valid.Meets (kernel setup R g) (planned setup R g X Z) W (R.Valid setup.schedules g setup.meaning)
abbrev frames (guard : Bool) : Bytes := bif guard then (R.on setup.schedules g).guard.indexFrame else (R.on setup.schedules g).model.indexFrame
abbrev making := (kernel setup R g).makeOnce (frames setup R g)
/-- The programs with the tags of the indices, and what adds the openings of these. -/
abbrev under (made : Stamps) := (kernel setup R g).named ((kernel setup R g).ownNames.stamped ((kernel setup R g).tagsOf made))
abbrev more (made : Stamps) := Proofs.Keyed.pasting ((kernel setup R g).outer (frames setup R g) 0 [] (kernel setup R g).bareKinds id) (kernel setup R g).hasIndex made
abbrev side (H : PairPlans) (W : (kernel setup R g).Witnesses) (made : Stamps) := (under setup R g made).dressed H (W.named _) () (2 ^ 26)
abbrev simulator (H : PairPlans) (W : (kernel setup R g).Witnesses) :=
  behind (first := (making setup R g).asExperimentStep) (more setup R g) fun made T => (side setup R g H W made).simulator T

variable {setup R g X Z} (accepted : (R.ahead setup.schedules setup.layout g ()).isSome)
include accepted

theorem kernel_ok : (kernel setup R g).passes ∧ (kernel setup R g).Settled ∧ (kernel setup R g).Rights := by
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := Root.settled (Final.Proof.owed setup) accepted (if g then fun _ => True else setup.meaning.Format) (if g then setup.meaning.Shaped else fun _ => True)
  exact ⟨pass, fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩, fun s => (each s).2.1, fun rows c =>
    ⟨by cases g; exacts [.rfl, ((Final.Proof.checked setup.accepted).1.blind rows c).1], fun _ w => funext₃ fun _ _ _ => congrArg (Bond.Equal R.pairs w) (clip_clip _ _)⟩⟩

theorem under_ok (made) : (under setup R g made).passes ∧ (under setup R g made).Settled ∧ (under setup R g made).Rights :=
  have k := kernel_ok accepted
  ⟨Pair.passes_named _ _ k.1, settled_named k.2.1 _, k.2.2⟩

variable (ok : R.planned setup.schedules g X Z (tier (R.on setup.schedules g).pair)) {W₀ W : (kernel setup R g).Witnesses}
  (m : Meets setup R g X Z W) {x} (valid : R.Valid setup.schedules g setup.meaning x)
include ok m valid

theorem writesFirst {H} (same : planned setup R g X Z = H) (L made) : WritesFirst (side setup R g H W made) ((under setup R g made).later H (W.named _) L () (2 ^ 26)) x
    (fun mode => (kernel setup R g).IsRight mode x.1.1 x.2.1) W.admits := by
  subst same
  obtain ⟨⟨plans, -, light, -⟩, -⟩ := honest_plain (S := kernel setup R g) (Bool.and_eq_true_iff.1 ok).1 rfl rfl rfl
  obtain ⟨yes, one, right⟩ := under_ok accepted made
  intro hash finds r mr _ files e mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := under setup R g made) () _ e mode
  rw [(release_commitments (h := hash) (c := (side setup R g _ W made).committers mode x r)).1]
  exact written_valid (S := under setup R g made) () _ yes (PairPlans.passes_named _ _ plans) one (byKernel% m) valid right (fun s => Pair.toils_named _ _ (light s))
    hash finds mode r tape ⟨Serves.full mr, Serves.full mt⟩ requests admitted _ _
    (prove_files (h := hash) _ ((side setup R g _ W made).committers mode x r) _ _ 0).2.2

theorem service_cross (formed : (kernel setup R g).FormedOnce) {H} (same : planned setup R g X Z = H) (m₀ : Meets setup R g X Z W₀) {n : ℕ} (few : n ≤ min ((scrolls g X Z).serves (R.on setup.schedules g).pair) (2 ^ 15)) (parts) :
    ZeroKnowledgeBy (I := (Plain.shown Unit).also Stamps) (simulator setup R g H W₀) (.after ((making setup R g).underRule endRule).asExperimentStep
      fun made => (((side setup R g H W made).service x).recast (Plain.adding Unit (more setup R g made))).underRule endRule)
      ((kernel setup R g).tells W x) ⟨W.admits, n, 2 ^ 64 + n, parts⟩ (1 / 2 ^ 146) := by
  subst same
  have h := (Bool.and_eq_true_iff.1 ok).1
  obtain ⟨⟨plans, hopes, -, far⟩, rare, guess, u, v, y, z⟩ := honest_plain (S := kernel setup R g) h rfl rfl rfl
  obtain ⟨c, calls, -⟩ := Root.vouched (Final.Proof.owed setup) accepted
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  have core := cross_behind (S := kernel setup R g) () (frames setup R g) (kernel_ok accepted).1 plans (kernel_ok accepted).2.1 m₀ m hopes far h.2.1.1
    ((Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)) formed calls valid n (2 ^ 64 + n) parts
  have few := le_min_iff.1 few
  refine fun run => (core run).imp_left (·.trans ((add_le_add_left (leak_closed (System.overload_zero (H := (planned setup R g X Z).toPlans) n few.1)
    v (y.trans h.1.2.2.2.2) _ rare guess u z) _).trans ?_))
  have w := Keyed.Proof.small (b := n) (q := 2 ^ 64 + n + n * 0 + 2 ^ 49 + 2 ^ 42) few.2 (by omega)
  obtain q | q := Lifetime.tiers (R.on setup.schedules g).pair <;> rw [q]
  exacts [w.1.trans (by gcongr <;> norm_num), w.2]

end Proofs.Alone
