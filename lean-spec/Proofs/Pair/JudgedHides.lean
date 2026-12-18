-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.JudgedSpecs
import Proofs.Pair.JudgeTold
import Proofs.Pair.JudgedCourt
import Proofs.Pair.JudgedLayer
import Proofs.Pair.JudgedMembers

open scoped Proofs.Conditions

/-! Specs with a judge: completeness and zero knowledge. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Core.At Proofs.Steps Proofs.Serves Proofs.Prover Proofs.Keys Proofs.Front Proofs.Extra.Lift.Deployed
attribute [local irreducible] drawSalts withWorkFallback

theorem both_verify {Q : HolographicProtocol} {h C C'} {s : ProofStrings} (k : (Q.checkPublished (C, C') s).evaluate h = true) :
    (Q.weights.verify false false Q.drawString s.weights.key (Q.weights.split C s.weights.commitString).1 (Q.weights.split C s.weights.commitString).2).evaluate h = true ∧
    (Q.safeguard.verify true false Q.drawString s.safeguard.key (Q.safeguard.split C' s.safeguard.commitString).1 (Q.safeguard.split C' s.safeguard.commitString).2).evaluate h = true := by
  replace k := (decides_iff _).1 k
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, checkFiles_eq] at k
  simp only [verify_split_iff]
  split at k; swap; · simp at k
  rename_i a
  obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
  split at k; swap; · cases k
  rename_i b
  exact ⟨a.2.1, b.2.1⟩

theorem opens_made {Secret A} (S : Encoding Secret) (g draw) (t : Secret → A) (key w c salts h) : let made := (draw >>= fun s => S.commitOutput g false s w c salts salts).evaluate (ruledHash h)
    (((S.scheme g draw).onTensors t).opens key (S.split made.commitment made.proof).1 (t w) (w, c.randomness, salts)).evaluate h = true := by
  simp only [CommitmentScheme.onTensors, Encoding.scheme, Encoding.split, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, decide_true, Bool.true_and, decides_iff,
    Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, release_commitment, if_true, Option.isSome_some]

/-- A provider is complete if its batch prover is. -/
theorem plain_sure {D} {I : KeyedIOP D} {V H join own} (joins : Joins H join)
    (valid : ∀ p w g r, V (I.weights w) (I.safeguard g) r → I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output)
    (pass : ∀ z ∈ own, BatchesPass H z (admittedTexts I.iop.Admitted) ∧ RenewalsPass H z (admittedTexts I.iop.Admitted) ∧ ∃ p, I.iop.Admitted p [] ∧ 0 < I.iop.maxBatchSize p) :
    Sure (lone I V H join own) fun w g => V (I.weights w) (I.safeguard g) := fun h keys made w g held a u b v => by
  cases (plain_keys I V h).symm.trans made
  have started : ((a.1, b.1), b.2) ∈ (((lone I V H join own).stateful.start (keysAt I.iop h) ⟨(w, g), held⟩).run h).support := mem_bind.2 ⟨a, u, mem_bind.2 ⟨b, v, mem_pure.2 rfl⟩⟩
  rw [plain_start joins] at started
  obtain ⟨s, m, e⟩ := (PMF.mem_support_map_iff ..).1 started
  have pass := pass _ held
  have ready := Extra.Long.ready_start (f := id) pass.1 pass.2.1 pass.2.2 (fun _ => id) s m
  obtain ⟨first, same⟩ := first_of m
  obtain ⟨keys, checks⟩ := ready_first ready same
  obtain ⟨c, d⟩ := both_verify checks
  have e₁ : _ = a.1 := congrArg (·.1.1) e
  have e₂ : _ = b.1 := congrArg (·.1.2) e
  have e₃ : _ = b.2 := congrArg (·.2) e
  refine ⟨?_, fun p r serves ok π mπ => ?_⟩
  · simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, by rw [← e₁]; erw [← congrArg (·.1) keys]; exact c, by rw [← e₂]; erw [← congrArg (·.2) keys]; exact d, nofun⟩
    · iterate 2 obtain ⟨_, -, u⟩ := mem_bind.1 u
      obtain ⟨_, made, u⟩ := mem_bind.1 u
      cases mem_ruled.1 made; cases mem_pure.1 u
      exact opens_made ..
    · obtain ⟨_, w', _, _, _⟩ := a
      obtain rfl : w' = w := by iterate 3 obtain ⟨_, -, u⟩ := mem_bind.1 u
                                exact congrArg (·.2.1) (mem_pure.1 u)
      iterate 2 obtain ⟨_, -, v⟩ := mem_bind.1 v
      obtain ⟨_, made, v⟩ := mem_bind.1 v
      cases mem_ruled.1 made; cases mem_pure.1 v
      exact opens_made ..
  rw [← e₃] at mπ ⊢
  replace mπ : π ∈ (((lone I V H join own).stateful.prove (keysAt I.iop h) (up H s.2) (p, r) ()).run h).support := mπ
  rw [plain_prove ⟨0, 1⟩ h first] at mπ
  obtain ⟨y, my, mπ⟩ := mem_bind.1 mπ
  cases mem_pure.1 mπ
  have fair : (I.batchProver V H ⟨0, 1⟩ .univ).Admits ⟨(w, g), trivial⟩ [] (some (p, [(0, r)])) [r] := ⟨Nat.one_pos, nofun, by
    rintro _ _ ⟨⟩; exact ⟨serves.2, List.forall_mem_singleton.2 ((if_pos serves.1).mpr ok), fun _ _ m => by cases List.mem_singleton.1 m; exact ⟨rfl, serves.1⟩⟩⟩
  obtain ⟨k₁, k₂, k, -⟩ := (ready_turn (secrets := .univ) (x := ⟨(w, g), trivial⟩) (fun p r k => valid p _ _ r k.1 k.2) fair (by rintro _ ⟨⟩; exact serves.2) ready (y, s.2)
    (by rw [batch_eq]; exact mem_bind.2 ⟨y, my, mem_pure.2 rfl⟩)).1
  have strings : y.1 = { s.1.2 with batch := y.1.batch } := by
    obtain ⟨_, _, ⟨_, _⟩, _, _, _⟩ := s
    simp only [batch, KeyedIOP.batchProver, map_bind, map_pure] at my
    iterate 3 obtain ⟨_, -, my⟩ := mem_bind.1 my
    cases mem_pure.1 my; dsimp only at same; subst same; rfl
  obtain ⟨files, l⟩ := y
  dsimp only at k k₂ strings
  obtain _ | ⟨k, ⟨⟩⟩ := k
  have last := (checkAll_steps.1 (k₂ ▸ k.2)).2.2.2
  rw [← e₁, ← e₂]
  rw [strings] at last ⊢
  have links : s.1.2.weights.link = none ∧ s.1.2.safeguard.link = none := by rw [← same, first.2]; exact ⟨rfl, rfl⟩
  refine ⟨?_, rfl⟩
  simp only [links, Option.getD_none] at last; exact last

local instance : Inhabited DomainSeparators := ⟨⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩⟩
open Extra.Judged in
theorem judge_few {R} {read : RelationReader R} {s sep d J data} (a : Extra.Judged.Is d J) : ∀ own, ∀ y ∈ (judgeModelTranslator.translate d).provers data own, ((judgeModelTranslator.translate d).provider read s sep y.1 y.2 own).QueryBound (2 ^ 55) := by
  rw [a.interpret]
  rintro own _ ⟨setup, p, -, -, rfl⟩
  have c x := cheap_under setup x p
  have tape := (c default).tape
  have yes : J.contents.schedules.pair.passes := Judges.passes J
  obtain ⟨one, two, -⟩ := light J default
  have start := (modest setup).start false nofun
  have string : J.iop.randomString.length = J.contents.schedules.index.counts.sum := string_length ⟨J.contents, none, false⟩ ⟨J.model, ⊤, ⊤⟩
  refine ⟨fun k w => ?_, fun k ⟨w, first, _, made⟩ g => ?_, fun ⟨x, p, index⟩ ⟨secrets, ρ, salts, made⟩ r => ?_⟩
  · refine bound_after tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string J.iop) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_format (T := J.contents.schedules) yes false J.conditions.1 one _ _ _ _ _)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string J.iop) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_format (T := J.contents.schedules) yes true J.conditions.2 two _ _ _ _ _)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after ((c x).batchTape p) fun τ => bound_after (bound_salts _) fun s => bound_before ?_ fun _ => bound_pure ..
    exact bound_mono ((c x).batch ..) (by norm_num)

abbrev Judging := JudgedProverParameters flashProveChecker judgeModelChecker
variable (pp : Judging)
abbrev Judging.first : Proving := proving ⟨pp.served, pp.servedProver, pp.servedBound, pp.proversPass.1⟩
abbrev Judging.second (x : DomainSeparators) : SeparatedProverParameters judgeModelChecker judgeModelTranslator := ⟨⟨pp.judge, x⟩, pp.judgeProver, pp.judgeBound, pp.proversPass.2⟩
abbrev Judging.most := min (min pp.servedBound.batches pp.judgeBound.batches) (2 ^ 15)
abbrev Judging.argument := judgedArgument flashProveTranslator judgeModelTranslator pp.toJudgedParameters

theorem judged_index : DB pp.argument.index (2 ^ 55) Any ∧ ∀ h, (pp.argument.index.evaluate h).isSome := by
  have a : DB (Statements.flashProveArgument flashProveTranslator pp.served).index (2 ^ 54) Any := index_few pp.first.toSeparatedParameters ((made_few pp.served).mono (by norm_num) fun _ => id)
  have b : DB (judgeArgument judgeModelTranslator pp.judge).index (2 ^ 50) Any := JudgeTold.index_few (pp.second default).toSeparatedParameters (JudgeTold.made_few pp.judge)
  refine ⟨a.bind (by norm_num) fun o _ => ?_, fun h => ?_⟩
  · obtain _ | _ := o; · trivial
    refine b.bind (by norm_num) fun o _ => ?_
    obtain _ | _ := o <;> trivial
  have some {D} (I : KeyedIOP D) {R} (read : RelationReader R) (s) (sep : DeterministicAlgorithm DomainSeparators) : ∃ k, (I.compiled read s (some <$> sep)).index.evaluate h = some k := by
    rw [index_eq]; simp only [DeterministicAlgorithm.evaluate_bind, map_eq_pure_bind, DeterministicAlgorithm.evaluate_pure, Option.elim_some, evaluate_workRuled, indexers]; exact ⟨_, rfl⟩
  exact Option.isSome_iff_exists.2 ⟨_, judged_made.2 ⟨_, (some ..).choose_spec, _, (some ..).choose_spec, rfl⟩⟩

theorem judged_serves {own own'} : ∀ P ∈ pp.providers flashProveTranslator judgeModelTranslator own own', P.QueryBound (2 ^ 57) ∧ P.Complete := by
  rintro _ ⟨H, join, H', join', m, m', rfl⟩
  obtain ⟨J, a, k, -⟩ := Extra.Judged.reads (pp.second default).toSeparatedParameters
  have few := judged_few (provider_few pp.first own _ m) (judge_few a own' _ m')
  refine ⟨⟨fun _ _ => bound_mono (few.1 ..) (by norm_num), fun _ _ _ => bound_mono (few.2.1 ..) (by norm_num), fun _ _ _ => bound_mono (few.2.2 ..) (by norm_num)⟩,
    judged_complete (keyed_sure (V := SpecOnTensors.IsValid) (spec := pp.first.onTensors) fun x => sure_of ((olds pp.first x).2 own _ (under_mem m x)) ?_)
      (keyed_sure (M := ⊤) (C := ⊤) (V := fun _ : Unit => (pp.second default).onTensors.IsJudged) (spec := ()) fun x => ?_) (fun w g u v r _ _ => Judged.split_valid _ _ _ r u v) fun _ => rfl⟩
  · rintro h ⟨_, _⟩ ⟨_, _, _, _⟩ r π m
    iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
    exact congrArg (·.2) (mem_pure.1 m)
  have all : ∀ I, I = J.translated (pp.judge.description.raw 0) → ∀ own, ∀ y ∈ I.provers pp.judgeProver own,
      Sure (lone (I.under x) (pp.second default).onTensors.IsJudged (y.1.under x) y.2 own) fun w g => (pp.second default).onTensors.IsJudged (I.weights w) (I.safeguard g) := by
    rintro _ rfl own _ ⟨setup, p, same, right, rfl⟩
    have linked : KL.Klv.honestLinks J.contents.schedules setup.description := same ▸ (Extra.Judged.plans (pp.second default) a).2.2.2.1.1
    exact plain_sure (I := (J.translated _).under x) (joins_judge setup p x) k.valid fun z m => (Judges.Framed.judge_pass_under J x setup p (setup.provers p).scoresToTry z (right z m)).imp_right (And.imp_left (· linked))
  exact all _ a.interpret own' _ m'

abbrev Judging.member (x : DomainSeparators) : Member := ⟨⟨⟨pp.served, x⟩, pp.servedProver, pp.servedBound, pp.proversPass.1⟩, ⟨0, pp.most⟩, ⟨Nat.zero_le _, (min_le_left ..).trans (min_le_left ..)⟩, min_le_right ..⟩
attribute [local irreducible] HidesAfter checkShared in
theorem judged_after : ∃ S, ∀ own own', ∀ P ∈ pp.providers flashProveTranslator judgeModelTranslator own own', HidesAfter P.stateful S 5 pp.argument.index pp.most fun n m _ => courtBound (n + m) := by
  obtain ⟨J, a, k, -⟩ := Extra.Judged.reads (pp.second default).toSeparatedParameters
  have allowed := Extra.Judged.renews ⟨pp.second default, ⟨0, pp.most⟩, ⟨Nat.zero_le _, (min_le_left ..).trans (min_le_right ..)⟩, min_le_right ..⟩ a
  have each (x : DomainSeparators × DomainSeparators) := court_hides (pp.member x.1) pp.tailsSuffice rfl k a.interpret x.2 allowed (N := pp.most) ⟨le_rfl, le_rfl⟩
  choose S each using each
  obtain ⟨p⟩ := some_layout pp.first.toSeparatedParameters; obtain ⟨q⟩ := JudgeTold.some_layout (pp.second default).toSeparatedParameters
  refine ⟨Steps.Macro.simulator (fun _ => steps flashProveTranslator judgeModelTranslator pp.toJudgedParameters) S (parted flashProveTranslator judgeModelTranslator pp.toJudgedParameters p q), ?_⟩
  rintro own own' _ ⟨H, join, H', join', m, m', rfl⟩
  exact judged_hides pp.first.onTensors.IsValid (pp.second default).onTensors.IsJudged H join own H' join' own' p q (S := S) (t := 2 ^ 22) (ε := fun n m _ => courtBound (n + m)) ((Nat.mul_le_mul_right 2 (min_le_right ..)).trans (by norm_num))
    (fun w g u v r _ _ => Judged.split_valid _ _ _ r u v) fun x => each x own _ (under_mem m x.1) own' _ (under_mem m' x.2)

theorem court_small : Joint.courtError 1 1 (2 ^ 22) + 5 * (2 ^ 22 : ℕ) / 2 ^ 160 + (5 : ℕ) / 2 ^ 250 ≤ 1 / 2 ^ 127 := by
  unfold Joint.courtError
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

theorem _root_.Proved.judgedSpecsAreCompleteAndHide : delta% Statements.Goal.judgedSpecsAreCompleteAndHide := by
  refine ⟨fun pp => ⟨(judged_index pp).1.bound, (judged_index pp).2, fun _ _ => judged_serves pp, Judged.members_row pp⟩, ?_⟩
  choose S each using judged_after
  refine ⟨S, fun ι pp P given => picked 5 (ε := fun n m _ => courtBound (n + m)) (fun i => (judged_index (pp i)).1.bound) (fun i => let ⟨_, _, m⟩ := given i; each _ _ _ _ m) fun n m _ => ?_⟩
  split; swap; · exact .inl le_rfl
  exact .inr (by rw [courtBound, if_pos (by omega)]; exact court_small)

end Proofs.Pair
