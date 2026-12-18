-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Indexers
import Proofs.Extra.CanHold
import Proofs.Extra.JudgeReads
import Proofs.Extra.LiftJudge
import Proofs.Framing.JudgeCosts
import Proofs.Goals.ExtraJudges

/-! A judge's services serve and hide, under any labels. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Judged
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Keys DeterministicAlgorithm Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Blind.Kernel
open Proofs.Core.Serve (Served Ready real_keeps ready_start)
open Proofs.Front (DB Any)

def up {P} (y : DisclosedStep P) : OpenTurn P := y.map fun y => (y.1, y.2, [])
def closed (P : HolographicProtocol) : Front (Option P.BatchLayout) ProofStrings (Commitment × ProofStrings) (DisclosedStep P) (List ProofRequest) StepAnswer :=
  ⟨Prod.mk, fun y => (up y).map (·.1), fun y => (up y).map (·.2), fun _ => id, fun a => (a.1, a.2.1)⟩

section
variable {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} {test} {Valid} {H : HonestProvers I.iop} {bound} {own : Set I.iop.Secrets} {hash keys}

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
/-- **One turn**, for any condition on requests that the protocol meets. -/
theorem ready_turn (made : keys ∈ (I.forSpec spec test).index.evaluate hash)
    (valid : ∀ p w g r, Valid (I.weights w) (I.safeguard g) r → I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output)
    {x : own} {key earlier turn} {requests : List ProofRequest} {s : H.Memory} (fair : (I.batchProver Valid H bound own).Admits x earlier turn requests) (inv : Ready H x.1 hash key s) :
    ∀ r ∈ (((I.batchProver Valid H bound own).prove keys s turn requests).run hash).support,
      Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) key (up turn) (r.1.1, r.1.2, []) ∧ Ready H x.1 hash key r.2 := by
  obtain ⟨-, rfl⟩ := Core.Honest.keys_eq made
  obtain ⟨y, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : y = x.1 := inv.own
  intro r m
  obtain _ | ⟨p, shown⟩ := turn
  · obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
    obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
    obtain ⟨later, ml, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    have k := inv.renewable (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩) later (mem_ruled.1 ml)
    refine ⟨⟨inv.keys, rfl, rfl, ?_⟩, rfl, inv.opens, inv.keys, k, inv.renewable, inv.some⟩
    obtain ⟨p, empty, some⟩ := inv.some
    obtain ⟨a, b⟩ := Keyed.files_pass (texts := []) some empty k
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    dsimp only at a b
    simp only [Steps.evaluate_decides, Check.at_bind, Check.at_liftM, Option.bind_some, a, b, Check.at_pure, Option.isSome_some]
  obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
  obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
  obtain ⟨batch, mb, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  obtain ⟨admitted, all, mine⟩ := fair.2.2 p shown rfl
  have pass := inv.honours p (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (by rw [admittedTexts, List.map_map]; exact admitted) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only at pass mb
  rw [← mem_ruled.1 mb] at pass
  refine ⟨⟨inv.keys, pass.same, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, r⟩ mem => ?_), .nil⟩, inv⟩
  obtain ⟨at', formed⟩ := mine i r mem
  obtain ⟨allowed, v, bits⟩ := valid p _ _ r ((if_pos formed).mp (all r (List.mem_of_getElem? at'))) formed
  have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
  have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
  refine ⟨Proofs.Core.Serve.seated pass lt (seat i), Core.checkAll_reads.2 ⟨allowed, pass.same, pass.accepts i _ t v, bits ▸ ?_⟩⟩
  exact read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named i)) (pass.verdict i _ t v)

attribute [local irreducible] drawSalts withWorkFallback Served HonestProvers.startBatchProver in
theorem service_serves (made : keys ∈ (I.forSpec spec test).index.evaluate hash)
    (valid : ∀ p w g r, Valid (I.weights w) (I.safeguard g) r → I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output)
    (pass : ∀ z ∈ own, BatchesPass H z (admittedTexts I.iop.Admitted) ∧ RenewalsPass H z (admittedTexts I.iop.Admitted) ∧ ∃ p, I.iop.Admitted p [] ∧ 0 < I.iop.maxBatchSize p)
    (n k) (session : (I.batchProver Valid H bound own).Session n k) :
    ∀ view ∈ ((session.real keys).run hash).support, I.iop.DisclosedPass session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view := by
  intro view m
  have pass := pass _ session.secrets.2
  obtain ⟨⟨_, inv⟩, each⟩ := real_keeps session (Inv := Ready H session.secrets.1 hash) (Good := fun c y π => Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) c (up y) (π.1, π.2, []))
    (ready_start (f := id) pass.1 pass.2.1 pass.2.2 fun _ => id) (fun _ _ _ _ _ => ready_turn made valid) view m
  refine ⟨inv.opens, fun y strings mine m => ?_⟩
  have k := each y _ m
  unfold Served at k
  obtain _ | ⟨_, _⟩ := y; exacts [k, ⟨k.1, k.2.1, k.2.2.1⟩]

attribute [local irreducible] drawSalts withWorkFallback in
theorem published_pass (pass : ∀ z ∈ own, BatchesPass H z (admittedTexts I.iop.Admitted) ∧ RenewalsPass H z (admittedTexts I.iop.Admitted) ∧ ∃ p, I.iop.Admitted p [] ∧ 0 < I.iop.maxBatchSize p)
    {n k} (session : (I.batchProver Valid H bound own).Session n k) :
    ∀ view ∈ ((session.real keys).run hash).support, (I.iop.checkPublished (view.key.1, view.key.2.safeguardCommitment) view.key.2).evaluate hash = true := by
  intro view m
  have pass := pass _ session.secrets.2
  refine (real_keeps session (Inv := fun c _ => (I.iop.checkPublished (c.1, c.2.safeguardCommitment) c.2).evaluate hash = true) (Good := ⊤) (fun s m => ?_) (fun _ _ _ _ _ _ a _ _ => ⟨trivial, a⟩) view m).1.choose_spec
  have inv := ready_start (f := id) pass.1 pass.2.1 pass.2.2 (fun _ => id) s m
  have e : s.2.2.2.2.2 = s.1.2 := by
    obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m; rfl
  obtain ⟨p, empty, some⟩ := inv.some
  obtain ⟨a, b⟩ := Keyed.files_pass (texts := []) some empty inv.honours
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  rw [HolographicProtocol.checkPublished, evaluate_workRuled]
  refine (DeterministicAlgorithm.evaluate_bind _ _ _).trans (?_ : (Check.at _ _).isSome = _)
  dsimp only at a b
  rw [e] at a b
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, a, b]

variable (spec test) in
attribute [local irreducible] drawSalts withWorkFallback in
theorem prove_up (s y u) : ((I.batchProver Valid H bound own).prove keys s y u).run hash =
    (((I.openService spec test H bound own).prove keys s (up y) u).run hash).map fun b => ((b.1.1, b.1.2.1), b.2) := by
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := s
  obtain _ | ⟨_, _⟩ := y <;> simp only [KeyedIOP.batchProver, KeyedIOP.openService, up, Option.map_none, Option.map_some, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map]

theorem bound_up {P} {bound : ChosenProofBound} {l : List (DisclosedStep P)} {y} (k : bound.Admits l y) : bound.Admits (l.map up) (up y) := by
  obtain _ | y := y
  · refine lt_of_eq_of_lt ?_ k
    rw [List.countP_map]; exact List.countP_congr fun | none, _ => .rfl | some _, _ => .rfl
  · refine lt_of_eq_of_lt ?_ k
    simp only [List.rtakeWhile, List.length_reverse, ← List.map_reverse, List.takeWhile_map, List.length_map]
    congr 2; funext y; cases y <;> rfl

theorem closed_acts (classes : H.scoresToTry = classesOf) {k} (made : (I.forSpec spec test).index.evaluate hash = some keys) {x : (I.batchProver Valid H bound own).Secrets}
    (fair : ∀ l y u, (I.batchProver Valid H bound own).Admits x l y u → ∀ p s, up y = some (p, s) → Fair x.1 p s u) :
    Front.Acts (Z := I.batchProver Valid H bound own) (closed I.iop) (H.renewingService bound x.1) x keys k hash := by
  refine ⟨fun l => One x.1 (l.map up), own_start hash, fun l y u s t lt ok r => ?_⟩
  rw [prove_up spec test, ← PMF.map_id (RandomizedAlgorithm.run hash ((H.renewingService bound x.1).batch ..))]
  exact (one_turn classes made (bound_up ok.1) (fair l y u ok) r).map fun _ _ _ _ ⟨e, c, d, g⟩ =>
    ⟨e, _, List.length_map up ▸ c, d, rfl, (congrArg (One x.1 · _ _) List.map_append).mpr g⟩
end

theorem bits_eq (J : Judge) (p w g) {t : List Token} (two : 2 ≤ t.length) (takes : J.Takes t) :
    J.iop.bits p w g (Judges.promptOf J t) [t.getLastD 0] = if J.Bit w g t then 1 else 0 := by
  obtain ⟨D, M⟩ := Judges.exists_model J
  have d : (Judges.promptOf J t).take 10 ++ (Judges.promptOf J t).drop (10 + J.promptLength) = KL.Entry.Judge.words t := by
    rw [show (Judges.promptOf J t).drop (10 + J.promptLength) = t.dropLast from List.drop_left' (by simp [Judges.blank_length]; omega)]; rfl
  have ten : 10 ≤ (KL.Entry.Judge.words t).length := by rw [← d]; simp [Judges.promptOf]
  have V := (Judges.takes_iff J two).1 takes
  rw [Judges.promptOf_eq, ← M.terms] at V
  have e := Judges.verdict_src J M p w g (Judges.promptOf J t) [t.getLastD 0]
  dsimp only at e
  rw [e, d, if_pos (Judges.valid_prompted (Judges.sizes J).pos ten (M.prompted _ _) (by simp only [KL.Says.Judging.asked, ← M.terms] at V; exact V)), KL.Judge.joined_eq ten]
  have r : KL.Ends.request (KL.Entry.Judge.words t) [t.getLastD 0] = ⟨20, 0, 0, t.length - 1, t⟩ := by
    simp [KL.Ends.request, Nat.ofDigits, KL.Entry.Judge.words, List.replicate, -List.getLastD_eq_getLast?, Judges.last_eq two]
  rw [r, if_neg (c := KL.Ends.Request.piece _) (by norm_num [KL.Ends.Request.piece]), add_zero]
  exact if_congr ((M.objects ..).symm.trans (or_iff_right (not_not_intro takes)).symm) rfl rfl

theorem Says.valid {s J} (k : Says s J) (p w g r) (a : s.IsJudged (weightsOf J w) (safeguardOf J g) r) (formed : J.iop.WellFormed (0 :: r.prompt) r.output) :
    J.iop.Allows p (r.score :: r.prompt) ∧ J.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = J.iop.bits p w g (r.score :: r.prompt) r.output := by
  obtain ⟨t, two, takes, e⟩ := a
  rw [k.request, k.bit w g two takes] at e; subst e
  have wf := (Judges.wellFormed_class J (c := 0) (by decide) _ _).1 formed
  exact ⟨⟨nofun, k.listed, Nat.zero_le _⟩, ⟨wf, rfl⟩, (bits_eq J p w g two ((Judges.takes_iff J two).2 ((Judges.fits_iff J ..).1 wf.1.2.2))).symm⟩

theorem Says.fair {s J} (k : Says s J) {raw x H bound own z l y} {u : List ProofRequest} (a : (((J.translated raw).under x).batchProver s.IsJudged H bound own).Admits z l y u) (p shown) (e : up y = some (p, shown)) :
    Fair (P := J.iop.under x) z.1 p shown u := by
  obtain ⟨⟨p, shown⟩, rfl, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a, b, c⟩ := a.2.2 p shown rfl
  replace a : u.length ≤ J.parameters.slots := (List.length_map _).ge.trans a
  have ok r (m : r ∈ u) (f : J.iop.WellFormed (0 :: r.prompt) r.output) := (k.valid p _ _ r ((if_pos f).mp (b r m)) f).2
  refine ⟨((List.length_map _).trans List.length_zipIdx).trans_le a, fun r m => ?_, fun i r m => (c i r m).1, fun i r m => (ok r (List.mem_of_getElem? (c i r m).1) (c i r m).2).1, fun i v m => ?_⟩
  · by_cases f : J.iop.WellFormed (0 :: r.prompt) r.output
    exacts [.inl (ok r m f).1, .inr ⟨(if_neg f).mp (b r m), fun _ v => f ((Judges.scored z.1.1 _ _).2 _ v)⟩]
  · obtain ⟨⟨i, r⟩, v, ⟨⟩⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_right nofun)
    obtain ⟨at', f⟩ := c _ _ v
    refine ⟨(List.getElem?_eq_some_iff.1 at').1.trans_le a, ?_⟩
    change Option.elim _ _ _ = _
    rw [List.getElem?_map, at']; exact (ok r (List.mem_of_getElem? at') f).2.symm

open KL KL.Final FlashProve FlashProve.Compiler in
theorem tie_few (p : KL.Final.PickedJudge) : p.onceTie.asExperimentStep.QueryBound 200 := have k := p.judge.listed.2.1
  FewAlg.queryBound (few_le (Bridge.Tie.onceTie_few ((Final.Proof.chair (.inr p)).1.taken.2.1 2 (by decide)) (Bridge.tied_few k :) fun g => by have := Bridge.Tie.brief_of (Bridge.tied_once k g); cases g <;> exact this) (by decide))

theorem indexer_few (ck : Bool) (pp : SeparatedProverParameters judgeModelChecker judgeModelTranslator) : (pp.indexer ck).toRandomized.QueryBound (2 ^ 54) := by
  obtain ⟨J, a, -, e, -⟩ := reads pp.toSeparatedParameters
  obtain ⟨⟨setup, -⟩, -⟩ := plans pp a
  have each i : DB (checkJudgeSeparators pp.description pp.separators i) 200 Any := by
    obtain _ | i := i; swap; · simp only [checkJudgeSeparators, a.judge, Option.elim_some, Nat.succ_ne_zero, false_and, if_false]; trivial
    rw [a.labels]; split; swap; · trivial
    generalize a.pick _ _ = K
    refine Core.Honest.db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 ?_)
    have e : K.validateDigests.toSrc = (Judges.picked K).onceTie := by
      rw [PickedJudge.validateDigests]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := K <;> exact Picked.run_toSrc _
    rw [DeterministicAlgorithm.toSrc_toRandomized, e]; exact tie_few _
  refine (Core.Honest.index_few (by cases ck; exacts [trivial, (Core.Honest.db_allM each _).mono (by rw [e]; simp [parOf]) fun _ => id]) ?_ ?_).bound <;> rw [SeparatedParameters.translated, a.interpret]
  · have := (modest setup).start false nofun
    exact (string_length ⟨J.contents, none, false⟩ ⟨J.model, ⊤, ⊤⟩).trans_le ((Nat.le_add_left ..).trans this)
  · obtain ⟨one, two, three⟩ := light J pp.separators
    exact ⟨three, fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (one I e :), fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (two I e :)⟩

theorem renews (pp : BatchProverParameters judgeModelChecker judgeModelTranslator) {J} (a : Is pp.description J) :
    AllowsLinks J.contents.schedules (pp.proverDescription.programs 0) pp.chosen.links pp.chosen.batches :=
  let ⟨_, _, _, ⟨b, ⟨c, d⟩, e⟩, _⟩ := plans pp.toSeparatedProverParameters a
  ⟨b, ⟨pp.covered.1.1.trans c, (Nat.mul_le_mul_right _ pp.covered.1.1).trans d⟩, pp.covered.1.2.trans e⟩

theorem Says.hides {s J} (k : Says s J) (raw x test) {data : ProverDescription} {bound : ChosenProofBound} (allowed : AllowsLinks J.contents.schedules (data.programs 0) bound.links bound.batches) :
    let I := (J.translated raw).under x; ∃ S, ∀ own, ∀ y ∈ I.provers data own, ∀ N,
      HidesAfter (I.batchProver s.IsJudged y.1 bound own) S 1 (I.forSpec s test).index N fun n m k => handBound bound.links n m (min k N) := by
  intro I
  obtain ⟨S, zk⟩ := Judges.Framed.judge_front_hides_under J _ bound x allowed (Keys := I.iop.Keys) (closed I.iop)
  refine ⟨S, ?_⟩
  rintro own _ ⟨_, ⟨setup, p, same, right, rfl⟩, rfl⟩ N
  let H : HonestProvers I.iop := HonestProvers.under { setup.provers p with scoresToTry := classesOf } x
  let Z := I.batchProver s.IsJudged H bound own
  refine same% (zk setup p classesOf same Z.Secrets Z.State Z.start Z.prove Z.Admits (·.1) (I.forSpec s test).index N (fun z => right _ z.2)
    (fun z h keys n made => closed_acts (I := I) (H := H) rfl made fun _ _ _ => k.fair)
    fun z l y u a => ⟨by obtain _ | ⟨p, shown⟩ := y; exacts [rfl, (congrArg (I.iop.Admitted p) members_fst).mpr (k.fair a _ _ rfl).admitted],
      _, H, z.1, up y, rfl, rfl, rfl, by cases y <;> rfl, rfl, k.fair a⟩)

theorem _root_.Proved.judgesAreCompleteAndHide : delta% Statements.Goal.judgesAreCompleteAndHide := by
  intro Parameters index Z Specified
  let ck := false
  refine ⟨fun pp => ?_, ?_⟩
  · obtain ⟨J, a, k, -⟩ := reads pp.toSeparatedParameters
    suffices ∀ I, I = (J.translated (pp.description.raw 0)).under pp.separators → ∀ own, ∀ y ∈ I.provers pp.proverDescription own, y.1.DrawWithoutQueries ∧
        (I.batchProver pp.onTensors.IsJudged y.1 pp.chosen own).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index.evaluate hash, ∀ n k (session : (I.batchProver pp.onTensors.IsJudged y.1 pp.chosen own).Session n k),
          ∀ view ∈ ((session.real keys).run hash).support, I.iop.DisclosedPass session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view ∧
            (I.iop.checkPublished (view.key.1, view.key.2.safeguardCommitment) view.key.2).evaluate hash = true by
      rintro H own ⟨_, m⟩
      have k := this _ (congrArg (·.under pp.separators) a.interpret) own _ m
      exact ⟨k.1, indexer_few ck _, k.2⟩
    rintro _ rfl own _ ⟨_, ⟨setup, p, same, right, rfl⟩, rfl⟩
    have c := cheap_under setup pp.separators p
    have linked : KL.Klv.honestLinks J.contents.schedules setup.description := same ▸ (renews pp a).1
    refine ⟨⟨c.tape, c.linkTape, c.batchTape⟩, Hold.service_bound (I := (J.translated (pp.description.raw 0)).under pp.separators) c linked, fun h keys made _ _ session view m => ?_⟩
    have pass z m := (Judges.Framed.judge_pass_under J pp.separators setup p (setup.provers p).scoresToTry z (right z m)).imp_right (And.imp_left (· linked))
    exact ⟨service_serves made k.valid pass _ _ session view m, published_pass pass session view m⟩
  have each (pp : Parameters) : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ N,
      HidesAfter (pp.translated.batchProver pp.onTensors.IsJudged y.1 pp.chosen own) S 1 (pp.translated.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index N
        fun n m k => handBound pp.chosen.links n m (min k N) := by
    obtain ⟨J, a, k, -⟩ := reads pp.toSeparatedParameters
    refine ⟨(renews pp a).2.1.1, ?_⟩
    rw [show pp.translated = _ from congrArg (·.under pp.separators) a.interpret]
    exact k.hides _ _ _ (renews pp a)
  choose few S each using each
  refine ⟨S, fun ι pp H own specified => ?_⟩
  intro Hides
  have all (links N ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : handBound links (2 ^ 64) (2 ^ 54) N + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides N ε := by
    refine picked 1 (ε := fun n m _ => handBound links n m N) (fun i => indexer_few ck _) (fun i => ?_) fun n m _ => ?_
    · obtain ⟨_, m⟩ := specified i
      exact fun n u k session keys Q a b => (each (pp i) _ _ m N n u k session keys Q a b).mono (add_le_add (handBound_mono (le i) le_rfl le_rfl (min_le_right ..)) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (handBound_mono le_rfl (by omega) (by omega) le_rfl) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ (fun i => few _) (handBound_links t), fun none => all 0 _ _ (fun i => (none i).le) handBound_copy⟩

end Proofs.Extra.Judged
