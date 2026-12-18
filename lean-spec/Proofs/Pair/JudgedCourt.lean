-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployRuns
import Proofs.Extra.JudgeServes
import Proofs.Extra.LiftCourt
import Proofs.Pair.Both

open scoped Proofs.Conditions

/-! A service and a judge, each under any separators, are simulated together. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Core.At Proofs.Core.Shared Proofs.Joint Proofs.Front Proofs.Prover Proofs.Sites Proofs.Steps Proofs.Extra.Deploy Proofs.Extra.Lift.Deployed Proofs.Pair.Steps Proofs.Blind.Kernel
attribute [local irreducible] drawSalts withWorkFallback drawShared

abbrev Member := BatchProverParameters flashProveChecker flashProveTranslator
attribute [local irreducible] checkShared in
abbrev one (pp : Member) (passes : checkShared [(pp.description, pp.proverDescription, pp.chosen.links)]) : Shared' := ⟨0, fun _ => pp, passes, fun _ => rfl⟩
abbrev noSearch : Statements.Searches := ⟨0, rfl⟩
def seat (g : Bool) : Fin 4 := if g then 3 else 2
def courtBound (q : ℕ) : ℝ≥0∞ := if q ≤ 2 ^ 66 then courtError 1 1 (2 ^ 22) + 5 * (2 ^ 22 : ℕ) / 2 ^ 160 else 1

theorem at_one {h β} : ∀ {n} {α : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (α i)) (i) (F : α i → PMF β), (((inOrder f).run h).bind fun u => F (u i)) = ((f i).run h).bind F
  | n + 1, _, f, i, F => by
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
    cases i using Fin.cases; exacts [congrArg _ (funext fun x => PMF.bind_const _ (F x)), (congrArg _ (funext fun _ => at_one (fun i => f i.succ) _ F)).trans (PMF.bind_const ..)]
theorem joins_judge {J : Judge} (setup : JudgeProverSetup J) (p x) : Joins ((setup.provers p).under x) fun ρ ρ' b => if b then ρ' b else ρ b := by
  refine ⟨fun h => ?_, fun _ _ _ => by simp [HonestProvers.under, JudgeProverSetup.provers]⟩
  have (x y : PMF RandomTape) : let z := x.bind fun a => y.bind fun b => PMF.pure fun g : Bool => if g then b else a
      (z.bind fun ρ => z.map fun ρ' b => if b then ρ' b else ρ b) = z := by
    simp +contextual only [PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, if_true, Bool.false_eq_true, if_false, PMF.bind_const]
  simp only [HonestProvers.under, JudgeProverSetup.provers, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  exact this ..

theorem apart_of {n S} {I : Installation n} (m : More I.publicPart S) (y : I.Secrets) [Unique (Fin (partsOf m).batchProvers)] [Unique (Fin (partsOf m).judges)]
    (differ : ∀ i g j g', (I.server i).commitmentOf g = (I.server j).commitmentOf g' → i = j ∧ g = g')
    (one : ∀ i, (I.provers y 0 (.inl i)).sampleTape = twoTapes (I.offline (.inl i)) ∧ ∀ g, (formats I (.inl i) g).symbols ≤ 2 ^ 35)
    (two : ∀ j, (I.provers y 0 (.inr j)).sampleTape = twoTapes (I.offline (.inr j)) ∧ ∀ g, (formats I (.inr j) g).symbols ≤ 2 ^ 35) : Apart (proversOf m y 0) (secretsOf m y ()) := by
  intro h β F
  have cells i g : (I.offline i g).cells ≤ I.cells := Finset.le_sup (f := fun o : I.Server × Bool => (I.offline o.1 o.2).cells) (Finset.mem_univ (i, g))
  let A i u := (I.provers y 0 (.inl i)).startBatchProver (y.own _) (withShared (I.offline (.inl i)) (formats I (.inl i)) u)
  let B j u := (I.provers y 0 (.inr j)).startBatchProver (y.own _) (withShared (I.offline (.inr j)) (formats I (.inr j)) u)
  have first := JointJudge.inOrder_own h (drawShared I.cells) (fun i => (I.server (.inl i)).commitmentOf) A (fun i => (I.provers y 0 (.inl i)).startBatchProver (y.own _))
    (fun s u => ((inOrder fun j => B j (s ∘ (I.server (.inr j)).commitmentOf)).run h).bind fun v => F (u default) (v default)) (fun _ _ _ _ e => (differ _ _ _ _ e).imp_left Sum.inl.inj)
    (fun i => start_law (H := I.provers y 0 (.inl i)) _ _ (by rw [(one i).1]; exact JointJudge.withShared_law (cells (.inl i)) (one i).2 h))
    fun s i g u => congrArg (fun (t : ∀ _, Bool → _) (w : ∀ i, _ × (I.provers y 0 (.inl i)).Memory) => ((inOrder fun j => B j (t j)).run h).bind fun v => F (w default) (v default))
      (funext₂ fun j g' => Function.update_of_ne (fun e => Sum.inr_ne_inl (differ (.inr j) g' (.inl i) g e).1) ..)
  have second (u) := JointJudge.inOrder_own h (drawShared I.cells) (fun j => (I.server (.inr j)).commitmentOf) B (fun j => (I.provers y 0 (.inr j)).startBatchProver (y.own _))
    (fun _ v => F u (v default)) (fun _ _ _ _ e => (differ _ _ _ _ e).imp_left Sum.inr.inj)
    (fun j => start_law (H := I.provers y 0 (.inr j)) _ _ (by rw [(two j).1]; exact JointJudge.withShared_law (cells (.inr j)) (two j).2 h)) fun _ _ _ _ => rfl
  simp only [Extra.Lift.Deployed.started, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
  refine first.trans ((PMF.bind_comm ..).trans ?_)
  refine (congrArg _ (funext fun u : ∀ i, _ × (I.provers y 0 (.inl i)).Memory => ((second (u default)).trans (PMF.bind_const ..)).trans (at_one (fun j => (I.provers y 0 (.inr j)).startBatchProver (y.own _)) default (F (u default))))).trans ?_
  exact at_one (fun i => (I.provers y 0 (.inl i)).startBatchProver (y.own _)) default fun u => (((I.provers y 0 (.inr default)).startBatchProver (y.own _)).run h).bind (F u)

def simAt {n S} {K : PublicInstallation n} (m : More K S) (d : Option (StandFor K S)) : StatefulSimulator (Keys (partsOf m)) (Published (partsOf m)) (Σ i, DisclosedStep ((partsOf m).iop i)) StepAnswer :=
  d.elim ⟨Unit, fun _ => pure ((fun _ => (default, .empty), fun _ => (default, .empty, []), fun _ => (default, .empty, [])), ()), fun _ _ => .none, fun _ _ => pure ((.empty, []), ())⟩ ((front (see m)).simulator (Keys (partsOf m)))
attribute [local irreducible] Stand.Backs Under in
theorem eager_hides {n S} {I : Installation n} {m : More I.publicPart S} {y : I.Secrets} {M Fits} (fit : Fitted m y M () Fits) (classes : y.coServices.scoresToTry = fun _ => classesOf) {d}
    (near : Backed I d (2 ^ 68) (courtError 1 1) 5) : HidesAfter (eager (proversOf m y 0) {secretsOf m y ()} Fits) (simAt m (some d)) 5 (partsOf m).index (2 ^ 22) fun n u _ => courtBound (n + u) := by
  intro n u j session keys Q short made
  unfold courtBound; dsimp only; split; swap; · exact Under.one le_self_add
  let t : StepCount := ⟨2 ^ 22, le_rfl, by norm_num⟩
  have := min_le_right j (2 ^ 22)
  exact (classed_under fit classes (near t 0 y M Q (n + min j (2 ^ 22)) (by omega)) this made session session.secrets.2).mono
    (le_of_eq_of_le (add_right_comm ..) (add_le_add (add_le_add le_rfl (opened_le t (by omega) this)) le_rfl))

section
variable {pp : Member} {passes} {V} (k : Facts (one pp passes) fun _ => V) (tables : Tables V) (alone : List Token × List Token → V.iop.BatchLayout) {J : Judge} (x : DomainSeparators) {bound : ChosenProofBound}
  (setup : JudgeProverSetup J) (allowed : AllowsLinks J.contents.schedules setup.description bound.links bound.batches) (place : J.iop.BatchLayout)
abbrev install : Installation 4 :=
  { coServices := coOf k (fun _ => tables) fun _ => alone, labelling _ := pp.separators
    ties := { masters := 0, count := 0, masterOf := (·.elim0), setupOf := (·.elim0), tie := (·.elim0), labels := (·.elim0), maker := (·.elim0), makes := (·.elim0) }
    judges := 1, judge _ := ⟨J, place, bound, fun _ => setup, allowed, fun _ => rfl⟩, judgeLabelling _ := x, number := Fin.castAddEmb 2, judgeNumber _ := seat }
theorem seats_differ (i g j g') (e : ((install k tables alone x setup allowed place).server i).commitmentOf g = ((install k tables alone x setup allowed place).server j).commitmentOf g') : i = j ∧ g = g' := by
  revert e; obtain i | i := i <;> obtain j | j := j <;> cases Fin.fin_one_eq_zero i <;> cases Fin.fin_one_eq_zero j <;> cases g <;> cases g' <;> first | exact fun _ => ⟨rfl, rfl⟩ | exact fun e => nomatch congrArg Fin.val e
theorem consistent : (install k tables alone x setup allowed place).Consistent := by
  refine ⟨(·.elim0), (·.elim0), fun n => ?_, fun i g j g' e => ?_⟩
  · fin_cases n; exacts [⟨.inl (0 : Fin 1), false, rfl⟩, ⟨.inl (0 : Fin 1), true, rfl⟩, ⟨.inr (0 : Fin 1), false, rfl⟩, ⟨.inr (0 : Fin 1), true, rfl⟩]
  · obtain ⟨rfl, rfl⟩ := seats_differ k tables alone x setup allowed place i g j g' e; rfl
theorem suffice {ι κ n n'} [Fintype ι] [Fintype κ] (a : ι) (b : κ) (u : ∀ i, i = a) (v : ∀ j, j = b) {T X B} {C : ι → Bool → Fin n} {T' X' B'} {C' : κ → Bool → Fin n'} (k : WordsSuffice T X B C) (e : T' b = T a ∧ X' b = X a ∧ B' b = B a) : WordsSuffice T' X' B' C' := by
  let _ : Unique ι := ⟨⟨a⟩, u⟩; let _ : Unique κ := ⟨⟨b⟩, v⟩
  simp only [WordsSuffice, Finset.sum_filter, Fintype.sum_unique, Unique.forall_iff, if_true] at k ⊢
  change T' default = T default ∧ X' default = X default ∧ B' default = B default at e
  rw [e.1, e.2.1, e.2.2]; exact k
theorem courtly : Courtly (install k tables alone x setup allowed place) := by
  refine ⟨consistent .., ⟨(Finset.card_le_univ _).trans (show Fintype.card (Fin 1 ⊕ Fin 1) ≤ 16 by simp), suffice (0 : Fin 1) ⟨.inl (0 : Fin 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩ Fin.fin_one_eq_zero ?_
    (Shared.fit k (fun _ => tables) fun _ => alone) ⟨rfl, rfl, rfl⟩, ⟨Nat.zero_le _, (·.elim0), (·.elim0)⟩, fun i => ?_⟩, (by norm_num : 1 ≤ 16), fun i j g e => (seats_differ k tables alone x setup allowed place i g (.inr j) g e).1⟩
  · rintro ⟨i | j, m⟩; exacts [by cases Fin.fin_one_eq_zero i; rfl, nomatch (Finset.mem_filter.1 m).2]
  · exact ⟨_, le_rfl, 0, by omega, Nat.mul_le_mul_left _ (k.renews i).2.2, (Finset.sum_eq_zero fun e _ => e.elim0).trans_le (Nat.zero_le _), (·.elim0)⟩
variable {tables setup} in
abbrev secrets {w v} (a : tables.AreWitnesses (plans (one pp passes) (fun _ => V) 0) w) (b : setup.HaveWitnesses v) : (install k tables alone x setup allowed place).Secrets :=
  ⟨Shared.secretsOf k (fun _ => tables) (fun _ => alone) (y := fun _ => w) (fun _ => ⟨a, rfl⟩) fun _ => classesOf, ⟨(·.elim0), (·.elim0), (·.elim0), (·.elim0)⟩, fun _ => v,
    fun _ i j g e => by obtain ⟨rfl, -⟩ := seats_differ k tables alone x setup allowed place i g j g e; rfl, fun _ _ => b⟩
abbrev more (s : SpecOnTensors) (raw : RawVerifierDescription) : More (install k tables alone x setup allowed place).publicPart noSearch where
  face | .inl _ => .of (interp pp.description V pp.separators) | .inr _ => .of ((J.translated raw).under x)
  valid | .inl _ => pp.onTensors.IsValid | .inr _ => s.IsJudged
  marks _ _ := false
instance {s raw} : Unique (Fin (partsOf (more k tables alone x setup allowed place s raw)).batchProvers) := Fin.instUnique
instance {s raw} : Unique (Fin (partsOf (more k tables alone x setup allowed place s raw)).judges) := Fin.instUnique

variable {tables setup} {w v} (a : tables.AreWitnesses (plans (one pp passes) (fun _ => V) 0) w) (b : setup.HaveWitnesses v) {s : SpecOnTensors} (raw : RawVerifierDescription)
theorem fitted (tie : Extra.Judged.Says s J) : Fitted (more k tables alone x setup allowed place s raw) (secrets k alone x allowed place a b) (·.elim0) () ⊤ := by
  refine ⟨?_, fun i p u e _ => by
    change V.iop.Admitted p (List.map _ (List.map _ u)); rw [List.map_map]; exact e, (·.elim0), (·.elim0), rfl⟩
  rintro (i | j) p r ok formed
  · have := ((k.tells 0).valid p w.1 w.2 r).1 ⟨ok, formed⟩
    exact ⟨this.1, this.2.1, this.2.2, (k.tells 0).lt r (((k.tells 0).lists p r).1 this.1)⟩
  · have := tie.valid p v.1 v.2 r ok formed
    exact ⟨this.1, this.2.1, this.2.2, by rw [show r.score = 20 from this.2.1.2]; decide⟩
theorem apart : let m := more k tables alone x setup allowed place s raw; let y := secrets k alone x allowed place a b; Apart (proversOf m y 0) (secretsOf m y ()) :=
  apart_of _ _ (seats_differ k tables alone x setup allowed place) (fun _ => ⟨rfl, Sites.symbols_le V⟩) fun _ => ⟨rfl, JointJudge.symbols_le J⟩
attribute [local irreducible] HidesAfter Backed in
theorem install_hides (tie : Extra.Judged.Says s J) (none : pp.chosen.links = 0) {own own' N} (few : N ≤ pp.chosen.batches ∧ N ≤ bound.batches) (right : ∀ w ∈ own, tables.AreWitnesses (plans (one pp passes) (fun _ => V) 0) w)
    (right' : ∀ v ∈ own', setup.HaveWitnesses v) {D : ∀ K : PublicInstallation 4, Option (StandFor K noSearch)} (backed : ∀ I : Installation 4, Courtly I → I.publicPart.HasQuietSecrets → Nonempty noSearch.Secrets →
      ∃ d ∈ D I.publicPart, Backed I d (2 ^ 68) (courtError I.coServices.copies I.judges) 5) {join} : let m := more k tables alone x setup allowed place s raw; let H := proversOf m (secrets k alone x allowed place a b) 0
    Joins (H.provers (.inl default)) join → HidesAfter (pair H join own (fun ρ ρ' b => if b then ρ' b else ρ b) own' N) (Macro.simulator (fun _ : Unit => layer (partsOf m)) (fun _ => simAt m (D _)) fun keys => ⟨(), spread keys⟩) 5
      (pairIndex (partsOf m)) (2 ^ 22) fun n u _ => courtBound (n + u) := by
  intro m H joins
  obtain ⟨d, (e : D _ = _), near⟩ := backed _ (courtly k tables alone x setup allowed place) ⟨_, secrets k alone x allowed place a b, rfl, Shared.quiet k _ _ _⟩ ⟨(·.elim0)⟩
  rw [show (install k tables alone x setup allowed place).coServices.copies = 1 from (Fin.sum_univ_one fun _ => pp.chosen.links + 1).trans (congrArg (· + 1) none)] at near
  rw [e]
  refine pair_hides (Fits := ⊤) (ε := fun n u => courtBound (n + u)) joins (joins_judge setup place x) (fun _ _ => nofun) (fun | .inl _ => few.1 | .inr _ => few.2) (Extra.Deploy.index_eq _) fun z => ?_
  have a' := right _ z.1.2; have b' := right' _ z.2.2
  have one := apart k alone x allowed place a' b' (s := s) raw
  have two := eager_hides (fitted k alone x allowed place a' b' raw tie) rfl near
  exact ⟨secretsOf m (secrets k alone x allowed place a' b') (), ⟨rfl, rfl⟩, byKernel% one, byKernel% two⟩
end

attribute [local irreducible] Stand.Backs Under HidesAfter in
set_option maxHeartbeats 2000000 in
/-- **One simulator for a service and a judge.** -/
theorem court_hides (pp : Member) (passes : checkShared [(pp.description, pp.proverDescription, pp.chosen.links)]) (none : pp.chosen.links = 0) {s J} (tie : Extra.Judged.Says s J) {raw I₀} (is : I₀ = J.translated raw) (x) {data : ProverDescription} {bound : ChosenProofBound}
    (allowed : AllowsLinks J.contents.schedules (data.programs 0) bound.links bound.batches) {N} (few : N ≤ pp.chosen.batches ∧ N ≤ bound.batches) : let I := pp.translated; let I' := I₀.under x
    ∃ S, ∀ own, ∀ y ∈ I.provers pp.proverDescription own, ∀ own', ∀ y' ∈ I'.provers data own',
      HidesAfter (both (lone I pp.onTensors.IsValid y.1 y.2 own).stateful (lone I' s.IsJudged y'.1 y'.2 own').stateful () () N) S 5 (bothIndex (loneIndex I pp.onTensors.IsValid) (loneIndex I' s.IsJudged)) (2 ^ 22)
        fun n m _ => courtBound (n + m) := by
  subst is
  obtain ⟨U, k⟩ := facts (one pp passes)
  replace k : Facts (one pp passes) fun _ => U 0 := (funext fun i => congrArg U (Fin.fin_one_eq_zero i) : U = fun _ => U 0) ▸ k
  generalize U 0 = V at k
  intro I I'
  rw [show I = _ from (k.chose 0).interpret _]
  by_cases some : ∃ own, ∃ y ∈ (interp pp.description V pp.separators).provers pp.proverDescription own, ∃ own', ∃ y', y' ∈ I'.provers data own'; swap
  · exact ⟨⟨Unit, fun _ => pure ((default : Shown × Shown), ()), fun _ _ => .none, fun _ _ => pure (⟨[], [], [], [], []⟩, ())⟩, fun own y a own' y' b => absurd ⟨own, y, a, own', y', b⟩ some⟩
  obtain ⟨_, _, ⟨all₀, -⟩, _, _, _, ⟨⟨_, accepted, a₀, b₀, c₀⟩, p₀, ⟨⟩, -⟩, -⟩ := some
  obtain ⟨D, backed⟩ := court_backed (n := 4) (S := noSearch) (Nat.zero_le _)
  let m₀ := more k all₀.tables all₀.alone x ⟨_, accepted, a₀, b₀, c₀⟩ allowed p₀ s raw
  refine ⟨byKernel% (Macro.simulator (fun _ : Unit => layer (partsOf m₀)) (fun _ => simAt m₀ (D _)) fun keys => ⟨(), spread keys⟩), ?_⟩
  rintro own _ ⟨all, same, rfl⟩ own' _ ⟨_, ⟨⟨_, _, a, b, c⟩, p, ⟨⟩, right, rfl⟩, rfl⟩
  obtain ⟨_, passes', tables, witnesses, alone, room, layouts, levels⟩ := all
  obtain rfl := funext same
  unfold HidesAfter
  intro n u j session
  have joins := Honest.joins_labelled (⟨_, passes', tables, witnesses, alone, room, layouts, classesOf⟩ : ProverSetup V own) pp.separators
  have main := install_hides k alone x (setup := ⟨_, accepted, a, b, c⟩) allowed p (witnesses _ session.secrets.1.2) (right _ session.secrets.2.2) raw tie none few witnesses right backed (join := fun ρ ρ' b => if b then ρ' b else ρ b) (byKernel% joins)
  unfold HidesAfter at main
  exact byKernel% (main n u j (byKernel% session))

end Proofs.Pair
