-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Behind
import Proofs.Joint.Switch

/-! Services of the page that run together are the implementation's nodes that run together. Nothing here depends on files. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Sites
open Statements Proofs.Prover Proofs.Joint
open Proofs.Masters (TurnWrapper)
open FlashProve.Compiler (Star.Node Star.nodes Kits.outset Kits.together endRule)
open VerifiableInference (RandomizedOracleAlgorithm)

theorem inOrder_coupled {h h' : Hash} : ∀ {n} {α β : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (α i)}
    {f' : ∀ i, RandomizedOracleAlgorithm (β i)} {R : ∀ i, α i → β i → Prop}, (∀ i, Coupled (R i) ((f i).run h) ((f' i).run h')) →
    Coupled (fun a b => ∀ i, R i (a i) (b i)) ((inOrder f).run h) ((RandomizedOracleAlgorithm.each f').run h')
  | 0, _, _, _, _, _, _ => Coupled.pure fun i => i.elim0
  | n + 1, _, _, f, f', R, k => by
    simp only [inOrder, RandomizedOracleAlgorithm.each, RandomizedAlgorithm.run_bind, run_bind']
    exact (k 0).bind fun _ _ _ _ a => (inOrder_coupled fun i => k i.succ).bind fun _ _ _ _ b => Coupled.pure (Fin.cases a b)

section one
variable {P : HolographicProtocol} (H : HonestProvers P) (budget : ChosenProofBound) (secrets : P.Secrets) (admits : P.BatchLayout → List ClientRequest → Prop)
  (A : Star.Node ℕ) {M : Type} (μ : P.BatchLayout → M) (Good : P.BatchLayout → Texts → Prop) (x : A.Secrets)

abbrev turnsBy : Turns (Option P.BatchLayout) (Option M) := ⟨Option.map μ, Option.map P.maxBatchSize⟩

/-- What a node adds to its files, as programs and at each hash function. -/
structure Adder (X : Adds (Option A.T.Mode) (List SrcFiles) (Option M) (List SrcFiles)) where
  add : Hash → Commitment → SrcFiles → Keyed.Adding P A.T.Mode
  more : Keyed.More
  noted : ∀ h c f, (add h c f).setup = (more c f).evaluate h
  shows : ∀ l k, X.shows l k = l
  now : ∀ h c l setup, nowOf (turnsBy μ) h X ((X.start c l).evaluate (ruledHash h)) setup =
    let a := add (ruledHash h) c (firstFiles l); ⟨setup, Option.map a.mode, addedTurn a⟩

variable {A μ} {X : Adds (Option A.T.Mode) (List SrcFiles) (Option M) (List SrcFiles)} (D : Adder A μ X) (told : VerifiableInference.Batch (Option M) → Told)

/-- What the comparison needs beside the draws. -/
structure Stands : Prop where
  same : A.budget = srcBudget budget
  slot : ∀ mode (t : A.Tape mode) i, A.honest.slot t i = i
  masked : Masked H secrets
  widest : Widest P secrets.1
  suits : ∀ h c f p requests, admits p requests → let m := (D.add h c f).mode p
    Suits H secrets Good (A.honest.relation x m) (A.protocol m).slots p requests
  leak : ∃ relation reports, (fun b => PMF.pure (told b)) = VerifiableInference.leakWithLinks (tellsOf relation reports) ∧
    ∀ p requests, admits p requests → (∀ text ∈ H.scored secrets.1 requests, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2) ∧
      reports (μ p) (classed H secrets.1 requests) = (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests))

/-- With these first draws, the page's provers write the node's files with what is added, also after renewals. -/
def Matched (h : Hash) (a : H.Tape × Salts) (r : A.T.Randomness) : Prop :=
  let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h); ∃ l, let added := D.add (ruledHash h) first.1.commitment l
  Keyed.ServingBy (T := A.T) H secrets Good x added A.honest.toStrategies h a.1 none first r l ∧
    Keyed.Renewing (T := A.T) H secrets Good x added A.honest.toStrategies A.later h a.1 a.2 r

/-- The first proofs and keys that the page publishes for these files. -/
abbrev Adder.setups (h : Hash) (c : Commitment) (l : List SrcFiles) : Setups := (D.more c (firstFiles l)).evaluate (ruledHash h)

structure Begun (h : Hash) (a : Commitment × ProofStrings × List Turn × H.State) (b : Commitment × List SrcFiles × (A.service x).State) : Prop where
  commitment : a.1 = b.1
  published : a.2.1 = pageFiles (D.setups h b.1 b.2.1) (firstFiles b.2.1)
  guard : b.2.1.map (·.safeguardCommitment) = [a.2.1.safeguardCommitment]
  rel : RelatedLinks (T := A.T) H secrets (D.add (ruledHash h) b.1 (firstFiles b.2.1)) Good x A.honest.toStrategies A.later h (D.setups h b.1 b.2.1) [] a.2.2 b.2.2

variable (A)
def started (h : Hash) (a : H.Tape × Salts) : Commitment × ProofStrings × List Turn × H.State :=
  ((startState H secrets h a).releases.1.commitment, (startState H secrets h a).published, [], startState H secrets h a)

def srcStarted (h : Hash) (r : A.T.Randomness) : Commitment × List SrcFiles × (A.service x).State :=
  let y := (A.honest.release A.honest.first x r).evaluate h; (y.1, y.2, [], none, r, [])

theorem run_startWith (f h) : (H.startWith secrets f).run h = (salted H.sampleTape 32 h).map fun a => started H secrets h (f a) := by
  simp only [HonestProvers.startWith, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  exact salted_bind ..

theorem run_renewing_start (h) : (H.renewingService budget secrets).start.run h = (salted H.sampleTape 32 h).map (started H secrets h) := by
  have a : (H.renewingService budget secrets).start.run h =
      ((H.service secrets).start.run h).map fun a => (a.1, a.2.1, [], a.2.2) := RandomizedAlgorithm.run_bind ..
  erw [a, run_start, PMF.map_comp]; rfl

theorem run_outset (write h) : (Kits.outset A x write).run h = (A.honest.sample.run h).map fun r => srcStarted A x h (write r) := by
  simp only [Kits.outset, run_bind', Src.run_step, PMF.pure_bind, run_done]; rfl

variable {H budget secrets admits A Good x D told}

theorem Matched.begun {h a r} (k : Matched H secrets Good x D h a r) :
    Begun H secrets Good x D h (started H secrets h a) (srcStarted A x (ruledHash h) r) := by
  obtain ⟨l, k, k'⟩ := k
  have e : (A.honest.release A.honest.first x r).evaluate (ruledHash h) = _ := k.release _
  have shown := k.shows none rfl nofun
  have rel := related_start (Report := ℕ) k
  simp only [srcStarted, e]
  rw [D.noted] at shown rel
  exact ⟨rfl, shown, congrArg (fun f : ProofStrings => [f.safeguardCommitment]) shown.symm, rfl, rfl, k', rel⟩

/-- The starts are coupled, and whatever else `X` says of the overwritten draws is kept. -/
theorem startWith_coupled {h f write} {X : H.Tape × Salts → A.T.Randomness → Prop}
    (k : Coupled (fun a r => X (f a) (write r)) (salted H.sampleTape 32 h) (A.honest.sample.run (ruledHash h))) :
    Coupled (fun a b => ∃ d r, X d r ∧ a = started H secrets h d ∧ b = srcStarted A x (ruledHash h) r)
      ((H.startWith secrets f).run h) ((Kits.outset A x write).run (ruledHash h)) := by
  rw [run_startWith, run_outset]
  exact k.map fun _ _ _ _ k => ⟨_, _, k, rfl, rfl⟩

variable (S : Stands H budget secrets admits Good x D told)
include S

theorem Stands.sims {h a b} (k : Begun H secrets Good x D h a b) :
    Sims (fun _ => H.score secrets.1) (A := ProofStrings) (B := List SrcFiles) (H.renewingService budget secrets) (A.service x)
      (fun m l => m.elim (l = []) (admits · l)) h (Option.map P.maxBatchSize)
      (nowOf (turnsBy μ) h X ((X.start b.1 b.2.1).evaluate (ruledHash h)) fun _ => D.setups h b.1 b.2.1) a.2.2 b.2.2 := by
  rw [D.now]
  let added := D.add (ruledHash h) b.1 (firstFiles b.2.1)
  refine ⟨fun log => RelatedLinks (T := A.T) H secrets added Good x A.honest.toStrategies A.later h (D.setups h b.1 b.2.1) (log.map (·.2)),
    ⟨fun log a b m l r ok => ?_, fun before m z after a b r => ?_⟩, k.rel⟩
  · have := RelatedLinks.batch (T := A.T) (honest := A.honest) budget S.slot S.masked (move := m) (requests := l) r
      (by rintro p rfl; exact S.suits _ _ _ p l ok) (classed H secrets.1 l) fun _ => texts_classed ..
    rw [← S.same] at this
    simp only [List.map_append]
    cases m <;> exact this
  · obtain ⟨e, u, v⟩ := RelatedLinks.bitCheck (T := A.T) (honest := A.honest) budget r before.length
    rw [← S.same] at v
    refine ⟨e, u.trans ?_, v⟩
    simp only [List.map_append, List.map_cons, ← List.length_map (f := (·.2)) («as» := before), at_length, Option.bind_some, Option.map_map]; rfl

theorem Stands.tells {fits : M → _ → Prop} (fit : ∀ p l, admits p l → fits (μ p) (classed H secrets.1 l)) (b : Batch (Option P.BatchLayout))
    (ok : b.mode.elim (b.members.map (·.1) = []) (admits · (b.members.map (·.1)))) :
    Tells (turnsBy μ) (fun _ => H.score secrets.1) (fun m l => m.elim (l = []) (fits · l)) told (H.renewingLeak secrets) b := by
  obtain ⟨relation, reports, leak, right⟩ := S.leak
  have one {y z : Told} (e : PMF.pure y = PMF.pure z) : y = z := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  obtain ⟨_ | p, members⟩ := b
  · obtain rfl : members = [] := List.map_eq_nil_iff.1 ok
    exact ⟨rfl, _, rfl, rfl, one (congrFun leak _)⟩
  refine ⟨fit _ _ ok, _, rfl, ?_, one ((congrFun leak _).trans ?_)⟩
  · exact (told_fst H secrets.1 ⟨p, members⟩).symm
  · erw [show members.map (fun r => (withScore (H.score secrets.1) r.1, r.2)) = ((scoring H secrets.1).batch ⟨μ p, srcMembers members⟩).members from by simp only [VerifiableInference.Labels.batch, srcMembers, List.map_map]; rfl]
    show (tellsOf _ _ ((scoring H secrets.1).batch ⟨μ p, srcMembers members⟩)).map _ = _
    erw [tells_eq H secrets.1 S.widest ⟨p, members⟩ (μ p) (right _ _ ok).1, (right _ _ ok).2, PMF.pure_map]; rfl
end one

variable {n : ℕ} {P : Fin n → HolographicProtocol} {H : ∀ i, HonestProvers (P i)} {budget : Fin n → ChosenProofBound} {secrets : ∀ i, (P i).Secrets}
  {admits : ∀ i, (P i).BatchLayout → List ClientRequest → Prop} {A : Fin n → Star.Node ℕ} {M : Fin n → Type} {μ : ∀ i, (P i).BatchLayout → M i}
  {Good : ∀ i, (P i).BatchLayout → Texts → Prop} {x : ∀ i, (A i).Secrets} 
  (X : ∀ i, Adds (Option (A i).T.Mode) (List SrcFiles) (Option (M i)) (List SrcFiles)) (D : ∀ i, Adder (A i) (μ i) (X i)) {told : ∀ i, VerifiableInference.Batch (Option (M i)) → Told}

variable (μ) in
abbrev turnsAll : Turns (jointInterface P).Mode (Σ i, Option (M i)) := .all (fun i => turnsBy (μ i)) Sigma.mk

abbrev addsAll : Adds (Σ i, Option (A i).T.Mode) (Fin n → Commitment × List SrcFiles) (Σ i, Option (M i)) (Fin n → Commitment × List SrcFiles) :=
  VerifiableInference.Recast.all (I := FlashProve.Compiler.Ride.Linked Unit ℕ) X newPart

def readOwn (s : Setups) (p : Commitment × List SrcFiles) : Commitment × ProofStrings := (p.1, pageFiles s (firstFiles p.2))

/-- The first proofs and keys of all servers. -/
def notes {n} (more : Fin n → Keyed.More) (p : Fin n → Commitment × List SrcFiles) : VerifiableInference.DeterministicOracleAlgorithm (Fin n → Setups) :=
  .each fun i => more i (p i).1 (firstFiles (p i).2)

theorem notes_eq {n} (more : Fin n → Keyed.More) (p h) : (notes more p).evaluate h = fun i => (more i (p i).1 (firstFiles (p i).2)).evaluate h :=
  VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..

theorem notes_few {n a} {more : Fin n → Keyed.More} (few : ∀ i c f, (more i c f).asExperimentStep.QueryBound a) (p) : (notes more p).asExperimentStep.QueryBound (n * a) :=
  VerifiableInference.DeterministicOracleAlgorithm.each_asks fun _ => few _ _ _

abbrev notedAll (more : Fin n → Keyed.More) := noting (addsAll X) fun _ => notes more

variable (P) in
def readSites (p : (Fin n → Commitment × List SrcFiles) × (Fin n → Setups)) : (jointInterface P).Published × ((jointInterface P).Mode → Setups) :=
  (fun i => readOwn (p.2 i) (p.1 i), fun m => p.2 m.1)

variable {X} in
include D in
theorem showsAll (p k) : (addsAll X).shows p k = p := funext fun i => Prod.ext rfl ((D i).shows ..)

theorem nowAll (h c p) (u : Fin n → Setups) : nowOf (turnsAll μ) h (addsAll X) (((addsAll X).start c p).evaluate (ruledHash h)) (fun m => u m.1) =
    .all (fun i => nowOf (turnsBy (μ i)) h (X i) (((X i).start (p i).1 (p i).2).evaluate (ruledHash h)) fun _ => u i) Sigma.mk := by
  erw [VerifiableInference.DeterministicOracleAlgorithm.evaluate_each]; rfl

variable {X D} (S : ∀ i, Stands (H i) (budget i) (secrets i) (admits i) (Good i) (x i) (D i) (told i))
  {α N : Type} {draw : RandomizedAlgorithm α} {draw' : RandomizedOracleAlgorithm N}
  {start : α → ∀ i, RandomizedAlgorithm (Commitment × ProofStrings × ((H i).renewingService (budget i) (secrets i)).State)}
  {outset : ∀ i, N → RandomizedOracleAlgorithm (Commitment × List SrcFiles × ((A i).service (x i)).State)}
  {h : Hash} (starts : Coupled (fun a ν => ∀ i, Coupled (Begun (H i) (secrets i) (Good i) (x i) (D i) h)
    ((start a i).run h) ((outset i ν).run (ruledHash h))) (draw.run h) (draw'.run (ruledHash h)))

theorem own_all : (fun m : (jointInterface P).Mode => (H m.1).score (secrets m.1).1).FactorsThrough (turnsAll μ).mode :=
  fun _ _ e => congrArg (fun i => (H i).score (secrets i).1) (congrArg (Sigma.fst (β := fun i => Option (M i))) e)

include S starts in
theorem together_starts (t) : Starts (turnsAll μ) (fun m => (H m.1).score (secrets m.1).1)
    (Service.together (fun i => (H i).renewingService (budget i) (secrets i)) (draw >>= fun a => inOrder (start a)))
    (Kits.together (I := FlashProve.Compiler.Ride.Linked Unit ℕ) draw' (fun i => (A i).service (x i)) outset) (jointLimits admits t).admits h (notedAll X fun i => (D i).more) (readSites P) := by
  unfold Starts
  simp only [Service.together, Kits.together, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_bind', run_done, PMF.bind_bind]
  refine starts.bind fun _ _ _ _ k => (inOrder_coupled k).bind fun a _ b _ k => Coupled.pure ?_
  dsimp only
  erw [noting_start, notes_eq]
  simp only [show ∀ e p k, (notedAll X e).shows p k = (p, k.2) from fun _ _ _ => Prod.ext (showsAll D ..) rfl]
  refine ⟨rfl, funext fun i => Prod.ext (k i).commitment (k i).published, ?_⟩
  erw [show nowOf _ h (notedAll X _) _ _ = _ from nowAll X h default (fun i => ((b i).1, (b i).2.1)) fun i => (D i).setups h (b i).1 (b i).2.1]
  exact (switch_all (fun i => ((A i).service (x i) : Src _ (List SrcFiles))) Function.injective_id _).sims (P := P) (A := (jointInterface P).Published) (first := pure fun i => a i) (s := (fun i => (b i).2.2, []))
    (Z := fun i => (H i).renewingService (budget i) (secrets i)) (admits := (jointLimits admits t).admits) (score := fun i => (H i).score (secrets i).1)
    (slots := fun i => Option.map (P i).maxBatchSize) (a := fun i => (a i).2.2) (fun i => (S i).sims (k i)) ⟨rfl, rfl⟩

include S in
theorem together_tells {fits : ∀ i, M i → List VerifiableInference.ClientRequest → Prop} (fit : ∀ i p l, admits i p l → fits i (μ i p) (classed (H i) (secrets i).1 l))
    (t) (b : Batch (jointInterface P).Mode) (ok : (jointLimits admits t).admits b.mode (b.members.map (·.1))) :
    Tells (turnsAll μ) (fun m => (H m.1).score (secrets m.1).1) (fun m l => m.2.elim (l = []) (fits m.1 · l)) (VerifiableInference.leakOfAll told)
      (fun turn => (H turn.mode.1).renewingLeak (secrets _) ⟨turn.mode.2, turn.members⟩) b :=
  (S b.mode.1).tells (fit _) ⟨b.mode.2, b.members⟩ ok

end Proofs.Sites
