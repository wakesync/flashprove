-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedPlays
import Proofs.Extra.LiftDeployed

/-! The prover that makes all parts at the start, turn by turn, as the services that make all openings. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift.Deployed
open Statements Proofs.Prover Proofs.Joint Proofs.Core.Hand Proofs.Core.Shared Proofs.Core.At

section
variable {P : HolographicProtocol} {H : HonestProvers P} {bound : ChosenProofBound} {x : P.Secrets}
variable (H) in
/-- The scores are those that the nonces name. -/
def Scores : Prop := H.score = HonestProvers.score { H with scoresToTry := classesOf }
theorem Scores.scored (e : Scores H) {p shown u} (k : Fair x p shown u) : H.scored x.1 (u.zipIdx.map Core.Hand.ask) = u.map fun r => (r.score :: r.prompt, r.output) := by
  rw [HonestProvers.scored, e]; exact k.scored (H := { H with scoresToTry := classesOf }) rfl
theorem Scores.leak (e : Scores H) (b) : H.renewingLeak x b = HonestProvers.renewingLeak { H with scoresToTry := classesOf } x b := by
  simp only [HonestProvers.renewingLeak, HonestProvers.leakWithBits, HonestProvers.told, HonestProvers.scored]; rw [e]
/-- The state of the service below, and what the service remembers. -/
def Kept (x : P.Secrets) (earlier : List (DisclosedStep P)) (s : List Turn × H.State) (t : H.Memory) : Prop :=
  s.1 = earlier.map kind ∧ s.2.openings.length = s.1.count .batch ∧ t = (x, (s.2.ρ, s.2.salts), s.2.ρ', s.2.releases, s.2.published)
theorem ask_last {turns : List Turn} {s : H.State} {j old e} (long : j = turns.length) (count : List.length old = turns.count .batch) (new : s.openings = old ++ [e]) :
    (H.renewingService bound x).ask (turns ++ [.batch], s) j () = .done (some e, turns ++ [.batch], s) := by
  simp only [HonestProvers.renewingService, Service.withRenewals, HonestProvers.serviceWithEnvelopes, HonestProvers.service]
  rw [show batchAt (turns ++ [.batch]) j = some old.length by simpa [batchAt, long] using count.symm]
  simp only [new, List.getElem?_concat_length]; rfl
attribute [local irreducible] drawSalts in
theorem kept_start (h f) : Coupled (fun a b => (a.1, a.2.1) = b.1 ∧ Kept x [] a.2.2 b.2) ((H.startWith x f).run h) ((H.startBatchProver x f).run h) := by
  simp only [HonestProvers.startWith, HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
  exact .pure ⟨rfl, rfl, rfl, rfl⟩
end

attribute [local irreducible] drawSalts in
theorem kept_turn {D} {I : KeyedIOP D} {IsValid own} {H : HonestProvers I.iop} {bound x} (classes : Scores H) {h} {keys : I.iop.Keys} {earlier s t y u}
    (made : ∀ p, (keys.2 p).1 = (p, (I.iop.indexer.underOverride workFallback).evaluate h p)) (allowed : bound.Admits earlier y)
    (fair : ∀ p shown, y = some (p, shown) → Fair x p (shown, []) u) (r : Kept x earlier s t) :
    Coupled (fun a b => ∃ e, (H.renewingService bound x).ask a.2.2 earlier.length () = .done (e, a.2.2) ∧ Answered (y.map (·.2, [])) a.1 a.2.1 e (b.1.1, b.1.2, []) ∧ Kept x (earlier ++ [y]) a.2.2 b.2)
      (((H.renewingService bound x).batch s (y.map (·.1)) (((y.map (·.2, ([] : List (ℕ × ℕ)))).elim [] (members ·.1 u)).map (·.1))).run h) (((I.batchProver IsValid H bound own).prove keys t y u).run h) := by
  obtain ⟨_, ρ, salts, ρ', releases, published, bitChecks⟩ := s
  obtain ⟨⟨⟩, count, rfl⟩ := r
  dsimp only at count
  replace allowed := allows (·.1) allowed
  obtain _ | ⟨p, shown⟩ := y
  · simp only [HonestProvers.renewingService, Service.withRenewals, if_pos allowed, KeyedIOP.batchProver]
    simp only [Option.map_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.bind_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨none, ?_, ⟨rfl, rfl⟩, by simp [kind], by simpa using count, rfl⟩
    rw [show batchAt (earlier.map kind ++ [.renewal]) earlier.length = none by simp [batchAt]]; rfl
  · have k := fair p _ rfl
    simp only [HonestProvers.renewingService, Service.withRenewals, if_pos allowed, KeyedIOP.batchProver, HolographicProtocol.Keys.index, made]
    simp only [Option.map_some, Option.elim_some, members_fst, HonestProvers.serviceWithEnvelopes, HonestProvers.service, classes.scored k,
      RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨_, ask_last (bound := bound) (x := x) (List.length_map _).symm count rfl, ⟨⟨_, rfl⟩, _, rfl, Prod.ext (List.map_congr_left fun y m => ?_) rfl⟩, by simp [kind], by simpa using count, rfl⟩
    simp [k.placed _ _ m, k.shown _ _ m, (k.right _ _ (List.mem_append_left _ (List.mem_map_of_mem m))).1]

variable {z : KeyedSystem} (H : z.Provers) {secrets : Set z.Secrets} {Fits : ∀ i, (z.iop i).Provability} {E : Type}

/-- The lists of scores play no part in the provers with a state. -/
def rescored : z.Provers := { H with provers i := { H.provers i with scoresToTry := classesOf } }
theorem eager_rescored {run} : eager H secrets Fits run = eager (rescored H) secrets Fits run := rfl

abbrev servers (x : z.Secrets) : Service (jointInterface z.iop) := Service.together (fun i => (H.provers i).renewingService (z.component i).bound (x.own i)) do
  let shared ← H.draw
  let a ← inOrder fun i => (H.provers (.inl i)).startWith (x.own _) (H.use shared _)
  let b ← inOrder fun j => (H.provers (.inr j)).startWith (x.own _) (H.use shared _)
  pure (Sum.rec a b)
/-- Masters, ties and searches, after the servers. -/
def extras (x : z.Secrets) (g : ∀ i, (Commitment × ProofStrings) × (H.provers i).Memory)
    (run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun _ A => A) : RandomizedAlgorithm ((Fin z.comparisons → Answer) × (Fin z.searches → Answer)) :=
  (inOrder fun j => run j (released H x j)) >>= fun m => (inOrder fun e => tied H x e (g _) (m (z.referenceOf e))) >>= fun p => inOrder (searched x) >>= fun s => pure (p, s)

variable (see : (jointInterface z.iop).Published → E → (Fin z.comparisons → Answer) × (Fin z.searches → Answer))
def front : Front (jointInterface z.iop).Mode ((jointInterface z.iop).Published × E) (Published z) (Σ i, DisclosedStep (z.iop i)) (List ProofRequest) StepAnswer :=
  ⟨fun _ a => (a.1, see a.1 a.2), fun y => ⟨y.1, y.2.map (·.1)⟩, fun y => y.2.map (·.2, []), fun _ => id, fun π => (π.1, π.2.1)⟩

variable {H see} {run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape)}
variable (H see run) in
/-- What the services publish beside is read as masters, ties and searches. -/
def Beside (x : z.Secrets) (more : (servers H x).State → RandomizedAlgorithm E) (h : Hash) : Prop := ∀ (g : ∀ i, (Commitment × ProofStrings) × (H.provers i).Memory) s,
  (∀ i, Kept (x.own i) [] (s i) (g i).2) → Coupled (fun a b => see (g · |>.1) a = b) ((more (s, [])).run h) ((extras H x g run).run h)
theorem eager_start {x : secrets} {more h keys} (beside : Beside H see run x.1 more h) : Coupled (fun a b => (front see).key a.1 a.2.1 = b.1 ∧ a.2.2.2 = [] ∧ ∀ i, Kept (x.1.own i) [] (a.2.2.1 i) (b.2 i))
    (((servers H x.1).publishing more).start.run h) (((eager H secrets Fits run).start keys x).run h) := by
  have e : ((eager H secrets Fits run).start keys x).run h = (H.draw.run h).bind fun a => ((started H x.1 a).run h).bind fun g => ((extras H x.1 g run).run h).bind fun y => PMF.pure (((g · |>.1), y), (g · |>.2)) := by
    simp only [eager, extras, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]
  rw [e]
  simp only [Service.publishing, servers, Service.together, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro shared - _ - rfl
  have c : Coupled (fun (a : ∀ i, Commitment × ProofStrings × List Turn × (H.provers i).State) b => ∀ i, ((a i).1, (a i).2.1) = (b i).1 ∧ Kept (x.1.own i) [] (a i).2.2 (b i).2)
      (((inOrder fun i => (H.provers (.inl i)).startWith (x.1.own _) (H.use shared _)).run h).bind fun a => ((inOrder fun j => (H.provers (.inr j)).startWith (x.1.own _) (H.use shared _)).run h).bind fun b => PMF.pure (Sum.rec a b))
      ((started H x.1 shared).run h) := by
    simp only [started, RandomizedAlgorithm.run_bind]
    exact (inOrder_both fun i => kept_start h _).bind fun _ _ _ _ u => (inOrder_both fun i => kept_start h _).bind fun _ _ _ _ v => .pure (Sum.rec u v)
  refine (c.bind (f := fun a => ((more (fun i => (a i).2.2, [])).run h).bind fun y => PMF.pure (fun _ => false, (fun i => ((a i).1, (a i).2.1), y), fun i => (a i).2.2, [])) fun a _ g m r => ?_).cast (by simp only [PMF.bind_bind, PMF.pure_bind]; rfl) rfl
  have same : (fun i => ((a i).1, (a i).2.1)) = (g · |>.1) := funext fun i => (r i).1
  exact (beside g _ fun i => (r i).2).bind fun _ _ _ _ u => .pure ⟨Prod.ext same (same ▸ u :), rfl, fun i => (r i).2⟩

/-- **It acts as the services together.** -/
theorem eager_acts (classes : ∀ i, Scores (H.provers i)) {x : secrets} {more : (servers H x.1).State → RandomizedAlgorithm E} {h} {keys : Keys z} {k}
    (made : ∀ i p, ((keys i).2 p).1 = (p, ((z.iop i).indexer.underOverride workFallback).evaluate h p))
    (beside : Beside H see run x.1 more h)
    (fair : ∀ l y u, (eager H secrets Fits run).Admits x l y u → ∀ p s, y.2 = some (p, s) → Fair (x.1.own y.1) p (s, []) u) :
    Front.Acts (Z := eager H secrets Fits run) (front see) ((servers H x.1).publishing more) x keys k h := by
  refine ⟨fun earlier (s : (servers H x.1).State) (t : ∀ i, (H.provers i).Memory) => s.2 = earlier.map (·.1) ∧ ∀ i, Kept (x.1.own i) (part i earlier) (s.1 i) (t i), eager_start beside, ?_⟩
  rintro earlier ⟨i, y⟩ u ⟨s, _⟩ t - ok ⟨⟨⟩, r⟩
  simp only [Service.publishing, servers, Service.together, eager, front, Front.batch, RandomizedAlgorithm.run_bind]
  refine (kept_turn (classes i) (made i) ok.1.1 (fair _ _ _ ok) (r i)).bind fun a _ b _ ⟨e, asked, answer, next⟩ => .pure ⟨e, _, ?_, answer, rfl, by simp, fun j => ?_⟩
  · rw [← List.length_map (f := (·.1)) («as» := earlier)]
    simp only [List.getElem?_concat_length, List.take_left', Function.update_self, ← part_length (X := fun i => DisclosedStep (z.iop i))]
    erw [asked]
    exact congrArg (fun x => RandomizedAlgorithm.done (_, x, _)) (Function.update_eq_self_iff.2 (Function.update_self ..).symm)
  · by_cases c : j = i
    · subst c; dsimp only; erw [Function.update_self, Function.update_self, part_self]; exact next
    · dsimp only; erw [Function.update_of_ne c, Function.update_of_ne c, part_other (Ne.symm c)]; exact r j

end Proofs.Extra.Lift.Deployed
