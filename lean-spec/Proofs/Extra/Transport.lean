-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick
import Proofs.Earlier.Core
import Proofs.Picked.Game

/-! A prover whose instances and proofs are read off those of another hides and serves as this one does. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Transport
open Statements Proofs.Core.At
variable {Keys K X X' Pf Pf' : Type} (f : X' → X) (e : X → X') (g : X → Pf → Pf')

def down : InstanceVerifier X' Pf' → InstanceVerifier X Pf
  | .stop => .stop
  | .query q next => .query q fun a => down (next a)
  | .sample b next => .sample b fun a => down (next a)
  | .requestProof next => .requestProof fun x π => down (next (e x) (g x π))

theorem down_bound : ∀ (V : InstanceVerifier X' Pf') n, V.QueryBound n → (down e g V).QueryBound n
  | .stop, _, _ => trivial
  | .query _ next, _, b => ⟨b.1, fun a => down_bound (next a) _ (b.2 a)⟩
  | .sample _ next, _, b => fun a => down_bound (next a) _ (b a)
  | .requestProof next, _, b => fun _ _ => down_bound (next _ _) _ (b _ _)

def up (v : InstanceView K X Pf) : InstanceView K X' Pf' := { v with proofs := v.proofs.map fun y => (e y.1, g y.1 y.2) }

theorem steps_via {W State : Type} {draw answer} {prove : State → X → W → RandomizedAlgorithm (Pf × State)} {prove' : State → X' → W → RandomizedAlgorithm (Pf' × State)}
    {E : InstanceView K X' Pf' → Option (X' × W)} (ok : ∀ v x u, E (up e g v) = some (x, u) → e (f x) = x ∧ ∀ s, prove' s x u = prove s (f x) u >>= fun r => pure (g (f x) r.1, r.2))
    (V : InstanceVerifier X' Pf') : ∀ k v s, V.steps draw answer prove' E k (up e g v) s =
      (down e g V).steps draw answer prove (fun v => (E (up e g v)).map (Prod.map f id)) k v s >>= fun w => pure (up e g w) := by
  induction V with
  | stop => intro k v s; simp only [down, InstanceVerifier.steps, pure_bind]
  | query q next ih => intro k v s; simp only [down, InstanceVerifier.steps, bind_assoc, ← ih]; rfl
  | sample b next ih => intro k v s; simp only [down, InstanceVerifier.steps, bind_assoc, ← ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [down, InstanceVerifier.steps, pure_bind]
    cases c : E (up e g v) with
    | none => simp only [Option.map_none, pure_bind]
    | some y =>
      obtain ⟨a, b⟩ := ok v y.1 y.2 c
      simp only [Option.map_some, Prod.map, id, b, bind_assoc, pure_bind, ← ih, a]
      refine bind_congr fun r => ?_
      simp only [up, List.map_append, List.map_singleton, a]

variable (Z : StatefulProver Keys K X Pf) (prove : Keys → Z.State → X' → Z.Witness → RandomizedAlgorithm (Pf' × Z.State)) (Admits : Z.Secrets → List X' → X' → Z.Witness → Prop)

/-- The same secrets, witnesses, states and start. -/
abbrev other : StatefulProver Keys K X' Pf' := ⟨Z.Secrets, Z.Witness, Z.State, Z.start, prove, Admits⟩

/-- On what is admitted, the other prover is read off the first. -/
def Reads : Prop := ∀ s l x u, Admits s (l.map e) x u → Z.Admits s l (f x) u ∧ e (f x) = x ∧ ∀ keys t, prove keys t x u = Z.prove keys t (f x) u >>= fun r => pure (g (f x) r.1, r.2)

def simulator (S : StatefulSimulator Keys K X Pf) : StatefulSimulator Keys K X' Pf' :=
  ⟨S.State, S.start, S.programmed, fun t x => S.simulateProof t (f x) >>= fun r => pure (g (f x) r.1, r.2)⟩

variable {f e g Z prove Admits} (reads : Reads f e g Z prove Admits) {n k}

include reads in
theorem fair (session : (other Z prove Admits).Session n k) (v : InstanceView K X Pf) (x u) (c : session.environment (up e g v) = some (x, u)) :
    Z.Admits session.secrets (v.proofs.map (·.1)) (f x) u ∧ e (f x) = x ∧ ∀ keys t, prove keys t x u = Z.prove keys t (f x) u >>= fun r => pure (g (f x) r.1, r.2) :=
  reads _ _ _ _ (by simpa only [up, List.map_map, Function.comp_def] using session.fair _ _ _ c)

def below (session : (other Z prove Admits).Session n k) : Z.Session n k where
  secrets := session.secrets
  proofs := session.proofs
  few := session.few
  verifier p := down e g (session.verifier p)
  bounded p := down_bound e g _ _ (session.bounded p)
  environment v := (session.environment (up e g v)).map (Prod.map f id)
  fair v x u c := by
    obtain ⟨⟨x', u'⟩, d, c⟩ := Option.map_eq_some_iff.1 c
    cases c
    exact (fair reads session v _ _ d).1

theorem real_eq (session : (other Z prove Admits).Session n k) (keys) : session.real keys = (below reads session).real keys >>= fun w => pure (up e g w) := by
  simp only [StatefulProver.Session.real, bind_assoc]
  exact bind_congr fun p => steps_via f e g (fun v x u c => ⟨(fair reads session v x u c).2.1, (fair reads session v x u c).2.2 keys⟩) _ _ { key := p.1 } _

theorem ideal_eq (S) (session : (other Z prove Admits).Session n k) (keys) : ideal (simulator f g S) session keys = ideal S (below reads session) keys >>= fun w => pure (up e g w) := by
  simp only [ideal, bind_assoc]
  exact bind_congr fun p => steps_via f e g (prove := fun t y _ => S.simulateProof t y) (fun v x u c => ⟨(fair reads session v x u c).2.1, fun _ => rfl⟩) _ _ { key := p.1 } _

include reads in
/-- Hiding. -/
theorem hides {S c index N ε} (z : HidesAfter Z S c index N ε) : HidesAfter (other Z prove Admits) (simulator f g S) c index N ε := fun n m k session keys Q a b =>
  (z n m k (below reads session) keys Q a b).map (up e g) (fun h => by rw [real_eq reads, RandomizedAlgorithm.run_bind]; rfl) fun h => by rw [ideal_eq reads, RandomizedAlgorithm.run_bind]; rfl

include reads in
/-- What holds in every real run. -/
theorem real_support (session : (other Z prove Admits).Session n k) {keys h v} (m : v ∈ ((session.real keys).run h).support) :
    ∃ w ∈ (((below reads session).real keys).run h).support, v = up e g w := by
  rw [real_eq reads, RandomizedAlgorithm.run_bind] at m
  obtain ⟨w, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨w, a, (PMF.mem_support_pure_iff ..).1 b⟩

section
variable {M R R' : Type} (r : R → R')

def blind : AdaptiveAdversary M R' → AdaptiveAdversary M R
  | .stop => .stop
  | .query q next => .query q fun a => blind (next a)
  | .sample b next => .sample b fun a => blind (next a)
  | .send m next => .send m fun a => blind (next (r a))

theorem blind_bound : ∀ (a : AdaptiveAdversary M R') n k, a.Bound n k → (blind r a).Bound n k
  | .stop, _, _, _ => trivial
  | .query _ next, _, _, b => ⟨b.1, fun a => blind_bound (next a) _ _ (b.2 a)⟩
  | .sample _ next, _, _, b => fun a => blind_bound (next a) _ _ (b a)
  | .send _ next, _, _, b => ⟨b.1, fun _ => blind_bound (next _) _ _ (b.2 _)⟩

theorem blind_run {h} {reply : M → DeterministicAlgorithm R} {reply' : M → DeterministicAlgorithm R'} (same : ∀ m, (reply' m).evaluate h = r ((reply m).evaluate h)) (a : AdaptiveAdversary M R') :
    (a.run reply').run h = (((blind r a).run reply).run h).map (List.map (Prod.map id r)) := by
  induction a with
  | stop => exact (PMF.pure_map (List.map (Prod.map id r)) []).symm
  | query q next ih => exact ih _
  | sample b next ih => simp only [blind, AdaptiveAdversary.run, RandomizedAlgorithm.run, ih, PMF.map_bind]
  | send m next ih =>
    simp only [blind, AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, ih, same, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]
    rfl

theorem log_map {α β} (f : α → β) (a : RandomizedAlgorithm α) : (a >>= fun x => pure (f x)).withTrace = a.withTrace >>= fun y => pure (f y.1, y.2) := by
  induction a with
  | done => rfl
  | sample b k ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
  | query q k ih =>
    refine congrArg (RandomizedAlgorithm.query q) (funext fun r => ?_)
    simp only [RandomizedAlgorithm.bind_eq, ih, bind_assoc]; rfl

/-- Fewer commitments, shorter replies and fewer wrong messages. -/
theorem fooled {C C' : Type} (c : C' → C) {check : C → M → DeterministicAlgorithm R} {check' : C' → M → DeterministicAlgorithm R'} {Wrong Wrong' ε}
    (same : ∀ h x m, (check' x m).evaluate h = r ((check (c x) m).evaluate h)) (less : ∀ x Q m a, Wrong' x Q m (r a) → Wrong (c x) Q m a)
    (z : RarelyFooledRepeatedly check Wrong ε) : RarelyFooledRepeatedly check' Wrong' ε := fun n n' k A => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_)
    (z n n' k ⟨A.1 >>= fun x => pure (c x.1, ⟨blind r x.2.1, blind_bound r _ _ _ x.2.2⟩), bound_bind (n := 0) A.2 fun _ => trivial⟩)
  simp only [log_map, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  refine Proofs.Picked.bind_le _ fun ⟨⟨x, a⟩, Q⟩ => ?_
  simp only [blind_run r (same h x), PMF.bind_map, Function.comp_def, Proofs.Picked.bind_pure_measure]
  refine MeasureTheory.measure_mono fun run ⟨y, m, bad⟩ => ?_
  obtain ⟨y', m', rfl⟩ := List.mem_map.1 m
  exact ⟨y', m', less _ _ _ _ bad⟩
end

end Proofs.Extra.Transport
