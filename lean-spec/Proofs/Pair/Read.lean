-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Transport

/-! A prover that is read off another one, which its keys name. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair
open Statements Proofs.Core.At Proofs.Extra.Transport
variable {Keys Keys' K K' X X' Pf Pf' : Type} (f : X' → X) (e : X → X') (g : X → Pf → Pf') (a : K → K')

def lift (v : InstanceView K X Pf) : InstanceView K' X' Pf' := { v with key := a v.key, proofs := v.proofs.map fun y => (e y.1, g y.1 y.2) }

theorem steps_via {W W' S S' : Type} (m : S → S') (w : W' → W) {draw} {answer : S → BitString → RandomizedAlgorithm (Digest × S)} {answer' : S' → BitString → RandomizedAlgorithm (Digest × S')}
    {prove : S → X → W → RandomizedAlgorithm (Pf × S)} {prove' : S' → X' → W' → RandomizedAlgorithm (Pf' × S')} {E : InstanceView K' X' Pf' → Option (X' × W')}
    (asks : ∀ s q, answer' (m s) q = answer s q >>= fun r => pure (r.1, m r.2))
    (ok : ∀ v x u, E (lift e g a v) = some (x, u) → e (f x) = x ∧ ∀ s, prove' (m s) x u = prove s (f x) (w u) >>= fun r => pure (g (f x) r.1, m r.2))
    (V : InstanceVerifier X' Pf') : ∀ k v s, V.steps draw answer' prove' E k (lift e g a v) (m s) =
      (down e g V).steps draw answer prove (fun v => (E (lift e g a v)).map (Prod.map f w)) k v s >>= fun v => pure (lift e g a v) := by
  induction V with
  | stop => intro k v s; simp only [down, InstanceVerifier.steps, pure_bind]
  | query q next ih => intro k v s; simp only [down, InstanceVerifier.steps, bind_assoc, asks, pure_bind, ← ih]; rfl
  | sample b next ih => intro k v s; simp only [down, InstanceVerifier.steps, bind_assoc, ← ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [down, InstanceVerifier.steps, pure_bind]
    cases c : E (lift e g a v) with
    | none => simp only [Option.map_none, pure_bind]
    | some y =>
      obtain ⟨a, b⟩ := ok v y.1 y.2 c
      simp only [Option.map_some, Prod.map, b, bind_assoc, pure_bind, ← ih, a]
      refine bind_congr fun r => ?_
      simp only [lift, List.map_append, List.map_singleton, a]

/-- Under the given keys, the second prover is read off the first. -/
structure Reads (Z : StatefulProver Keys K X Pf) (Z' : StatefulProver Keys' K' X' Pf') (keys : Keys) (keys' : Keys') where
  secrets : Z'.Secrets → Z.Secrets
  witness : Z'.Witness → Z.Witness
  state : Z.State → Z'.State
  start : ∀ s, Z'.start keys' s = Z.start keys (secrets s) >>= fun r => pure (a r.1, state r.2)
  step : ∀ s l x u, Z'.Admits s (l.map e) x u → Z.Admits (secrets s) l (f x) (witness u) ∧ e (f x) = x ∧
    ∀ t, Z'.prove keys' (state t) x u = Z.prove keys t (f x) (witness u) >>= fun r => pure (g (f x) r.1, state r.2)

variable {f e g a} {Z : StatefulProver Keys K X Pf} {Z' : StatefulProver Keys' K' X' Pf'} {keys keys'} (reads : Reads f e g a Z Z' keys keys') {n k} (session : Z'.Session n k)

theorem Reads.fair (v : InstanceView K X Pf) (x u) (c : session.environment (lift e g a v) = some (x, u)) :
    Z.Admits (reads.secrets session.secrets) (v.proofs.map (·.1)) (f x) (reads.witness u) ∧ e (f x) = x ∧
      ∀ t, Z'.prove keys' (reads.state t) x u = Z.prove keys t (f x) (reads.witness u) >>= fun r => pure (g (f x) r.1, reads.state r.2) :=
  reads.step _ _ _ _ (by simpa only [lift, List.map_map, Function.comp_def] using session.fair _ _ _ c)

def Reads.below : Z.Session n k where
  secrets := reads.secrets session.secrets
  proofs := session.proofs
  few := session.few
  verifier p := down e g (session.verifier (a p))
  bounded p := down_bound e g _ _ (session.bounded _)
  environment v := (session.environment (lift e g a v)).map (Prod.map f reads.witness)
  fair v x u c := by
    obtain ⟨⟨x', u'⟩, d, c⟩ := Option.map_eq_some_iff.1 c
    cases c
    exact (reads.fair session v _ _ d).1

theorem Reads.real_eq : session.real keys' = (reads.below session).real keys >>= fun v => pure (lift e g a v) := by
  simp only [StatefulProver.Session.real, reads.start, bind_assoc, pure_bind]
  exact bind_congr fun p => steps_via f e g a reads.state reads.witness (fun _ _ => rfl) (fun v x u c => (reads.fair session v x u c).2) _ _ { key := p.1 } _

theorem Reads.real_support {h v} (m : v ∈ ((session.real keys').run h).support) : ∃ w ∈ (((reads.below session).real keys).run h).support, v = lift e g a w := by
  rw [reads.real_eq, RandomizedAlgorithm.run_bind] at m
  obtain ⟨w, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨w, a, (PMF.mem_support_pure_iff ..).1 b⟩

section
variable {ι : Type} (f g a) (S : ι → StatefulSimulator Keys K X Pf) (back : Keys' → ι × Keys)

/-- The keys say which simulator runs. -/
def named : StatefulSimulator Keys' K' X' Pf' where
  State := Σ i, (S i).State
  start keys := (S (back keys).1).start (back keys).2 >>= fun r => pure (a r.1, ⟨_, r.2⟩)
  programmed s := (S s.1).programmed s.2
  simulateProof s x := (S s.1).simulateProof s.2 (f x) >>= fun r => pure (g (f x) r.1, ⟨_, r.2⟩)

variable {f g a S back}
theorem hides_named {Y : ι → StatefulProver Keys K X Pf} {c N ε} {index : ι → DeterministicAlgorithm (Option Keys)} {index' : DeterministicAlgorithm (Option Keys')}
    (made : ∀ h keys', index'.evaluate h = some keys' → (index (back keys').1).evaluate h = some (back keys').2 ∧ Nonempty (Reads f e g a (Y (back keys').1) Z' (back keys').2 keys'))
    (z : ∀ i, HidesAfter (Y i) (S i) c (index i) N ε) : HidesAfter Z' (named f g a S back) c index' N ε := fun n m k session keys' Q short fixed => by
  obtain ⟨reads⟩ := (made _ _ (fixed default)).2
  refine (z _ n m k (reads.below session) _ Q short fun h => (made _ _ (fixed h)).1).map (lift e g a) (fun h => by rw [reads.real_eq, RandomizedAlgorithm.run_bind]; rfl) fun h => ?_
  have : ideal (named f g a S back) session keys' = ideal (S (back keys').1) (reads.below session) (back keys').2 >>= fun v => pure (lift e g a v) := by
    simp only [ideal, named, bind_assoc, pure_bind]
    exact bind_congr fun p => steps_via f e g a (S' := Σ i, (S i).State) (⟨_, ·⟩) reads.witness (prove := fun t y _ => (S (back keys').1).simulateProof t y)
      (fun s q => by dsimp only; cases (S (back keys').1).programmed s q <;> rfl) (fun v x u c => ⟨(reads.fair session v x u c).2.1, fun _ => rfl⟩) _ _ { key := p.1 } _
  rw [this, RandomizedAlgorithm.run_bind]; rfl
end

end Proofs.Pair
