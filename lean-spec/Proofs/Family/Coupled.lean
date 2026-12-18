-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Transport
import Proofs.Serves.Runs

/-! A prover that runs in step with another, in law, hides and serves as this one does. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Family.Coupled
open Statements Proofs.Core.At Proofs.Extra.Transport
variable {Keys K K' X X' Pf Pf' : Type}

/-- Both laws come from one. -/
def Both {α β T S S' : Type} (c : α → β) (a : T → S) (b : T → S') (I : α → T → Prop) (x : PMF (α × S)) (y : PMF (β × S')) : Prop :=
  ∃ μ : PMF (α × T), x = μ.map (Prod.map id a) ∧ y = μ.map (Prod.map c b) ∧ ∀ r ∈ μ.support, I r.1 r.2
theorem bind_on {α β} {μ : PMF α} {f g : α → PMF β} (e : ∀ r ∈ μ.support, f r = g r) : μ.bind f = μ.bind g := PMF.ext fun x => tsum_congr fun r => by
  by_cases m : μ r = 0; · simp [m]
  rw [e r m]
def lift (κ : K → K') (e : X → X') (g : K → X → Pf → Pf') (v : InstanceView K X Pf) : InstanceView K' X' Pf' := ⟨κ v.key, v.proofs.map fun y => (e y.1, g v.key y.1 y.2), v.trace, v.randomDraws⟩

theorem steps {W W' T S S' : Type} {κ : K → K'} {e : X → X'} {g : K → X → Pf → Pf'} {a : T → S} {b : T → S'} {draw answer answer'} {prove : S → X → W → PMF (Pf × S)} {prove' : S' → X' → W' → PMF (Pf' × S')}
    {E : InstanceView K X Pf → Option (X × W)} {E' : InstanceView K' X' Pf' → Option (X' × W')} {N} {I : K → T → Prop} (asks : ∀ c t q, I c t → Both id a b (fun _ => I c) (answer (a t) q) (answer' (b t) q))
    (ok : ∀ v, v.proofs.length < N → (E' (lift κ e g v)).elim (E v = none) fun y => ∃ x u, E v = some (x, u) ∧ e x = y.1 ∧ ∀ t, I v.key t → Both (g v.key x) a b (fun _ => I v.key) (prove (a t) x u) (prove' (b t) y.1 y.2))
    (V : InstanceVerifier X' Pf') : ∀ k v t, k + v.proofs.length ≤ N → I v.key t → V.steps draw answer' prove' E' k (lift κ e g v) (b t) = ((down e (g v.key) V).steps draw answer prove E k v (a t)).map (lift κ e g) := by
  induction V with
  | stop => intro k v s _ _; simp only [down, InstanceVerifier.steps]; exact (PMF.pure_map ..).symm
  | query q next ih =>
    intro k v t le i; obtain ⟨μ, x, y, z⟩ := asks _ t q i
    simp only [down, InstanceVerifier.steps, x, y, bind, PMF.bind_map, PMF.map_bind]
    exact bind_on fun r m => ih r.1 k { v with trace := v.trace ++ [(q, r.1)] } r.2 le (z r m)
  | sample n next ih =>
    intro k v t le i; simp only [down, InstanceVerifier.steps, bind, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r k { v with randomDraws := v.randomDraws ++ [r.1] } t le i)
  | requestProof next ih =>
    rintro (_ | k) v t le i <;> simp only [down, InstanceVerifier.steps]; · exact (PMF.pure_map ..).symm
    have c := ok v (by omega); revert c
    rcases E' (lift κ e g v) with _ | ⟨_, u'⟩; · intro (c : E v = none); rw [c]; exact (PMF.pure_map ..).symm
    rintro ⟨x, u, c, rfl, d⟩; obtain ⟨μ, y, z, w⟩ := d t i
    simp only [c, y, z, bind, PMF.bind_map, PMF.map_bind]
    refine bind_on fun r m => .trans ?_ (ih (e x) (g v.key x r.1) k { v with proofs := v.proofs ++ [(x, r.1)] } r.2 (by simp; omega) (w r m))
    simp only [lift, List.map_append]; rfl

variable (κ : K → K') (f : X' → X) (g : K → X → Pf → Pf') (Z : StatefulProver Keys K X Pf) (Z' : StatefulProver Keys K' X' Pf') (N : ℕ)
/-- For up to N proofs, the second prover's values are read off those of the first. -/
structure Follows where
  T : Type
  (a : T → Z.State) (b : T → Z'.State) (e : X → X') (secrets : Z'.Secrets → Z.Secrets) (witness : X' → Z'.Witness → Z.Witness)
  (Inv : Hash → K → T → Prop) (Fine : Keys → Prop)
  start : ∀ keys s h, Both κ a b (Inv h) ((Z.start keys (secrets s)).run h) ((Z'.start keys s).run h)
  step : ∀ s l x u, l.length < N → Z'.Admits s (l.map e) x u → Z.Admits (secrets s) l (f x) (witness x u) ∧ e (f x) = x ∧
    ∀ keys, Fine keys → ∀ h c t, Inv h c t → Both (g c (f x)) a b (fun _ => Inv h c) ((Z.prove keys (a t) (f x) (witness x u)).run h) ((Z'.prove keys (b t) x u).run h)

def simulator (S : StatefulSimulator Keys K X Pf) : StatefulSimulator Keys K' X' Pf' :=
  ⟨K × S.State, fun k => (fun r => (κ r.1, r)) <$> S.start k, (S.programmed ·.2), fun t x => Prod.map (g t.1 (f x)) (t.1, ·) <$> S.simulateProof t.2 (f x)⟩

namespace Follows
variable {κ f g Z Z' N} (F : Follows κ f g Z Z' N) {n k} (session : Z'.Session n k)
theorem fair {v : InstanceView K X Pf} {y} (lt : v.proofs.length < N) (c : session.environment (lift κ F.e g v) = some y) : type_of% (F.step session.secrets (v.proofs.map (·.1)) y.1 y.2 (by simpa using lt) (by
    simpa only [lift, List.map_map, Function.comp_def] using session.fair _ _ _ c)) := F.step _ _ _ _ (by simpa using lt) (by simpa only [lift, List.map_map, Function.comp_def] using session.fair _ _ _ c)
def below : Z.Session n k where
  secrets := F.secrets session.secrets
  proofs := session.proofs
  few := session.few
  verifier p := down F.e (g p) (session.verifier (κ p))
  bounded p := down_bound F.e _ _ _ (session.bounded _)
  environment v := if v.proofs.length < N then (session.environment (lift κ F.e g v)).map fun y => (f y.1, F.witness y.1 y.2) else none
  fair v x u c := by
    obtain ⟨lt, c⟩ := Option.ite_none_right_eq_some.1 c
    obtain ⟨y, d, ⟨⟩⟩ := Option.map_eq_some_iff.1 c
    exact (F.fair session lt d).1
theorem picks {Q : K → X → Z.Witness → X' × Z'.Witness → Prop} (q : ∀ v : InstanceView K X Pf, v.proofs.length < N → ∀ y, session.environment (lift κ F.e g v) = some y → Q v.key (f y.1) (F.witness y.1 y.2) y) (v) (lt : v.proofs.length < N) :
    (session.environment (lift κ F.e g v)).elim ((F.below session).environment v = none) fun y => ∃ x u, (F.below session).environment v = some (x, u) ∧ F.e x = y.1 ∧ Q v.key x u y := by
  simp only [below, if_pos lt]; cases c : session.environment (lift κ F.e g v); · rfl
  exact ⟨_, _, rfl, (F.fair session lt c).2.1, q v lt _ c⟩

variable (few : k ≤ N) (keys h)
include few
theorem real_eq (fine : F.Fine keys) : (session.real keys).run h = (((F.below session).real keys).run h).map (lift κ F.e g) := by
  obtain ⟨μ, x, y, z⟩ := F.start keys session.secrets h
  simp only [StatefulProver.Session.real, RandomizedAlgorithm.run_bind, run_steps, y, show (Z.start keys (F.below session).secrets).run h = _ from x, PMF.bind_map, PMF.map_bind]
  exact bind_on fun r m => steps (I := F.Inv h) (fun c t q i => ⟨.pure (h q, t), Eq.symm (PMF.pure_map ..), Eq.symm (PMF.pure_map ..), fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ i⟩)
    (F.picks session (Q := fun c x u y => ∀ t, F.Inv h c t → Both (g c x) _ _ (fun _ => F.Inv h c) ((Z.prove keys (F.a t) x u).run h) ((Z'.prove keys (F.b t) y.1 y.2).run h))
      fun v lt y c => (F.fair session lt c).2.2 keys fine h _) _ _ { key := r.1 } r.2 (session.few.trans few) (z r m)
theorem ideal_eq (S) : (ideal (simulator κ f g S) session keys).run h = ((ideal S (F.below session) keys).run h).map (lift κ F.e g) := by
  simp only [run_ideal, simulator, RandomizedAlgorithm.run_map, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => steps (a := id) (b := (r.1, ·)) (I := fun c _ => c = r.1) (fun c t q i => ⟨_, (PMF.map_id _).symm, Eq.symm (PMF.pure_map ..), fun _ _ => i⟩)
    (F.picks session (Q := fun c x u y => ∀ t, c = r.1 → Both (g c x) id (r.1, ·) (fun _ _ => c = r.1) ((S.simulateProof t x).run h) (((S.simulateProof t (f y.1)).run h).map (Prod.map (g r.1 (f y.1)) (r.1, ·))))
      fun v lt y c t i => ⟨_, (PMF.map_id _).symm, i ▸ rfl, fun _ _ => i⟩) _ _ { key := r.1 } r.2 (session.few.trans few) rfl)
variable {keys h} in
theorem support (fine : F.Fine keys) {v} (m : v ∈ ((session.real keys).run h).support) : ∃ w ∈ (((F.below session).real keys).run h).support, lift κ F.e g w = v :=
  (PMF.mem_support_map_iff ..).1 (F.real_eq session few keys h fine ▸ m)
omit few
theorem hides {S c ε} {index : DeterministicAlgorithm (Option Keys)} (fine : ∀ h keys, index.evaluate h = some keys → F.Fine keys) (z : HidesAfter Z S c index N ε) : HidesAfter Z' (simulator κ f g S) c index N ε := fun n m k session keys Q a b =>
  (z n m k (F.below session) keys Q a b).map _ (F.real_eq session (min_le_right ..) keys · (fine _ _ (b default))) fun h => F.ideal_eq session (min_le_right ..) keys h S
end Follows

open Proofs.Serves in
/-- A property of each proof after the earlier ones, which the prover's state keeps. -/
theorem trace {Z : StatefulProver Keys K X Pf} {n k} (session : Z.Session n k) {keys hash} {Inv : K → List (X × Pf) → Z.State → Prop} {Good : K → List (X × Pf) → X → Pf → Prop}
    (start : ∀ s ∈ ((Z.start keys session.secrets).run hash).support, Inv s.1 [] s.2)
    (keeps : ∀ key l x u s, Z.Admits session.secrets (l.map (·.1)) x u → Inv key l s → ∀ r ∈ ((Z.prove keys s x u).run hash).support, Good key l x r.1 ∧ Inv key (l ++ [(x, r.1)]) r.2) :
    ∀ view ∈ ((session.real keys).run hash).support, ∀ l x π, l ++ [(x, π)] <+: view.proofs → Good view.key l x π := by
  have steps (V : InstanceVerifier X Pf) : ∀ k (view : InstanceView K X Pf) s, Inv view.key view.proofs s → (∀ l x π, l ++ [(x, π)] <+: view.proofs → Good view.key l x π) →
      ∀ last ∈ ((V.steps (.sample · .done) (fun s input => .query input fun a => .done (a, s)) (Z.prove keys) session.environment k view s).run hash).support,
        ∀ l x π, l ++ [(x, π)] <+: last.proofs → Good last.key l x π := by
    induction V with
    | stop => intro k view s inv all last m; obtain rfl := mem_pure.1 m; exact all
    | query input next ih =>
      intro k view s inv all last m
      obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl : x = (hash input, s) := (PMF.mem_support_pure_iff ..).1 mx
      exact ih _ k _ s (by exact inv) (by exact all) last m
    | sample bound next ih =>
      intro k view s inv all last m
      obtain ⟨x, -, m⟩ := mem_bind.1 m
      exact ih x k _ s (by exact inv) (by exact all) last m
    | requestProof next ih =>
      rintro (_ | k) view s inv all last m; · obtain rfl := mem_pure.1 m; exact all
      rw [InstanceVerifier.steps] at m
      rcases e : session.environment view with _ | ⟨x, u⟩ <;> rw [e] at m; · obtain rfl := mem_pure.1 m; exact all
      obtain ⟨r, mr, m⟩ := mem_bind.1 m
      obtain ⟨good, inv⟩ := keeps _ _ x u s (session.fair view x u e) inv r mr
      refine ih x r.1 k { view with proofs := view.proofs ++ [(x, r.1)] } r.2 inv (fun l y π mem => ?_) last m
      obtain e | mem := List.prefix_concat_iff.1 mem
      · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' e rfl; exact good
      · exact all _ _ _ mem
  intro view m
  obtain ⟨s, ms, m⟩ := mem_bind.1 m
  exact steps _ _ { key := s.1 } _ (start s ms) (by simp) view m
end Proofs.Family.Coupled
