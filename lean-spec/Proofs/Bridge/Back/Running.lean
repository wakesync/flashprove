-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Families
import Proofs.Bridge.Stated.Running
import Proofs.Stated.PublishedGamesRunning
/-! The earlier statements on changes of provers follow from the page's, for indexers that don't refuse. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open Bridge Proofs.Family Proofs.Core.At Proofs.Extra.Lift MeasureTheory Surface.AdaptiveAdversary
abbrev total {K : Type} (index : DeterministicAlgorithm K) : DeterministicAlgorithm (Option K) := (some ∘ id) <$> index
namespace Back
variable {K P X Y O : Type} {index : DeterministicAlgorithm K}
theorem bound_mono {M R : Type} {A : Surface.AdaptiveAdversary M R O} : ∀ {t k k'}, k ≤ k' → A.Bound t k → A.Bound t k' := by
  induction A with
  | done => exact fun _ _ => trivial
  | query _ _ ih => exact fun le b => ⟨b.1, fun a => ih a le (b.2 a)⟩
  | sample _ _ ih => exact fun le b a => ih a le (b a)
  | send _ _ ih => exact fun le b => ⟨b.1.trans_le le, fun a => ih a (Nat.sub_le_sub_right le 1) (b.2 a)⟩
theorem raise {Z : Surface.StatefulProver K P X Y} {S ζ} (h : Z.IsZeroKnowledge index S ζ) (j) : Z.IsZeroKnowledge index S fun t t' k => ζ t t' (max k j) :=
  fun t t' k A => h t t' _ ⟨A.State, A.firstStage, fun s p => ⟨_, bound_mono (le_max_left ..) (A.secondStage s p).2⟩⟩
variable {Z : StatefulProver K P X Y} {S : StatefulSimulator K P X Y} {N : ℕ} {ζ : ℕ → ℕ → ℕ → ℝ≥0∞}
theorem toNew (h : Z.IsZeroKnowledge (total index) S N ζ) : (Z.pull id).IsZeroKnowledge index S fun t t' k => if k ≤ N then ζ t t' k else 1 :=
  zk_pull (f := id) (g := id) (fun _ => rfl) rfl h
/-- The error at j steps holds for min j N steps. -/
theorem toNewAt (h : Z.IsZeroKnowledge (total index) S N ζ) (j) : (Z.pull id).IsZeroKnowledge index S fun t t' k => if k ≤ min j N then ζ t t' j else 1 := by
  have : Z.IsZeroKnowledge (total index) S N fun t t' k => ζ t t' (if k < N then k else max k j) := zk_eq.2 fun t t' k => by
    have := zk_eq.1 h t t' (if k < N then k else max k j)
    rwa [show min (if k < N then k else max k j) N = min k N by split <;> omega] at this
  refine fun t t' k A => ?_
  dsimp only; split; swap; · exact distance_le_one ..
  have := raise (toNew this) (min j N) t t' k A
  simp only [show max k (min j N) = min j N by omega, min_le_right, if_true] at this
  rwa [show (if min j N < N then min j N else max (min j N) j) = j by split <;> omega] at this
theorem toOld (h : ∀ j, ∃ ζ', (Z.pull id).IsZeroKnowledge index S ζ' ∧ ∀ t t', ζ' t t' (min j N) ≤ ζ t t' j) : Z.IsZeroKnowledge (total index) S N ζ :=
  fun t t' j A => let ⟨_, a, b⟩ := h j; (zk_push (f := id) (g := id) (fun _ => rfl) rfl a N t t' j A).trans (b ..)
theorem runs (Z : StatefulProver K P X Y) : Z.possibleRuns = (Z.pull id).possibleRuns := (funext₃ (possibleRuns_pull Z id)).symm
theorem index_bound {c} (h : (total index).toRandomized.QueryBound c) : index.toRandomized.QueryBound c := by
  induction index generalizing c with
  | done => trivial
  | query _ _ ih => cases c; exacts [h, fun a => ih a (h a)]
theorem bind_first {α β γ : Type} (h) (a : RandomizedAlgorithm α) (φ : α → β) (f : β → PMF γ) : ((a >>= fun x => pure (φ x)).run h).bind f = (a.run h).bind fun x => f (φ x) := by
  simp only [RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]
end Back
open Back

def OnTotal.secretSeedsPreserveZeroKnowledge : Prop := ∀ {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof) (F : SeedFormat) (idle : Set Instance),
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets schedule, Z'.possibleRuns hash keys (secrets, schedule) ⊆ Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator N (ζ : (t t' k : ℕ) → ℝ≥0∞) (a b c : ℕ) (active : ℕ∞),
      let ζ' (t t' k : ℕ) : ℝ≥0∞ :=
        let m := (min ↑k active).toNat
        let q := t + t' + c + (a + 2) + m * (b + 2)
        let d := 1024 + 16 * m
        ζ t t' k + ((q + d) * d + 65 : ℕ) / 2 ^ 256
      Z.IsZeroKnowledge (total index) simulator N ζ → (total index).toRandomized.QueryBound c → Z.QueryBound a b → Z.WorksAtMost idle active →
      Z'.IsZeroKnowledge (total index) simulator N ζ'
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.secretSeedsPreserveZeroKnowledge.of (k : Stated.secretSeedsPreserveZeroKnowledge) : OnTotal.secretSeedsPreserveZeroKnowledge := fun {_ _ _ _} => have k := @k _ _ _ _; fun Z F idle => (k Z F idle).imp_right fun k _ => k _
theorem Back.secretSeedsPreserveZeroKnowledge (new : Surface.New.secretSeedsPreserveZeroKnowledge) : OnTotal.secretSeedsPreserveZeroKnowledge := by
  intro Keys Published Instance Proof Z F idle
  obtain ⟨u, v⟩ := new (Z.pull id) F idle
  refine ⟨by rw [runs Z, runs (Z.withSecretSeeds F idle)]; exact u, fun index S N ζ a b c T zk i q w => toOld fun j => ⟨_, v index S _ a b c T (toNewAt zk j) (index_bound i) q w, fun t t' => ?_⟩⟩
  have : (min (↑(min j N) : ℕ∞) T).toNat ≤ (min ↑j T).toNat :=
    ENat.toNat_le_toNat (min_le_min_right _ (Nat.cast_le.2 (min_le_left ..))) (ne_top_of_le_ne_top (ENat.coe_ne_top j) (min_le_left ..))
  simp only [le_refl, if_true]
  exact add_le_add le_rfl (ENNReal.div_le_div_right (Nat.cast_le.2 (by gcongr)) _)

def OnTotal.mixingPreservesZeroKnowledge : Prop := ∀ {Keys Published Instance Proof : Type} {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof),
    let Z' := StatefulProver.mixed Z
    (∀ hash keys (secrets : ∀ i, (Z i).Secrets), Z'.possibleRuns hash keys secrets ⊆ ⋃ i, (Z i).possibleRuns hash keys (secrets i)) ∧
    (∀ a b, (∀ i, (Z i).QueryBound a b) → Z'.QueryBound a b) ∧
    (∀ idle (active : ℕ), (∀ i, (Z i).WorksAtMost idle active) → Z'.WorksAtMost idle active) ∧
    ∀ index simulator N ζ, (∀ i, (Z i).IsZeroKnowledge (total index) simulator N ζ) → Z'.IsZeroKnowledge (total index) simulator N ζ
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.mixingPreservesZeroKnowledge.of (k : Stated.mixingPreservesZeroKnowledge) : OnTotal.mixingPreservesZeroKnowledge := fun {_ _ _ _ _} => have k := @k _ _ _ _ _; fun Z => (k Z).imp_right (·.imp_right (·.imp_right fun k _ => k _))
theorem Back.mixingPreservesZeroKnowledge (new : Surface.New.mixingPreservesZeroKnowledge) : OnTotal.mixingPreservesZeroKnowledge := by
  intro Keys Published Instance Proof m Z
  obtain ⟨a, b, c, d⟩ := new fun i => (Z i).pull id
  exact ⟨by simp only [runs]; exact a, b, c, fun index S N ζ zk => toOld fun j => ⟨_, d index S _ fun i => toNewAt (zk i) j, fun _ _ => by simp⟩⟩

def OnTotal.abortingAndPrecomputingPreserveZeroKnowledge : Prop := ∀ {Keys Published Instance Proof : Type},
    (∃ lift : StatefulSimulator Keys Published Instance Proof → StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N a b : ℕ),
      let Follows (Z' : StatefulProver Keys Published (Option Instance) (Option Proof)) (own : Z'.Secrets → Z.Secrets) : Prop :=
        (let shown (step : Option Instance × Option Proof) : Bool := step ≠ (none, none)
        ∀ hash keys secrets published steps, (published, steps) ∈ Z'.possibleRuns hash keys secrets →
          ∃ disclosed, (published, disclosed) ∈ Z.possibleRuns hash keys (own secrets) ∧ steps.filter shown = disclosed.map (Prod.map some some)) ∧
        (Z.QueryBound a b → Z'.QueryBound a b) ∧
        ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
          let ζ' t t' k := ζ t t' (min k N)
          Z.IsZeroKnowledge (total index) simulator N ζ → Z'.IsZeroKnowledge (total index) (lift simulator) N' ζ'
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result (numbers : List ℕ),
      let coins (i : ℕ) := numbers.getD i 0
      (result, numbers) ∈ (A.withDraws.run hash).support → (A.withCoins coins).evaluate hash = result
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.abortingAndPrecomputingPreserveZeroKnowledge.of (k : Stated.abortingAndPrecomputingPreserveZeroKnowledge) : OnTotal.abortingAndPrecomputingPreserveZeroKnowledge := fun {_ _ _ _} => have k := @k _ _ _ _; k.imp_left (·.imp fun _ k Z N a b => (k Z N a b).imp (·.imp_right (·.imp_right fun k _ => k _)) (·.imp_right (·.imp_right fun k _ => k _)))
theorem Back.abortingAndPrecomputingPreserveZeroKnowledge (new : Surface.New.abortingAndPrecomputingPreserveZeroKnowledge) : OnTotal.abortingAndPrecomputingPreserveZeroKnowledge := by
  intro Keys Published Instance Proof
  obtain ⟨⟨lift, a⟩, b⟩ := @new Keys Published Instance Proof
  refine ⟨⟨lift, fun Z N a' b' => ?_⟩, b⟩
  obtain ⟨⟨c, d, e⟩, c', d', e'⟩ := a (Z.pull id) N a' b'
  have u := aborting_pull Z N b'
  have v := precomputing_pull Z id N
  refine ⟨⟨?_, fun q => queryBound_push _ (u ▸ d q), fun index S ζ N' zk => toOld fun j => ⟨_, u ▸ raise (e index S _ (toNew zk)) j, fun _ _ => ?_⟩⟩, ?_, fun q => queryBound_push _ (v ▸ d' q),
    fun index S ζ N' zk => toOld fun j => ⟨_, v ▸ raise (e' index S _ (toNew zk)) j, fun _ _ => ?_⟩⟩
  · intro shown hash keys s p l m; rw [runs Z]; exact c hash keys s p l ((runs_cast u).2 (by rw [runs] at m; exact m))
  · simp
  · intro shown hash keys s p l m; rw [runs Z]; exact c' hash keys s p l ((runs_cast v).2 (by rw [runs] at m; exact m))
  · simp

def OnTotal.refusalsPreserveZeroKnowledge : Prop := ∀ {Keys Published Instance Proof Note : Type}
    (note : Published → List (Instance × Proof) → Instance → DeterministicAlgorithm Note) (c : ℕ)
    (few : ∀ published proved x, (note published proved x).toRandomized.QueryBound c),
    ∃ lift : StatefulSimulator Keys Published Instance Proof → StatefulSimulator Keys Published (Instance × Bool) (Proof ⊕ Note),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N : ℕ),
      let Z' := Z.testing N note
      (∀ secrets earlier x u, ∃! decision, Z'.Admits secrets earlier (x, decision) u) ∧
      (let withProof : (Instance × Bool) × (Proof ⊕ Note) → Option (Instance × Proof)
          | ((x, _), .inl proof) => some (x, proof)
          | (_, .inr _) => none
      ∀ hash keys secrets published steps, (published, steps) ∈ Z'.possibleRuns hash keys secrets →
        let proved := steps.filterMap withProof
        (∀ x decision answer, ((x, decision), answer) ∈ steps → answer.isLeft = decision) ∧
        (published, proved) ∈ Z.possibleRuns hash keys secrets ∧ proved.length ≤ N) ∧
      (∀ a b, Z.QueryBound a b → Z'.QueryBound a (max b c)) ∧
      ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
        let ζ' t t' k := ζ t (t' + c * k) (min k N)
        Z.IsZeroKnowledge (total index) simulator N ζ → Z'.IsZeroKnowledge (total index) (lift simulator) N' ζ'
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.refusalsPreserveZeroKnowledge.of (k : Stated.refusalsPreserveZeroKnowledge) : OnTotal.refusalsPreserveZeroKnowledge := fun {_ _ _ _ _} => have k := @k _ _ _ _ _; fun note c few => (k note c few).imp fun _ k Z N => (k Z N).imp_right (·.imp_right (·.imp_right fun k _ => k _))
theorem Back.refusalsPreserveZeroKnowledge (new : Surface.New.refusalsPreserveZeroKnowledge) : OnTotal.refusalsPreserveZeroKnowledge := by
  intro Keys Published Instance Proof Note note c few
  obtain ⟨lift, a⟩ := new (Keys := Keys) note c few
  refine ⟨lift, fun Z N => ?_⟩
  obtain ⟨a, b, d, e⟩ := a (Z.pull id) N
  exact ⟨a, by rw [runs Z, runs (Z.testing N note)]; exact b, d, fun index S ζ N' zk => toOld fun j => ⟨_, raise (e index S _ (toNew zk)) j, fun _ _ => by simp⟩⟩

theorem Back.proving_steps {K P X Y C I C' O : Type} {Z : Surface.StatefulProver K P X Y} {read : X → Divided C I} {split : Y → Divided C' O} {n h k s p l st}
    (r : (Z.disclosingLater read split n).Reaches h k s p l st) : ((l.map Prod.fst).filterMap Sum.getLeft?).length ≤ n := by
  induction r with
  | start => exact Nat.zero_le _
  | step l _ x _ _ _ _ a _ ih => rcases x with x | x <;> simp only [List.map_append, List.filterMap_append, List.length_append]; exacts [a.1, ih]

theorem Back.delayedDisclosurePreservesProofs (new : Surface.New.delayedDisclosurePreservesProofs) : Stated.delayedDisclosurePreservesProofs := by
  intro Keys Published X Proof Common Item Common' Own Z read split steps
  obtain ⟨⟨a, -⟩, b⟩ := new (Z.pull id) read split steps
  have u := disclosingLater_pull Z id read split steps
  refine ⟨fun _ _ q => queryBound_push _ (u ▸ a _ _ q), ?_⟩
  intro ps un hash keys t' k session v m
  have r := (runs_cast u).2 ((runs_pull (f := id)).2 ⟨_, _, session, rfl, v, m, rfl, rfl⟩)
  obtain ⟨early, c, d, e⟩ := b hash keys session.secrets.1 session.secrets.2 _ _ r
  have short : early.length ≤ steps := by
    obtain ⟨_, r⟩ := r
    refine le_trans (le_of_eq ?_) (proving_steps r)
    rw [← List.length_map (f := un), ← show v.proofs.filterMap ps = _ from d, List.filterMap_map, List.length_filterMap_eq_countP, List.length_filterMap_eq_countP]
    exact List.countP_congr fun | (.inl _, _), _ => Iff.rfl | (.inr _, _), _ => Iff.rfl
  obtain ⟨s, f, all, g, i, rfl⟩ := runs_exact c t' short
  exact ⟨s, f, all, g, i.symm, d, fun n item (_, _) m => e n item _ _ m⟩

/-- The second half of the earlier disclosureNeedsNoQueries. -/
theorem Back.delayedDisclosureNeedsNoQueries (new : Surface.New.delayedDisclosurePreservesProofs) (t : ℕ) {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof) (read : X → Divided Common Item) (split : Proof → Divided Common' Own) :
    (Z.disclosingLater read split t).WorksAtMost (.range .inr) t := by
  have := (new (Z.pull id) read split t).1.2
  rw [disclosingLater_pull] at this; exact this

def OnTotal.sameSimulatorGivesIndistinguishability : Prop := ∀ {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof) (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞),
    let δ t t' k := 2 * ζ t t' k
    Z.IsZeroKnowledge (total index) simulator N ζ → Z'.IsZeroKnowledge (total index) simulator N ζ → Z.IsIndistinguishableFrom Z' (total index) N δ
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.sameSimulatorGivesIndistinguishability.of (k : Stated.sameSimulatorGivesIndistinguishability) : OnTotal.sameSimulatorGivesIndistinguishability := fun {_ _ _ _} => have k := @k _ _ _ _; fun Z Z' _ => k Z Z' _
theorem Back.sameSimulatorGivesIndistinguishability (new : Surface.New.sameSimulatorGivesIndistinguishability) : OnTotal.sameSimulatorGivesIndistinguishability := by
  intro Keys Published Instance Proof Z Z' index simulator N ζ
  intro δ a b t t' k c first second
  let F : Bool → Surface.StatefulProver Keys Published Instance Proof := fun | true => Z.pull id | false => Z'.pull id
  have alike := new F index simulator _ fun | true => toNewAt a k | false => toNewAt b k
  let env (x : Z.Session t' (min k N) × Z'.Session t' (min k N)) (v) : Option (Instance × ∀ j, (F j).Witness) :=
    (x.1.environment v).bind fun y => (x.2.environment v).map fun y' => (y.1, fun | true => y.2 | false => y'.2)
  let sec (x : Z.Session t' (min k N) × Z'.Session t' (min k N)) : ∀ j, (F j).Secrets := fun | true => x.1.secrets | false => x.2.secrets
  have both (x : Z.Session t' (min k N) × Z'.Session t' (min k N)) (e : ∀ v, x.1.nextInstance v = x.2.nextInstance v) (v) :
      (env x v).map (fun y => (y.1, y.2 true)) = x.1.environment v ∧ (env x v).map (fun y => (y.1, y.2 false)) = x.2.environment v := by
    have := e v; revert this; simp only [env, StatefulProver.Session.nextInstance]
    rcases x.1.environment v with _ | ⟨y, u⟩ <;> rcases x.2.environment v with _ | ⟨y', u'⟩ <;> rintro ⟨⟩ <;> exact ⟨rfl, rfl⟩
  refine iSup_le fun E => ?_
  let T := {x : Z.Session t' (min k N) × Z'.Session t' (min k N) // let (S, S') := x; S.verifier = S'.verifier ∧ S.proofs = S'.proofs ∧ ∀ view, S.nextInstance view = S'.nextInstance view}
  have fine (x : T) (p) : (asTree (env x.1) (x.1.1.verifier p) x.1.1.proofs { key := p }).Fine (fun l y u => ∀ j, (F j).Admits (sec x.1 j) l y (u j)) t' (min k N) [] :=
    asTree_fine (fun v y u e => fun
      | true => x.1.1.fair v _ _ (by rw [← (both x.1 x.2.2.2 v).1, e]; rfl)
      | false => x.1.2.fair v _ _ (by rw [← (both x.1 x.2.2.2 v).2, e]; rfl)) _ _ _ _ { key := p } (x.1.1.bounded p) x.1.1.few
  let A : Surface.MaliciousVerifier Keys (∀ j, (F j).Secrets) Published (Instance × ∀ j, (F j).Witness) Proof Bool t t' (min k N) :=
    ⟨Keys × T, fun keys => ⟨(c keys).1 >>= fun x => pure (sec x.1, keys, x), bound_bind (n := 0) (c _).2 fun _ => trivial⟩,
      fun s p => ⟨ofTree (fun v => decide (some (s.1, s.2.1.1.verifier, v) ∈ E)) _, ofTree_bound _ (fine s.2 p)⟩⟩
  have z := (le_iSup _ {some true}).trans (alike t t' _ A true false)
  simp only [le_refl, if_true] at z
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;>
    refine lintegral_congr fun h => (event ..).trans (.trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm) <;>
    simp only [first, second] <;> rw [run_after, total, DeterministicAlgorithm.evaluate_map] <;>
    simp only [run_realGame, A, Function.comp, id, Option.elim_some, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.map_bind] <;> erw [bind_first] <;>
    refine congrArg _ (funext fun x => ?_) <;> obtain ⟨⟨S, S'⟩, e⟩ := x <;>
    simp only [RandomizedAlgorithm.run_bind, run_real, PMF.map_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_map] <;>
    refine congrArg _ (funext fun y => ?_) <;> erw [run_ofTree h _ _ _ _ _ { key := y.1 } (fine ⟨(S, S'), e⟩ y.1)]
  · erw [← funext fun v => (both (S, S') e.2.2 v).1, ← steps_map id (fun _ (u : ∀ j, (F j).Witness) => (u true : Z.Witness)) (env := env (S, S')) (make' := fun s x u => (Z.prove (index.evaluate h) s x (u true)).run h) (answer' := plain h)
      (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => Eq.symm (PMF.map_id _)), asTree_seen (w := { key := y.1 }), PMF.bind_map, PMF.map_comp]
    exact congrArg _ (funext fun v => congrArg PMF.pure (by simp))
  · erw [← e.1, ← e.2.1, ← funext fun v => (both (S, S') e.2.2 v).2, ← steps_map id (fun _ (u : ∀ j, (F j).Witness) => (u false : Z'.Witness)) (env := env (S, S')) (make' := fun s x u => (Z'.prove (index.evaluate h) s x (u false)).run h) (answer' := plain h)
      (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => Eq.symm (PMF.map_id _)), asTree_seen (w := { key := y.1 }), PMF.bind_map, PMF.map_comp]
    exact congrArg _ (funext fun v => congrArg PMF.pure (by simp))

namespace Back
variable {K P X W Y O State : Type} {index : DeterministicAlgorithm K}
/-- A prover that may be told to do nothing. -/
@[reducible] def idling (Z : Surface.StatefulProver K P X Y) : Surface.StatefulProver K P (Option X) (Option Y) :=
  { Z with
    Witness := Option Z.Witness
    prove k s x u := match x, u with | some x, some u => (fun y => (some y.1, y.2)) <$> Z.prove k s x u | _, _ => pure (none, s)
    Admits s l x u := ∀ y ∈ x, ∃ v ∈ u, Z.Admits s l.reduceOption y v }
@[reducible] def idlingSim (S : StatefulSimulator K P X Y) : StatefulSimulator K P (Option X) (Option Y) :=
  { S with simulateProof s x := x.elim (pure (none, s)) fun x => (fun y => (some y.1, y.2)) <$> S.simulateProof s x }
def skip : Surface.AdaptiveAdversary (Option X × Option W) (Option Y) O → Surface.AdaptiveAdversary (X × W) Y (Option O)
  | .done o => .done (some o)
  | .query i n => .query i fun a => skip (n a)
  | .sample b n => .sample b fun a => skip (n a)
  | .send (none, _) n => skip (n none)
  | .send (some _, none) _ => .done none
  | .send (some x, some u) n => .send (x, u) fun π => skip (n (some π))
theorem skip_bound {A : Surface.AdaptiveAdversary (Option X × Option W) (Option Y) O} : ∀ {t k}, A.Bound t k → (skip A).Bound t k := by
  induction A with
  | done => exact fun _ => trivial
  | query _ _ ih => exact fun b => ⟨b.1, fun a => ih a (b.2 a)⟩
  | sample _ _ ih => exact fun b a => ih a (b a)
  | send x _ ih => rcases x with ⟨_ | x, _ | u⟩ <;> intro t k b; exacts [bound_mono (Nat.sub_le ..) (ih _ (b.2 _)), bound_mono (Nat.sub_le ..) (ih _ (b.2 _)), trivial, ⟨b.1, fun a => ih _ (b.2 _)⟩]
theorem run_skip {Ok : List X → X → W → Prop} (h pr) (mk : State → X → W → RandomizedAlgorithm (Y × State)) (mk' : State → Option X → Option W → RandomizedAlgorithm (Option Y × State))
    (a : ∀ s u, mk' s none u = pure (none, s)) (b : ∀ s x u, mk' s (some x) (some u) = (fun y => (some y.1, y.2)) <$> mk s x u) (A : Surface.AdaptiveAdversary (Option X × Option W) (Option Y) O) :
    ∀ l s, (A.interact (fun l x u => ∀ y ∈ x, ∃ v ∈ u, Ok l.reduceOption y v) pr mk' l s).run h = (((skip A).interact Ok pr mk l.reduceOption s).run h).map Option.join := by
  induction A with
  | done => intro l s; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro l s; rw [skip, run_query, run_query]; exact ih ..
  | sample _ _ ih => intro l s; rw [skip, run_sample, run_sample, PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
  | send x _ ih =>
    intro l s; rcases x with ⟨_ | x, u⟩
    · rw [skip, run_send, if_pos (by simp), a, RandomizedAlgorithm.run_pure, PMF.pure_bind, ih]; simp [List.reduceOption_append]
    rcases u with _ | u
    · rw [skip, run_send, if_neg (by simp)]; exact Eq.symm (PMF.pure_map ..)
    rw [skip, run_send, run_send]; simp only [Option.mem_def, Option.some.injEq, forall_eq', exists_eq_left']; split
    · rw [b, RandomizedAlgorithm.run_map, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => (ih ..).trans (by simp [List.reduceOption_append]))
    · exact Eq.symm (PMF.pure_map ..)
theorem idling_zk {Z : Surface.StatefulProver K P X Y} {S ζ} (zk : Z.IsZeroKnowledge index S ζ) : (idling Z).IsZeroKnowledge index (idlingSim S) ζ := by
  refine zk_new.2 fun t t' k A => ?_
  let A' : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y (Option Bool) t t' k := ⟨A.State, A.firstStage, fun s p => ⟨skip (A.secondStage s p).1, skip_bound (A.secondStage s p).2⟩⟩
  refine le_trans (le_of_eq ?_) ((distance_map Option.join _ _).trans (zk_any zk A'))
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;>
    simp only [RandomizedAlgorithm.run_map, run_realGame, run_idealGame, A', PMF.map_bind] <;>
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  · exact run_skip h _ _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ [] _
  · exact run_skip h _ (fun own x _ => S.simulateProof own x) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ [] _
variable {ι : Type} {W : ι → Type}
/-- One verifier with an environment for each member. -/
def shared (env : ∀ i, InstanceView P X Y → Option (X × W i)) (g : InstanceView P X Y → O) : InstanceVerifier X Y → ℕ → InstanceView P X Y →
    Surface.AdaptiveAdversary ((ι → Option X) × ∀ i, Option (W i)) (Option X × Option Y) O
  | .stop, _, v | .requestProof _, 0, v => .done (g v)
  | .query x n, r, v => .query x fun a => shared env g (n a) r { v with trace := v.trace ++ [(x, a)] }
  | .sample b n, r, v => .sample b fun a => shared env g (n a) r { v with randomDraws := v.randomDraws ++ [a.val] }
  | .requestProof n, r + 1, v => .send (fun i => (env i v).map (·.1), fun i => (env i v).map (·.2)) fun
    | (some x, some π) => shared env g (n x π) r { v with proofs := v.proofs ++ [(x, π)] }
    | _ => .done (g v)
theorem shared_bound {env : ∀ i, InstanceView P X Y → Option (X × W i)} {g : InstanceView P X Y → O} (V : InstanceVerifier X Y) : ∀ t r k v, V.QueryBound t → r ≤ k → (shared env g V r v).Bound t k := by
  induction V with
  | stop => exact fun _ _ _ _ _ _ => by rw [shared]; trivial
  | query _ _ ih => exact fun t r k v a b => by rw [shared]; exact ⟨a.1, fun d => ih d _ _ _ _ (a.2 d) b⟩
  | sample _ _ ih => exact fun t r k v a b => by rw [shared]; exact fun d => ih d _ _ _ _ (a d) b
  | requestProof _ ih =>
    rintro t (_ | r) k v a b <;> rw [shared]; · trivial
    exact ⟨by omega, fun | (some x, some π) => ih _ _ _ _ _ _ (a x π) (by omega) | (none, _) => trivial | (some _, none) => trivial⟩
theorem run_shared (Z : ι → StatefulProver K P X Y) (m i keys h s) (env : ∀ i, InstanceView P X Y → Option (X × (Z i).Witness)) (g : InstanceView P X Y → O)
    (few : ∀ v, (Set.range fun i => (env i v).map (·.1)).ncard ≤ m) (fair : ∀ v x u, env i v = some (x, u) → (Z i).Admits (s i) (v.proofs.map (·.1)) x u) (V : InstanceVerifier X Y) :
    let Z' := Surface.StatefulProver.hiddenAmong (fun i => idling ((Z i).pull id)) m i
    ∀ r v l st, (l.map (· i)).reduceOption = v.proofs.map (·.1) → ((shared env g V r v).interact (Z'.Admits s) (fun _ _ => none) (Z'.prove keys) l st).run h =
      (V.steps uniform (plain h) (fun s x u => ((Z i).prove keys s x u).run h) (env i) r v st).map (some ∘ g) := by
  intro Z'
  induction V with
  | stop => intro r v l st _; rw [shared, InstanceVerifier.steps]; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro r v l st e; simp only [shared, InstanceVerifier.steps, run_query, bind, PMF.pure_bind]; exact ih _ _ _ _ _ e
  | sample _ _ ih => intro r v l st e; simp only [shared, InstanceVerifier.steps, bind, PMF.map_bind]; erw [run_sample]; exact congrArg _ (funext fun a => ih _ _ _ _ _ e)
  | requestProof _ ih =>
    rintro (_ | r) v l st e <;> rw [shared, InstanceVerifier.steps]; · exact Eq.symm (PMF.pure_map ..)
    erw [run_send, if_pos ⟨few v, fun y a => by
      obtain ⟨⟨x, u⟩, d, rfl⟩ := Option.map_eq_some_iff.1 a
      exact ⟨u, by simp [d], e ▸ fair v x u d⟩⟩]
    simp only [Z', Surface.StatefulProver.hiddenAmong]
    rcases d : env i v with _ | ⟨x, u⟩
    · simp only [Option.map_none, pure_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]; exact Eq.symm (PMF.pure_map ..)
    simp only [Option.map_some, bind_map_left, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
    erw [PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ _ _ _ _ _ (by simp [d, ← e, List.reduceOption_append]))
theorem inhabited {α : Type} (a : RandomizedAlgorithm α) : Nonempty α := by
  induction a with
  | done x => exact ⟨x⟩
  | query _ _ ih => exact ih default
  | sample _ _ ih => exact ih 0
end Back

def OnTotal.fewInstancesLeakLittle : Prop := ∀ {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof) (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞)
    (hidden : ∀ i, (Z i).IsZeroKnowledge (total index) simulator N ζ)
    (t t' k m : ℕ) (adversary : Keys → Bounded t
      {x : ∀ i, (Z i).Session t' (min k N) // (∀ i, (x i).verifier = (x 0).verifier ∧ (x i).proofs = (x 0).proofs) ∧ ∀ view, {y | ∃ i, (x i).nextInstance view = y}.ncard ≤ m})
    (guess : Keys → (Published → InstanceVerifier Instance Proof) → InstanceView Published Instance Proof → Fin (l + 1)),
    let game (i : Fin (l + 1)) : RandomizedAlgorithm Prop := do
      let some (keys, x) ← afterIndexer (total index) adversary | pure False
      let view ← (x.val i).real keys
      pure (guess keys (x.val i).verifier view = i)
    (∑ i, Prob (game i) {won | won}) / (l + 1) ≤ m ^ k / (l + 1) + ζ t t' k
/-- It is the earlier statement at indexers that don't refuse. -/
theorem OnTotal.fewInstancesLeakLittle.of (k : Stated.fewInstancesLeakLittle) : OnTotal.fewInstancesLeakLittle := fun {_ _ _ _ _} => have k := @k _ _ _ _ _; fun Z _ => k Z _
theorem Back.fewInstancesLeakLittle (new : Surface.New.fewInstancesLeakLittle) : OnTotal.fewInstancesLeakLittle := by
  intro Keys Published Instance Proof l Z index simulator N ζ hidden t t' k m adversary guess
  intro game
  have pos : 0 < m := by
    obtain ⟨x⟩ := inhabited (adversary (index.evaluate default)).1
    obtain ⟨y⟩ := inhabited ((Z 0).start (index.evaluate default) (x.1 0).secrets)
    exact lt_of_lt_of_le ((Set.ncard_pos (Set.finite_range _)).2 (Set.range_nonempty _)) (x.2.2 { key := y.1 })
  let T := {x : ∀ i, (Z i).Session t' (min k N) // (∀ i, (x i).verifier = (x 0).verifier ∧ (x i).proofs = (x 0).proofs) ∧ ∀ view, {y | ∃ i, (x i).nextInstance view = y}.ncard ≤ m}
  have := new (fun i => idling ((Z i).pull id)) index _ _ (fun i => idling_zk (toNewAt (hidden i) k)) t t' (min k N) m pos
    ⟨Keys × T, fun keys => ⟨(adversary keys).1 >>= fun x => pure (fun i => (x.1 i).secrets, keys, x), bound_bind (n := 0) (adversary _).2 fun _ => trivial⟩,
      fun s p => ⟨shared (fun i => (s.2.1 i).environment) (guess s.1 (s.2.1 0).verifier) ((s.2.1 0).verifier p) (s.2.1 0).proofs { key := p },
        shared_bound _ _ _ _ _ ((s.2.1 0).bounded p) (s.2.1 0).few⟩⟩
  simp only [le_refl, if_true] at this
  refine le_of_eq_of_le (congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (add_le_add
    (ENNReal.div_le_div_right (pow_le_pow_right₀ (by exact_mod_cast pos) (min_le_left ..)) _) le_rfl))
  refine lintegral_congr fun h => .trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm
  simp only [game]; rw [run_after, total, DeterministicAlgorithm.evaluate_map]
  simp only [run_realGame, Function.comp, id, Option.elim_some, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.map_bind, run_real]
  erw [bind_first]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  erw [run_shared Z m i _ h (fun i => (x.1 i).secrets) _ _ x.2.2 (x.1 i).fair _ _ { key := y.1 } [] _ rfl]
  rw [(x.2.1 i).1, (x.2.1 i).2, PMF.map_comp]
  exact congrArg _ (funext fun v => congrArg PMF.pure (by simp))
end Statements
