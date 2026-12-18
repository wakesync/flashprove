-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Guess
import Proofs.Extra.Hiding
import Proofs.Extra.Idle
import Proofs.Extra.LiftDrawn
import Proofs.Extra.LiftHeld
import Proofs.Extra.SeedsTop
import Proofs.Extra.ShowServices
import Proofs.Family.OneBack
import Proofs.Further.MalformedTesting
import Proofs.Stated.PublishedRunning

/-! The theorems for one prover, from those for families. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
open Statements Proofs Proofs.Family Proofs.Core.At Proofs.Extra.Lift

set_option smartUnfolding false in
theorem Bridged.oneSimulatorMakesProversIndistinguishable : delta% Statements.Stated.oneSimulatorMakesProversIndistinguishable := by
  intro Keys K X Pf Z Z' index S N ζ a b n n' k c
  have := Extra.lookAlike (one_hides a) (one_hides b) 0 n n' k (alone () c)
  rw [Nat.zero_add] at this
  refine le_trans (le_of_eq ?_) ((distance_map (Option.map fun y => y.2) _ _).trans this)
  refine congrArg₂ statisticalDistance (congrArg Prob ?_) (congrArg Prob ?_) <;> dsimp only <;> erw [run_alone, bind_map_left, map_bind, ← drop_log] <;>
    refine bind_congr fun | (none, _) => rfl | (some (keys, ⟨(u, v), e⟩), _) => ?_
  · exact Eq.trans (by rfl) (map_bind (m := RandomizedAlgorithm) ..).symm
  · exact Eq.trans (by simp only [show u.verifier = v.verifier from e.1]; rfl) (map_bind (m := RandomizedAlgorithm) ..).symm

theorem Bridged.secretSeedsKeepGuarantees : delta% Statements.Stated.secretSeedsKeepGuarantees := fun Z F idle =>
  let ⟨a, b⟩ := Proved.secretSeedsPreserveGuarantees (Parameters := Unit) (fun _ => Z) F fun _ => idle
  ⟨a (), fun _ _ _ _ _ _ _ _ z i q w => hides_one (b _ _ _ _ _ _ _ _ (one_hides z) fun _ => ⟨q, w, i⟩)⟩

theorem Bridged.mixingKeepsGuarantees : delta% Statements.Stated.mixingKeepsGuarantees := by
  intro Keys K X Pf m Z
  obtain ⟨a, b⟩ := (Proved.mixingPreservesGuarantees (Parameters := Unit) (fun _ => m) fun _ => Z).1 ()
  refine ⟨a, b, fun idle t => (Proved.disclosingNeedsNoQueries t).2.2.2 Z idle, fun index S N ζ zk => hides_eq.2 fun n n' k c => iSup_le fun E => ?_⟩
  let below (i) (keys : Keys) : Bounded n ((Z i).Session n' (min k N)) := ⟨(c keys).1 >>= fun c =>
    pure ((asPlay (moved c (c.secrets i) (fun _ u => u i) fun _ _ _ a => a i)).pad {v | some (keys, c, v) ∈ E}).session, bound_bind (n := 0) (c keys).2 fun _ => trivial⟩
  let out {i} (y : Option (Keys × (Z i).Session n' (min k N) × InstanceView K X Pf)) : Prop := y.elim (none ∈ E) (Odd ·.2.2.randomDraws.length)
  have z i := max_le_iff.1 ((le_iSup _ {won | won}).trans ((distance_map out _ _).trans (hides_eq.1 (zk i) n n' k (below i))))
  have event {α : Type} (p : RandomizedAlgorithm α) (E : Set α) : Prob p E = Prob ((· ∈ E) <$> p) {won | won} :=
    MeasureTheory.lintegral_congr fun h => by rw [RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]; rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) (max_le (drawn_le fun i => (z i).1) (drawn_le fun i => (z i).2)) <;>
    refine (event ..).trans (congrFun (prob_congr fun h => ?_) _) <;>
    simp only [RandomizedAlgorithm.run, map_bind, run_after] <;> rcases index.evaluate h with _ | keys <;>
    simp only [below, out, Option.elim_none, Option.elim_some, map_pure, map_bind, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] <;>
    rw [PMF.bind_comm (PMF.uniformOfFintype _)] <;> refine congrArg _ (funext fun c => ?_)
  · rw [drawn_real, PMF.bind_bind]
    exact congrArg _ (funext fun i => Eq.symm ((Play.real_pad ..).trans (by rw [asPlay_real, PMF.bind_map]; rfl)))
  · refine (PMF.bind_const (uniform m) _).symm.trans (congrArg _ (funext fun i => Eq.symm ((Play.ideal_pad ..).trans ?_)))
    rw [moved_ideal c (x := c.secrets i) (ω := fun _ u => u i) (ok := fun _ _ _ a => a i), asPlay_ideal, PMF.bind_map]; rfl

theorem Bridged.abortingAndPrecomputingKeepGuarantees : delta% Statements.Stated.abortingAndPrecomputingKeepGuarantees :=
  let ⟨⟨lift, k⟩, r⟩ := Proved.abortingAndPrecomputingPreserveGuarantees
  ⟨⟨lift, fun Z N a b => let ⟨u, v⟩ := k Unit _ _ _ _ (fun _ => Z) (fun _ => N) a b
    ⟨⟨(u.1 ()).1, (u.1 ()).2, fun _ _ _ s z => hides_one (u.2 _ _ _ N (fun _ => s) (fun _ => le_rfl) (one_hides z))⟩,
      (v.1 ()).1, (v.1 ()).2, fun _ _ _ s z => hides_one (v.2 _ _ _ N (fun _ => s) (fun _ => le_rfl) (one_hides z))⟩⟩, r⟩

section
open Proofs.Extra.Hold
attribute [local irreducible] drawSalts withWorkFallback
theorem Proofs.Family.batch_stays {P : HolographicProtocol} {valid H bound own h keys state x u y} (m : y ∈ (((P.batchProver valid H bound own).prove keys state (some x) u).run h).support) : y.2 = state := by
  obtain ⟨_, -, m⟩ := mem_then m
  obtain ⟨_, -, m⟩ := mem_then m
  obtain ⟨_, -, m⟩ := mem_then m
  cases mem_pure m; rfl

open Statements in
def Statements.Earlier.onlyRenewalStepsChangeTheState : Prop :=
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicProtocol) (R : IndexedRelation) (spec : R.Spec)
        model constraints request H join,
      let provider : (P.compile spec model constraints request).Provider :=
        P.provider H join
      Keeps provider.stateful ∅ ∧ ∀ b, provider.QueryBound b →
        provider.stateful.QueryBound (2 * b) b) ∧
    (∀ (P : HolographicProtocol) IsValid H bound secrets,
      let Z := P.batchProver IsValid H bound secrets
      Keeps Z {none} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ n (P : Fin n → HolographicProtocol) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = none} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
          discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u)
theorem Single.onlyRenewalStepsChangeTheState : delta% Statements.Earlier.onlyRenewalStepsChangeTheState := by
  refine ⟨fun P R s m c q H j => ⟨?_, fun b ⟨x, y, z⟩ => ⟨fun _ _ => Keys.bound_mono (Keys.bound_bind (x ..) fun _ => Keys.bound_before (y ..) fun _ => Keys.bound_pure ..) (two_mul b).ge, fun _ _ _ _ => z ..⟩⟩,
    fun P v H b o => ⟨?_, fun _ _ _ _ _ _ => ?_⟩, fun n P v b J o => ⟨?_, fun _ _ _ _ _ _ _ => ?_⟩⟩
  · intro h keys state x _ u proof next m
    obtain ⟨_, -, m⟩ := mem_then m
    obtain ⟨_, -, m⟩ := mem_then m
    obtain ⟨_, -, m⟩ := mem_then m
    cases mem_pure m; rfl
  · rintro h keys state (_ | x) ne u proof next m
    exacts [(ne rfl).elim, batch_stays m]
  · simp only [HolographicProtocol.batchProver, discard_bind, discard_pure]
  · rintro h keys state ⟨i, _ | x⟩ ne u proof next m; · exact (ne rfl).elim
    obtain ⟨y, s, m⟩ := mem_then m
    cases mem_pure m
    exact (congrArg (Function.update state i) (batch_stays s)).trans (Function.update_eq_self ..)
  · simp only [jointProver, HolographicProtocol.batchProver, discard_bind, discard_pure, bind_assoc, pure_bind]
end

theorem Bridged.delayedDisclosureGivesTheSameProofs : delta% Statements.Stated.delayedDisclosureGivesTheSameProofs := fun Z read split t => Proved.batchProversDiscloseLater.1 Z read split t

theorem Bridged.disclosureNeedsNoQueries : delta% Statements.Stated.disclosureNeedsNoQueries := fun t =>
  ⟨fun _ _ _ _ _ => Extra.Idle.works (fun _ _ _ _ => trivial) fun _ _ _ _ a => a.1, (Proved.disclosingNeedsNoQueries t).2.2.1⟩

theorem Bridged.refusedInstancesGetNoProof : delta% Statements.Stated.refusedInstancesGetNoProof := fun note c few =>
  let ⟨lift, k⟩ := Proved.refusedRequestsGetNoProof.1
  ⟨lift note, fun Z N => let ⟨u, v, w⟩ := k Unit _ _ _ _ _ (fun _ => Z) (fun _ => N) (fun _ => note) c fun _ => few
    ⟨u (), (v ()).1, (v ()).2, fun _ _ _ s z => hides_one (w _ _ _ N (fun _ => s) (fun _ => le_rfl) (one_hides z))⟩⟩

theorem Bridged.requestsCanBeLeftOut : delta% Statements.Stated.requestsCanBeLeftOut := by
  refine ⟨Further.Testing.rejected, ?_⟩
  rintro claim ⟨P, _, _, _⟩ par ⟨-, ⟨place, -, -, shape⟩, -⟩ IsValid H bound secrets x earlier p kept Z room apart each
  let B := par.shape (P.indexOf p)
  let ok (i : ℕ) (r : ProofRequest) : Prop :=
    (let y := request (0 :: r.prompt) r.output
      if B.track = 1 then B.WellFormedFor y else B.WellFormedFor y → (place p).start (i + (y.text.length + B.question - 1) / 32) = i) ∧
    (P.WellFormed (0 :: r.prompt) r.output → ProofRequest.WellFormed ⟨r.prompt, r.output, 0, 0⟩ claim.spec (par.longest (P.indexOf p))) ∧
    if P.WellFormed (0 :: r.prompt) r.output then IsValid x.val r else r.score = 0
  have reads (l : List ProofRequest) : (P.Admitted p (l.map fun r => ⟨r.prompt, r.output, 0⟩) ∧ ∀ r ∈ l, if P.WellFormed (0 :: r.prompt) r.output then
      IsValid x.val r else r.score = 0) ↔ l.length ≤ B.usableSlots ∧ ∀ i, ∀ r ∈ l[i]?, ok i r := by
    refine (and_congr_left' ((shape p).2 _)).trans ?_
    simp only [BatchLayout.Admits, List.length_map, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, fun i r m => ⟨b i r m, c r (List.mem_of_getElem? m), d r (List.mem_of_getElem? m)⟩⟩,
      fun ⟨a, b⟩ => ⟨⟨⟨a, ?_⟩, fun r m => let ⟨i, e⟩ := List.getElem?_of_mem m; (b i r e).2.1⟩, fun r m => let ⟨i, e⟩ := List.getElem?_of_mem m; (b i r e).2.2⟩⟩
    exact fun i r m => (b i r m).1
  obtain ⟨l, fine, has⟩ := Further.Testing.together B.usableSlots ok kept apart fun item m =>
    let ⟨l, _, _, k⟩ := each item m; let ⟨a, b, c⟩ := k p _ rfl; ⟨l, (reads l).1 ⟨a, b⟩, (c item.1 item.2 (.head _)).1⟩
  refine ⟨l, room, nofun, ?_⟩
  rintro _ _ ⟨⟩
  exact ⟨((reads l).2 fine).1, ((reads l).2 fine).2, fun i r m => ⟨has _ m, let ⟨_, _, _, k⟩ := each _ m; ((k p _ rfl).2.2 i r (.head _)).2⟩⟩

theorem Bridged.fewInstancesTellLittle : delta% Statements.Stated.fewInstancesTellLittle := by
  intro Keys K X Pf l Z index S N ζ hides n n' k m c guess
  have := Proved.instancesTellLittle (Parameters := Unit) (fun _ => index) l (fun i _ => Z i) (fun _ => S) (fun _ => N) ζ (fun i => one_hides (hides i)) 0 n n' k m (alone () c) fun _ => guess
  rw [Nat.zero_add] at this
  refine le_of_eq_of_le (congrArg (· / _) (Finset.sum_congr rfl fun i _ => congrArg (Prob · _) ?_)) this
  erw [run_alone, bind_map_left, ← drop_log]
  exact bind_congr fun | (none, _) => rfl | (some _, _) => rfl
