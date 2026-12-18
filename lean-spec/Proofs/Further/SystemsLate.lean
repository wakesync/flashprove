-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployRuns
import Proofs.Goals.ExtraLateStarts

/-! Batch provers that start late act as those that start together, behind a layer that shows them late. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Further.Late
open Statements Proofs.Extra.Lift Proofs.Core.At Proofs.Tied Function
variable {K : ValidityChecker} {T : Translator K} (z : SharedParameters K T) (J : JointProvers fun i => (z.member i).iop) (secrets : Set (∀ i, (z.member i).iop.Secrets))

abbrev Keys : Type := ∀ i, (z.member i).iop.Keys
abbrev Own : Type := Σ i, DisclosedStep (z.member i).iop
abbrev server (i) := (z.member i).translated.batchProver (z.member i).onTensors.IsValid (J.provers i) (z.member i).chosen .univ
def showing : Showing (Fin (z.last + 1) → Publication) (Own z) (Fin (z.last + 1) ⊕ Own z) Publication StepAnswer (Publication × StepAnswer) (fun i => DisclosedStep (z.member i).iop) 0 0 :=
  ⟨fun | .inl i => .start i | .inr ⟨i, t⟩ => .serve i t, Sigma.mk, fun c => (c, Fin.elim0, Fin.elim0), fun c => (c, c.2, []), Prod.mk⟩
abbrev making (x : ∀ i, (z.member i).iop.Secrets) (keys : Keys z) : Making (List ProofRequest) Publication StepAnswer (Publication × StepAnswer) (fun i => DisclosedStep (z.member i).iop) 0 0 :=
  ⟨J.Shared, Unit, fun i => (J.provers i).Memory, 0, Fin.elim0, Fin.elim0, J.draw, fun a i => (J.provers i).startBatchProver (x i) (J.use a i), Fin.elim0, (·.elim0), Fin.elim0, fun i => (server z J i).prove (keys i)⟩

theorem prove_eq (x keys) (s : (making z J x keys).Lazy) (t u) : (z.staggeredProver J secrets).prove keys (x, s.1, s.2.1, s.2.2.1) t u =
    (fun r => (r.1, x, r.2.1, r.2.2.1, r.2.2.2.1)) <$> (making z J x keys).turn (showing z) s ((showing z).move t) u := by
  obtain ⟨a, b, latest, r⟩ := s
  obtain i | ⟨i, t⟩ := t <;> simp only [SharedParameters.staggeredProver, showing, Making.turn, map_bind, map_pure, bind_assoc, pure_bind] <;> rfl

theorem acts (x keys k h) : ((showing z).layer (Keys z)).Acts (Z := z.batchProver J secrets) (Z' := z.staggeredProver J secrets) (fun _ _ u => some u) x x keys k h := by
  refine late_acts (showing z) (Z := z.batchProver J secrets) (Z' := z.staggeredProver J secrets) (making z J x.1 keys) id (fun s => (x.1, s.1, s.2.1, s.2.2.1)) id
    (fun a => inOrder ((making z J x.1 keys).first a)) (fun a => firsts_inOrder _ h) (RandomizedAlgorithm.run_bind ..)
    (fun _ _ _ => (congrArg _ (prove_eq ..)).trans (RandomizedAlgorithm.run_map ..)) ?_ (fun _ _ _ _ => RandomizedAlgorithm.run_bind ..) ?_
  · simp only [SharedParameters.batchProver, jointBatchProver, Making.eager, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map, inOrder, PMF.pure_bind]
    refine congrArg _ (funext fun a => congrArg _ (funext fun g => ?_))
    congr
  · rintro l t u - (⟨e, -⟩ | ⟨e, -⟩) <;> exact e.elim0

theorem pass_eq : (showing z).pass = Sum.getRight? := funext fun | .inl _ | .inr ⟨_, _⟩ => rfl

theorem fair (x keys) {k' k} (le : k' ≤ k) : ((showing z).layer (Keys z)).Fair (fun _ _ u => some u) keys ((z.staggeredProver J secrets).Admits x) ((z.batchProver J secrets).Admits x) k' k (showing z).Inv :=
  (showing z).fair id le fun l t u y ok e => by rw [pass_eq] at *; exact ok y e

theorem beneath {n k} (session : (z.staggeredProver J secrets).Session n k) (keys h) : ∀ v ∈ ((session.real keys).run h).support,
    ∃ below : (z.batchProver J secrets).Session n k, below.secrets = session.secrets ∧ ∃ w ∈ ((below.real keys).run h).support,
      (∀ i a, (.inl i, a) ∈ v.proofs → a = (w.key i, (w.key i).strings, [])) ∧ (∀ i t c a, (.inr ⟨i, t⟩, c, a) ∈ v.proofs → c = w.key i) ∧
      ∀ i, (v.proofs.filterMap fun (step, _, answer) => step.getRight?.bind fun ⟨j, step⟩ => if h : j = i then some (h ▸ step, answer) else none) =
        w.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none := fun v m => by
  obtain ⟨below, e, w, seen, -, -, -, _, rfl, all, a, b, c⟩ := Layer.beneath session (fair z J secrets session.secrets keys le_rfl) (acts ..) v m
  refine ⟨below, e, w, seen, ?_⟩
  rw [a, b]
  refine ⟨fun _ _ m => ?_, fun _ _ _ _ m => ?_, fun i => ?_⟩
  iterate 2 obtain ⟨⟨_, _ | _⟩, -, ⟨⟩⟩ := List.mem_map.1 m <;> rfl
  rw [List.filterMap_map, List.filterMap_filterMap]
  refine List.filterMap_congr fun ⟨t, π⟩ m => ?_
  have := c _ m
  obtain _ | ⟨j, t⟩ := t <;> cases π <;> cases this <;> rfl

section
open Proofs.Serves Proofs.Prover Proofs.Front Proofs.Sites Proofs.Core Proofs.Core.Shared Proofs.Core.Serve Proofs.Framing Proofs.Extra.Lift.Deployed
open scoped Proofs.Own
def Starts [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop :=
  ∀ secrets, ∀ J ∈ joint z (fun i => (I i).iop) secrets, ∀ x ∈ secrets, ∀ hash, ∀ shared ∈ (J.draw.run hash).support, ∀ i,
    ∀ s ∈ (((J.provers i).startBatchProver (x i) (J.use shared i)).run hash).support,
    (s.1.2.weights.key, s.1.2.safeguard.key) = (keysAt (I i).iop hash).1 ∧ ((I i).iop.checkPublished (s.1.1, s.1.2.safeguardCommitment) s.1.2).evaluate hash = true

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.checkPublished in
theorem starts [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) : Starts z fun i => (z.member i).translated := by
  obtain ⟨V, k⟩ := facts z
  rw [k.interpret]
  intro secrets J m x held hash shared a i s b
  obtain ⟨tables, alone, levels, rfl, -, named⟩ := joint_gives k m
  obtain ⟨_, ⟨setup, d, rfl⟩, e⟩ := named x held i
  have pass := labelled_pass setup (z.member i).separators rfl (by rw [d]; exact (k.renews i).1)
  dsimp only at e
  rw [e] at pass
  have r := ready_start pass.1 pass.2.1 pass.2.2 (fun _ md => withShared_mem (plan := ((coOf k tables alone).member i).offline) _ (fun g => mem_inOrder a (numbers z.last i g)) md) _ b
  refine ready_first ⟨r.own, r.opens, r.keys, r.honours, r.renewable, r.some⟩ ?_
  iterate 3 obtain ⟨_, -, b⟩ := mem_bind.1 b
  obtain rfl := mem_pure.1 b; rfl

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.checkPublished HonestProvers.startBatchProver inOrder in
theorem published_pass [KL.Final.Intake] {z : SharedParameters flashProveChecker flashProveTranslator} {own J} (m : J ∈ z.provers own) {hash keys} (made : keys ∈ z.index.evaluate hash) {n k}
    (session : (z.batchProver J own).Session n k) : ∀ w ∈ ((session.real keys).run hash).support, ∀ i,
    ((w.key i).2.weights.key, (w.key i).2.safeguard.key) = (keys i).commitKeys ∧ ((z.member i).iop.checkPublished ((w.key i).1, (w.key i).2.safeguardCommitment) (w.key i).2).evaluate hash = true := fun w seen => by
  obtain rfl : keys = fun i => keysAt (z.member i).iop hash := funext fun i => Option.some.inj ((all_each made i).symm.trans (Proofs.Extra.Deploy.generated_keys ..))
  refine (real_keeps session (Inv := fun c _ => ∀ i, ((c i).2.weights.key, (c i).2.safeguard.key) = (keysAt (z.member i).iop hash).1 ∧
    ((z.member i).iop.checkPublished ((c i).1, (c i).2.safeguardCommitment) (c i).2).evaluate hash = true) (Good := ⊤) (fun s ms i => ?_) (fun _ _ _ _ _ _ a _ _ => ⟨trivial, a⟩) w seen).1.choose_spec
  obtain ⟨shared, a, ms⟩ := mem_bind.1 ms
  obtain ⟨y, b, ms⟩ := mem_bind.1 ms
  obtain rfl := mem_pure.1 ms
  exact starts z own J ((Set.ext_iff.1 (provers_eq own) J).1 m) _ session.secrets.2 hash shared a i _ (mem_inOrder b i)
end

end Proofs.Further.Late
open Statements Proofs.Keys Proofs.Core Proofs.Core.Shared Proofs.Extra.Hold Proofs.Extra.Lift Proofs.Further.Late

attribute [local irreducible] drawSalts withWorkFallback in
theorem Proved.staggeredBatchProversAreCompleteAndHide [KL.Final.Intake] : delta% Statements.Goal.staggeredBatchProversAreCompleteAndHide := by
  obtain ⟨complete, S, hides⟩ := Proved.sharedBatchProversAreCompleteAndHide
  refine ⟨fun z own J m => ⟨?_, fun hash keys made n k session view seen => ?_⟩, fun z => ((showing z).layer _).simulator (S z), fun ι z J own N given t => ?_⟩
  · obtain ⟨V, k⟩ := facts z
    have cheap : ∀ I, I = interps z V → ∀ own, ∀ J ∈ joint z (fun i => (I i).iop) own, J.draw.QueryBound 0 ∧ ∀ i, ∃ l : Prop, l ∧ Cheap (J.provers i) l := by
      rintro _ rfl own J m
      refine ⟨((serves_at k).2 own J m).2.1, fun i => ?_⟩
      obtain ⟨tables, alone, levels, rfl, -⟩ := joint_gives k m
      exact ⟨_, (k.renews i).1, Proofs.Framing.cheap_framed (tables i) (.inr (k.planned i)) ..⟩
    obtain ⟨draw, c⟩ := cheap _ k.interpret own J ((Set.ext_iff.1 (provers_eq own) J).1 m)
    choose _ l c using c
    have first {β : Type} {x : RandomizedAlgorithm β} {n} (k : x.QueryBound n) : ∀ made : Option β, (made.elim x pure).QueryBound n
      | none => k
      | some _ => bound_pure _ _
    refine ⟨fun _ _ => bound_before draw fun _ => bound_pure .., fun keys ⟨x, a, b, latest⟩ t u => ?_⟩
    have start i := first (start_few (c i) (x i) (J.use a i)) (b i)
    obtain i | ⟨i, t⟩ := t
    · exact bound_before (bound_mono (start i) (by norm_num)) fun _ => bound_pure ..
    · exact bound_mono (bound_bind (start i) fun _ => bound_before (service_few (valid := (z.member i).onTensors.IsValid) (bound := (z.member i).chosen) (own := .univ) (c i) (l i) _ _ _ _) fun _ => bound_pure ..) (by norm_num)
  · obtain ⟨below, e, w, seen, a, b, c⟩ := beneath z J own session keys hash view seen
    refine ⟨w.key, fun i => ?_⟩
    obtain ⟨one, pass⟩ := ((complete z).2.2.2 own J m).2.2.2 hash keys made n k below w seen i
    exact ⟨one, (published_pass m made below w seen i).1, (published_pass m made below w seen i).2, a i, b i, by rw [c i, ← e]; exact pass⟩
  · exact hides_behind (fun a => a) (Z' := fun a => (z a).staggeredProver (J a) (own a)) (fun a => (showing (z a)).layer (Keys (z a))) (hides ι z J own N given t) id (fun _ _ => le_rfl)
      fun a x keys _ => ⟨x, _, _, fair (z a) (J a) (own a) x keys le_rfl, fun h _ => acts (z a) (J a) (own a) x keys _ h⟩
