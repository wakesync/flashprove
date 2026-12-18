-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.JointProvers
import Proofs.Bridge.Protocols
import Proofs.Bridge.Forms
import Proofs.Bridge.EnforcingLemmas
import Proofs.Bridge.Stated.Joint
import Proofs.Stated.PublishedGamesJoint
import Proofs.Stated.PublishedRunning
import Proofs.Stated.PublishedGamesRunning
/-! The theorems on joint provers say the same in both forms. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
attribute [local irreducible] Statements.publishedProtocols drawSalts withWorkFallback
open Surface (ProtocolName)

/-- Both forms quantify over the same names and bounds. -/
theorem over_names {φ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → ProtocolName) → (Fin (last + 1) → Surface.ProofBound) → Prop}
    {ψ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → Published) → (Fin (last + 1) → ChosenProofBound) → Prop}
    (k : ∀ files last name b, φ files last name b ↔ ψ files last (fun i => (name i).old) fun i => (b i).chosen) :
    (∀ files last name b, φ files last name b) ↔ ∀ files last name b, ψ files last name b :=
  ⟨fun a files last name b => by
    obtain ⟨m, rfl⟩ : ∃ m : _ → ProtocolName, name = fun i => (m i).old := ⟨fun i => (name i).new, funext fun i => (name i).old_new.symm⟩
    exact (k files last m fun i => (b i).new).1 (a ..), fun a files last name b => (k ..).2 (a ..)⟩
theorem valids_eq (files) {last} (name : Fin (last + 1) → ProtocolName) :
    (fun i => (Surface.publishedProtocols files (name i)).IsValid) = fun i => ((publishedProtocols files).protocol (name i).old).IsValid :=
  funext fun i => isValid_eq (name i).spec_eq
theorem some_iff {α β} {A : Set α} {f : α → β} : {J | ∃ x ∈ A, J = f x}.Nonempty ↔ A.Nonempty := ⟨fun ⟨_, x, u, _⟩ => ⟨x, u⟩, fun ⟨x, u⟩ => ⟨_, x, u, rfl⟩⟩
theorem all_iff {α β} {A : Set α} {f : α → β} {φ : β → Prop} : (∀ J ∈ {J | ∃ x ∈ A, J = f x}, φ J) ↔ ∀ x ∈ A, φ (f x) :=
  ⟨fun k x u => k _ ⟨x, u, rfl⟩, fun k _ ⟨x, u, e⟩ => e ▸ k x u⟩
/-- A simulator for all provers, in both forms. -/
theorem sim_iff {K K₀ P X Y} (f : K → K₀) (g : K₀ → K) {φ : StatefulSimulator K P X Y → Prop} {ψ : StatefulSimulator K₀ P X Y → Prop}
    (a : ∀ S, φ S → ψ (S.pull g)) (b : ∀ S, ψ S → φ (S.pull f)) : (∃ S, φ S) ↔ ∃ S, ψ S := ⟨fun ⟨_, u⟩ => ⟨_, a _ u⟩, fun ⟨_, u⟩ => ⟨_, b _ u⟩⟩
theorem ex_iff {α β} {φ : α → Prop} {ψ : β → Prop} (f : α → β) (g : β → α) (a : ∀ x, φ x → ψ (f x)) (b : ∀ y, ψ y → φ (g y)) : (∃ x, φ x) ↔ ∃ y, ψ y := ⟨fun ⟨_, u⟩ => ⟨_, a _ u⟩, fun ⟨_, u⟩ => ⟨_, b _ u⟩⟩
theorem recast_iff {K K₀ P P' X Y Y'} (f : K → K₀) (g : K₀ → K) (gP : P' → P) (fP : P → P') (gY : Y' → Y) (fY : Y → Y') {φ : StatefulSimulator K P' X Y' → Prop} {ψ : StatefulSimulator K₀ P X Y → Prop}
    (a : ∀ S, φ S → ψ ((S.recast gP gY).pull g)) (b : ∀ S, ψ S → φ ((S.pull f).recast fP fY)) : (∃ S, φ S) ↔ ∃ S, ψ S := ex_iff _ _ a b
theorem passes_iff {P : HolographicProtocol} {x h keys p l l'} (e : l' = List.map (Prod.map id Surface.StepAnswer.old) l) : P.slim.DisclosedPass x h keys p l ↔
    P.DisclosedPass x h (oldKeys keys).commitKeys (oldKeys keys).indexKey { key := Surface.Publication.old p, proofs := l' } := e ▸ Surface.disclosedPass_old.symm.trans disclosedPass_iff
theorem opened_iff {P : HolographicProtocol} {x h keys p l l'} (e : l' = List.map (Prod.map id (Prod.map Surface.StepAnswer.old id)) l) : P.slim.OpenedPass x h keys p l ↔
    P.OpenedPass x h (oldKeys keys) (Surface.Publication.old p) l' := e ▸ Surface.openedPass_old.symm.trans openedPass_iff
theorem bind_pair {α β β'} {o : Option α} {F : α → β} {F' : α → β'} {g : β' → β} (e : ∀ a, F a = g (F' a)) : (o >>= fun a => pure (F a)) = Option.map g (o >>= fun a => pure (F' a)) := by
  cases o; exacts [rfl, congrArg some (e _)]
macro "picked" : tactic => `(tactic| (refine pick (fun ⟨y, _⟩ => ?_) _; first | exact bind_pair fun _ => rfl | (rcases y with _ | _; exacts [rfl, bind_pair fun _ => rfl])))
abbrev allOld {n} (p : Fin n → Surface.Publication) (i) := (p i).old
abbrev allNew {n} (p : Fin n → Publication) (i) := Surface.Publication.new (p i)

theorem same_joint : Surface.New.jointProversAreCompleteAndZeroKnowledge ↔ Stated.jointProversAreCompleteAndZeroKnowledge := by
  refine over_names fun files last name b => ?_
  rw [← together_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  refine Iff.trans ?_ (and_iff_right (fun i => ProtocolName.weights_iff.1 ((r.1 _).1 ⟨i, rfl⟩).2)).symm
  refine and_congr (forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right' some_iff) ?_
  refine recast_iff oldAll newAll allOld allNew Surface.StepAnswer.old Surface.StepAnswer.new (fun S k x J u => ?_) fun S k x => all_iff.2 fun J u => ?_
  · obtain ⟨c, z⟩ := k x _ ⟨J, u, rfl⟩
    refine ⟨fun h keys m t j s v o => ?_, fun s => sim_old (jointSim ..) all_back index_eq (z s) le_rfl⟩
    cases (keys_mem index_eq).1 m
    obtain ⟨p, l, m, a, d⟩ := of_session (jointSim ..) o s.secrets rfl
    have c := c h s.secrets _ _ m
    rw [a, d]; exact fun i => (c i).imp_right (passes_iff (by picked)).1
  · obtain ⟨c, z⟩ := k x J u
    refine ⟨fun h y p l m => ?_, fun s => sim_new (jointSim ..) all_back index_eq (z s)⟩
    obtain ⟨t, j, s, e, v, o, a, d⟩ := to_session (jointSim ..) m
    have c := c h _ ((keys_mem index_eq).2 rfl) t j s v o
    cases e
    rw [a, d] at c; exact fun i => (c i).imp_right (passes_iff (by picked)).2

theorem same_represent : Surface.New.publishedSharedWeightsRepresentMembers ↔ Stated.publishedSharedWeightsRepresentMembers := by
  refine over_names fun files last name b => ?_
  rw [← together_iff]; refine imp_congr_right fun r => ?_
  have v i := represents_at ((publishedProtocols files).protocol (name i).old) (name i).spec_eq
  refine forall₂_congr fun i M => imp_congr (iff_of_eq (congrArg (KL.Eval.IsMember · M) (name i).spec_eq)) (exists_congr fun w => and_congr some_iff (forall_congr' fun j => ?_))
  exact Iff.rfl

theorem keys_iff {P : HolographicProtocol} {s : ProofStrings} {k : P.slim.Keys} : s.weights.key = k.modelKey ∧ s.safeguard.key = k.constraintsKey ↔ (s.weights.key, s.safeguard.key) = (oldKeys k).commitKeys :=
  Iff.symm (Prod.ext_iff (x := (_, _)) (y := (_, _)))
theorem left_mem {α β γ : Type} {l : List ((α ⊕ β) × γ)} {y a} : (y, a) ∈ leftEntries l ↔ (.inl y, a) ∈ l := by
  induction l with
  | nil => simp [leftEntries]
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> simp [leftEntries, ih]
theorem left_pick {α β γ δ : Type} (f : α × γ → Option δ) (g : (α ⊕ β) × γ → Option δ) (a : ∀ y c, g (.inl y, c) = f (y, c)) (b : ∀ y c, g (.inr y, c) = none) (l) : (leftEntries l).filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> simp [leftEntries, List.filterMap_cons, a, b, ih]
abbrev bothOld := Prod.map Surface.Publication.old Surface.StepAnswer.old
abbrev bothNew := Prod.map Surface.Publication.new Surface.StepAnswer.new
theorem mem_old {α} {l : List (α × Surface.Publication × Surface.StepAnswer)} {y a} : (y, a) ∈ l.map (Prod.map id bothOld) ↔ ∃ a', (y, a') ∈ l ∧ a = bothOld a' :=
  List.mem_map.trans ⟨fun ⟨(_, a'), m, e⟩ => by cases e; exact ⟨a', m, rfl⟩, fun ⟨_, m, e⟩ => ⟨_, m, e ▸ rfl⟩⟩
theorem published_iff {P : HolographicProtocol} {C C'} (s : Surface.SharedProof) : P.slim.checkPublished C C' s = P.checkPublished (C, C') (s.old C') := checkPublished_eq C C' (s.old C')
/-- The rows on one protocol of a staggered run, in the earlier form. -/
def OldPass {n} (P : Fin n → HolographicProtocol) (i) (x : (P i).Secrets) (h : Hash) (keys : (P i).Keys) (p : Publication) (l : List ((Fin n ⊕ Σ j, DisclosedStep (P j)) × Publication × StepAnswer)) (own : List (DisclosedStep (P i) × StepAnswer)) : Prop :=
  (p.2.weights.key, p.2.safeguard.key) = keys.commitKeys ∧ ((P i).checkPublished (p.1, p.2.safeguardCommitment) p.2).evaluate h = true ∧
    (∀ a, (.inl i, a) ∈ l → a = (p, p.2, [])) ∧ (∀ step shown response, (.inr ⟨i, step⟩, shown, response) ∈ l → shown = p) ∧
    (P i).DisclosedPass x h keys.commitKeys keys.indexKey { key := p, proofs := own }
abbrev ownOld {n} (P : Fin n → HolographicProtocol) (i) : (Fin n ⊕ Σ j, DisclosedStep (P j)) × Publication × StepAnswer → Option (DisclosedStep (P i) × StepAnswer)
  | (y, _, response) => do pure (← stepOf i (← y.getRight?), response)
theorem staggered_iff {n} {P : Fin n → HolographicProtocol} {i x h keys p l} : Surface.StaggeredPass (fun i => (P i).slim) i x h keys p l ↔
    OldPass P i x h (oldKeys keys) p.old (l.map (Prod.map id bothOld)) ((l.map (Prod.map id bothOld)).filterMap (ownOld P i)) := by
  refine and_congr (keys_iff (s := p.old.2)) (and_congr (by rw [published_iff]) (and_congr ⟨fun k a m => ?_, fun k a m => ?_⟩ (and_congr ⟨fun k _ _ _ m => ?_, fun k _ _ _ m => ?_⟩ (passes_iff (by picked)))))
  · obtain ⟨a', m', rfl⟩ := mem_old.1 m; rw [k a' m']; rfl
  · exact congrArg bothNew (k _ (mem_old.2 ⟨a, m, rfl⟩))
  · obtain ⟨⟨_, _⟩, m', e⟩ := mem_old.1 m; cases e; exact congrArg _ (k _ _ _ m')
  · exact congrArg Surface.Publication.new (k _ _ _ (mem_old.2 ⟨_, m, rfl⟩))
/-- What a prover has published has an empty slot string, or nothing reads it. -/
theorem OldPass.bare {n} {P : Fin n → HolographicProtocol} {i x h keys p} {l : List _} {own} (k : OldPass P i x h keys p (l.map (Prod.map id bothOld)) own) :
    OldPass P i x h keys (Surface.Publication.new p).old (l.map (Prod.map id bothOld)) own := by
  obtain ⟨a, b, c, d, e⟩ := k
  refine ⟨a, b, fun y m => ?_, fun _ _ _ m => ?_, e⟩
  · have := c y m; obtain ⟨y, -, rfl⟩ := mem_old.1 m; exact congrArg (bothOld ∘ bothNew) this
  · have := d _ _ _ m; obtain ⟨⟨_, _⟩, -, e⟩ := mem_old.1 m; cases e; exact congrArg (Surface.Publication.old ∘ Surface.Publication.new) this
theorem same_staggered : Surface.New.staggeredProversAreCompleteAndZeroKnowledge ↔ Stated.staggeredProversAreCompleteAndZeroKnowledge := by
  refine over_names fun files last name b => ?_
  rw [← together_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  refine recast_iff oldAll newAll id id bothOld bothNew (fun S k x J u => ?_) fun S k x => all_iff.2 fun J u => ?_
  · obtain ⟨c, z⟩ := k x _ ⟨J, u, rfl⟩
    refine ⟨fun h keys m t j s v o => ?_, fun s => sim_old (staggeredSim ..) all_back index_eq (z s) le_rfl⟩
    cases (keys_mem index_eq).1 m
    obtain ⟨p, l, m, a, d⟩ := of_session (staggeredSim ..) o s.secrets rfl
    have c := c h s.secrets _ m
    rw [d]; obtain ⟨q, c⟩ := c; exact ⟨allOld q, fun i => (c i).imp_right staggered_iff.1⟩
  · obtain ⟨c, z⟩ := k x J u
    refine ⟨fun h y l m => ?_, fun s => sim_new (staggeredSim ..) all_back index_eq (z s)⟩
    obtain ⟨t, j, s, e, v, o, a, d⟩ := to_session (staggeredSim ..) m
    have c := c h _ ((keys_mem index_eq).2 rfl) t j s v o
    cases e
    rw [d] at c; obtain ⟨q, c⟩ := c; exact ⟨allNew q, fun i => (c i).imp_right fun c => staggered_iff.2 (OldPass.bare c)⟩

abbrev commonOld (x : Commitment × Surface.SharedProof) : ProofStrings := x.2.old x.1
abbrev commonNew (x : ProofStrings) : Commitment × Surface.SharedProof := (x.safeguardCommitment, x.new)
section
variable {K K₀ P P' X Y Y' : Type} {Z : Surface.StatefulProver K P' X Y'} {W : Surface.StatefulProver K P X Y} {Z₀ : StatefulProver K₀ P X Y} {f : K → K₀} (c : Surface.Sim W Z) (e : W = Z₀.pull f)
  {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {g : K₀ → K}
include c e
theorem via_all (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {ε} (h : ∀ N, Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) :
    Z.IsZeroKnowledge index ((S.pull f).recast c.fP c.fY) (Surface.errorUpTo ⊤ ε) := by subst e; exact sim_all c gf i h
theorem via_old (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {M : ℕ∞} {ε} (h : Z.IsZeroKnowledge index S (Surface.errorUpTo M ε)) (le : N ≤ M) :
    Z₀.IsZeroKnowledge index₀ ((S.recast c.gP c.gY).pull g) N (upTo64 ε) := by subst e; exact sim_old c gf i h le
theorem via_of {h keys t k} {s : Z₀.Session t k} {v} (o : v ∈ ((s.real (f keys)).run h).support) :
    ∃ x p l, (p, l) ∈ Z.possibleRuns h keys x ∧ v.proofs = l.map (Prod.map id c.gY) := by
  subst e; obtain ⟨p, l, m, -, d⟩ := of_session c o (c.s.symm s.secrets) (c.s.apply_symm_apply _).symm; exact ⟨_, p, l, m, d⟩
theorem via_to {h keys x p l} (m : (p, l) ∈ Z.possibleRuns h keys x) :
    ∃ t k, ∃ s : Z₀.Session t k, ∃ v ∈ ((s.real (f keys)).run h).support, v.proofs = l.map (Prod.map id c.gY) := by
  subst e; obtain ⟨t, k, s, -, v, o, -, d⟩ := to_session c m; exact ⟨t, k, s, v, o, d⟩
end
theorem same_sim {α β} {a b : RandomizedAlgorithm α} {g : α → β} (e : a = b) : g <$> a = g <$> b := e ▸ rfl
abbrev laterSim {n} {P : Fin n → HolographicProtocol} (V b) (J : JointProvers P) (x) {C I} (read : _ → Divided C I) (t : ℕ) :=
  simLater (jointSim V b J x) read id id commonOld commonNew (fun _ => rfl) (fun _ => rfl) t
theorem later_eq {n} {P : Fin n → HolographicProtocol} (V b) (J : JointProvers P) (x) (t : ℕ) :
    ((jointProver P V b J x).pull oldAll).disclosingLater (fun | ⟨i, step⟩ => ((⟨i, (Surface.DisclosedStep.read (P := (P i).slim) step).common⟩ : Σ i, Surface.DisclosedStep (P i).slim), (Surface.DisclosedStep.read (P := (P i).slim) step).items)) id t =
    ((jointProver P V b J x).disclosingLater (fun | ⟨i, step⟩ => ((⟨i, step.read.common⟩ : Σ i, DisclosedStep (P i)), step.read.items)) id t).pull oldAll := by
  rw [disclosingLater_pull]
  exact congrArg (fun d => (StatefulProver.disclosingLater _ d id t).pull oldAll) (funext fun ⟨_, _⟩ => by dsimp only; rw [read_eq])
theorem same_later : Surface.New.jointProversMayDiscloseLater ↔ Stated.jointProversMayDiscloseLater := by
  refine over_names fun files last name b => ?_
  rw [← together_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  exact recast_iff oldAll newAll allOld allNew (Prod.map (Option.map commonOld) id) (Prod.map (Option.map commonNew) id)
    (fun S k => ⟨fun _ _ _ _ => same_sim (k.1 ..), fun x J u s N => via_old (laterSim ..) (later_eq ..) all_back index_eq (k.2 x _ ⟨J, u, rfl⟩ s) le_top⟩)
    fun S k => ⟨fun _ _ _ _ => same_sim (k.1 ..), fun x => all_iff.2 fun J u s => via_all (laterSim ..) (later_eq ..) all_back index_eq (k.2 x J u s)⟩

def openSim {n} {P : Fin n → HolographicProtocol} (V b) (J : JointProvers P) (x) :
    Surface.Sim (((jointProver P V (fun i => (b i).chosen) J x).openingSlots id (fun | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩)).pull oldAll)
      ((Surface.jointProver (fun i => (P i).slim) V b J.slim x).openingSlots id (fun | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩)) :=
  let c := simOpening (jointSim V b J x) id id (fun _ => rfl) (fun | ⟨i, step⟩, more => ⟨i, DisclosedStep.disclosing step more⟩) commonOld fun _ => rfl
  { gP := allOld, fP := allNew, gY := Prod.map Surface.StepAnswer.old id, fY := Prod.map Surface.StepAnswer.new id, hP _ := rfl, hY _ := rfl, s := .refl _, w := .refl _
    σ := c.σ, start := c.start
    prove k st := fun (⟨_, step⟩, o) u => by rcases step with _ | ⟨_, _⟩ <;> exact c.prove k st (⟨_, _⟩, o) u
    admits x l := fun (⟨_, step⟩, o) u => by rcases step with _ | ⟨_, _⟩ <;> exact c.admits x l (⟨_, _⟩, o) u }
theorem same_open : Surface.New.jointProversMayOpenSlots ↔ Stated.jointProversMayOpenSlots := by
  refine over_names fun files last name b => ?_
  rw [← together_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  refine recast_iff oldAll newAll allOld allNew (Prod.map Surface.StepAnswer.old id) (Prod.map Surface.StepAnswer.new id) (fun S k x J u => ?_) fun S k x => all_iff.2 fun J u => ?_
  · obtain ⟨c, z⟩ := k x _ ⟨J, u, rfl⟩
    refine ⟨fun h keys m t j s v o => ?_, fun s => sim_old (openSim ..) all_back index_eq (z s) le_rfl⟩
    cases (keys_mem index_eq).1 m
    obtain ⟨p, l, m, a, d⟩ := of_session (openSim ..) o s.secrets rfl
    have c := c h s.secrets _ _ m
    rw [a, d]; exact fun i => (c i).imp_right (opened_iff (by picked)).1
  · obtain ⟨c, z⟩ := k x J u
    refine ⟨fun h y p l m => ?_, fun s => sim_new (openSim ..) all_back index_eq (z s)⟩
    obtain ⟨t, j, s, e, v, o, a, d⟩ := to_session (openSim ..) m
    have c := c h _ ((keys_mem index_eq).2 rfl) t j s v o
    cases e
    rw [a, d] at c; exact fun i => (c i).imp_right (opened_iff (by picked)).2

theorem batch_bound {P : HolographicProtocol} (V) (H : HonestProvers P) (j b) (s : Set P.Secrets) {t t'} : ((P.slim.batchProver V (H.slim j) b).onSecrets (Subtype.val : s → _)).QueryBound t t' ↔ (P.batchProver V H b.chosen s).QueryBound t t' :=
  sim_bound (batchSim H j V b s) newKeys (fun _ => rfl) (fun _ => rfl) fun k st x u => ⟨newMemory H j st, batch_like H j _ _ _ k st x u⟩
theorem same_bounds : Surface.New.batchProversHaveQueryBounds ↔ Stated.batchProversHaveQueryBounds := by
  refine forall_congr' fun files => and_congr ⟨fun k n => ?_, fun k n => all_iff.2 fun x u V b => ?_⟩ ?_
  · obtain ⟨n, rfl⟩ := ProtocolName.old_onto n
    intro P x u V c s
    have := k n _ ⟨x, u, rfl⟩ V c.new
    exact (batch_bound V x.provers x.join c.new s).1 ⟨fun a y => this.1 a y.1, this.2⟩
  · have := (batch_bound V x.provers x.join b .univ).2 (k n.old x u V b.chosen .univ)
    exact ⟨fun a y => this.1 a ⟨y, trivial⟩, this.2⟩
  · refine Iff.trans ⟨fun k _ => k, fun k => k files⟩ (Iff.trans (over_names fun _ last name b => ?_) ⟨fun k => k files, fun k _ => k⟩)
    rw [← together_iff]; refine imp_congr_right fun r => and_congr (index_bound index_eq).symm (forall_congr' fun x => all_iff.trans (forall₃_congr fun J _ V => ?_))
    exact and_congr (sim_bound (jointSim ..) newAll (fun _ => rfl) (fun _ => rfl) (joint_like _ _ _ _)) (sim_bound (staggeredSim ..) newAll (fun _ => rfl) (fun _ => rfl) fun k st x u => ⟨_, staggered_like' _ _ _ _ k st x u⟩)
end Statements.Bridge
