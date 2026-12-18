-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Executable
import Proofs.Core.SharedHides
import Proofs.Extra.Transport
import Proofs.Goals.Corollaries

/-! The theorems on services and on the executable, without opened slots. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Without
open Statements Proofs.Extra.Transport Proofs.Core.At
section
variable {P : HolographicProtocol} {D : Type} {I : KeyedIOP D} {spec : SpecOnTensors} {test : DeterministicAlgorithm Bool} {H : HonestProvers I.iop} {bound : ChosenProofBound} {own : Set I.iop.Secrets}

def into (x : DisclosedStep P) : OpenTurn P := x.map fun y => (y.1, y.2, [])
def back (x : OpenTurn P) : DisclosedStep P := x.map fun y => (y.1, y.2.1)
def cut {X : Type} (_ : X) (a : OpenAnswer) : StepAnswer := (a.1, a.2.1)

theorem admits_map {α β} {b : ChosenProofBound} (e : Option α → Option β) (same : ∀ x, (e x).isSome = x.isSome) {l x x'} (like : x'.isSome = x.isSome) (a : b.Admits (l.map e) x') : b.Admits l x := by
  have one : (l.map e).countP (·.isNone) = l.countP (·.isNone) := by
    rw [List.countP_map]; exact List.countP_congr fun y _ => by simp only [Function.comp, ← Option.not_isSome, same]
  have two : ((l.map e).rtakeWhile (·.isSome)).length = (l.rtakeWhile (·.isSome)).length := by
    simp only [List.rtakeWhile, List.length_reverse, ← List.map_reverse, List.takeWhile_map, List.length_map, Function.comp_def, same]
  cases x <;> cases x' <;> simp only [ChosenProofBound.Admits, one, two] at a ⊢ <;> first | exact a | cases like

theorem one_reads : Reads into back cut (I.openService spec test H bound own) (I.batchProver spec.IsValid H bound own).prove (I.batchProver spec.IsValid H bound own).Admits := by
  rintro s l (_ | ⟨p, shown⟩) u ⟨a, -, c⟩
  · exact ⟨⟨admits_map back (by rintro (_ | _) <;> rfl) rfl a, nofun⟩, rfl, fun _ ⟨_, ⟨_, _⟩, _, _, _⟩ => by simp only [KeyedIOP.batchProver, KeyedIOP.openService, into, Option.map_none, bind_assoc, pure_bind, cut]⟩
  · obtain ⟨c, d, e⟩ := c p shown rfl
    refine ⟨⟨admits_map back (by rintro (_ | _) <;> rfl) rfl a, ?_⟩, rfl, fun _ ⟨_, ⟨_, _⟩, _, _, _⟩ => by simp only [KeyedIOP.batchProver, KeyedIOP.openService, into, Option.map_some, bind_assoc, pure_bind, cut, List.map_nil, HolographicProtocol.Keys.index]⟩
    rintro _ _ _ ⟨⟩
    exact ⟨c, d, e, nofun⟩

theorem serves_up {x hash commitKeys key} {w : InstanceView _ (OpenTurn P) OpenAnswer} (k : P.ServesOpen x hash commitKeys key w) {v : InstanceView _ (DisclosedStep P) StepAnswer}
    (same : v.key = w.key) (each : ∀ y ∈ v.proofs, ∃ z ∈ w.proofs, y = (back z.1, z.2.1, z.2.2.1)) : P.DisclosedPass x hash commitKeys key v := by
  unfold HolographicProtocol.DisclosedPass
  rw [same]
  refine ⟨k.1, fun turn strings own m => ?_⟩
  obtain ⟨⟨t, s, o, o'⟩, m', ⟨⟩⟩ := each _ m
  have := k.2 t s o o' m'
  rcases t with _ | ⟨p, shown, opened⟩
  exacts [this, ⟨this.1, this.2.1, this.2.2.1⟩]
end

theorem _root_.Proved.batchProversAreComplete [KL.Final.Intake] : delta% Statements.Goal.batchProversAreComplete := fun pp => by
  refine ⟨(Opened.servicesServe pp).1, fun secrets x m => ?_⟩
  intro Z hash keys made n k session view mv
  obtain ⟨w, mw, rfl⟩ := real_support (one_reads (test := (pure true))) session mv
  exact serves_up ((Opened.servicesServe pp).2 secrets x m hash keys made n k _ w mw) rfl fun y m => let ⟨z, a, b⟩ := List.mem_map.1 m; ⟨z, a, b.symm⟩

theorem _root_.Proved.batchProversHideOthers [KL.Final.Intake] : delta% Statements.Goal.batchProversHideOthers := by
  choose S each using fun pp => (Hand.services_after pp).2
  refine ⟨fun pp => simulator into cut (S pp), fun ι pp Z specified => Hand.hides_rows pp fun i N => ?_⟩
  obtain ⟨own, y, m, e⟩ := specified i
  rw [e]
  exact hides one_reads (each (pp i) own y m N)

section
variable {n : ℕ} {I : Fin n → KeyedIOP ProverDescription} {spec : Fin n → SpecOnTensors} {test : Fin n → DeterministicAlgorithm Bool} {bound : Fin n → ChosenProofBound} {J : JointProvers fun i => (I i).iop} {own : Set (∀ i, (I i).iop.Secrets)}
def intoAt (x : Σ i, DisclosedStep (I i).iop) : Σ i, OpenTurn (I i).iop := ⟨x.1, into x.2⟩
def backAt (x : Σ i, OpenTurn (I i).iop) : Σ i, DisclosedStep (I i).iop := ⟨x.1, back x.2⟩

theorem joint_reads : Reads intoAt backAt cut (openJoint I spec test bound J own) (jointBatchProver I (spec · |>.IsValid) bound J own).prove (jointBatchProver I (spec · |>.IsValid) bound J own).Admits := by
  rintro s l ⟨i, x⟩ u a
  have k := one_reads (I := I i) (spec := spec i) (test := test i) (H := J.provers i) (bound := bound i) (own := .univ) ⟨s.1 i, trivial⟩
    (l.filterMap fun ⟨j, t⟩ => if h : j = i then some (h ▸ t) else none) x u (by
      refine Eq.mp (congrArg (fun l => ((I i).batchProver (spec i).IsValid (J.provers i) (bound i) .univ).Admits _ l x u) ?_) a
      rw [List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun ⟨j, t⟩ _ => by by_cases h : j = i; exacts [by subst h; simp [backAt], by simp [backAt, h]])
  refine ⟨k.1, congrArg (Sigma.mk i) k.2.1, fun keys t => ?_⟩
  simp only [jointBatchProver, openJoint, intoAt, bind_assoc, pure_bind]
  erw [k.2.2, bind_assoc]
  exact bind_congr fun _ => rfl
end

theorem shared_reads [KL.Final.Intake] (z : Shared.Shared') (J own) : Reads intoAt backAt cut (z.openService J own) (z.batchProver J own).prove (z.batchProver J own).Admits :=
  joint_reads (I := (z.member · |>.translated)) (spec := (z.member · |>.onTensors)) (test := (fun _ => pure true)) (bound := (z.member · |>.chosen)) (J := J) (own := own)

theorem _root_.Proved.sharedBatchProversAreCompleteAndHide [KL.Final.Intake] : delta% Statements.Goal.sharedBatchProversAreCompleteAndHide := by
  refine ⟨fun z => ⟨(Shared.shared_serves z).1, Shared.shared_labels z, Shared.stored_label z, fun secrets J m => ?_⟩, ?_⟩
  · obtain ⟨a, b, c, d⟩ := (Shared.shared_serves z).2 secrets J m
    refine ⟨a, b, c, fun hash keys made n k session view mv i => ?_⟩
    obtain ⟨w, mw, rfl⟩ := real_support (shared_reads z J secrets) session mv
    obtain ⟨u, v⟩ := d hash keys made n k _ w mw i
    refine ⟨u, serves_up v rfl fun y m => ?_⟩
    obtain ⟨_, m1, e⟩ := List.mem_filterMap.1 m
    obtain ⟨⟨⟨j, t⟩, π⟩, m2, rfl⟩ := List.mem_map.1 m1
    by_cases h : j = i
    · subst h; exact ⟨(t, π), List.mem_filterMap.2 ⟨(⟨j, t⟩, π), m2, dif_pos rfl⟩, (Option.some.inj ((dif_pos rfl).symm.trans e)).symm⟩
    · cases (dif_neg h).symm.trans e
  choose S each using Shared.shared_after
  exact ⟨fun z => simulator intoAt cut (S z), fun ι z J secrets N given t => Shared.shared_row z t (fun a => (given a).2) fun a => hides (shared_reads (z a) (J a) (secrets a)) (each (z a) _ _ (given a).1 t)⟩

theorem _root_.Proved.executableIsTheVerifier : delta% Statements.Goal.executableIsTheVerifier := fun pp build logging i a b c d =>
  congrArg Prod.fst (Opened.executableIsTheVerifier pp build logging i a b c d [])

theorem _root_.Proved.fewQueries [KL.Final.Intake] : delta% Statements.Goal.fewQueries := fun pp =>
  ⟨Proofs.Core.checked_eq pp ▸ (Opened.fewQueries pp).1, fun C C' r π o => (Opened.fewQueries pp).2 C C' r π o ⟨0, 0, []⟩ _ (.head _)⟩

theorem _root_.Proved.executableAcceptsHonestProofs : delta% Statements.Goal.executableAcceptsHonestProofs := by
  intro pp stored secrets x specified keys made same Z n k session view run p shown strings own m build logging i bytes read
  obtain ⟨held, named, each⟩ := ((Proved.batchProversAreComplete pp).2 secrets x specified _ keys made n k session view run).2 _ _ _ m
  have e : pp.toSeparatedParameters.published.translated = pp.translated := congrArg (translate pp.description).under stored.symm
  obtain ⟨a, b⟩ := Prod.mk.inj ((same p).2.trans held.symm)
  have all {α β γ} {R : α → β → Prop} {l l'} (k : List.Forall₂ R l l') {f : α → β → γ} {t : γ → Bool} (yes : ∀ x y, R x y → t (f x y) = true) : (l.zipWith f l').map t = l.map fun _ => true := by
    induction k <;> simp_all
  refine (Proved.executableIsTheVerifier pp.toSeparatedParameters build logging i ..).trans ?_
  rw [e, KeyedIOP.answer]
  simp only [KeyedIOP.passes, read, Option.any_some, a, b, (same p).1, named]
  exact all each fun ⟨_, _⟩ ⟨_, _⟩ ok => named ▸ ok.2

end Proofs.Core.Without
