-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Sound
import Proofs.Extra.Either
import Proofs.Goals.ExtraSlots

/-! Opened slots and the check without texts. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Slots
open Statements Proofs.Extra.Transport Proofs.Core Proofs.Core.At Proofs.Core.Without
section
variable {P : HolographicProtocol} {D : Type} {I : KeyedIOP D} {spec : SpecOnTensors} {test : DeterministicAlgorithm Bool} {H : HonestProvers I.iop} {bound : ChosenProofBound} {own : Set I.iop.Secrets}

def into (x : DisclosedStep P × List (ℕ × ℕ)) : OpenTurn P := x.1.map fun y => (y.1, y.2, x.2)
def out (x : OpenTurn P) : DisclosedStep P × List (ℕ × ℕ) := (back x, x.elim [] (·.2.2))
def cut {X : Type} (_ : X) (a : OpenAnswer) : StepAnswer × List Bytes := ((a.1, a.2.1), a.2.2)

theorem found {u : List ProofRequest} {β} (k : ℕ → β) : ∀ {opened : List (ℕ × ℕ)}, (∀ i bits, (i, bits) ∈ opened → ∃ r ∈ u[i]?, r.bits = bits) →
    (opened.filterMap fun (i, _) => u[i]?.map (i, ·)).map (k ·.1) = opened.map (k ·.1)
  | [], _ => rfl
  | (i, b) :: l, a => by
    obtain ⟨r, e, -⟩ := a i b (.head _)
    simp only [List.filterMap_cons, Option.mem_def.1 e, Option.map_some, List.map_cons, found k fun i b m => a i b (.tail _ m)]

theorem prove_eq {Keys K Turn : Type} (Z : StatefulProver Keys K Turn StepAnswer) (requests showing keys state turn) (opened : List (ℕ × ℕ)) (u) :
    (Z.openingSlots requests showing).prove keys state (turn, opened) u = Z.prove keys state (showing turn (opened.filterMap fun (i, _) => (requests u)[i]?.map (i, ·))) u >>= fun r =>
      pure (((r.1.1, r.1.2.drop opened.length), (r.1.2.take opened.length).map (·.2)), r.2) := rfl

abbrev opening (I : KeyedIOP D) (spec : SpecOnTensors) (H bound own) := (I.batchProver spec.IsValid H bound own).openingSlots id DisclosedStep.disclosing

theorem one_reads : Reads into out cut (I.openService spec test H bound own) (opening I spec H bound own).prove (opening I spec H bound own).Admits := by
  rintro s l ⟨_ | ⟨p, shown⟩, opened⟩ u ⟨⟨a, b, c⟩, d⟩ <;> rw [List.map_map] at a
  · obtain rfl : u = [] := b rfl
    obtain rfl : opened = [] := List.eq_nil_iff_forall_not_mem.2 fun x m => by obtain ⟨_, e, -⟩ := d x.1 x.2 m; cases e
    exact ⟨⟨admits_map back (by rintro (_ | _) <;> rfl) rfl a, nofun⟩, rfl, fun _ ⟨_, ⟨_, _⟩, _, _, _⟩ => (prove_eq ..).trans <| by
      simp only [DisclosedStep.disclosing, KeyedIOP.batchProver, KeyedIOP.openService, into, Option.map_none, bind_assoc, pure_bind, cut]; rfl⟩
  · obtain ⟨c, e, f⟩ := c p _ rfl
    refine ⟨⟨admits_map back (by rintro (_ | _) <;> rfl) rfl a, ?_⟩, rfl, fun _ ⟨_, ⟨_, _⟩, _, _, _⟩ => (prove_eq ..).trans ?_⟩
    · rintro _ _ _ ⟨⟩
      refine ⟨c, e, fun i r m => f i r (List.mem_append_right _ m), fun i bits m => ?_⟩
      obtain ⟨r, x, y⟩ := d i bits m
      exact ⟨r, x, (f i r (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, m, Option.mem_map_of_mem _ x⟩))).2, y⟩
    · simp only [DisclosedStep.disclosing, KeyedIOP.batchProver, KeyedIOP.openService, into, Option.map_some, bind_assoc, pure_bind, cut, List.map_append]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun z => ?_
      erw [found z.2 d, List.drop_left' (List.length_map _), List.take_left' (List.length_map _), List.map_map]; rfl

theorem serves_up {x hash} {keys : P.Keys} {w : InstanceView _ (OpenTurn P) OpenAnswer} (k : P.ServesOpen x hash keys.1 (fun p => (keys.2 p).2.2) w) {l}
    (each : ∀ y ∈ l, ∃ z ∈ w.proofs, y = (out z.1, cut z.1 z.2)) : P.OpenedPass x hash keys w.key l := by
  refine ⟨Without.serves_up k rfl fun y m => ?_, fun p shown opened strings own openings m => ?_⟩
  · obtain ⟨y', m1, rfl⟩ := List.mem_map.1 m
    obtain ⟨z, m2, rfl⟩ := each y' m1
    exact ⟨z, m2, rfl⟩
  · obtain ⟨⟨_ | ⟨p, s, o⟩, a, b, c⟩, m', ⟨⟩⟩ := each _ m
    exact (k.2 _ _ _ _ m').2.2.2
end

theorem _root_.Proved.batchProversOpenSlots [KL.Final.Intake] : delta% Statements.Goal.batchProversOpenSlots := by
  let ck := false
  refine ⟨fun pp H secrets ⟨join, m⟩ hash keys made n k session view mv => ?_, ?_⟩
  · obtain ⟨w, mw, rfl⟩ := real_support (one_reads (test := (if ck then pp.separatorsPass else pure true))) session mv
    exact serves_up (Hand.serves_either ck pp secrets _ m hash keys made n k _ w mw) fun y m => let ⟨z, a, b⟩ := List.mem_map.1 m; ⟨z, a, b.symm⟩
  choose S each using fun pp => (Hand.services_either ck pp).2
  exact ⟨fun pp => simulator into cut (S pp), fun ι pp H secrets specified => Hand.either_rows ck pp fun i N =>
    let ⟨_, m⟩ := specified i; hides one_reads (each (pp i) _ _ m N)⟩

section
variable {n : ℕ} {I : Fin n → KeyedIOP ProverDescription} {spec : Fin n → SpecOnTensors} {test : Fin n → DeterministicAlgorithm Bool} {bound : Fin n → ChosenProofBound} {J : JointProvers fun i => (I i).iop} {own : Set (∀ i, (I i).iop.Secrets)}
def intoAt (x : (Σ i, DisclosedStep (I i).iop) × List (ℕ × ℕ)) : Σ i, OpenTurn (I i).iop := ⟨x.1.1, into (x.1.2, x.2)⟩
def outAt (x : Σ i, OpenTurn (I i).iop) : (Σ i, DisclosedStep (I i).iop) × List (ℕ × ℕ) := (⟨x.1, (out x.2).1⟩, (out x.2).2)
variable (I spec bound J own) in
abbrev openings := (jointBatchProver I (spec · |>.IsValid) bound J own).openingSlots id fun ⟨i, turn⟩ more => ⟨i, turn.disclosing more⟩

theorem joint_reads : Reads intoAt outAt cut (openJoint I spec test bound J own) (openings I spec bound J own).prove (openings I spec bound J own).Admits := by
  rintro s l ⟨⟨i, x⟩, o⟩ u ⟨a, b⟩
  have k := one_reads (I := I i) (spec := spec i) (test := test i) (H := J.provers i) (bound := bound i) (own := .univ) ⟨s.1 i, trivial⟩
    (l.filterMap fun ⟨j, t⟩ => if h : j = i then some (h ▸ t) else none) (x, o) u ⟨by
      refine Eq.mp (congrArg (fun l => ((I i).batchProver (spec i).IsValid (J.provers i) (bound i) .univ).Admits _ l _ u) ?_) a
      rw [List.map_map, List.map_map, List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun ⟨j, t⟩ _ => by by_cases h : j = i; exacts [by subst h; simp [outAt], by simp [outAt, h]], b⟩
  refine ⟨k.1, congrArg (fun y : DisclosedStep (I i).iop × _ => ((⟨i, y.1⟩ : Σ i, DisclosedStep (I i).iop), y.2)) k.2.1, fun keys t => ?_⟩
  have e := congrArg (· >>= fun r => pure (r.1, Function.update t i r.2)) ((prove_eq ..).symm.trans (k.2.2 (keys i) (t i)))
  refine (prove_eq ..).trans ?_
  simp only [jointBatchProver, openJoint, intoAt, bind_assoc, pure_bind]
  exact (bind_assoc ..).symm.trans (by exact e) |>.trans (bind_assoc ..) |> fun z => by exact z
end

theorem shared_reads [KL.Final.Intake] (ck : Bool) (z : Shared.Shared') (J own) : let Z J own := (z.batchProver J own).openingSlots id fun ⟨i, turn⟩ more => ⟨i, turn.disclosing more⟩
    Reads intoAt outAt cut (Shared.serviceBy ck z (z.member · |>.translated) J own) (Z J own).prove (Z J own).Admits :=
  joint_reads (I := (z.member · |>.translated)) (spec := (z.member · |>.onTensors)) (test := fun i => (if ck then (z.member i).separatorsPass else pure true)) (bound := (z.member · |>.chosen)) (J := J) (own := own)

theorem _root_.Proved.sharedBatchProversOpenSlots [KL.Final.Intake] : delta% Statements.Goal.sharedBatchProversOpenSlots := by
  let ck := false
  refine ⟨fun z secrets J m hash keys made n k session view mv i => ?_, ?_⟩
  · obtain ⟨w, mw, rfl⟩ := real_support (shared_reads ck z J secrets) session mv
    have k := ((Shared.serves_either ck z).2 secrets J ((Set.ext_iff.1 (Shared.provers_eq _) J).1 m)).2.2.2.2 hash keys made n k _ w mw i
    refine ⟨k.1, serves_up k.2 fun y m => ?_⟩
    obtain ⟨_, m1, e⟩ := List.mem_filterMap.1 m
    obtain ⟨⟨⟨j, t⟩, π⟩, m2, rfl⟩ := List.mem_map.1 m1
    by_cases h : j = i
    · subst h; exact ⟨(t, π), List.mem_filterMap.2 ⟨(⟨j, t⟩, π), m2, dif_pos rfl⟩, (Option.some.inj ((dif_pos rfl).symm.trans e)).symm⟩
    · cases (dif_neg h).symm.trans e
  choose S each using Shared.shared_either ck
  exact ⟨fun z => simulator intoAt cut (S z), fun ι z J secrets N given t => Shared.either_row ck z t (fun a => (given a).2) fun a => hides (shared_reads ck (z a) (J a) (secrets a)) (each (z a) _ _ (given a).1 t)⟩

theorem _root_.Proved.executableChecksSlots : delta% Statements.Goal.executableChecksSlots := fun pp =>
  ⟨Opened.executableIsTheVerifier pp, fun C C' x π => (Opened.fewQueries pp).2 C C' ⟨[], [], 0, 0⟩ π [] x _ (.tail _ (.head _))⟩

theorem _root_.Proved.soundBesideBitsCheck : delta% Statements.Goal.soundBesideBitsCheck :=
  ⟨modelExtractor, safeguardExtractor, flashProveBindsAndIsSound, fun l => fooled id id (fun h x m => by
    simp only [AnyProof.accepted, AnyProof.bitsPass, replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, id])
    (fun _ _ _ _ b => ⟨b.1, fun k => b.2 ⟨right_of k, let ⟨a, w, u, v, _⟩ := k; ⟨a, w, u, v⟩⟩⟩) (inTurns (l := l))⟩

end Proofs.Extra.Slots
