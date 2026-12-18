-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadTop.lean: the model that committed tensors hold under a spec. -/
import KL.ReadTenOpens
import KL.ReadIntsOpens
import KL.ReadHybridOpens
import KL.ReadGeneralOpens
import KL.ReadBf16Opens
namespace KL.Dsl
open Eval Klv Bridge Ends
attribute [-instance] KL.Menu.Depth.plain
/-- In a class, the family whose switch is on. -/
def Spec.seated (spec : Spec) (P : Menu.Depth) (w : KL.Spec.Tensors) : Eval.LanguageModel :=
  if Menu.Depth.ints ∧ w 0 "mask/ints/family" [0] = 1 then .transformer (spec.openedInts P w)
  else if Menu.Depth.far ∨ Menu.Depth.super ∧ w 0 "mask/super/family" [0] = 1 then .hybrid (spec.openedSuper P w) else .general (spec.openedWide P w)
/-- **The model in the tensors**, by the text alone. Many tensors may hold one model. -/
noncomputable def Spec.opened (spec : Spec) (w : KL.Spec.Tensors) : Option Eval.LanguageModel := spec.walk.toOption.bind fun
  | .menu P _ => spec.seated P w
  | .ten _ => (spec.families.head?.bind (·.openedTen w)).map .transformer
  | V => (V.openedFloats w).map .bf16
theorem Spec.opened_congr {a b : Spec} (h : a.modelAlone = b.modelAlone) : a.opened = b.opened := (show a.opened = a.modelAlone.opened from rfl).trans (h ▸ rfl)
variable {spec : Spec} {T : Papers} {L : Setup} {fixes w rows}
theorem Spec.opened_framed {P D} (h : spec.walk = .ok (.menu P D)) : spec.opened w = some (spec.seated P w) := by rw [Spec.opened, h]; rfl
theorem Spec.opened_ten {model S} (one : spec.families = [model]) (h : spec.walk = .ok (.ten S)) : spec.opened w = (model.openedTen w).map .transformer := by rw [Spec.opened, h, one]; rfl
theorem lineup_floats {model : Model} {V} (k : model.floats = .ok V) : V.core matches .exact .. | .far .. | .hybrid .. := by
  obtain ⟨F, -, rfl⟩ := Model.floats_ok k; unfold Floats.lineup; dsimp only; cases F.mix <;> cases F.long <;> rfl
/-- A class's line-up is the walk's. -/
theorem Spec.framed_of {P D} (d : spec.derives T L fixes = .ok ()) (U : L.lineup = .menu P D) : spec.walk = .ok (.menu P D) ∧ spec.framed = .ok (.menu P D) := by
  obtain ⟨V, a, e, -⟩ := Spec.derives_ok d; rw [U] at e
  obtain rfl : V = .menu P D := by cases V <;> cases e; rfl
  refine ⟨a, (Spec.walk_ok a).resolve_left ?_⟩; rintro ⟨_, -, -, ⟨-, _, -, ⟨⟩⟩ | ⟨-, k⟩⟩
  cases lineup_floats k
theorem Spec.opensClass [P : Menu.Depth] {D B q} (h : spec.framed = .ok (.menu P D)) (s : Menu.fulfilled D) (F : ((Menu.lined D oneSlot).at B q).Format w) (le : rows ≤ spec.context) :
    let x := Says.Menu.held D ((Menu.lined D oneSlot).at B q) w; Opens spec (spec.seated P w) (Says.Menu.meaning x.1 x.2) rows := by
  have a := Transformer.opens_ints h s F (few := le); have b := Hybrid.opens_super h s F (rows := rows); have c := General.opens_wide h s F (le := le)
  obtain rfl : D = Spec.dial := by obtain ⟨_, _, _, ⟨⟩, -⟩ := Spec.framed_ok h; rfl
  intro x; have far (up : Menu.Depth.far) M : Says.Menu.held Spec.dial M w = Says.Menu.heldFar (Ints.exp16 17 true) M w := by rw [Says.Menu.held, if_pos up]; rfl
  unfold Spec.seated; split_ifs with i j <;> [refine a ?_; refine b ?_; refine c ?_] <;> by_cases up : Menu.Depth.far <;>
    first | rw [far (by exact up), Says.Menu.heldFar] | rw [Says.Menu.held_near (Bool.eq_false_iff.2 (by exact up)), Says.Menu.heldNear]
  iterate 2 rw [if_pos (by exact i)]
  · rw [if_neg (by exact i)]
  · rw [if_neg (by exact i), if_pos (by exact j.resolve_left up)]
  · exact absurd (.inl up) j
  · rw [if_neg (by exact i), if_neg (by exact fun k => j (.inr k))]
theorem Spec.seated_unit {P D} (h : spec.framed = .ok (.menu P D)) : (spec.seated P w).unit = if spec.families.any (·.scheme = .bf16) then 32 else 0 := by
  obtain ⟨_, _, _, -, a, -⟩ := Spec.framed_ok h
  rw [if_neg]; · unfold Spec.seated; split_ifs <;> rfl
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]; intro x m e
  have := ((Spec.hosted_ok a).2.2 x m).1; rw [e] at this; cases this
/-- **Weights in a key's format open to a member**, which runs as the key's program. -/
theorem Spec.opens {text} (d : spec.derives T L fixes = .ok ()) (s : Says.suits T L text) {i : ℕ} {P own} (m : P ∈ (pair T L)[i]?) (r : own ∈ (Says.programs T L text)[i]?) (F : P.branch.Format w)
    (le : (¬spec.folded → rows ≤ (Says.rule T.terms (Says.rows T L)).maximumLength + P.ends.added) ∧ rows ≤ spec.context) :
    ∃ M ∈ spec.opened w, Opens spec M ((own w).2.meaning (own w).1) rows ∧ M.unit = if spec.families.any (·.scheme = .bf16) then 32 else 0 := by
  obtain ⟨V, a, e, -, -, offered⟩ := Spec.derives_ok d; have fits := (of_decide_eq_true s).2.2
  have z : (P, own) ∈ (pair T L).zip (Says.programs T L text) := List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨m, r⟩)
  obtain ⟨_, ⟨⟩, -, ⟨-, -, -, sup⟩, ⟨law, -⟩, -⟩ := (List.forall₂_iff_zip.1 (Says.reads s)).2 z w F
  unfold Spec.opened; rw [a]
  obtain ⟨model, one, free, ⟨folded, S, k, rfl⟩ | ⟨b, k⟩⟩ | k := Spec.walk_ok a
  · obtain ⟨Z, own, ok, clamps⟩ : ∃ Z, L.lineup.core = .ten Z ∧ Z.ok ∧ T.terms.toManner.clamps := by
      revert fits; revert e; cases L.lineup <;> intro e fits
      case exact | far | hybrid | menu => exact absurd e (by simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing])
      all_goals refine ⟨_, rfl, ?_⟩; unfold Says.fits Says.everyOk at fits; dsimp only at fits; try split_ifs at fits
      all_goals simp only [decide_eq_true_eq, Option.any_eq_true, Bool.decide_and, Bool.and_eq_true] at fits; tauto
    have full : Z.full := by
      have := (of_decide_eq_true s).1.2.2.2.2 clamps; revert this own; cases L.lineup <;> rintro ⟨⟩ m <;> exact (Bool.and_eq_true_iff.1 (of_decide_eq_true m).1.1).1
    obtain ⟨N, n, o⟩ := Transformer.opens_ten one free offered k e own ok full ⟨clamps, Spec.derives_start d folded⟩ z F le.2
    refine ⟨_, by simp only [Except.toOption, Option.bind_some, one, List.head?, Option.mem_def.1 n]; rfl, o, ?_⟩
    simp only [Spec.folded, one, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at folded; simp [one, folded.1, LanguageModel.unit]
  · obtain ⟨N, n, o⟩ := Bf16.opens_floats one free k e (fun y => if_neg (by simp [y])) fits z F ⟨sup, law⟩ ⟨le.1 (by simp [Spec.folded, one, b]), le.2⟩
    refine ⟨_, ?_, o, by simp [one, b, LanguageModel.unit]⟩
    revert n; cases V <;> intro n <;> first | cases n; done | exact congrArg (Option.map _) n
  · obtain ⟨_, _, _, rfl, -⟩ := Spec.framed_ok k; revert fits; revert e; cases L.lineup <;> intro e fits <;> first | cases e; done | cases fits
end KL.Dsl
