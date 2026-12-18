-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ToldNear.lean: under one further statement, programs of one ID have the same formats. -/
import KL.CardsTold
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec
theorem bare_core {U U' : Lineup} (k : U.core = U'.core) {t B q} : (U.members t B q).map (Bridge.bare ·.ends) = (U'.members t B q).map (Bridge.bare ·.ends) := Bridge.bare_core k
theorem fixed_core (X : Further) {Y U U'} (k : Lineup.core U = U'.core) : X.Fixed ⟨Y, U⟩ = X.Fixed ⟨Y, U'⟩ := by
  have e (U : Lineup) : X.Fixed ⟨Y, U⟩ = X.Fixed ⟨Y, U.core⟩ := by cases U <;> rfl
  rw [e U, e U', k]
abbrev level (S : Model) : Model := { Bridge.bare S with eased := false, shut := 0 }
/-- A condition that all settings of the function `far` meet. -/
def _root_.KL.Ends.Manner.distant (q : Manner) : Prop := q.clamps = false ∧ q.prompted = none ∧ q.test.window = 1
theorem level_framed {U U' : Lineup} (k : U.framed.core = U'.framed.core) {t} {q : Manner} (near : U.afar = U'.afar ∨ q.distant) : (U.members t oneSlot q).map (level ·.ends) = (U'.members t oneSlot q).map (level ·.ends) := by
  by_cases a : U.afar = U'.afar; · simpa only [List.map_map, Function.comp_def] using congrArg (List.map ({ · with eased := false, shut := 0 })) (bare_core (Lineup.core_of k a))
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ := q; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := near.resolve_left a
  obtain ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Lineup.afar_not k a <;> rfl
/-- One frame gives one format of the safeguard, across the two functions in bf16 at settings that the function `far` takes. -/
theorem upon_framed (X : Further) {T T' : Papers} {Y U U' M M'} (k : (Lineup.framed U).core = (Lineup.framed U').core) (q : T.terms.toManner = T'.terms.toManner) (near : U.afar = U'.afar ∨ T'.terms.distant) (e : M.Shaped = M'.Shaped) :
    (X.upon T ⟨Y, U⟩ M).Shaped = (X.upon T' ⟨Y, U'⟩ M').Shaped := by
  have b : (pairAt T ⟨Y, U⟩ oneSlot).map (level ·.ends) = (pairAt T' ⟨Y, U'⟩ oneSlot).map (level ·.ends) := by unfold pairAt; rw [q]; exact level_framed k near
  have any {α} (f : Model → α) (h : ∀ S, f (level S) = f S := by exact fun _ => rfl) : (pairAt T ⟨Y, U⟩ oneSlot).map (f ·.ends) = (pairAt T' ⟨Y, U'⟩ oneSlot).map (f ·.ends) := by
    simpa only [List.map_map, Function.comp_def, h] using congrArg (List.map f) b
  have at' {α} (f : Model → α) (z : α) (d : ℕ) (h : ∀ S, f (level S) = f S := by exact fun _ => rfl) : (pairAt T ⟨Y, U⟩ oneSlot)[d]?.elim z (f ·.ends) = (pairAt T' ⟨Y, U'⟩ oneSlot)[d]?.elim z (f ·.ends) := by
    have := congrArg (·[d]?) (any f h); simp only [List.getElem?_map] at this; revert this
    cases (pairAt T ⟨Y, U⟩ oneSlot)[d]? <;> cases (pairAt T' ⟨Y, U'⟩ oneSlot)[d]? <;> simp
  have c : cut T ⟨Y, U⟩ = cut T' ⟨Y, U'⟩ := by have := congrArg (List.foldl max 0) (any (·.channels)); simp only [List.foldl_map] at this; simp only [cut, this]
  have g : guarding T ⟨Y, U⟩ = guarding T' ⟨Y, U'⟩ := by unfold guarding pairAt; rw [q]; exact guarding_framed k
  have all (l : List Player) (d : ℕ) (P : Model → Prop) : (∀ x ∈ l[d]?, P x.ends) = l[d]?.elim True (P ·.ends) := by cases l[d]? <;> simp
  have s : X.showing T ⟨Y, U⟩ = X.showing T' ⟨Y, U'⟩ := by
    simp only [showing, marked, c, List.head?_eq_getElem?]; congr 1
    exacts [congrArg _ (at' (X.spots · _) ..), funext fun d => at' (X.rules · _) .., funext₂ fun d w => (all _ d (fun S => X.Hold S w ∧ Facts.Ahead S w)).trans ((at' (fun S => X.Hold S w ∧ Facts.Ahead S w) ..).trans (all _ d (fun S => X.Hold S w ∧ Facts.Ahead S w)).symm)]
  have r : X.raw T ⟨Y, U⟩ = X.raw T' ⟨Y, U'⟩ := by simp only [raw, c, g, List.head?_eq_getElem?]; exact at' (fun S => Rules.all [_, X.rules S _, if X.steps.shown = [] then {} else X.steps.rules S]) ..
  have h w : (∀ P ∈ pairAt T ⟨Y, U⟩ oneSlot, X.steps.Hold P.ends w) = ∀ P ∈ pairAt T' ⟨Y, U'⟩ oneSlot, X.steps.Hold P.ends w := by
    simpa only [List.forall_mem_map] using congrArg (∀ x ∈ ·, x) (any (X.steps.Hold · w))
  unfold upon rawData; simp only [e, s, r, h]; rfl
theorem upon_near (X : Further) {T T' : Papers} {Y U U' M M'} (k : Lineup.core U = U'.core) (q : T.terms.toManner = T'.terms.toManner) (e : M.Format = M'.Format ∧ M.Shaped = M'.Shaped) :
    (X.upon T ⟨Y, U⟩ M).Format = (X.upon T' ⟨Y, U'⟩ M').Format ∧ (X.upon T ⟨Y, U⟩ M).Shaped = (X.upon T' ⟨Y, U'⟩ M').Shaped :=
  ⟨by unfold upon; simp only [e.1, fixed_core X k], X.upon_framed (Lineup.core_framed k).1 q (.inl (Lineup.core_framed k).2) e.2⟩
end KL.Says.Further
