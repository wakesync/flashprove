-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The starts of a key's programs, and the truth of their laws on public arrays. -/
import Direct.Join
noncomputable section
namespace Readable.Key
open KL KL.Klv Function FlashProve FlashProve.Compiler Direct
variable (K : Key) (N : Labels) (A : Asides) (parameters : Parameters) (future : List ℕ → List ℕ) (g l : Bool)
def onceGiven : Given := let C := K.side g
  ⟨parameters, future, [dom, givenAns, givenZ] ++ (C.program l).index.elim [] fun _ => [indexZ], [(KL.given, C.symbols, C.rows + C.spare)], N.files, listedKinds, ⊤⟩
def batchGiven (Fits : (Bool → Array ℕ) → Prop) : Given := let word i (C : Committed) := (i, C.copySymbols, C.rows + C.spare)
  ⟨parameters, future, [dom, givenAns, givenZ, guardAns, guardZ] ++ K.batch.index.elim [] fun _ => [indexZ], [word KL.given K.weights, word guardWord K.safeguard], N.files, K.kinds, Fits⟩
variable {K N A parameters future g l}
theorem once_plain : (K.onceGiven N parameters future g l).Plain := by unfold onceGiven Given.Plain; dsimp only; cases Program.index _ <;> dsimp only [Option.elim] <;> decide
theorem batch_plain {Fits} : (K.batchGiven N parameters future Fits).Plain := by unfold batchGiven Given.Plain; dsimp only; cases Program.index _ <;> dsimp only [Option.elim] <;> decide
theorem once_bound (h : parameters.share = 0) : (K.onceGiven N parameters future g l).Bound := ⟨once_plain, absurd h⟩
theorem batch_bound {Fits} (h : parameters.share = 0) : (K.batchGiven N parameters future Fits).Bound := ⟨batch_plain, absurd h⟩
theorem once_starts : let C := K.side g; let P := C.program l; let T := (K.thin N A).pair.side g
    (((K.slim N).pair.side g).start false).ids.Nodup → parameters.owns = 0 → P.drawn = [] → P.data ⊆ C.commit.data → (P.index.isSome → C.commit.near.any (·.2.exact)) → C.commit.dataLaw N.files ⊤ ∈ (A.once g).laws →
    P.Starts C.commit (K.onceGiven N parameters future g l) (T.cfg false) (T.start false) := by
  intro C P T apart owns drawn data near law
  have e : (T.start false).ids = [0, 1, 2, 3, 4, 5, 6, 7] ++ ((T.lent false ++ C.commit.shapes) ++ []).map Prod.fst := by cases g <;> rfl
  have e' : T.near false = C.commit.near.filter (·.2.exact) := by cases g <;> rfl
  replace apart : (T.start false).ids.Nodup := by cases g <;> exact apart
  refine ⟨⟨by cases g <;> rfl, by cases g <;> exact ⟨rfl, rfl⟩, rfl, .head _⟩, fun n u => ?_, fun i m => ?_, ⟨data, by cases g <;> exact law⟩, .inl drawn⟩
  · obtain rfl : n = 0 := Nat.le_zero.1 (owns ▸ u); exact List.mem_of_getElem? (i := 7) rfl
  suffices i ∈ [0, 1, 2, 3] ∨ i ∈ ((T.lent false ++ C.commit.shapes) ++ []).map Prod.fst by
    rw [e] at apart ⊢
    refine ⟨List.mem_append.2 (this.imp_left (by clear * -; revert i; decide)), fun n u k => ?_⟩
    obtain rfl : n = 0 := Nat.le_zero.1 (owns ▸ u); subst k
    exact this.elim (by decide) fun k => (List.nodup_append.1 apart).2.2 _ (by decide) _ k rfl
  have d := @List.map_subset _ _ _ _ (·.1) data i
  simp only [onceGiven, drawn, Programs.lent, e', Program.shapes, List.map_append, List.map_map, List.mem_append, comp_def] at m ⊢
  change Option.isSome ((K.side g).program l).index → _ at near; unfold P C at m
  cases u : ((K.side g).program l).index <;> rw [u] at m near; · simp only [Option.elim, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at m ⊢; tauto
  obtain ⟨x, a, b⟩ := (Option.any_eq_true ..).1 (near rfl)
  simp only [a, Option.filter_some, b, if_true, Option.elim, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at m ⊢; tauto
theorem batch_starts {Fits} (apart : (K.slim N).pair.begin.ids.Nodup) (own : K.batch.own.map (·.id) = (List.range' 1 parameters.owns).map ownNumber) (law : K.batch.dataLaw N.files Fits ∈ A.batch.laws)
    (fact : K.batch.drawnFact K.kinds ∈ A.granted) (some : K.batch.index.isSome) : let T := (K.thin N A).pair; K.batch.Starts K.batch (K.batchGiven N parameters future Fits) T.config T.begin := by
  intro T
  obtain ⟨q, u⟩ := Option.isSome_iff_exists.1 some
  have e : T.begin.ids = [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, indexZ, indexErrors, indexNought] ++ (K.batch.drawn.map (·.1) ++ (K.batch.data.map (·.1) ++ K.batch.own.map (·.id))) := by
    show [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ (T.batch.data ++ T.batch.own).map Prod.fst = _
    simp only [T, thin, papersBy, Papers.pair, Papers.programs, Program.near, u, Program.shapes, List.map_append, List.map_map, comp_def, List.append_assoc]; rfl
  replace apart : T.begin.ids.Nodup := apart
  have o n (k : n ≤ parameters.owns) : ownNumber n = 7 ∨ ownNumber n ∈ K.batch.own.map (·.id) := (eq_or_ne n 0).imp (by rintro rfl; rfl) fun _ => own ▸ List.mem_map_of_mem (List.mem_range'_1.2 (by omega))
  rw [e] at apart; simp only [List.nodup_append, List.mem_append] at apart
  obtain ⟨-, ⟨-, ⟨-, -, a1⟩, a2⟩, a3⟩ := apart
  refine ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, .head _⟩, fun n k => ?_, fun i m => ?_, ⟨List.Subset.refl _, law⟩, .inr (.tail _ (List.mem_append_right _ (.tail _ (List.mem_filter.2
    ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ fact)), ?_⟩))))⟩
  · have := o n k; simp only [e, List.mem_append, List.mem_cons]; tauto
  · simp only [batchGiven, u, e, Option.elim, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil] at m ⊢
    exact ⟨by tauto, fun n k z => by
      have := o n k; have := a1 i; have := a2 i; have := a3 7 (by decide) i; have := fun m => a3 i m i; simp only [← z, List.mem_cons] at *; grind⟩
  · unfold Program.drawnFact; generalize K.batch.drawn.map _ = D at a3; replace a3 := a3 indexErrors (by decide)
    rcases D with _ | ⟨a, _ | _⟩ <;> simp only [Fact.forPlans, Bool.not_false]; grind
theorem generates [Setting] {P : Program} {X cfg z G kinds} (b : P.Begun X cfg z G) (e : X.kinds = listedKinds ++ kinds) : Generates kinds := fun _ _ low => by
  rw [b.ground, e]; exact gen_listing low
end Readable.Key
