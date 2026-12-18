-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarHop.lean: services side by side are simulated by their programs side by side. -/
import KL.StarLayer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
local notation "Batch" => VerifiableInference.Batch
variable {α β A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type}
/-- At most so many answers, all at inputs of seals. -/
def Covered (v : VerifiableInference.Table) (N : ℕ) : Prop := ∃ Z : List BitString, Z.length ≤ N ∧ ∀ y, v y ≠ none → y ∈ Z ∧ HasUse [6, 23, 24, 26] y
/-- What a service and its programs must meet, at b batches. -/
structure Meet (s : Service I) (P : Program I A B) (turn rate N b : ℕ) where
  Room : ℕ → P.State → Prop
  real : s.start.QueryBound turn ∧ ∀ σ, (∀ m r, (s.batch σ m r).QueryBound turn) ∧ ∀ t a, (s.part σ t a).QueryBound 0
  made : P.start.QueryBound turn ∧ ∀ σ, (∀ m r a, (P.batch σ m r a).QueryBound turn) ∧ ∀ t a x, (P.part σ t a x).QueryBound 0
  start : ∀ h, ∀ y ∈ (P.start.run h).support, P.laid y.2.2 = (fun _ => none) ∧ ∀ k ≤ b, Room k y.2.2
  less : ∀ k σ, Room (k + 1) σ → Room k σ ∧ ∀ h m r a, ∀ y ∈ ((P.batch σ m r a).run h).support, Room k y.2.2
  room : ∀ k σ, Room k σ → Covered (P.laid σ) N ∧ ∀ h t a x, ∀ y ∈ ((P.part σ t a x).run h).support, Room k y.2
  blind : ∀ v N h σ m r a, Covered v N → (P.batch σ m r a).run (hashWithValues v h) = (P.batch σ m r a).run h
  shy : ∀ v N h σ m r, Covered v N → ∀ F, (∀ x, F x ≤ 1) → expect ((s.batch σ m r).run (hashWithValues v h)) F ≤ expect ((s.batch σ m r).run h) F + (rate * N : ℕ) * (1 / 2 ^ 256)
def either (d d' : Layer I) : Layer I where
  State := d.State ⊕ d'.State
  laid := Sum.elim d.laid d'.laid
  batch s b := s.elim (fun s => (d.batch s b).bind fun y => .done (y.1, .inl y.2)) fun s => (d'.batch s b).bind fun y => .done (y.1, .inr y.2)
  part s t a := s.elim (fun s => (d.part s t a).bind fun y => .done (y.1, .inl y.2)) fun s => (d'.part s t a).bind fun y => .done (y.1, .inr y.2)
theorem first_last (v : Fin n → VerifiableInference.Table) (j y) (later : v j y = none ∨ ∀ i, j < i → v i y = none) : (firstOf (fun i => if i = j then fun _ => none else v i) y).or (v j y) = firstOf v y := by
  have key : ∀ l : List (Fin n), l.Pairwise (· < ·) → (l.findSome? fun i => (if i = j then fun _ => none else v i) y).or (if j ∈ l then v j y else none) = l.findSome? (v · y) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro p; have ih := ih (List.pairwise_cons.1 p).2; have lt := (List.pairwise_cons.1 p).1
      by_cases e : a = j
      · subst e
        rw [if_neg fun m => lt_irrefl _ (lt _ m), Option.or_none] at ih
        simp only [List.findSome?_cons, if_true, ih, List.mem_cons_self]
        obtain k | k := later
        · simp [k]
        · rw [List.findSome?_eq_none_iff.2 fun i m => k i (lt i m)]; cases v a y <;> rfl
      simp only [List.findSome?_cons, if_neg e, List.mem_cons, Ne.symm e, false_or]
      cases v a y; exacts [ih, rfl]
  simpa [firstOf] using key _ (List.pairwise_lt_finRange n)
variable (s : ∀ i, Service (I.moded (M i))) (P : ∀ i, Program (I.moded (M i)) A B) (told : ∀ i, Batch (M i) → A × B)
abbrev two (i) := either (plainly (s i)) ((P i).layer (told i))
/-- The first k are programs. -/
def starts (k : ℕ) : Starts (two s P told) := fun i => if i.val < k then ((P i).begin (told i)).bind fun y => .done (y.1, y.2.1, .inr y.2.2) else (s i).start.bind fun y => .done (y.1, y.2.1, .inl y.2.2)
variable {s P} {turn rate b q p : ℕ} {N : Fin n → ℕ} (meet : ∀ i, Meet (s i) (P i) turn rate (N i) b) {admits : ∀ i, M i → List ClientRequest → Prop}
theorem left_stays {d d' : Layer I} {σ : (either d d').State} (l : σ.isLeft) (h) : (∀ x, ∀ y ∈ (((either d d').batch σ x).run h).support, y.2.isLeft) ∧ ∀ t a, ∀ y ∈ (((either d d').part σ t a).run h).support, y.2.isLeft := by
  obtain σ | σ := σ; swap; · cases l
  exact ⟨fun _ _ m => let ⟨_, _, e⟩ := mem_map_run m; e ▸ rfl, fun _ _ _ m => let ⟨_, _, e⟩ := mem_map_run m; e ▸ rfl⟩
theorem left_none {i} {σ : (two s P told i).State} (l : σ.isLeft) : (two s P told i).laid σ = fun _ => none := by obtain σ | σ := σ; exacts [rfl, nomatch l]
theorem left_starts {k : ℕ} {h} {i : Fin n} (le : k ≤ i.val) : ∀ y ∈ ((starts s P told k i).run h).support, y.2.2.isLeft := fun y m => by
  rw [starts, if_neg (not_lt.2 le)] at m; obtain ⟨_, -, rfl⟩ := mem_map_run m; rfl
theorem keep {γ : Fin n → Type} {Q : ∀ i, γ i → Prop} {σ : ∀ i, γ i} {i j z} (old : Q j (σ j)) (new : Q i (σ i) → Q i z) : Q j (update σ i z j) := by
  by_cases e : j = i
  · subst e; rw [update_self]; exact new old
  · rwa [update_of_ne e]
theorem into (j : Fin n) : Below (joint _ (starts s P told j)) (around _ j (starts s P told j)) (Limits.all admits b q p) 0 := .of_along fun h => by
  refine ⟨fun _ _ _ σ σ' => σ = σ' ∧ (σ.1 j).isLeft, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ σ _ y ⟨rfl, l⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (Option.getD · _) (first_last _ j y (.inl (congrFun (left_none told l) y))).symm, rfl, l⟩
  · rintro _ _ _ σ _ x - ⟨rfl, l⟩
    simp only [World.at, Layer.world, beside, left_none told l, ite_self, values_none, Ride.run_map]
    exact .maps fun y m => ⟨rfl, rfl, keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) l fun l => (left_stays l h).1 _ y m⟩
  · rintro _ _ _ σ _ t a ⟨rfl, l⟩
    simp only [World.at, Layer.world, beside, left_none told l, ite_self, values_none]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl, l⟩
    simp only [Option.elim, Ride.run_map]
    exact .maps fun y m => ⟨rfl, rfl, keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) l fun l => (left_stays l h).2 _ _ y m⟩
  simp only [Layer.world, Ride.run_map]
  exact .maps fun a m => ⟨rfl, rfl, rfl, left_starts told le_rfl _ (mem_each m j)⟩
include meet
theorem two_asks (i σ) : (∀ x, ((two s P told i).batch σ x).QueryBound turn) ∧ ∀ t a, ((two s P told i).part σ t a).QueryBound 0 := by
  obtain σ | σ := σ
  · exact ⟨fun _ => qb_done (qb_done (((meet i).real.2 σ).1 ..) _) _, fun _ _ => qb_done (((meet i).real.2 σ).2 ..) _⟩
  refine ⟨fun _ => qb_done (qb_done (((meet i).made.2 _).1 ..) _) _, fun t _ => qb_done ?_ _⟩
  simp only [Program.layer]; cases σ.2[t]?
  exacts [trivial, qb_done (((meet i).made.2 _).2 ..) _]
theorem outOf (j : Fin n) : Below (around _ j (starts s P told (j + 1))) (joint _ (starts s P told (j + 1))) (Limits.all admits b q p) (b * ((rate * N j : ℕ) * (1 / 2 ^ 256))) := .of_along fun h => by
  generalize e : ((rate * N j : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞) = δ
  let Q k i (z : (two s P told i).State) : Prop := z.elim (fun _ => False) fun z => (meet i).Room k z.1
  refine ⟨fun k _ c σ σ' => σ = σ' ∧ (∀ i, j < i → (σ.1 i).isLeft) ∧ Q k j (σ.1 j) ∧ c = k * δ, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k le => .mono ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)⟩
  · rintro _ _ _ σ _ y ⟨rfl, l⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (Option.getD · _) (first_last _ j y (.inr fun i lt => congrFun (left_none told (l.1 i lt)) y)), rfl, l⟩
  · rintro k _ _ σ _ ⟨⟨i, m⟩, members⟩ - ⟨rfl, l, r, rfl⟩
    simp only [World.at, Layer.world, beside, values_none, Ride.run_map, Nat.cast_succ, add_mul, one_mul]
    refine .near (fun F one => ?_) (.maps fun y mem => ⟨rfl, rfl, fun i' lt => keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) (l i' lt) fun l => (left_stays l h).1 _ y mem, ?_, rfl⟩)
    · split; · rw [values_none]; exact le_self_add
      have cover : Covered ((two s P told j).laid (σ.1 j)) (N j) := by revert r; cases σ.1 j; exacts [False.elim, fun r => ((meet j).room _ _ r).1]
      rw [Ride.run_withValues]
      cases σ.1 i <;> simp only [either, Sum.elim_inl, Sum.elim_inr, plainly, Program.layer, Service.world, bind, pure, Ride.run_map, expect_map]
      exacts [e ▸ (meet i).shy _ _ _ _ _ _ cover _ fun _ => one _, by erw [(meet i).blind _ _ _ _ _ _ _ cover]; exact le_self_add]
    by_cases u : j = i
    · subst u
      dsimp only; rw [update_self]
      revert r mem; cases σ.1 j; · exact fun r => r.elim
      intro r mem
      obtain ⟨_, mem₀, rfl⟩ := mem_map_run mem; obtain ⟨z, mem', rfl⟩ := mem_map_run mem₀
      exact ((meet j).less _ _ r).2 _ _ _ _ z mem'
    dsimp only; rw [update_of_ne u]
    revert r; cases σ.1 j; exacts [id, fun r => ((meet j).less _ _ r).1]
  · rintro k _ _ σ _ t a ⟨rfl, l, r, rfl⟩
    simp only [World.at, Layer.world, beside, Twin2.withValues_of_quiet _ _ ((two_asks told meet _ _).2 ..)]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl, l, r, rfl⟩
    rename_i i
    simp only [Option.elim, Ride.run_map]
    refine .maps fun y mem => ⟨rfl, rfl, fun i' lt => keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) (l i' lt) fun l => (left_stays l h).2 _ _ y mem, keep (Q := Q k) r ?_, rfl⟩
    revert mem; cases σ.1 i; · exact fun _ r => r.elim
    rename_i z
    intro mem r
    obtain ⟨_, mem', rfl⟩ := mem_map_run mem
    simp only [Program.layer] at mem'
    revert mem'; cases z.2[(σ.2.take t).count i]? <;> intro mem'
    · cases (PMF.mem_support_pure_iff ..).1 mem'; exact r
    obtain ⟨w, u, rfl⟩ := mem_map_run mem'
    exact ((meet i).room _ _ r).2 _ _ _ _ w u
  simp only [Layer.world, Ride.run_map]
  refine .maps fun a m => ⟨rfl, rfl, rfl, fun i lt => left_starts told lt _ (mem_each m i), ?_, rfl⟩
  have := mem_each m j
  rw [starts, if_pos (Nat.lt_succ_self _)] at this
  obtain ⟨_, u, v⟩ := mem_map_run this; obtain ⟨z, u', rfl⟩ := mem_map_run u
  show Q k j (a j).2.2
  rw [v]; exact ((meet j).start h z u').2 k le
theorem change (j : Fin n) {ε} (near : (s j).world.Near ((P j).world (told j)) ⟨admits j, b, q + (n + b) * turn, p⟩ ε) :
    Below (around _ j (starts s P told j)) (around _ j (starts s P told (j + 1))) (Limits.all admits b q p) ε := fun run E => by
  have few i : (starts s P told j i).QueryBound turn := by
    unfold starts; split
    exacts [qb_done (qb_done (meet i).made.1 _) _, qb_done (meet i).real.1 _]
  rw [← root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (s j).start _ (fun _ _ => rfl) (if_neg (lt_irrefl _)) fun _ _ _ => rfl,
    ← root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := starts s P told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((P j).begin (told j)) (starts s P told (j + 1))
      (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) fun h y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ((meet j).start h z u).1]
  refine tree_near near _ run.few (fun id x => ?_) E
  have k v σ c' p' := build_ok (j := j) (two_asks told meet) run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
  refine ⟨lift_batches (fun _ => (k ..).1) _, (lift_bounded (fun _ => (k ..).2) _ _ (qb_each few)).mono ?_ le_rfl⟩
  have : run.batchCount * turn ≤ b * turn := Nat.mul_le_mul_right _ run.few
  show q + _ + _ ≤ q + _; rw [Nat.add_mul]; omega
omit meet
theorem atFirst : Below (Service.all s).world (joint _ (starts s P told 0)) (Limits.all admits b q p) 0 := .of_along fun h => by
  have up (σ : ∀ i, (s i).State) (i z) : update (fun i => (Sum.inl (σ i) : (two s P told i).State)) i (.inl z) = fun i' => .inl (update σ i z i') := funext fun i' => (apply_update (fun i => Sum.inl) σ i z i').symm
  refine ⟨fun _ _ _ σ σ' => σ' = (fun i => .inl (σ.1 i), σ.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ σ _ y rfl
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨(congrArg (Option.getD · (h y)) (show List.findSome? (fun _ => none) (List.finRange n) = none by simp)).symm, rfl⟩
  · rintro _ _ _ σ _ x - rfl
    simp only [World.at, Layer.world, beside, values_none, either, plainly, Sum.elim_inl, Service.world, Service.all, bind, pure, Ride.run_map, PMF.map_comp]
    exact .maps fun y m => ⟨rfl, Prod.ext (up ..) rfl⟩
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Layer.world, beside, values_none, either, plainly, Sum.elim_inl, Service.world, Service.all]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl⟩
    simp only [Option.elim, Ride.run_map, PMF.map_comp]
    exact .maps fun y m => ⟨rfl, Prod.ext (up ..) rfl⟩
  simp only [Layer.world, Service.world, Service.all, Ride.run_map]
  rw [each_map (g := starts s P told 0) (f := fun i => (s i).start) (h := h) _ fun i => Ride.run_map .., PMF.map_comp]
  exact .maps fun a m => ⟨rfl, rfl, rfl⟩
theorem atLast : Below (joint _ (starts s P told n)) ((Program.all P).world (leakOfAll told)) (Limits.all admits b q p) 0 := .of_along fun h => by
  have up (σ : ∀ i, (P i).State) (l : Fin n → List B) (i z w) : update (fun i => (Sum.inr (σ i, l i) : (two s P told i).State)) i (.inr (z, w)) = fun i' => .inr (update σ i z i', update l i w i') :=
    funext fun i' => by by_cases e : i' = i <;> (try subst e) <;> simp [*]
  refine ⟨fun _ _ _ σ σ' => ∃ l : Fin n → List B, σ = (fun i => .inr (σ'.1.1 i, l i), σ'.1.2) ∧ σ'.2.length = σ'.1.2.length ∧ (∀ i, (l i).length = σ'.1.2.count i) ∧
    ∀ t i, σ'.1.2[t]? = some i → (l i)[(σ'.1.2.take t).count i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ _ σ y ⟨l, rfl, r⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨rfl, l, rfl, r⟩
  · rintro _ _ _ _ ⟨⟨σ, who⟩, later⟩ ⟨⟨i, m⟩, members⟩ - ⟨l, rfl, u, v, w⟩
    simp only [World.at, Layer.world, beside, values_none, either, Program.layer, Program.all, Sum.elim_inr, Ride.run_map, PMF.map_comp] at u v w ⊢
    refine .maps fun y _ => ⟨rfl, _, Prod.ext (up ..) rfl, by simp [u], fun i' => ?_, fun t i' e => ?_⟩
    · by_cases e : i' = i; exacts [by subst e; simp [v], by simp [e, Ne.symm e, v]]
    simp only [comp_apply] at e ⊢
    by_cases lt : t < who.length
    · rw [List.getElem?_append_left lt] at e
      rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t i' e]
      by_cases c : i' = i
      · subst c; rw [update_self, List.getElem?_append_left (v _ ▸ count_lt e)]
      · rw [update_of_ne c]
    obtain rfl : t = who.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    obtain rfl : i = i' := by simpa using e
    rw [update_self, List.take_left' rfl, ← v, ← u]; simp; rfl
  · rintro _ _ _ _ ⟨⟨σ, who⟩, later⟩ t a ⟨l, rfl, u, v, w⟩
    simp only [World.at, Layer.world, beside, values_none, either, Program.layer, Program.all, Sum.elim_inr] at u v w ⊢
    cases e : who[t]? with
    | none => rw [List.getElem?_eq_none_iff.2 (u ▸ List.getElem?_eq_none_iff.1 e)]; exact .pure ⟨rfl, l, rfl, u, v, w⟩
    | some i =>
      simp only [Option.elim_some, w t i e]
      cases later[t]? with
      | none => exact .pure ⟨rfl, l, Prod.ext (update_eq_self ..) rfl, u, v, w⟩
      | some x =>
        simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
        exact .maps fun y _ => ⟨rfl, l, Prod.ext ((up ..).trans (by rw [update_eq_self]; rfl)) rfl, u, v, w⟩
  simp only [Layer.world, Program.begin, Program.all, Ride.run_map]
  rw [each_map (g := starts s P told n) (f := fun i => (P i).start) (h := h) (fun i y => (y.1, y.2.1, .inr (y.2.2, []))) fun i => by
    rw [starts, if_pos i.2]; exact (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)), PMF.map_comp]
  erw [PMF.map_comp]
  exact .maps fun a m => ⟨rfl, rfl, fun _ => [], rfl, rfl, fun _ => rfl, nofun⟩
include meet in
/-- **Side by side.** -/
theorem all_hides {ε : Fin n → ℝ≥0∞} (near : ∀ j, (s j).world.Near ((P j).world (told j)) ⟨admits j, b, q + (n + b) * turn, p⟩ (ε j)) :
    (Service.all s).world.SimulatedBy (Program.all P).simulator (fun x => PMF.pure (leakOfAll told x)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * N j : ℕ) * (1 / 2 ^ 256)))) := fun run => by
  let e (k : ℕ) : ℝ≥0∞ := if lt : k < n then ε ⟨k, lt⟩ + b * ((rate * N ⟨k, lt⟩ : ℕ) * (1 / 2 ^ 256)) else 0
  have hops : ∀ k ≤ n, Below (Service.all s).world (joint _ (starts s P told k)) (Limits.all admits b q p) (∑ i ∈ Finset.range k, e i) := fun k => by
    induction k with
    | zero => exact fun _ => atFirst told
    | succ k ih =>
      intro lt
      have := (((ih (Nat.le_of_lt lt)).trans (into told ⟨k, lt⟩)).trans (change told meet _ (near _))).trans (outOf told meet _)
      rwa [Finset.sum_range_succ_comm, show e k = _ from dif_pos lt, add_comm (ε _), add_assoc, ← zero_add (∑ _ ∈ _, _)]
  have := ((hops n le_rfl).trans (atLast told)).near run
  rw [Program.lazy, zero_add, Finset.sum_range] at this
  exact this.trans_eq (Finset.sum_congr rfl fun i _ => dif_pos i.2)
end FlashProve.Compiler.Star
