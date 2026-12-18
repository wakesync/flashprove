-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The column queries, the folds of copies, and their weights at a point. -/
import Direct.Queries
import Direct.QueryCopies
import Direct.Batching
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL QueryState.V
variable [Setting] {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {stage : ℕ} {c : Copy.V} {q : Queries.V}

theorem sum_modified {α} (g : α → F) (f : α → α) : ∀ (l : List α) n (h : n < l.length), ((l.modify n f).map g).sum + g l[n] = (l.map g).sum + g (f l[n])
  | _ :: _, 0, _ => by simp; ring
  | _ :: l, n + 1, h => by simp [add_assoc, sum_modified g f l n (Nat.lt_of_succ_lt_succ h)]
/-- Other weights of copies for one stage. -/
def reweighed (x : QueryState.V) (stage : ℕ) (f : List (ℕ → F) → List (ℕ → F)) : QueryState.V :=
  { x with queries := x.queries.modify stage fun q => { q with onCopies := f q.onCopies } }
/-- The queries are the same, but for these weights. -/
def SameQueries (x y : QueryState.V) : Prop := y.queries.size = x.queries.size ∧
  (∀ n : ℕ, ∃ l, y.queries[n]! = { x.queries[n]! with onCopies := l }) ∧ y.links = x.links
theorem alike_weighed (f) : SameQueries x (reweighed x stage f) := ⟨Array.size_modify, fun n => by
  simp only [reweighed, getElem!_def, Array.getElem?_modify]
  split_ifs; · cases x.queries[n]? <;> exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩, rfl⟩
theorem get_mem (h : stage < x.queries.size) : x.queries[stage]! ∈ x.queries := by simp [h]
theorem SameQueries.mem {y} (h : SameQueries x y) (m : q ∈ y.queries) : ∃ p ∈ x.queries, ∃ l, q = { p with onCopies := l } := by
  obtain ⟨n, lt, rfl⟩ := Array.getElem_of_mem m; exact ⟨_, get_mem (h.1 ▸ lt), getElem!_pos y.queries n lt ▸ h.2.1 n⟩
theorem fine_weighed (h : x.Fine s) (lt : stage < x.queries.size) (f) : (reweighed x stage f).Fine s ∧ let q := x.queries[stage]!
    ∀ μ, (reweighed x stage f).owed μ + q.onU (q.u μ) = x.owed μ + Queries.V.onU { q with onCopies := f q.onCopies } (q.u μ) := by
  have A := alike_weighed (x := x) (stage := stage) f
  refine ⟨⟨⟨fun q m => ?_, fun y m => ?_, fun a m => ?_⟩, fun q m => ?_⟩, fun μ => ?_⟩
  · obtain ⟨p, k, l, rfl⟩ := A.mem m; exact { h.1.1 p k with }
  · obtain ⟨l, e⟩ := A.2.1 y.stage; exact ⟨A.1 ▸ (h.1.2 y m).1, e ▸ { (h.1.2 y m).2 with }⟩
  · obtain ⟨d, t, u, lt, k⟩ := h.1.3 a m; obtain ⟨l, e⟩ := A.2.1 d.stage
    exact ⟨d, t, u, A.1 ▸ lt, e ▸ k.imp (.imp fun _ k => { k with }) ({ · with })⟩
  · obtain ⟨p, k, l, rfl⟩ := A.mem m; exact h.2 p k
  · rw [QueryState.V.owed, QueryState.V.owed, add_assoc, add_assoc, getElem!_pos x.queries _ lt]
    refine congrArg₂ _ (congrArg List.sum (List.map_congr_left fun y _ => ?_)) (Array.toList_modify ▸ sum_modified _ _ _ _ lt)
    obtain ⟨l, e⟩ := A.2.1 y.stage; rw [e]; rfl
theorem queries_gains {s' δ} (h : x.Fine s) (g : Gains s s' δ) : x.Fine s' := (stable (μ := 0) h fun k _ m => ⟨g.keeps k m, rfl⟩).1

/-! ## Step 2 -/
section
variable (fine : x.Fine s) (lt : stage < x.queries.size) (e : x.queries[stage]! = q) (of : c.Of q.toFolded.tables q.g stage)
include fine lt e of
theorem wp_minusU_of [Judge] {onPlace} {R : CoinV → Prop} (coin : wp (V.coins q.sides (degreeRisk 1)) s fun k s' => R k ∧ ∃ u b, s' = s.at u b) :
    wp (minusU.V c.queried onPlace) (x, i, o, s) fun k p => ∃ x' u b, p = (x', i, o, s.at u b) ∧ R k ∧ x'.Fine s ∧ SameQueries x x' ∧
      ∀ μ y, c.Picks q (q.u μ) y → x'.owed μ = x.owed μ - ∑ side ∈ range q.sides, k side * ∑ z ∈ range (c.whole.J1 * c.whole.A), onPlace z * y side z := by
  unfold minusU.V queriesOf.V
  rw [(Of.mem of (Of.head of)).2.1]
  wp_steps; subst e
  refine wp_mono coin ?_
  rintro k _ ⟨r, u, b, rfl⟩
  wp_steps
  have := fine_weighed fine lt (· ++ c.queried.map (minus x.queries[stage]! k onPlace))
  exact ⟨_, u, b, rfl, r, this.1, alike_weighed (· ++ _), fun μ y p => add_right_cancel ((this.2 μ).trans (by rw [onU_minus (fine.1.1 _ (get_mem lt)) of p]; ring))⟩
/-- What foldsToU leaves, under the coins by run, place in a run and side. -/
structure FoldedToU (c : Copy.V) (q : Queries.V) (x x' : QueryState.V) (s s' : State) (z : RowValues.V) (gain : (Row F) → F) : Prop where
  (fine : x'.Fine s') (alike : SameQueries x x') (table : z.table = c.whole ∧ z.late = false)
  secret : z.z.shape = [Setting.parameters.cards, c.whole.J1, c.whole.J2, Table.rows.V c.whole] ∧ z.z.entry = id ∧ z.z.key % 2 = 1 ∧
    ¬ s.Fixed z.z.key ∧ s'.Fixed z.z.key
  gains : ∃ δ, Gains s s' δ ∧ ∀ μ θ y, μ z.z.key = c.whole.slab.read Setting.parameters.cards z.weight θ → c.Picks q (q.u μ) y →
    δ μ + x'.owed μ = x.owed μ + gain (c.fold q.toFolded θ - y)
theorem wp_foldsToU_of [Judge] (ok : s.Fine) {R : (Row F → F) → Prop}
    (coins : wp (V.coins (Table.chunks.V c.pieces) (degreeRisk 1)) s fun k s₁ => wp (eqCoins.V c.whole.A 1) s₁ fun w s₂ => (∃ u b, s₂ = s.at u b) ∧
      wp (V.coins q.sides (degreeRisk 1)) s₂ fun l s₃ => (R fun y => ∑ side ∈ range q.sides, l side * ∑ a ∈ range c.whole.A, w.1 [a] *
        ∑ j ∈ range c.whole.J1, k (c.pieces.J2 * j) * y side (c.whole.A * j + a)) ∧ ∃ u b, s₃ = s₂.at u b) :
    wp (foldsToU.V c q.toFolded) (x, i, o, s) fun z p => ∃ x' s' gain, p = (x', i, o, s') ∧ R gain ∧ FoldedToU c q x x' s s' z gain := by
  have lies := (e ▸ fine.1.1 _ (get_mem lt)).lies
  unfold foldsToU.V Table.newRowValues.V; dsimp only
  wp_use coins; intro k _ h; wp_use h; rintro w _ ⟨⟨u, b, rfl⟩, h⟩
  wp_step; refine wp_define fun onPlace _ place => ?_
  wp_use wp_minusU_of (s := s.at u b) fine lt e of h
  rintro l _ ⟨x', u, b, rfl, r, fine', alike, owed⟩
  wp_use wp_onCopyRows _; rintro onRow _ ⟨rfl, row⟩
  wp_use wp_newSecret (ok.at u b); rintro z s₁ ⟨g, shape, entry, odd, low, -⟩
  wp_use wp_claim g.fine (by simp only [entry, id]; linear); rintro _ s' ⟨g', fixed⟩
  refine wp_pure ⟨x', s', _, rfl, r, queries_gains (s := s) fine' (g.trans g').at, alike, ⟨rfl, rfl⟩, ⟨shape, entry, odd, fun f => f.1.not_ge low, fixed⟩,
    _, (g.trans g').at, fun μ θ y m p => ?_⟩
  rw [owed μ y p, add_comm, sub_add_eq_add_sub, add_sub_assoc, add_right_inj]
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, SecretV.at, entry, id, pow_one, Pi.sub_apply, mul_sub, sum_sub_distrib, sum_range_mul] at m ⊢
  refine congrArg₂ _ (sum_congr rfl fun side hs => ?_) (sum_congr rfl fun side _ => congrArg _ (sum_comm.trans (sum_congr rfl fun a ha => ?_)))
  · simp only [mul_sum, Copy.V.fold]
    rw [sum_comm, sum_comm (s := range c.whole.A)]; refine sum_congr rfl fun j hj => ?_
    rw [sum_comm (s := range c.whole.A)]; refine sum_congr rfl fun card hc => ?_
    rw [sum_comm (s := range c.whole.A)]; refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at *
    have : Setting.parameters.cards / q.toFolded.sides * side + card < Setting.parameters.cards := by
      conv_rhs => rw [← lies.cards, Layout.cards, ← lies.half]
      exact mul_comm side _ ▸ Lot.pair_lt hs hc
    rw [m, row r hr, Slab.read, clip_cons this, clip_cons (n := c.whole.slab.J1) hj, clip_cons (n := c.whole.slab.J2) (of.whole.1.ge), clip_cons (n := c.whole.slab.rows) hr, clip_nil]
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun lane _ => ?_
    simp only [mul_comm c.whole.A, Lot.pair_div (n := c.whole.A) (mem_range.1 ha), List.getD_cons_zero, List.getD_cons_succ]; ring
  · rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    have := Lot.pair_lt (mem_range.1 hj) (mem_range.1 ha)
    rw [mul_comm c.whole.A, place _ (.cons (by simpa [Table.places.V, of.whole.1] using this) .nil)]
    simp only [onFirst_cons, onNone_nil, mul_assoc]
    rw [sum_split this, (Lot.pair_div (mem_range.1 ha)).1, (Lot.pair_div (mem_range.1 ha)).2]; ring
/-- **The copy folds to u at the picked numbers**, as θ has it; and nothing is added if it does. -/
theorem wp_foldsToU [Judge] (ok : s.Fine) (θ μ) (r : F) : wp (foldsToU.V c q.toFolded) (x, i, o, s) fun z p => ∃ x' s' gain, p = (x', i, o, s') ∧
    FoldedToU c q x x' s s' z gain ∧ (∀ μ θ, μ z.z.key = c.whole.slab.read Setting.parameters.cards z.weight θ →
      c.Picks q (q.u μ) (c.fold q.toFolded θ) → s'.worth μ + x'.owed μ = s.worth μ + x.owed μ) ∧
    let μ' := Function.update μ z.z.key (c.whole.slab.read Setting.parameters.cards z.weight θ)
    Keeps μ s μ' s' ∧ (Sure → s'.worth μ' + x'.owed μ' + r = 0 → s.worth μ + x.owed μ + r = 0 ∧ c.Picks q (q.u μ) (c.fold q.toFolded θ)) := by
  obtain ⟨y, picks⟩ := exists_picks of (q.u μ)
  obtain ⟨n, -, pieces, rows, -⟩ := of.pieces
  have n0 : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl; have := Nat.mul_pos of.pos.2.2.1 of.pos.2.2.2.1; have := le_roundUp (a := c.whole.slots * c.whole.width) of.pos.2.2.2.2
    unfold Table.rows.V at rows; omega)
  let Y := c.fold q.toFolded θ - y
  refine wp_mono (wp_foldsToU_of fine lt e of ok (R := fun gain => gain 0 = 0 ∧ (Sure → s.worth μ + x.owed μ + r + gain Y = 0 → s.worth μ + x.owed μ + r = 0 ∧
    ∀ side < q.sides, ∀ a < c.whole.A, ∀ j < c.whole.J1, Y side (c.whole.A * j + a) = 0)) ?_) ?_
  · refine wp_batch_if (J := Fin q.sides × Fin c.whole.A) 0 (fun j m => if m % n = 0 then Y j.1 (c.whole.A * (m / n) + j.2) else 0) fun k _ _ _ one =>
      wp_eqCoins_if (J := Fin q.sides) 0 (fun side a => ∑ j ∈ range c.whole.J1, k (c.pieces.J2 * j) * Y side (c.whole.A * j + a)) fun w _ _ _ _ two =>
      ⟨⟨_, _, rfl⟩, wp_batch_if (J := Unit) (fun _ => s.worth μ + x.owed μ + r) _ fun l _ _ _ three =>
        ⟨⟨by simp, fun S z => ⟨(three S (fun _ => z) ()).1, fun side hs a ha j hj => ?_⟩⟩, _, _, rfl⟩⟩
    have := (one S (fun j => Eq.trans ?_ (two S (fun j => (zero_add _).trans ((three S (fun _ => z) ()).2 j j.2)) j.1 _ j.2.2)) (⟨_, hs⟩, ⟨_, ha⟩)).2 (j * n)
      (by rw [pieces]; exact Nat.mul_lt_mul_of_pos_right hj n0)
    · simpa [n0] using this
    rw [pieces]; simp only [Table.chunks.V, sum_range_mul, Pi.zero_apply, zero_add]
    refine sum_congr rfl fun m _ => (sum_eq_single_of_mem 0 (mem_range.2 n0) fun b hb ne => ?_).trans (by simp [n0])
    simp [Nat.mod_eq_of_lt (mem_range.1 hb), ne]
  rintro z _ ⟨x', s', gain, rfl, ⟨nil, luck⟩, h⟩
  obtain ⟨δ, g, eq⟩ := h.gains
  have keeps := (g.toKeeps μ).update h.secret.2.2.2.1 (c.whole.slab.read Setting.parameters.cards z.weight θ)
  refine ⟨x', s', gain, rfl, h, fun μ θ m p => by rw [g.worth, add_assoc, eq μ θ _ m p, sub_self, nil, add_zero], keeps, fun S zero => (luck S ?_).imp_right fun all d m side hs j1 h1 j2 h2 a ha => ?_⟩
  · have := eq _ θ y (Function.update_self ..) (by rwa [Queries.V.u, keeps.at (e ▸ fine.2 _ (get_mem lt)).2])
    rw [g.worth, ok.worth keeps, add_assoc _ (δ _), this, (stable fine fun k _ => keeps k).2] at zero
    linear_combination zero
  · have := all side hs _ (Nat.mod_lt (d.place q.g j1 j2 a) of.pos.2.1) _ (Nat.div_lt_of_lt_mul (mul_comm c.whole.A _ ▸ (Of.mem of m).2.2.2 j1 h1 j2 h2 a ha))
    rw [Nat.div_add_mod] at this; exact (sub_eq_zero.1 this).trans (picks d m side hs j1 h1 j2 h2 a ha)
end
end Readable.Direct
