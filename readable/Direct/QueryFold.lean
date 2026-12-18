-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A copy of the picked places folds as its sources do. -/
import Direct.QueryCopies
import Direct.StageLayout
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL
variable [Setting] {stage : ℕ} {c : Copy.V} {q : Queries.V} {d : Queried.V} {θ θ₀ : Tabs F} (of : c.Of q.toFolded.tables q.g stage)
include of

theorem copied_is (e : θ c.whole.id = c.copied q θ₀) : c.Is q θ θ₀ := fun d m j1 h1 j2 h2 i hi card hc row hr lane hl => by
  have lt := (Of.mem of m).2.2.2 j1 h1 j2 h2 i hi
  have := Classical.epsilon_spec (Of.fill of fun d j1 j2 i => (d, j1, j2, i)) d m j1 h1 j2 h2 i hi
  show θ c.whole.id _ = _
  rw [e]; refine (clip_inside (shape := [_, _, _, _, 32]) (.cons hc <| .cons (Nat.div_lt_of_lt_mul (mul_comm c.whole.A _ ▸ lt)) <| .cons (Nat.mod_lt _ of.pos.2.1) <|
    .cons (by simpa [Table.V.slab, of.whole.1] using hr) <| .cons hl .nil)).trans ?_
  simp [Nat.div_add_mod, this]
theorem copy_rows (m : d ∈ c.queried) {n} (le : Table.rows.V d.table.toTable ≤ n) (pos : 0 < Table.rows.V d.table.toTable) (lambda : ArrV) {y : ℕ → F}
    (padded : ∀ t ∈ c.source, ∀ row < Table.rows.V t, t.slots * t.width ≤ row → y row = 0) :
    ∑ row ∈ range (Table.rows.V c.whole), c.onRow lambda row * c.row d.table.toTable y row =
      ∑ row ∈ range n, lambda [row] * if row < Table.rows.V d.table.toTable then y row else 0 := by
  have room : c.whole.slots * c.whole.width ≤ Table.rows.V c.whole := le_roundUp of.pos.2.2.2.2
  have own t (k : t ∈ c.source) : d.table.toTable = t := List.mem_singleton.1 ((of.own t k).1 ▸ List.mem_map_of_mem (f := (·.table.toTable)) m)
  have cut {a b} (h : a ≤ b) {f : ℕ → F} (z : ∀ i < b, a ≤ i → f i = 0) : ∑ i ∈ range b, f i = ∑ i ∈ range a, f i :=
    (sum_subset (range_mono h) fun i u v => z i (mem_range.1 u) (by simpa using v)).symm
  unfold Copy.V.onRow Copy.V.row
  cases k : c.source.filter _ with
  | none =>
    have := le_foldl_max (List.mem_map_of_mem (f := (Table.rows.V ·.table.toTable)) m) 0
    rw [cut (min_le_left _ n) fun i _ _ => by simp [show ¬ i < Table.rows.V d.table.toTable by omega], cut (min_le_right (Table.rows.V c.whole) n) fun i _ _ => ?_]
    · exact sum_congr rfl fun i _ => by by_cases u : i < Table.rows.V d.table.toTable <;> simp [u, lt_of_lt_of_le _ this]
    refine mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun u => ?_)
    cases s : c.source with
    | none => have := ((of.hashed s).2.2.2.2.2.2 d m).2; omega
    | some t =>
      have o := of.own t s
      exact padded t s i (own t s ▸ u) ((Nat.mul_le_mul o.2.2.1.ge o.2.2.2.1).trans (by omega))
  | some t =>
    obtain ⟨s, w⟩ := Option.filter_eq_some_iff.1 k
    replace w := of_decide_eq_true w
    rw [own t s] at pos le ⊢
    have fit : t.slots * t.width ≤ Table.rows.V t := le_roundUp (Nat.pos_of_mul_pos_left pos)
    rw [cut ((of.own t s).2.2.1 ▸ room) fun i _ u => by simp [((Nat.le_div_iff_mul_le (by omega)).2 u).not_gt],
      cut (fit.trans le) fun i _ u => mul_eq_zero_of_right _ (ite_eq_right_iff.2 (padded t s i · u)), sum_range_mul, sum_range_mul]
    refine sum_congr rfl fun a ha => (cut w.le fun i u v => by simp [Nat.mod_eq_of_lt u, v.not_gt]).trans (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at *
    simp [two_digits (hi.trans w), ha, hi, (digits_lt ha hi).trans_le fit]
/-- The padding rows of a prescribed source are 0. -/
def Padding (c : Copy.V) (θ : Tabs F) : Prop := ∀ t ∈ c.source, ∀ card < Setting.parameters.cards, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2,
  ∀ row < Table.rows.V t, ∀ lane < 32, t.slots * t.width ≤ row → t.slab.entry θ card j1 a j2 row lane = 0
theorem fold_is {L} (lies : q.toFolded.Lies L) (hg : q.g ∣ 64) (is : c.Is q θ θ₀) (padded : Padding c θ₀) : let f := q.toFolded
    c.Picks q (L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) (L.laid θ₀)) (c.fold f θ) := fun d m side hs j1 h1 j2 h2 i hi => by
  have k : d.table.slab ∈ L.tables := lies.tables ▸ List.mem_map_of_mem (Of.mem of m).1
  have lt : q.picked d.table side j1 j2 i < d.table.toTable.A := (pickIn_lt (Nat.pos_of_dvd_of_pos hg (by decide)) hi _).1
  simp only [Copy.V.fold, Layout.fold, Layout.onRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lies.half, lies.ok.laid_number ⟨k, h1, h2, lt⟩]
  refine sum_congr rfl fun card hc => sum_comm.trans (sum_congr rfl fun lane hl => ?_)
  rw [mem_range] at *
  have u : L.half * side + card < Setting.parameters.cards := lies.cards ▸ Layout.card_lt (lies.sides ▸ hs) hc
  refine .trans ?_ (congrArg _ (copy_rows of m (lies.ok.each _ k).2.2.1 (lies.ok.each _ k).2.2.2.2.2.2 _ fun t s row a b => ?_))
  · rw [mul_sum]; refine sum_congr rfl fun row hr => ?_
    rw [is d m j1 h1 j2 h2 i hi _ u row (mem_range.1 hr) lane hl, Copy.V.source', ← lies.layout.half, lies.half, (two_digits hc).1]; ring
  · obtain rfl : d.table.toTable = t := List.mem_singleton.1 ((of.own t s).1 ▸ List.mem_map_of_mem (f := (·.table.toTable)) m)
    exact padded _ s _ u _ h1 _ lt _ h2 _ a _ hl b
end Readable.Direct
