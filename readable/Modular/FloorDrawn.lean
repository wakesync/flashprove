-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights that a move leaves, as vectors for later constraints. -/
import Modular.Floor
import Modular.Reduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open KL Finset Function Sumcheck
variable [Setting] {n : ℕ} {lanes : Prop} {x : Summand.V} {y : Operands} {θ : Tabs F}
theorem prod_mapIdx {α : Type} [Inhabited α] (l : List α) (f : ℕ → α → F) : (l.mapIdx f).prod = ∏ i ∈ range l.length, f i l[i]! := by
  rw [List.mapIdx_eq_zipIdx_map, Sumcheck.prod_zipIdx]
theorem total_value : x.total y θ = x.value (y · θ) := by simp only [Summand.V.total, Summand.V.value, prod_mapIdx]
theorem rest_eq {u : Reduced.V} : x.rest u y θ =
    ∑ i ∈ range x.unknown.length, Reduced.coef.V u i * x.under x.unknown[i]!.1 (y i θ) (Reduced.eq.V u) := by
  simp only [Summand.V.rest, sum_mapIdx, Summand.V.under, mul_comm (List.prod _)]; rfl
def weightAt (ρ : ℕ → F) (k : ℕ × ℕ × ℕ) : ℕ → F := if k.2.2 = 0 then eqOn ρ k.1 (log2 k.2.1) else laneF ρ
def roundsAt (k : ℕ × ℕ × ℕ) : List ℕ := Dim.rounds ⟨k.2.1, k.1⟩
def Feasible (n : ℕ) (lanes : Prop) (k : ℕ × ℕ × ℕ) : Prop := (∀ a ∈ roundsAt k, a < n) ∧ (k.2.2 ≠ 0 → lanes ∧ k.1 = 0 ∧ k.2.1 = 32)
def drawnAt (n : ℕ) (lanes : Prop) (ρ : ℕ → F) : Drawn := fun k => if Feasible n lanes k then some (weightAt ρ k) else none
theorem log2_32 : log2 32 = 5 := by decide +kernel
theorem weightAt_reads {k ρ ρ'} (f : Feasible n lanes k) (h : ∀ a ∈ roundsAt k, ρ a = ρ' a) : weightAt ρ k = weightAt ρ' k := by
  have e {first m} (g : ∀ b < m, first + b ∈ roundsAt k) : eqOn ρ first m = eqOn ρ' first m :=
    funext fun _ => prod_congr rfl fun b c => by rw [h _ (g b (mem_range.1 c))]
  unfold weightAt; split
  · exact e fun b c => List.mem_range'_1.2 ⟨by simp, by simpa⟩
  · obtain ⟨-, p, q⟩ := f.2 ‹_›
    have m a (c : a < 5) : a ∈ roundsAt k := by simp [roundsAt, Dim.rounds, p, q, log2_32, c]
    exact e (first := 0) (m := 5) fun b c => m _ (by omega)
theorem weightAt_corner {k i j} (f : Feasible n lanes k) (hi : i < k.2.1) (hj : j < k.2.1) :
    weightAt (corner (2 ^ k.1 * i)) k j = if j = i then 1 else 0 := by
  have : eqOn (corner (2 ^ k.1 * i)) k.1 (log2 k.2.1) j = if j = i then 1 else 0 := by
    rw [eqOn_corner (hj.trans_le (le_log2 _)), Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt (hi.trans_le (le_log2 _))]
  unfold weightAt; split; · exact this
  obtain ⟨-, p, q⟩ := f.2 ‹_›
  rw [laneF_corner (q ▸ hj), ← this, q, log2_32, p]
/-- An array under the weights of these keys. -/
def underKeys (keys : List (ℕ × ℕ × ℕ)) (a : Values) (ρ : ℕ → F) : F :=
  overAll (keys.map (·.2.1)) fun is => ((keys.map (weightAt ρ)).zipWith (· ·) is).prod * a is
theorem underKeys_cons {k keys a ρ} : underKeys (k :: keys) a ρ = ∑ i ∈ range k.2.1, weightAt ρ k i * underKeys keys (a <| i :: ·) ρ := by
  simp only [underKeys, List.map_cons, overAll_cons, List.zipWith_cons_cons, List.prod_cons, mul_assoc, overAll_mul]
variable {keys : List (ℕ × ℕ × ℕ)} (all : ∀ k ∈ keys, Feasible n lanes k) (apart : (keys.flatMap roundsAt).Nodup)
include all apart
theorem underKeys_picks {is} (box : InBox is (keys.map (·.2.1))) : ∃ ρ : ℕ → F, (∀ b ∉ keys.flatMap roundsAt, ρ b = 0) ∧
    ∀ ρ', (∀ b ∈ keys.flatMap roundsAt, ρ' b = ρ b) → ∀ a, underKeys keys a ρ' = a is := by
  induction keys generalizing is with
  | nil => cases box; exact ⟨0, fun _ _ => rfl, fun _ _ _ => by simp [underKeys]⟩
  | cons k keys ih =>
    obtain _ | @⟨i, _, is, _, lt, box⟩ := box
    rw [List.forall_mem_cons] at all; rw [List.flatMap_cons, List.nodup_append] at apart
    obtain ⟨ρ, zero, h⟩ := ih all.2 apart.2.1 box
    refine ⟨fun b => if b ∈ roundsAt k then corner (2 ^ k.1 * i) b else ρ b, fun b m => ?_, fun ρ' e a => ?_⟩
    · rw [List.flatMap_cons, List.mem_append, not_or] at m; simp only [if_neg m.1, zero b m.2]
    rw [underKeys_cons, weightAt_reads all.1 fun b m => (e b (List.mem_append_left _ m)).trans (if_pos m),
      sum_congr rfl fun j m => by rw [weightAt_corner all.1 lt (mem_range.1 m)], sum_tied lt]
    exact h _ (fun b m => (e b (List.mem_append_right _ m)).trans (if_neg fun c => apart.2.2 b c b m rfl)) _
theorem underKeys_low (a b ρ) : Shallow (if b ∈ keys.flatMap roundsAt then if lanes ∧ b < 5 then 8 else 1 else 0)
    fun z => underKeys keys a (update ρ b z) := by
  induction keys generalizing a with
  | nil => simpa [underKeys] using Shallow.const _
  | cons k keys ih =>
    rw [List.forall_mem_cons] at all; rw [List.flatMap_cons, List.nodup_append] at apart
    have one i : Shallow (if b ∈ roundsAt k then if lanes ∧ b < 5 then 8 else 1 else 0) fun z => weightAt (update ρ b z) k i := by
      unfold weightAt; by_cases e : k.2.2 = 0 <;> simp only [e, if_true, if_false]
      · exact shallow_mono (shallow_eqOn ..) (by unfold roundsAt Dim.rounds; split_ifs <;> omega)
      · obtain ⟨l, p, q⟩ := all.1.2 e
        exact shallow_mono (shallow_laneF ..) (by simp only [roundsAt, Dim.rounds, p, q, log2_32, l, List.mem_range'_1, true_and]; split_ifs <;> omega)
    simp only [underKeys_cons]
    refine shallow_sum _ fun i _ => shallow_mono ((one i).mul (ih all.2 apart.2.1 _)) ?_
    have := fun c d => apart.2.2 b c b d rfl
    simp only [List.flatMap_cons, List.mem_append]
    by_cases c : b ∈ roundsAt k <;> by_cases d : b ∈ keys.flatMap roundsAt <;> simp only [c, d] <;> simp; exact (this c d).elim
omit all apart
/-- A polynomial of low degree that isn't 0. Where it doesn't vanish, the weights show the arrays. -/
theorem shows_of_nonzero [Large] {J} (n lanes keys) (a : J → Values) : ∃ (G : (ℕ → F) → F) (ρ₀ : ℕ → F), Low n (fun b => if lanes ∧ b < 5 then 8 else 1) G ∧
    (∀ b, n ≤ b → ρ₀ b = 0) ∧ G ρ₀ ≠ 0 ∧ ∀ ρ, G ρ ≠ 0 → (drawnAt n lanes ρ).Shows keys a := by
  have got {ρ us} (e : keys.map (drawnAt n lanes ρ) = List.map some us) : (∀ k ∈ keys, Feasible n lanes k) ∧ us = keys.map (weightAt ρ) := by
    have f k (m : k ∈ keys) : Feasible n lanes k := by
      by_contra c; have := List.mem_map_of_mem (f := drawnAt n lanes ρ) m; rw [e] at this; simp [drawnAt, c] at this
    refine ⟨f, List.map_injective_iff.2 (Option.some_injective _) ?_⟩
    rw [← e, List.map_map]; exact List.map_congr_left fun k m => if_pos (f k m)
  by_cases h : (∀ k ∈ keys, Feasible n lanes k) ∧ (keys.flatMap roundsAt).Nodup ∧ ∃ j is, InBox is (keys.map (·.2.1)) ∧ a j is ≠ 0
  · obtain ⟨all, apart, j, is, box, ne⟩ := h; obtain ⟨ρ, zero, at'⟩ := underKeys_picks all apart box
    refine ⟨underKeys keys (a j), ρ, fun b _ _ => shallow_mono (underKeys_low all apart ..) (by split <;> simp), fun b le => zero b fun m => ?_,
      at' ρ (fun _ _ => rfl) _ ▸ ne, fun ρ g _ us e z => (g ((got e).2 ▸ z j :)).elim⟩
    obtain ⟨k, m, c⟩ := List.mem_flatMap.1 m; exact ((all k m).1 b c).not_ge le
  · exact ⟨fun _ => 1, 0, fun _ _ _ => .const _, fun _ _ => rfl, one_ne_zero, fun ρ _ apart us e _ j is box =>
      by_contra fun ne => h ⟨(got e).1, apart, j, is, box, ne⟩⟩
theorem placed_keeps : let z := Summand.placed.V x n; z.lanes = x.lanes ∧ z.unknown = x.unknown ∧ x.dims.length ≤ z.dims.length := by
  unfold Summand.placed.V; split_ifs <;> simp
theorem leaves_of_isLeft {r : List CoinV} {u z κ} (e : Summand.placed.V x r.length = z) (h : IsLeft κ z r u) (w : z.Within r.length)
    (kept : z.kept = false) (ne : z.unknown ≠ []) (pos : ∀ q ∈ z.unknown, 0 < q.2) (first : ∀ i ∈ z.lanes, z.dims[i]!.first = 0)
    (l : x.lanes.isSome → lanes) : Leaves' (drawnAt r.length lanes (pointOf r)) r.length x u := by
  obtain ⟨a, b, c⟩ := e ▸ placed_keeps (x := x) (n := r.length)
  refine ⟨h.length ▸ c, by simpa [h.points], b ▸ ?_, fun i d hd => ?_, fun i d hd => ?_⟩
  · by_cases m : Summand.masked.V z; · exact h.masked m
    have := List.length_le_sum_of_one_le (z.unknown.map (·.2)) (List.forall_mem_map.2 pos)
    have := List.length_pos_iff.2 ne
    rw [h.plain m]; simp [Summand.masked.V, kept] at *; omega
  all_goals
    rw [e] at hd; obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hd
    have at' : z.dims[i]! = z.dims[i] := getElem!_pos ..
    have lane (c : x.lanes = some i) := at' ▸ And.intro (first i (a ▸ c)) (w.2 i (a ▸ c)).2
  swap
  · have within b (m : b ∈ z.dims[i].rounds) := w.1 b (List.mem_flatMap.2 ⟨_, List.getElem_mem lt, m⟩)
    rw [show u.points[i]! = Dim.point.V z.dims[i] r by simp [h.points, lt]]
    refine ⟨?_, fun j hj => ((h.weights i lt).2 j (at' ▸ hj)).trans ?_⟩
    · have := within (z.dims[i].first + log2 z.dims[i].size - 1); simp [Dim.point.V, Dim.rounds] at this ⊢; omega
    rw [eqAtV_point within]
    by_cases c : x.lanes = some i <;> simp only [Summand.V.weight, a, c, Summand.V.eq, at', if_true, if_false]
    rw [(lane c).1, (lane c).2, log2_32]; rfl
  refine ⟨_, if_pos ⟨fun b m => w.1 b (List.mem_flatMap.2 ⟨_, List.getElem_mem lt, ?a⟩), fun c => ?b⟩, fun j hj => ?c⟩
  case a => revert m; unfold roundsAt Dim.rounds; split <;> simp +contextual [*, log2]
  case b =>
    have c : x.lanes = some i := by simpa using c
    exact ⟨l (by simp [c]), by simp [(lane c).1], (lane c).2⟩
  case c =>
    refine ((h.weights i lt).2 j (at' ▸ hj)).trans ?_
    by_cases c : x.lanes = some i <;> simp only [Summand.V.weight, weightAt, a, c, Summand.V.eq, at'] <;> simp [c]
    split <;> simp [*, log2, eqOn]
end Readable.Direct.Mod
