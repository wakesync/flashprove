-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's segments, pairs and cuts are the pieces of KL.Every. -/
import Direct.LongShape
import Direct.AttentionTiles
import KL.EveryFront
namespace Readable.Direct
open KL KL.Spec KL.Every Model Long List
open Nemotron (Axis.keyspan)
theorem stem_append (p s : String) (h :
    let l := ["plane", "head_slot", "listed_span", "limb", "gauge", "entry", "chunks", "pairs"]
    p ∈ l ∧ ∀ a ∈ l, p.toList <+: a.toList → a = p := by decide +kernel)
    (n : ¬"entry".toList <+: p.toList := by decide +kernel) : stem (p ++ s) = stem p := by
  unfold stem; generalize ["plane", "head_slot", "listed_span", "limb", "gauge", "entry", "chunks", "pairs"] = l at h
  have e : l.find? (·.toList <+: (p ++ s).toList) = l.find? (·.toList <+: p.toList) := by
    rw [String.toList_append, ← head?_filter, ← head?_filter]
    exact congrArg _ (filter_congr fun a m => decide_eq_decide.2 ⟨fun u =>
        (prefix_or_prefix_of_prefix u (prefix_append ..)).elim id
      fun v => h.2 a m v ▸ prefix_rfl, (·.trans (prefix_append ..))⟩)
  obtain ⟨x, u⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨p, h.1, decide_eq_true (prefix_rfl (l := p.toList))⟩ :
    (l.find? (·.toList <+: p.toList)).isSome)
  have : x ≠ "entry" := fun k => n (by simpa [k] using find?_some u)
  rw [e, u]; simp [this]
theorem range_rows {α} (f : ℕ → ℕ → α) (n) :
    ((range n).flatMap fun s => (range (s + 1)).map (f s)) = (range (n * (n + 1) / 2)).map fun j =>
        f (corner j).1 (corner j).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_succ (n := n), flatMap_append, ih, half_step, range_add, map_append, flatMap_singleton, map_map]
    exact congrArg _ (map_congr_left fun k m => by simp [corner_at (Nat.le_of_lt_succ (mem_range.1 m))])
theorem triangle_eq (n) : Model.triangle n = (range (n * (n + 1) / 2)).map corner := range_rows Prod.mk n
theorem range_runs {α} (f : ℕ → ℕ → α) (n p) :
    ((range n).flatMap fun r => (range p).map (f r)) = (range (n * p)).map fun j => f (j / p) (j % p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, ih, Nat.succ_mul, range_add, map_append, flatMap_singleton, map_map]
    refine congrArg _ (map_congr_left fun k m => ?_)
    have := mem_range.1 m
    simp [mul_comm n, Nat.mul_add_div (Nat.zero_lt_of_lt this), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
theorem cutAt_nodup {own K a ends} (h : (a :: ends).IsChain (· < ·)) : (cutAt own K ends a).Nodup := by
  induction ends generalizing a with
  | nil => exact .nil
  | cons b ends ih =>
    rw [isChain_cons_cons] at h
    exact nodup_cons.2 ⟨fun m => h.1.not_ge ((cut_from 0 h.2).2.2 _ m).2.2.2, ih h.2⟩
theorem flatten_pairs {α} {a b : List α} (h : a.length = b.length) : (a.zipWith ([·, ·]) b).flatten.Perm (a ++ b) := by
  induction a generalizing b with
  | nil => cases b; exacts [.nil, nomatch h]
  | cons x a ih => cases b; exacts [(nomatch h), Perm.cons _ (((ih (Nat.succ.inj h)).cons _).trans perm_middle.symm)]
/-- The piece that the text lists by run, first and last, in a layer with runs of K segments. -/
def cutPiece (K : ℕ) (y : ℕ × ℕ × ℕ) : Every.Piece := ⟨y.1 = 0, y.2.1, y.2.2 - y.2.1, K⟩
theorem listed_cut (name : ℕ → String) (K r a ends) :
    (((a :: ends).zip ends).mapIdx fun i y => (name i, r, y)).map (cutPiece K ·.2) = cutAt (r = 0) K ends a :=
  ext_getElem (by simp [cutAt]) fun _ _ _ => by simp [cutAt, cutPiece]
variable [M : Model] (P : Every.Plan)
theorem pairsIn_eq (G) {K} (h : 0 < K) : pairsIn G K = (range (positions / G.keys / K * pairs K)).map (pairAt K) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one.2 h
  simp only [pairsIn, range_succ_eq_map (n := K), flatMap_cons, range_zero, map_nil, nil_append, flatMap_map, range_rows,
      range_runs, pairs_is h]
  unfold pairAt; rw [pairs_is h]; rfl
def listedCuts (i : ℕ) : List (String × ℕ × ℕ × ℕ)
    := let c := cuts Direct.longer (P.at i) (M.settings.block i).rotary; c.1.flatten ++ c.2
def Segmented (i : ℕ) : Prop := (0 < i ∧ i ≤ layers) ∧ (Direct.longer.join i).weights ≠ [] ∧
  ((M.settings.block i).rotary → (P.at i).earlier.length = (P.at i).own.length)
variable [S : ByHeads P]
include S
theorem keySpans_eq : keySpans = axis "keypiece" M.cards :: cardSpans.map fun x =>
    axis s!"key_{x.name}" x.size := by rw [keySpans, S.spanAxes]; rfl
theorem names_keySpans : Names keySpans ["keypiece", "key_high", "key_in_chunk", "key_quarter0", "key_quarter1"] := by
  rw [keySpans_eq P]; exact .of_eq (by simp only [cardSpans, axis, List.map]; decide +kernel) (by simp [Bare, axis])
theorem stands_keySpans : Stands (Axis.keyspan wholeBatch) keySpans 4 :=
  have := S.eight; ⟨rfl, by rw [keySpans_eq P]; exact volume_spans (a := piece) rfl⟩
theorem long_position : position = piece :: cardSpans ++ [Model.pos] := congrArg (· ++ [Model.pos]) S.spanAxes
theorem long_positions : positions = 256 * M.spans := by
  rw [positions, long_position P, volume_append, volume_cons, S.whole]; show M.cards * _ * 32 = _; rw [S.cards]; ring
/-- A segment has n spans in four quarters, a chunk k segments, and the request c chunks. -/
theorem long_sizes : ∃ n k c, (0 < n ∧ 0 < k ∧ 0 < c) ∧ Direct.longer.keys = 32 * n ∧ Direct.longer.chunk = 32 * n * k ∧
    8 * M.spans = n * (k * c) ∧ Direct.longer.keys / 128 * 4 = n := by
  obtain ⟨-, -, z, ⟨a, k, b⟩, -⟩ := (of_decide_eq_true S.ok).1
  obtain ⟨c, d⟩ := S.chunks; have p := S.eight.spans; have q := z.2.2.2.1; have w := S.whole
  generalize (site M.settings wholeBatch).spans = n at a q
  rw [b, ← a] at d
  refine ⟨n, k, c, ⟨q, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩, a.symm, a ▸ b, by nlinarith, ?_⟩
  iterate 2 rintro rfl; omega
  simp only [cardSpans, volume_cons, volume_nil, axis, ← a, Nat.mul_div_mul_left _ _ (show 0 < 32 by decide)] at w ⊢
  have := Nat.div_mul_le_self M.spans n
  have : n ≤ 32 * n / 128 * (2 * (2 * 1)) := Nat.le_of_mul_le_mul_left (this.trans_eq w.symm) (Nat.pos_of_mul_pos_right (w ▸ p :))
  omega
variable {P} {i : ℕ} (h : Segmented P i)
include h
theorem Segmented.cutting : (P.at i).cutting (siteAt M.settings wholeBatch i) (Every.run M.settings P i) ∧
    (device M.settings P i).ok := by
  have := (of_decide_eq_true S.ok).2 (i - 1) (Nat.sub_one_lt_of_le h.1.1 h.1.2); rw [Nat.sub_add_cancel h.1.1] at this
  exact ⟨this.2.2.2.1, this.2.2.1⟩
omit S in
theorem Segmented.skip : (siteAt M.settings wholeBatch i).skip = Direct.longer.chunk / Direct.longer.keys := if_neg h.2.1
theorem run_eq : let G := Direct.longer; let K := if (M.settings.block i).rotary then G.chunk / G.keys else positions / G.keys
    Every.run M.settings P i = K ∧ K ≠ 0 := by
  obtain ⟨n, k, c, p, a, b, d, -⟩ := long_sizes P
  obtain ⟨u, -, -, -, -, v⟩ := of_decide_eq_true h.cutting.1; replace u := (of_decide_eq_true u).2
  have e : (siteAt M.settings wholeBatch i).chunks = k * c := by
    show 8 * M.spans / (Direct.longer.keys / 32) = _; rw [a, d,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ p.1]
  have f : Direct.longer.chunk / Direct.longer.keys = k := by rw [a, b, Nat.mul_div_cancel_left _ (by omega)]
  have g : positions / Direct.longer.keys = k * c := by
    rw [long_positions P, a, show 256 * M.spans = 32 * n * (k * c) by nlinarith, Nat.mul_div_cancel_left _ (by omega)]
  rw [e, h.skip, f] at u v
  have l : (P.at i).own.getLastD 0 = k * c := by
    rcases w : (P.at i).own with _ | ⟨x, l⟩ <;> rw [w] at u; exacts [absurd (Option.some.inj u) v.ne,
        by simpa [getLast?_cons] using u]
  simp only [Every.run, if_neg h.2.1, l, f, g, min_eq_left v.le, true_and]; split <;> omega
theorem listed_run : ∀ y ∈ listedCuts P i, y.2.1 ≠ 0 → Every.run M.settings P i = y.2.1 := fun y m z => by
  rw [(run_eq h).1]; simp only [listedCuts, cuts] at m
  split at m <;> simp only [*, if_true, if_false, Bool.false_eq_true]
  · replace m := (flatten_pairs (by simp [h.2.2 ‹_›])).subset (append_nil _ ▸ m :)
    simp only [mem_append, mem_mapIdx] at m; obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := m; exacts [absurd rfl z, rfl]
  · simp only [mem_append, mem_mapIdx, ← flatMap_def, flatMap_singleton'] at m; obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := m
    exacts [absurd rfl z, rfl]
theorem cuts_perm : ((listedCuts P i).map fun y => cutPiece (Every.run M.settings P i)
    y.2).Perm (pieces M.settings P wholeBatch i) ∧
    (pieces M.settings P wholeBatch i).Nodup := by
  obtain ⟨u, -, v, -⟩ := of_decide_eq_true h.cutting.1; have k := (run_eq h).2
  refine ⟨?_, nodup_append.2 ⟨cutAt_nodup (of_decide_eq_true u).1, cutAt_nodup (of_decide_eq_true v).1, ?_⟩⟩
  · simp only [listedCuts, cuts, pieces, h.skip, pairs, ← Nat.choose_two_right]
    split <;> simp only [*, if_true, if_false, Bool.false_eq_true] at k
    · rw [append_nil]; refine ((flatten_pairs (by simp [h.2.2 ‹_›])).map _).trans (.of_eq ?_)
      simp only [map_append, listed_cut, k, decide_true, decide_false]
    · simp only [← flatMap_def, flatMap_singleton', map_append, listed_cut, k, decide_true, decide_false, Perm.refl]
  · rintro q a _ b rfl; exact nomatch ((Site.cuts_sum u 0).2 q a).1.1.symm.trans ((Site.cuts_sum v 0).2 q b).1.1
end Readable.Direct
