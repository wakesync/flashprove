-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridAttend.lean: attention's tables have one setting, and its rules force its update. After SuperAttend. -/
import KL.HybridKit
import KL.HybridTiles
import KL.HybridRules
import KL.SuperAttend
namespace KL.Super.Hybrid.AttentionRules
open Super.AttentionRules (atTop scores_lay)
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries attentionWeights val_times
open Nemotron.Axis
open Super.Attention (steps coarse lifts gates fine within falling)
variable [Shape] {W W' : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Source} {r : ℕ → Row} {L : Starts} {t : Cell} {x : Ex}

variable [Reach] [Fold]
theorem one {D F} (hs : S.named) : ∀ t ∈ tabs B i S, t.One D F := by
  simp only [tabs, List.forall_mem_cons]
  refine ⟨one_of fun W W' e H => ?_, one_of fun W W' e H => ?_, round_one ?_, one_of fun W W' e H => ?_, by simp⟩
  · exact clamp_same H.bits H.bits' H.zero H.zero' (H.outer _ (by change Avoids _ _; simp [timesCoded, times, Source.features, queries, entry, weights, hs.ne "features" "attention/project/queries"]; simp [cell]))
  · have o (k) := H.outer (times i (S.x B) k (each [keyHead, c]) d) (by change Avoids _ _; simp [times, Source.x, keys, entry, weights, hs.ne "x" "attention/project/keys"]; simp [cell])
    exact (clamp_same H.bits H.bits' (fun r m => H.zero r (List.mem_append_left _ m)) (fun r m => H.zero' r (List.mem_append_left _ m)) (o _)).trans
      (clamp_same H.bits H.bits' (fun r m => H.zero r (List.mem_append_right _ m)) (fun r m => H.zero' r (List.mem_append_right _ m)) (o _))
  · change Avoids _ _; simp [words, mixed, entry, stored, cell]
  obtain ⟨A, p, q, u, v, g, -⟩ := scores_lay H.bits H.zero
  obtain ⟨A', p', q', u', v', g', -⟩ := scores_lay H.bits' H.zero'
  rw [H.outer _ (by
    change Avoids _ _
    simp [gap, top, triangle, inRow, datum, scores, words, entry, stored, cell,
      show Avoids [⟨.cell, i, "attention/scores/table"⟩] (later B) by unfold later ahead; dsimp only; split_ifs <;> simp [foreign, triangle, datum, Batch.reads]])] at u'
  obtain rfl := same_mod u u' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  refine (v.same v' H.bits H.bits' (by decide)).trans (g' := 47) (fun k h1 h2 => ?_) le_rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [g k (by omega), g' k (by omega)]

variable [Folds B] (hB : Seated B) (has : Has B a s n) (based : Based (tileData B) W) (format : Kept attentionWeights (W.weights i)) (hold : (rules B i S).Hold W) (hx : Carries S B W a s n r)
include hold in
theorem parts (he : Ok e) : (others B i).At W e ∧ ∀ t ∈ tabs B i S, t.own.At W e := ⟨(hold e he).of_all (.head _), fun t ht => (hold e he).of_all (.tail _ (List.mem_map_of_mem ht))⟩
include has based format hold hx
theorem projected : (∀ t < n, ∀ g ≤ keyHead.top, ∀ h ≤ query.top, ∀ j ≤ c.top, W (cell i "attention/project/q") [a, s, t, h, g, j] = Attention.query (W.weights i) r t g h j ∧ |Attention.query (W.weights i) r t g h j| ≤ 2 ^ 11) ∧
    ∀ t < n, ∀ g ≤ keyHead.top, ∀ j ≤ c.top, (W (cell i "attention/project/k") [a, s, t, g, j] = Attention.key (W.weights i) r t g j ∧ |Attention.key (W.weights i) r t g j| ≤ 2 ^ 12) ∧
      W (cell i "attention/project/v") [a, s, t, g, j] = Attention.value (W.weights i) r t g j ∧ |Attention.value (W.weights i) r t g j| ≤ 2 ^ 14 := by
  refine ⟨has.index3 _ _ _ fun e he => ?_, has.index2 _ _ fun e he => ?_⟩
  all_goals
    obtain ⟨o, t⟩ := parts hold he.ok
    have z := (laid_at o).2
    simp only [tabs, List.forall_mem_cons, List.forall_mem_append] at t z
  · have v := hx.coded (i := i) he "q" (each heads) (by simp [heads])
    have p := clamp_forces (laid_at t.1).1 (laid_at t.1).2 (v ▸ (onStream_le fun c hc j hj => sized format _ _ _ (by simp only [heads, vals_each]; shape) ⟨_, (.head _), rfl, rfl, by simp⟩).trans (by norm_num))
    have q := z.1.1
    rw [Ex.val_sub, p.1, v] at q; rw [v] at p
    simpa [heads, he.card, he.slot, Attention.query] using And.intro (eq_of_small q (based.small ..) (p.2.trans (by norm_num))) p.2
  · obtain ⟨b, y⟩ := laid_at t.2.1
    have v (k) := hx.line (i := i) he k (each [keyHead, c])
    have u (k) (h) := (row_le (u := W.weights i k) (l := vals e (each [keyHead, c])) (hx.x_le he.row) h).trans (show _ ≤ (2 : ℤ) ^ 120 by norm_num)
    have p := clamp_forces b (fun r m => y r (List.mem_append_left _ m)) (v _ ▸ u _ fun j hj => sized format _ _ _ (by simp only [vals_each]; shape) ⟨_, (.tail _ (.head _)), rfl, rfl, by simp⟩)
    have p' := clamp_forces b (fun r m => y r (List.mem_append_right _ m)) (v _ ▸ u _ fun j hj => sized format _ _ _ (by simp only [vals_each]; shape) ⟨_, (.tail _ (.tail _ (.head _))), rfl, rfl, by simp⟩)
    have q := z.1.2.1; have q' := z.1.2.2.1
    rw [Ex.val_sub, p.1, v] at q; rw [Ex.val_sub, p'.1, v] at q'; rw [v] at p p'
    simpa [he.card, he.slot, Attention.key, Attention.value] using And.intro (And.intro (eq_of_small q (based.small ..) (p.2.trans (by norm_num))) p.2) (And.intro (eq_of_small q' (based.small ..) (p'.2.trans (by norm_num))) p'.2)
variable (hL : Lays B L W)
include hB hL
omit has format hx hB hL in
theorem bounded (he : Ok e) : |(stored B i "attention/project/q" heads).val W e| ≤ 2 ^ 11 ∧ |(stored B i "attention/project/k" [keyHead, c]).val W e| ≤ 2 ^ 12 := by
  obtain ⟨o, t⟩ := parts hold he
  have z := (laid_at o).2
  simp only [tabs, List.forall_mem_cons, List.forall_mem_append] at t z
  obtain ⟨A, -, -, -, p⟩ := clamp_lay (laid_at t.1).1 (laid_at t.1).2 (by omega) (by omega)
  obtain ⟨A', -, -, -, q⟩ := clamp_lay (laid_at t.2.1).1 (fun r m => (laid_at t.2.1).2 r (List.mem_append_left _ m)) (by omega) (by omega)
  have u := z.1.1; have v := z.1.2.1
  rw [Ex.val_sub] at u v; rw [p.1] at u; rw [q.1] at v
  exact ⟨eq_of_small u (based.small ..) (p.2.trans (by norm_num)) ▸ p.2, eq_of_small v (based.small ..) (q.2.trans (by norm_num)) ▸ q.2⟩
theorem pair (he : In B a s n e) {o} (st : B.start L a s (row B e) = o) {k} (ht : e (tile B) = tileAt (e B.span) k) (hk : k ≤ Fold.most (e B.span)) {A}
    (hA : A = spell ((words B i).bits W e) 0 31 + 1 - 2 ^ 30 - Attention.score (W.weights i) r (row B e) (e keyHead) (e query) (32 * k + e key)) :
    (o ≤ 32 * k + e key ∧ 32 * k + e key ≤ row B e → 0 ≤ A ∧ |falling A| ≤ 2 ^ 24) ∧ (weight B i).val W e = (if o ≤ 32 * k + e key ∧ 32 * k + e key ≤ row B e then falling A else 0) ∧
    (atTop (scores B i)).val W e = if o ≤ 32 * k + e key ∧ 32 * k + e key ≤ row B e then if A = 0 then 1 else 0 else 0 := by
  obtain ⟨p0, t⟩ := parts hold he.ok
  obtain ⟨bw, z⟩ := laid_at p0
  simp only [tabs, List.forall_mem_append, List.forall_mem_cons] at t z
  obtain ⟨A', l0, l1, p, -, -, w, l2, l3, u⟩ := scores_lay (laid_at t.2.2.2.1).1 (laid_at t.2.2.2.1).2
  have y := z.1.2.2.2.2.2.2.1
  have T := at_tile hB based he.ok hL ht hk; have sp := span_lt hB he.ok; have := most_lt sp.1 hk; have kk : e key ≤ 31 := he.ok key; have := bw.spell 0 31
  rw [he.card, he.slot, st] at T
  rw [Ex.val_sub, w] at y
  rw [eq_of_small y (based.small ..) (l2.trans (by norm_num)), u]
  simp only [gap, top, Ex.val_sub, Ex.val_add, Ex.val_mul _ (Ex.sum ..), (T _ _).1, (T _ 0).2.1, (T 0 0).2.2, Ex.val_num, Cell.val_number] at p
  have l := abs_le.1 (abs_sum_le (n := 128) (f := fun j => (stored B i "attention/project/q" heads * .leaf (cell i "attention/project/k") (earlier B [keyHead, c])).val W (Function.update (Function.update e (keyspan B) k) c j))
    fun j hj => by
      have h := he.ok.update (v := c) (i := j) (by simp; omega)
      exact abs_mul_le (by simpa [heads] using (bounded based hold h).1) (by simpa [row] using (bounded based hold ((h.update (v := B.span) (i := k) (by simp; omega)).update (v := pos) kk)).2))
  split_ifs at p ⊢ with h <;> try (have := zero_of_le p (by omega) (by omega); exact ⟨fun c => (h c).elim, l3 (by omega), by omega⟩)
  all_goals
    obtain ⟨q, kv⟩ := projected has based format hold hx
    rw [sum_congr rfl (g := fun j => _) fun j hj => by
      have : j ≤ 127 := by simpa [Nat.lt_succ_iff] using hj
      simpa [heads, he.card, he.slot] using congrArg₂ (· * ·) (q _ he.row _ (he.ok _) _ (he.ok _) j this).1 (kv _ (h.2.trans_lt he.row) _ (he.ok _) j this).1.1] at p l
    obtain rfl : A' = A := by have := zero_of_le p (by omega) (by omega); rw [hA, Attention.score]; omega
    exact ⟨fun _ => ⟨l0, l2⟩, rfl, by omega⟩
theorem out_is : ∀ t < n, ∀ g ≤ keyHead.top, ∀ h ≤ query.top, ∀ j ≤ c.top, let y := Attention.out (W.weights i) (request B L a s r t) (t - B.start L a s t) g h j
    W (cell i "attention/average/o") [a, s, t, h, g, j] = y ∧ |y| ≤ 2 ^ 14 := by
  refine has.index3 _ _ _ fun e he => ?_
  obtain ⟨p0, t⟩ := parts hold he.ok
  obtain ⟨b, z⟩ := laid_at p0
  dsimp only
  rw [show request B L a s r (row B e) = fun j => r (B.start L a s (row B e) + j) from rfl]
  generalize st : B.start L a s (row B e) = o
  obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le (st ▸ start_le)
  rw [show row B e - o = τ by omega]
  set Y : ℕ → Row := fun j => r (o + j)
  simp only [tabs, List.forall_mem_cons, List.forall_mem_append] at t z
  obtain ⟨⟨-, -, -, z1, z2, z3, -⟩, z4⟩ := z
  have sp := span_lt hB he.ok; have mo := hB.bits; have hp : e pos < 32 := Nat.lt_succ_of_le (he.ok pos); have hr : τ < 8192 := by unfold row at hτ; omega
  have tl (k) (hk : k ≤ Fold.most (e B.span)) := (tile_to hB sp.1 hk).2.2
  generalize hR : spell ((words B i).bits W e) 0 31 + 1 - 2 ^ 30 = R
  set S := Attention.score (W.weights i) Y τ (e keyHead) (e query) with hS'
  have sc (j) : Attention.score (W.weights i) r (row B e) (e keyHead) (e query) (o + j) = S j := by rw [hτ]; rfl
  have P (k) (hk : k ≤ Fold.most (e B.span)) (j) (hj : j < 32) := pair hB has based format hold hx hL ((he.update (tl k hk)).update (v := key) (i := j) (by simp; omega)) (by simpa using st) (k := k)
    (A := R - Attention.score (W.weights i) r (row B e) (e keyHead) (e query) (32 * k + j)) (by simp) (by simpa) (by rw [bits_congr (e := e) (by simp [words, entry]), hR]; simp)
  have Q (k) (hk : k ≤ Fold.most (e B.span)) (j) (hj : j < 32) := (pair hB has based format hold hx hL (((he.update (tl k hk)).update (v := keyspan B) (i := k) (by have := most_lt sp.1 hk; simp; omega)).update (v := key) (i := j) (by simp; omega))
    (by simpa using st) (k := k) (A := R - Attention.score (W.weights i) r (row B e) (e keyHead) (e query) (32 * k + j)) (by simp) (by simpa) (by rw [bits_congr (e := e) (by simp [words, entry]), hR]; simp)).2.1
  simp only [update_self, row_update, Nemotron.Axis.tile_name, key_name, keyspan_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true] at P Q
  have lt (j) (hj : j < τ + 1) : 0 ≤ R - S j ∧ |falling (R - S j)| ≤ 2 ^ 24 := by
    have := (P ((o + j) / 32) (by have := Fold.le_most (e B.span); unfold row at hτ; omega) ((o + j) % 32) (by omega)).1 (by omega); rwa [Nat.div_add_mod, sc] at this
  have sc' {j} (h : o ≤ j) : Attention.score (W.weights i) r (row B e) (e keyHead) (e query) j = S (j - o) := by rw [← sc, Nat.add_sub_cancel' h]
  obtain rfl : (range (τ + 1)).sup' nonempty_range_add_one S = R := by
    rw [Ex.val_sub, Ex.val_sub, in_row hB based he.ok, keys_from hp rfl hτ _ (fun j => if R - S j = 0 then 1 else 0) fun k hk j hj => (P k hk j hj).2.2.trans (if_ctx_congr .rfl (fun h => by rw [sc' h.1]) fun _ => rfl),
      Cell.val_number, Ex.val_one] at z1
    obtain ⟨j, hj, ne⟩ := exists_of_sum_ne (n := τ + 1) (f := fun j => if R - S j = 0 then 1 else 0) fun h => by
      have := spell_le b 31 (10 + more B) 13; rw [h] at z1; have := zero_of_le z1 (by omega) (by omega); omega
    have p := le_sup' S (mem_range.2 hj)
    have q := (sup'_le_iff (a := R) nonempty_range_add_one S).2 fun j hj => sub_nonneg.1 (lt j (mem_range.1 hj)).1
    omega
  have v (j) (hj : j < τ + 1) := ((projected has based format hold hx).2 (o + j) (by have := he.row; omega) _ (he.ok _) _ (he.ok c)).2
  have l1 := abs_sum_le fun j hj => (lt j hj).2
  have l2 := abs_sum_le fun j hj => abs_mul_le (lt j hj).2 (v j hj).2
  have e1 := (in_triangle hB based he.ok (z := triangle B * weight B i) _ fun _ => rfl).trans (keys_from hp rfl hτ _ (Attention.weight (W.weights i) Y τ (e keyHead) (e query)) fun k hk j hj =>
    (Q k hk j hj).trans (if_ctx_congr .rfl (fun h => by rw [sc' h.1]; rfl) fun _ => rfl))
  have f := divide_forces b z4 (by simp) (by rw [e1]; exact l1.trans (by omega))
  rw [Ex.val_sub, in_triangle hB based he.ok _ fun _ => mul_assoc .., keys_from hp rfl hτ _ (fun j => Attention.weight (W.weights i) Y τ (e keyHead) (e query) j * Attention.value (W.weights i) r (o + j) (e keyHead) (e c))
    fun k hk j hj => by
      rw [Q k hk j hj, ← row]; split_ifs with h
      exacts [by rw [← (v _ (by omega)).1, sc' h.1]; simp [he.card, he.slot, h.1, Attention.weight, hS'], zero_mul _]] at z2
  have e2 := eq_of_small z2 (based.small ..) (l2.trans (by omega))
  have := Nemotron.AttentionRules.stored_round t.2.2.1 z3 (based.small ..) (by rw [Ex.val_mul, e2]; exact (abs_mul_le (Cell.val_number .. ▸ b.abs_spell _ 20) l2).trans (by omega))
  rw [Ex.val_mul, e2, Cell.val_number, f, e1] at this
  simpa [heads, he.card, he.slot, Attention.out, row, Attention.value, Y] using this
theorem forces (he : In B a s n e) :
    (update B i).val W e = Attention.update (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e d) := by
  have O := out_is hB has based format hold hx hL _ he.row
  refine sum_congr rfl fun h hh => sum_congr rfl fun g hg => ?_
  rw [List.foldr_nil, val_times fun j hj => by simpa [heads, he.card, he.slot] using (O g (by simp at hg ⊢; omega) h (by simp at hh ⊢; omega) j hj).1]; simp
end KL.Super.Hybrid.AttentionRules
