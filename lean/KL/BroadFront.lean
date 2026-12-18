-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadFront.lean: the family wide's factors, heads and attention are forced. -/
import KL.BroadFacts
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (pA cA member Packed sum_tile position)
open Sized (folded channel line sum_le val_line val_still)
open Wide (yA partner apart keysApart)
variable [Z : Shape] [Reach] {W : World} {e : Env} {B : Batch} {a s r t i : ℕ} {L : Starts} {D : Data} {X : ℕ → Row} {m w : Layer}
local notation "w₀" => World.weights W 0
local notation "wᵢ" => World.weights W i

scoped macro "listed" : term => `(by simp [ranges, firsts, halfRanges, bytes, words])
theorem abs_line {code : Code} (z : Z.ok) (ok : code.ok) (n) {w} (h : ∀ j < code.length, ∀ c < Z.c + 1, |w [j, c]| ≤ 128) : |line code n w| ≤ code.length * 2 ^ 27 :=
  (abs_sum_le fun j m => sum_le z.1 fun c m' => abs_mul_le (Code.abs_feature ok _ m) (h j m c m')).trans (by omega)
theorem abs_overHeads (z : Z.ok) {f A} (h : ∀ k y p c, Head k y p c → |f k y p c| ≤ A) : |overHeads f| ≤ 16384 * A :=
  (sum_le z.2.2.2.1 fun k b => abs_sum_le fun y c => abs_sum_le fun p d => abs_sum_le fun x e => h k y p x ⟨b, c, d, e⟩).trans (by omega)
theorem abs_squared (z : Z.ok) {y A} (h : ∀ c < Z.c + 1, |y c| ≤ A) : |squared y| ≤ 8192 * (A * A) := sum_le z.1 fun c m => abs_mul_le (h c m) (h c m)
section
variable (F : Facts m w)
include F
theorem Facts.word (key) (n : ℕ) (k : (key, n) ∈ singles 1 := by decide) : |word w ("words/" ++ key)| ≤ 2 ^ n := have := F.words _ k; abs_le.2 ⟨le_trans (by simp) this.1, this.2.le⟩
theorem Facts.sums (X t) {key h y p c} (k : key ∈ ["q", "k", "v"]) (H : Head h y p c) : |sums m w X key t [h, y, p, c]| ≤ 3 * 2 ^ 27 := by
  unfold Broad.sums; split_ifs with u
  · exact F.abs _ (axes := Q) (-2 ^ 22) (2 ^ 22 - 1) (n := 4) (by simp at k; rcases k with rfl | rfl | rfl <;> simp [firsts] at u ⊢) inside
  · exact abs_line F.ok finest_ok _ fun j (_ : j < 3) c _ => F.abs key (axes := Q ++ [three, channel]) (-128) 127 (n := 0) (by simp at k; rcases k with rfl | rfl | rfl <;> exact listed) inside
theorem Facts.squares (X t) {key g z} (k : key ∈ ["q", "k"]) (H : Head g z 0 0) : |squares m w X key t g z| ≤ 2 ^ 94 :=
  have k' : key ∈ ["q", "k", "v"] := by simp at k ⊢; tauto
  (abs_overHeads F.ok fun _ _ _ _ G => abs_mul_le (abs_mul_le (abs_mul_le (F.abs _ (axes := [hA, yA, hB, yB]) 0 1 (n := 0) (A := 1) (by rcases List.mem_pair.1 k with rfl | rfl <;> exact listed) inside)
    (F.abs _ (axes := Q) 0 (2 ^ 22 - 1) (n := 0) (A := 2 ^ 22) (by rcases List.mem_pair.1 k with rfl | rfl <;> exact listed) inside)) (F.sums X t k' G)) (F.sums X t k' G)).trans (by norm_num)
theorem Facts.turn {y c} (ht : t < 32 * Reach.spans) (h : y < 2 ∧ c < 64) : |turn m w "words/cos" t y c + Ints.word w "words/still"| ≤ 2 ^ 13 ∧ |turn m w "words/sin" t y c| ≤ 2 ^ 13 := by
  have p (a) (ha : a < 2) := And.intro (F.ranges (Broad.words "pick" [angles] 1) listed [a] (by simp [Broad.words]; omega))
    (And.intro (F.model _ (.head _) [t, a, y, c] (by simp [bytes]; omega)) (F.model _ (.tail _ (.head _)) [t, a, y, c] (by simp [bytes]; omega)))
  have p0 := p 0 (by omega); have p1 := p 1 (by omega); have k := F.pick; have u := (F.words ("still", 1) (by decide)).1
  simp only [Broad.words, bytes, String.reduceAppend, Broad.turn, sum_range_succ, sum_range_zero, abs_le] at p0 p1 u ⊢
  obtain x | x : w "words/pick" [0] = 0 ∨ w "words/pick" [0] = 1 := by omega
  all_goals obtain y | y : w "words/pick" [1] = 0 ∨ w "words/pick" [1] = 1 := by omega
  all_goals rw [x, y]; omega
theorem Facts.factor {key x} (k : key ∈ normedKinds) (h : lit w key = 1 → |ratio w key x| ≤ 2 ^ 20) : |factor w key x| ≤ 2 ^ 20 := by
  have := F.word ("plain_" ++ key) 20 (by clear h; revert key; decide)
  rw [← String.append_assoc] at this
  rcases F.normed key k with u | u <;> simp only [Broad.factor, u, zero_mul, zero_add, one_mul, add_zero]; exacts [this, h u.1]
theorem Facts.rotated {key h y p c} (k : key ∈ ["q", "k"]) (ht : t < 32 * Reach.spans) (H : Head h y p c) (f : |Broad.factor w key (Broad.squares m w X key t h y)| ≤ 2 ^ 20) : |rotated m w X key t h y p c| ≤ 2 ^ 31 * (3 * 2 ^ 46) :=
  have x (p) (hp : p < 2) := abs_mul_le f (F.sums X t (key := key) (by simp at k ⊢; tauto) (show Head h y p c by omega)); have u := F.turn ht (y := y) (c := c) (by omega)
  (abs_mul_le (F.abs _ (axes := [hA, yA, cA]) 0 (2 ^ 16 - 1) (n := 0) (A := 2 ^ 16) (by rcases List.mem_pair.1 k with rfl | rfl <;> exact listed) inside) (abs_add_le' (abs_mul_le u.1 (x p H.2.2.1))
    (abs_mul_le u.2 (B := 2 ^ 20 * (3 * 2 ^ 27)) (by split_ifs <;> (try rw [abs_neg]) <;> apply x <;> omega)))).trans (by norm_num)
end
omit Z in
theorem val_lit (key) : (switch i key).val W e = lit wᵢ key := rfl
theorem head_of (he : Ok e) : Head (e hA) (e yA) (e pA) (e cA) := ⟨Nat.lt_succ_of_le (he hA), Nat.lt_succ_of_le (he _), Nat.lt_succ_of_le (he _), Nat.lt_succ_of_le (he _)⟩
theorem all_heads (H : Here B a s t e) {P : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ e, Here B a s t e → P (e hA) (e yA) (e pA) (e cA)) (k y p c) (m : Head k y p c) : P k y p c := by
  simpa using h _ ((((H.update hA (i := k) inside).update yA (i := y) inside).update pA (i := p) inside).update cA (i := c) inside)
theorem val_squared (H : Here B a s t e) {key y} (h : ∀ c < Z.c + 1, W ⟨.cell, i, key⟩ [a, s, t, c] = y c) : (squaredOf B i key).val W e = squared y :=
  H.sum channel rfl fun c m H => by values [onChannels, H.tok, h c m]
def Summed (W : World) (i a s r t : ℕ) (X : ℕ → Row) : Prop :=
  ∀ key ∈ ["q", "k"], ∀ h y p c, Head h y p c → W ⟨.cell, i, key ++ "/sum"⟩ [a, s, r, h, y, p, c] = sums (W.weights 0) (W.weights i) X key t [h, y, p, c]
theorem val_squares (H : Here B a s r e) (S : Summed W i a s r t X) {key} (k : key ∈ ["q", "k"]) : (squaresOf B i key).val W e = squares w₀ wᵢ X key t (e hA) (e yA) :=
  H.sum hB rfl fun _ a H => H.sum yB rfl fun _ b H => H.sum pA rfl fun _ c H => H.sum cA rfl fun _ d H => by
    values [List.foldr_nil, H.tok]; simp [S key k _ _ _ _ ⟨a, b, c, d⟩]
theorem normed_forced (F : Facts m wᵢ) {key us y x} (k : key ∈ normedKinds) (h : lit wᵢ key = 1 → (normed B i key us y).At W e ∧ y.val W e = x ∧ |x| ≤ 2 ^ 126) :
    (factorOf B i key us).val W e = factor wᵢ key x ∧ |factor wᵢ key x| ≤ 2 ^ 20 := by
  have p := abs_le.1 (F.word (key ++ "_eps") 90 (by clear h; revert key; decide)); have q := abs_le.1 (F.word (key ++ "_target") 60 (by clear h p; revert key; decide))
  suffices u : lit wᵢ key = 1 → ratio wᵢ key x = spell (planes W ⟨.cell, i, key ++ "/factors"⟩ (vals e (tok B us))) 0 20 ∧ |ratio wᵢ key x| ≤ 2 ^ 20 by
    refine ⟨?_, F.factor k (u · |>.2)⟩
    values [factorOf, val_lit, factor]
    rcases F.normed key k with v | v; exacts [by simp [v], by rw [(u v.1).1]]
  intro u
  replace h := h u; obtain ⟨h, rfl, hm⟩ := h
  have b := h.bitsOf (.head _); have b' := h.bitsOf (.tail _ (.head _))
  have z : Zero _ W _ := h.zero
  rw [← String.append_assoc] at p q
  values [normed] at b b' z
  have r0 := b.spell 0 51
  have := b.spell 51 52; have := b.spell 103 52; have := b'.spell 20 51; have := b'.spell 71 51
  have := abs_le.1 (abs_mul_le (b.abs_spell 0 51) (b.abs_spell 0 51))
  have := abs_le.1 (abs_mul_le (b'.abs_spell 0 20) (abs_add_le' (b.abs_spell 0 51) abs_one.le))
  rw [abs_le] at hm
  have z1 := zero_of_le z.1 (by omega) (by omega)
  have z2 := zero_of_le z.2.1 (by omega) (by omega)
  have z3 := zero_of_le z.2.2.1 (by omega) (by omega)
  have z4 := zero_of_le z.2.2.2 (by omega) (by omega)
  rw [ratio, sqrt_eq (by linarith) r0.1 (s := spell _ 51 52) (by omega) (by omega), (floor_eq (q := spell _ 0 20) (r := spell _ 20 51) (by linarith) (by omega) (by omega)).1]
  exact ⟨rfl, b'.abs_spell 0 20⟩
theorem turned_val (P : Packed B L W a s r t) (H : Here B a s r e) (S : Summed W i a s r t X) {key} (k : key ∈ ["q", "k"]) (f : (factorOf B i key Broad.H).val W e = factor wᵢ key (squares w₀ wᵢ X key t (e hA) (e yA))) :
    (turnedOf B i key).val W e = rotated w₀ wᵢ X key t (e hA) (e yA) (e pA) (e cA) := by
  have hd := head_of H.ok
  have u (key) : (turnOf B i key).val W e = turn w₀ wᵢ key t (e yA) (e cA) := H.sum angles rfl fun _ _ H => by values [(P.vals H).2.2 0 _ [angles, yA, cA] (by simp)]; simp
  values [turnedOf, f, u, val_still P H, mul_one, H.tok, rotated, S key k _ _ _ _ hd, S key k _ _ 0 _ (show Head (e hA) (e yA) 0 (e cA) by omega), S key k _ _ 1 _ (show Head (e hA) (e yA) 1 (e cA) by omega)]
  rcases (by omega : e pA = 0 ∨ e pA = 1) with p | p <;> simp [p]
def Fed (W : World) (i a s r : ℕ) (x : Row) : Prop := ∀ j < codeFinest.length, ∀ c < Z.c + 1, W ⟨.cell, i, "stream/features"⟩ [a, s, r, j, c] = codeFinest.feature (input (W.weights 0) (fun c => x.code c / 8) c) j
theorem sums_val (P : Packed B L W a s r t) (H : Here B a s r e) (hf : Fed W (i - 1) a s r (X t)) (key) : (sumsOf B i key).val W e = sums w₀ wᵢ X key t [e hA, e yA, e pA, e cA] := by
  have : (lineOf ..).val W e = _ := val_line (i := i) H (key := key) (f := three) (us := Q) (by decide) (by simp) hf
  by_cases q : key = "q"
  · rw [sumsOf, sums, if_pos q, if_neg (by simp [q])]; exact this
  · values [sumsOf, q, if_false, this, (P.vals H).1, (P.vals H).2.1, sums]
    by_cases t = 0 <;> simp [*]
theorem value_le {h y p c} : |value m w X t h y p c| ≤ 2 ^ 14 := by have := clamp_range (round (sums m w X "v" t [h, y, p, c]) 8 + 2 ^ 14) 9 6; rw [value, abs_le]; omega
abbrev Further (B : Batch) (i : ℕ) (W : World) : Prop := ∀ k ∈ normedKinds, lit (W.weights i) k = 1 → (further B i k).Hold W
theorem project_forced (P : Packed B L W a s r t) (hW : Based D W) (F : Facts w₀ wᵢ) (hq : (queryTable B i).own.Hold W) (hk : (keyTable B i).own.Hold W) (h : (project B i).Hold W) (h' : Further B i W) (H : Here B a s r e) (ht : t < 32 * Reach.spans)
    (hf : Fed W (i - 1) a s r (X t)) : ∀ h y p c, Head h y p c → (∀ k ∈ ["q", "k"], W ⟨.cell, i, k⟩ [a, s, r, h, y, p, c] = turned w₀ wᵢ X k t h y p c ∧ |turned w₀ wᵢ X k t h y p c| ≤ 3 * 2 ^ 46 + 1) ∧
      W ⟨.cell, i, "v"⟩ [a, s, r, h, y, p, c] = value w₀ wᵢ X t h y p c := by
  have sm {e} (H : Here B a s r e) := sums_val P H hf
  have z {e} (H : Here B a s r e) := by
    have z : Zero _ W e := (h e H.ok).zero
    values [project, H.tok, sm H, keyTable, keys, tab] at z
    exact z
  have S : Summed W i a s r t X := by
    simp only [Summed, List.forall_mem_cons, String.reduceAppend]
    exact ⟨all_heads H fun e H => eq_of_small (z H).1 (hW.small ..) ((F.sums X t (by simp) (head_of H.ok)).trans (by norm_num)),
      all_heads H fun e H => eq_of_small (z H).2.1 (hW.small ..) ((F.sums X t (by simp) (head_of H.ok)).trans (by norm_num)), by simp⟩
  refine all_heads H fun e H => ?_
  have hd := head_of H.ok
  have tn {key} (k : key ∈ ["q", "k"]) := have k' : key ∈ normedKinds := by simp at k ⊢; tauto
    have f := normed_forced F k' fun u => ⟨by have := h' key k' u e H.ok; rwa [further, if_pos k] at this, val_squares H S k, (F.squares X t k (by omega)).trans (by norm_num)⟩
    And.intro (turned_val P H S k f.1) (F.rotated k ht hd f.2)
  have tq := tn (.head _); have tk := tn (.tail _ (.head _))
  have q := queries_forced (hq e H.ok) le_rfl (tq.1 ▸ tq.2.trans (by norm_num))
  have kv := keys_forced (hk e H.ok) le_rfl (tk.1 ▸ tk.2.trans (by norm_num)) (sm H "v" ▸ (F.sums X t (by simp) hd).trans (by norm_num))
  values [H.tok, sm H, tq.1, tk.1, Nat.reduceAdd] at q kv
  have z := (z H).2.2
  rw [kv.2] at z
  exact ⟨List.forall_mem_cons.2 ⟨⟨q, abs_round tq.2⟩, List.forall_mem_singleton.2 ⟨kv.1, abs_round tk.2⟩⟩, eq_of_small z (hW.small ..) (value_le.trans (by norm_num))⟩
variable [Sized.Halved B]
/-- The scores' expression at a tile, from the stored q and k. -/
theorem score_at (hB : B.tiled) (hW : Based (Sized.tiles B ++ data B) W) (H : Here B a s t e) {k j} (hk : @Near (folded B) _ (e B.span) k) (hj : j < 32) {q k' : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ z p c, Head (e hA) z p c → W ⟨.cell, i, "q"⟩ [a, s, t, e hA, z, p, c] = q z p c ∧ W ⟨.cell, i, "k"⟩ [a, s, 32 * k + j, e hA, z, p, c] = k' z p c) :
    (scoreOf B i).val W (@atKey (folded B) _ B e k j) = ∑ z ∈ range 2, wᵢ "words/join" [e hA, e yA, z] * ∑ p ∈ range 2, ∑ c ∈ range 64, q z p c * k' z p c - if e B.span < k then 0 else wᵢ "words/far" [e B.span - k, 32 + e pos - j] := by
  letI := folded B
  have hT := hW.mono (List.subset_append_left ..)
  have sp := H.span hB; have s2 : B.spans ≤ Reach.spans := (Folds.out (B := B) rfl).2
  have hd := head_of H.ok
  have H' := H.atKey hB hk hj
  have tl := tile_to hB sp.1 hk.2 hk.1; have := most_lt sp.1 hk.2
  refine (Ex.val_sub ..).trans (congrArg₂ _ (H'.sum partner rfl fun z hz _ => ?_) ?_)
  · have Hz := H.update partner (i := z) inside
    have u : update e partner z B.span = e B.span := by simp
    have H' := (Hz.atKey hB (u ▸ hk) hj).update (Axis.keyspan B) (i := k) inside
    rw [show update (atKey B e k j) partner z = atKey B (update e partner z) k j by
      rw [atKey, atKey, u, update_comm (by decide), update_comm (a := Axis.tile B) (by simp [partner, Axis.tile])], Ex.val_mul, sum_tile hB hT Hz (u ▸ hk) hj]
    refine congrArg₂ _ (by simp [atKey]) (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_)
    values [List.foldr_nil, H'.tok, vals_earlier, H'.card, H'.slot]
    simp [atKey, h z p c (by omega)]
  · refine (H'.sum _ (n := Reach.spans) (Nat.sub_add_cancel (by omega)) (f := fun l => (if l = e B.span - k then 1 else 0) * if e B.span < k then 0 else wᵢ "words/far" [l, 32 + e pos - j]) fun l _ H' => ?_).trans (sum_hot (by omega) (fun _ _ => rfl) _)
    refine (H'.sum _ (n := 64) rfl (f := fun d => (if d = 32 + e pos - j then 1 else 0) * ((if l = e B.span - k then 1 else 0) * if e B.span < k then 0 else wᵢ "words/far" [l, d])) fun d _ H' => ?_).trans
      (sum_hot (by omega) (fun _ _ => rfl) _)
    have x : Fold.row _ = _ ∧ Fold.column _ = _ ∧ _ := tl
    values [List.foldr_nil, hW.datum H'.ok (List.mem_append_right _ (.tail _ (.head _))), hT.datum H'.ok (key := "spare") (vs := [Axis.tile B]) (List.mem_append_left _ (List.mem_append_right _ (.head _)))]
    simp [atKey, tl.1, tl.2.1, x.1, x.2.1, show d + j = 32 + e pos ↔ d = 32 + e pos - j by omega]
    split_ifs <;> simp
omit [Sized.Halved B] in
theorem output_val (F : Facts w₀ wᵢ) (H : Here B a s r e) {key} (k : key ∈ ["o", "second_o"]) (att : ∀ h y p c, Head h y p c → let o := attend (wᵢ "words/o" [h, y]) (score w₀ wᵢ X t h y) (value w₀ wᵢ X · h y p c) t
    W ⟨.cell, i, "o/value"⟩ [a, s, r, h, y, p, c] + 128 = o ∧ |o| ≤ 2 ^ 15) : (outputOf B i key).val W e = output w₀ wᵢ X key t (e channel) ∧ |output w₀ wᵢ X key t (e channel)| ≤ 2 ^ 38 :=
  have := H.ok channel
  ⟨H.sum hA rfl fun _ a H => H.sum yA rfl fun _ b H => H.sum pA rfl fun _ c H => H.sum cA rfl fun _ d H => by values [List.foldr_nil, H.tok]; simp [(att _ _ _ _ ⟨a, b, c, d⟩).1],
    (abs_overHeads F.ok fun _ _ _ _ G => abs_mul_le (att _ _ _ _ G).2 (F.abs key (axes := channel :: Q) (-512) 511 (n := 0) (A := 512) (by rcases List.mem_pair.1 k with rfl | rfl <;> exact listed) (.cons this inside))).trans (by norm_num)⟩
theorem middle_forced (hB : B.tiled) (hW : Based (Sized.tiles B ++ data B) W) {o} (hL : Lays B L W) (F : Facts w₀ wᵢ) (h0 : i ≠ 0) (h : (layer B i).Hold W) (h' : Further B i W) (H : Here B a s (o + t) e) (st : B.start L a s (o + t) = o)
    (up : ∀ e, (awake (i - 1)).val W e = 1) (ft : ∀ r ≤ t, Fed W (i - 1) a s (o + r) (X r)) (x : (outer (i - 1)).Carried W (i - 1) a s (o + t) (X t)) : ∀ c < Z.c + 1,
    ((lit wᵢ "o" = 1 → W ⟨.cell, i, "second_o/sums"⟩ [a, s, o + t, c] = output w₀ wᵢ X "second_o" t c) ∧ |output w₀ wᵢ X "second_o" t c| ≤ 2 ^ 38) ∧
    W ⟨.cell, i, "middle"⟩ [a, s, o + t, c] = middle w₀ wᵢ X t c ∧ |middle w₀ wᵢ X t c| ≤ 2 ^ 59 := by
  letI := folded B
  rw [layer, if_neg h0] at h
  have hT := hW.mono (List.subset_append_left ..)
  have sp := H.span hB
  have sp' := H.start hB hL.admits st
  have pr (r) (hr : r ≤ t) := (H.move (r := o + r) (by omega)).elim fun e H => project_forced (X := X) (t := r) ⟨hB, hL, by rw [start_between (t := o + t) (by omega) (by omega), st, Nat.add_sub_cancel_left]⟩ hW F
    (h.of_all (.tail _ (.head _))) (h.of_all (.tail _ (.tail _ (.head _)))) (h.of_all (.tail _ (.tail _ (.tail _ (.head _))))) h' H (by omega) (ft r hr)
  have out {key} (k) (c) (hc : c < Z.c + 1) := output_val (X := X) (t := t) (key := key) F (H.update channel (i := c) inside) k <| all_heads H fun e H =>
    have hd := head_of H.ok
    attention_forced hB hT hL (h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) H rfl st (by simp) (S := score w₀ wᵢ X t (e hA) (e yA)) (V := (value w₀ wᵢ X · (e hA) (e yA) (e pA) (e cA)))
    (fun k hk j hj m => by
      have := pr (32 * k + j - o) (by omega)
      rw [Nat.add_sub_cancel' m.1] at this
      have sp := H.span hB
      exact (score_at hB hW H hk hj fun z p c u => ⟨((pr t le_rfl _ z p c u).1 _ (.head _)).1, ((this _ z p c u).1 _ (.tail _ (.head _))).1⟩).trans (by rw [score, if_neg (by omega)]; congr 3 <;> [skip; congr 1] <;> omega))
    (fun r m => by
      have x := abs_le.1 (abs_sum_le (n := 2) fun z _ => abs_mul_le (F.abs "words/join" (axes := [hA, yA, partner]) 0 (2 ^ 22 - 1) (n := 0) (A := 2 ^ 22) (l := [e hA, e yA, z]) listed inside) (abs_sum_le (n := 2) fun p _ => abs_sum_le (n := 64) fun c _ =>
        abs_mul_le ((pr t le_rfl (e hA) z p c (by omega)).1 _ (.head _)).2 ((pr r m (e hA) z p c (by omega)).1 _ (.tail _ (.head _))).2))
      have := abs_le.1 (F.abs "words/far" (axes := [apart Reach.spans, keysApart]) 0 (2 ^ 38 - 1) (n := 0) (A := 2 ^ 38) (l := [t / 32 - r / 32, 32 + t % 32 - r % 32]) listed inside)
      rw [score, abs_le]; omega)
    (fun r m => ⟨(pr r m _ _ _ _ hd).2, value_le⟩) (F.abs _ (axes := Broad.H) 0 (2 ^ 44 - 1) (n := 0) listed (Ok.tops H.ok _))
  simp only [update_self] at out
  have two (u : lit wᵢ "o" = 1) (c) (hc : c < Z.c + 1) : W ⟨.cell, i, "second_o/sums"⟩ [a, s, o + t, c] = output w₀ wᵢ X "second_o" t c := by
    have H := H.update channel (i := c) inside
    have z := (Rules.At.of_all (h' "o" (by simp) u _ H.ok) (.tail _ (.head _))).zero _ (.head _)
    values [if_true, (out (.tail _ (.head _)) c hc).1, onChannels, H.tok, String.reduceAppend] at z
    exact eq_of_small z (hW.small ..) ((out (by simp) c hc).2.trans (by norm_num))
  refine fun c hc => ⟨⟨(two · c hc), (out (by simp) c hc).2⟩, ?_⟩
  have H := H.update channel (i := c) inside
  have f := normed_forced F (key := "o") (by simp) fun u => ⟨Rules.At.of_all (h' "o" (by simp) u _ H.ok) (.head _), val_squared H (two u), (abs_squared F.ok fun c m => (out (by simp) c m).2).trans (by norm_num)⟩
  have b : |middle w₀ wᵢ X t c| ≤ 2 ^ 59 := (abs_add_le' (abs_mul_le x.carry.2 (x.code c hc ▸ abs_sixteenths (x.bits c hc))) (abs_mul_le f.2 (out (by simp) c hc).2)).trans (by norm_num)
  have z := (h.of_all (R := block B i) (by simp) _ H.ok).zero _ (.head _)
  values [up, one_mul, onChannels, f.1, (out (.head _) c hc).1, H.tok, x.carry.1, x.x c hc] at z
  exact ⟨eq_of_small z (hW.small ..) (b.trans (by norm_num)), b⟩
end KL.Broad
