-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFillAttend.lean: attention's tables can be filled, in the first program on narrow layers. -/
import KL.FarFillCodes
import KL.FarFillPairs
import KL.FarAttend
import KL.Bf16FillAttend
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Dy
open Ints (Here)
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {i : ℕ} {w : Bf16.Layer}

/-- A layer's weights, with 0 outside their axes. -/
structure Sized (Z : Frame) (w : Bf16.Layer) : Prop extends Plain Z w where
  turn : ∀ l, |w "turn_q" l| ≤ 2 ∧ Grid 117 (w "turn_q" l)
  heat : ∀ l, |w "heat" l| ≤ 2 ∧ Grid 16 (w "heat" l)
  sources : ∀ h < Z.heads, (∀ g < Z.sources, w "heard" [h, g] = 0) ∨ ∃ g < Z.sources, ∀ g' < Z.sources, w "heard" [h, g'] = if g' = g then 1 else 0
  far : w "far" [0, 0] = 0 ∨ w "far" [0, 0] = 1
/-- What an honest prover keeps beside the rules. -/
def attentionMore (P : Setting) (Z : Frame) (B : Seats) (i : ℕ) (x : Dy) : List Both := let q := queries Z B i; let k := keys Z B i
  [q.rules (querySum Z B i), k.rules (keySum Z B i), (single q 0).more, (single k 0).more, (valuePlate Z B i x).more, (middlePlate Z B i x).more, (mixes Z B i).hashed,
   { plain := (P.code.coded (codes i q)).own }, { plain := (P.code.coded (codes i k)).own }, q.tights, k.tights, (values Z B i).tights, (middles Z B.toBatch i).tights,
   { plain := hotSums P Z B i }, { exact := { sized := [(total Z B i, 1), (mix Z B i, 2 ^ 128), (revived Z B i * two 179, 2 ^ (B.length.log2 + 20)), (picks Z i, 1),
     (long i "turn_q/short" (each [Z.turn, pair, trig, half]) 117, 2), (long i "heat/short" (each [warmth, portion]) 16, 2)] } }]
section
variable (P Z B Y w) (X : ℕ → ℕ → ℕ → ℕ → ℚ)
/-- The rows of the request that begins with chunk f. -/
def view (f r : ℕ) : ℕ → ℚ := X (B.cardOf (f + r / B.rows)) (B.slotOf (f + r / B.rows)) (r % B.rows)
def mixedAt (a s t h c : ℕ) : ℚ := if B.packed = true → t / P.g * P.g < B.alive Y (B.number a s) then mixed Z B.rows w (view B X (B.request Y a s)) (B.part Y a s * B.rows + t) h c else 0
def middleAt (a s t d : ℕ) : ℚ := nearest (X a s t d + ∑ h ∈ range Z.heads, line 128 (mixedAt P Z B Y w X a s t h) (w "o") [d, h])
/-- The first program's condition, for the request of each slot. -/
def Within : Prop := (∀ a < B.cards, ∀ s < B.slots, Narrow Z B.rows w (view B X (B.request Y a s)) P.g P.offset B.length) ∧ ∀ h < Z.heads, source Z w h 1 = 1 → P = { g := P.g, offset := P.offset }
end
def meanTags : Tags := (queryWords ⟨0, true, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩ ⟨⟨0, 0, 0, false⟩, 0⟩ 0).tags
def attentionTags : Tags := normTags "norm1" ++ ([(.long, "q_sums/distance")] ++ ([(.long, "k_sums/distance")] ++ ([(.long, "turn_q/short")] ++ ([(.long, "heat/short")] ++ ([(.long, "sources/bit")] ++ ([(.cell, "copies")] ++
  (sideTags "q" ++ (sideTags "k" ++ ((plateTags "v" ++ siteTags valueEntry "v" "value") ++ (linkTags ++ (([(.cell, "rows")] ++ [(.cell, "keys")]) ++ ([(.long, "pairs/seen")] ++ ([(.long, "pairs/total")] ++ ([(.long, "pairs/mix")] ++ ([(.long, "pairs/other")] ++
  (meanTags ++ (codedTags farEntry "o" "far_mixed" ++ (plateTags "middle" ++ siteTags streamEntry "middle" "stream")))))))))))))))))) ++ pairTags
theorem least_range {keys : Finset ℕ} {s : ℕ → ℤ} {own} (h : own ∈ keys) (b : ∀ j ∈ keys, |s j| ≤ 128 * (65025 * 2 ^ 252 + 1)) : -2 ^ 257 ≤ least keys own s ∧ least keys own s < 2 ^ 257 := by
  have l := least_is (s := s) h
  refine ⟨by_contra fun c => ?_, (l.2 (show mass keys s (2 ^ 257 - 1) ≤ 1 from (sum_eq_zero fun j m => if_neg (by have := abs_le.1 (b j m); unfold cellOf; omega)).trans_le zero_le_one)).trans_lt (by omega)⟩
  exact ((one_lt_decay (by have := abs_le.1 (b _ h); unfold cellOf; omega)).trans_le (single_le_sum (f := fun j => decay (cellOf _ (s j))) (fun _ _ => decay_nonneg _) h)).not_ge l.1
theorem cell_nonneg {keys : Finset ℕ} {s : ℕ → ℤ} {own j} (h : own ∈ keys) (m : j ∈ keys) : 0 ≤ cellOf (least keys own s) (s j) := by_contra fun c =>
  ((one_lt_decay (not_le.1 c)).trans_le (single_le_sum (f := fun j => decay (cellOf _ (s j))) (fun _ _ => decay_nonneg _) m)).not_ge (least_is h).1
/-- The total and what is revived, in units of 2 ^ -179. -/
theorem mass_least {keys : Finset ℕ} {s : ℕ → ℤ} {own} (h : own ∈ keys) (few : keys.card ≤ 2 ^ 20) : let r := least keys own s
    ∃ N M : ℤ, (mass keys s r = N / 2 ^ 179 ∧ ∑ j ∈ keys, again (cellOf r (s j)) = M / 2 ^ 179) ∧ (2 ^ 170 ≤ N ∧ N ≤ 2 ^ 179) ∧ 0 ≤ M ∧ (M ≤ 2 ^ 40 ∧ M ≤ keys.card * 2 ^ 19) ∧ 2 ^ 179 < 256 * N + M := by
  intro r
  have g (j) (m : j ∈ keys) : Grid 179 (decay (cellOf r (s j))) ∧ Grid 179 (again (cellOf r (s j))) := by
    obtain ⟨x, e⟩ := Int.eq_ofNat_of_zero_le (cell_nonneg h m); rw [show cellOf r (s j) = x from e]; exact ⟨⟨_, (octaves_decay x).1.symm⟩, _, (octaves_decay x).2.symm⟩
  obtain ⟨N, hN⟩ : Grid 179 (mass keys s r) := sum_induction _ _ (fun _ _ => .add) ⟨0, by simp⟩ fun j m => (g j m).1
  obtain ⟨M, hM⟩ : Grid 179 (∑ j ∈ keys, again (cellOf r (s j))) := sum_induction _ _ (fun _ _ => .add) ⟨0, by simp⟩ fun j m => (g j m).2
  have a : mass keys s r ≤ 1 := (least_is h).1
  have b : 1 < mass keys s (r - 1) := by_contra fun c => by have := (least_is (s := s) h).2 (not_lt.1 c); omega
  have c := sum_nonneg (s := keys) fun j _ => again_nonneg (cellOf r (s j))
  have d := (sum_le_card_nsmul keys (fun j => again (cellOf r (s j))) (4096 * 2 ^ (-172 : ℤ)) fun j _ => by
    unfold again; split_ifs; exacts [mul_le_mul (curve_at _).2.le (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity) (by norm_num), by positivity])
  have few : (keys.card : ℚ) ≤ 2 ^ 20 := by exact_mod_cast few
  rw [mass_pred, hN, hM] at b; rw [hN] at a; rw [hM] at c d
  refine ⟨N, M, ⟨hN, hM⟩, ?_⟩
  simp only [← Int.cast_le (R := ℚ), ← Int.cast_lt (R := ℚ)]; push_cast; norm_num at d
  exact ⟨⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩, by linarith⟩
theorem mean_of {keys : Finset ℕ} {p : ℕ → ℚ} (hp : ∀ j, 0 ≤ p j) {N : ℤ} (h : ∑ j ∈ keys, p j = N / 2 ^ 179) (b : 2 ^ 170 ≤ N) : ⌊2 ^ 24 / ∑ j ∈ keys, p j⌋ = 2 ^ 203 / N ∧
    ∀ v : ℕ → ℚ, (∀ j, |v j| ≤ 2 ^ 128) → |⌊2 ^ 24 / ∑ j ∈ keys, p j⌋ / 2 ^ 24 * ∑ j ∈ keys, p j * v j| ≤ 2 ^ 128 := by
  refine ⟨?_, fun v hv => ?_⟩
  · lift N to ℕ using by omega
    rw [h, ← Rat.floor_intCast_div_natCast]; congr 1; push_cast; rw [div_div_eq_mul_div]; norm_num
  have q : (0 : ℚ) < N / 2 ^ 179 := by have := (Int.cast_le (R := ℚ)).2 b; push_cast at this; linarith
  have := (le_div_iff₀ q).1 (Int.floor_le (2 ^ 24 / _))
  refine (mul_le (abs_of_nonneg (by rw [h]; positivity)).le ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => mul_le (abs_of_nonneg (hp j)).le (hv j)))).trans ?_
  rw [← sum_mul, h]; linarith
theorem fine_le {Q R : List ℕ → States} {row key} (t : P.total = true) (h : ∀ c < 128, let x := Q (row ++ [c]); let y := R (key ++ [c]); (x.l < 16 ∧ P.order x.p x.r ≤ 261) ∧ y.l < 16 ∧ P.order y.p y.r ≤ 261) : |fineOf P Q R row key| ≤ 128 * (65025 * 2 ^ 252 + 1) := by
  have n (x : States) (h : x.l < 16 ∧ P.order x.p x.r ≤ 261) : |(x.number P : ℚ)| ≤ 255 * 2 ^ 261 := by
    have : P.upper x.h < 8 := Nat.mod_lt _ (by omega)
    exact_mod_cast abs_mul_le (abs_mul_le (A := 1) (B := 255) (abs_sign P x.h) (by rw [abs_le]; omega)) ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le h.2))
  refine abs_sum_le fun c m => ?_
  have x := abs_le.1 (mul_le (n _ (h c m).1) (n _ (h c m).2)); have y := abs_le.1 (near_sub (((Q (row ++ [c])).number P : ℚ) * (R (key ++ [c])).number P * 2 ^ (-270 : ℤ)))
  rw [if_pos t, ← Int.cast_le (R := ℚ), Int.cast_abs, abs_le]; push_cast; norm_num at y ⊢; constructor <;> linarith [x.1, x.2, y.1, y.2]
theorem Sized.source (hw : Sized Z w) {h} (hh : h < Z.heads) {a : ℕ → ℚ} (ha : ∀ g, Short (a g)) : Short (source Z w h a) := by
  rcases hw.sources h hh with e | ⟨g, m, e⟩ <;> rw [Far.source, sum_congr rfl fun k m => by rw [e k (mem_range.1 m)]]
  exacts [by simpa using ⟨⟨0, by simp⟩, by simp⟩, by simpa [m] using ha g]
theorem grid_turned {u : List ℕ → ℚ} {a : ℕ → ℚ} {p q t} (hu : ∀ l, Grid p (u l)) (ha : ∀ c, Grid q (a c)) (c) : Grid (q + p) (turned u t a c) := by
  have m (c l l') := (ha c).mul ((hu l).add (hu l')); simp only [turned]; split_ifs; exacts [(m ..).sub (m ..), (m ..).add (m ..)]
theorem placed (ok : P.ok Z B) (a : B.admits Y) {e} (he : Ok e) : let f := B.request Y (e B.card) (e B.slot); let τ := B.part Y (e B.card) (e B.slot) * B.rows + row B.toBatch e
    Row B f τ e ∧ Owns B Y f (τ + 1) ∧ τ < B.length ∧ τ % B.rows = row B.toBatch e := by
  intro f τ
  have r := rows_lt ok he; have o := ok.2.1; have at' := o.at_row a r.2.2.1 r.2.2.2.1 r.1; have n := o.number_lt r.2.2.1 r.2.2.2.1; have add := o.request_add a r.2.2.1 r.2.2.2.1; have pt := o.part_lt a r.2.2.1 r.2.2.2.1
  simp only [Seats.at', List.cons.injEq] at at'
  refine ⟨⟨he, at'.1.symm, at'.2.1.symm, at'.2.2.1.symm⟩, fun t m => ?_, by simp only [τ, Seats.length]; nlinarith, at'.2.2.1⟩
  have : t / B.rows < B.part Y (e B.card) (e B.slot) + 1 := Nat.div_lt_of_lt_mul (by simp only [τ] at m; nlinarith)
  exact ⟨by omega, (Seats.owner_between a n (Nat.le_add_right ..) (by change B.request Y _ _ + _ ≤ _; omega)).1⟩
theorem implicit_none {W L e} (C : Ground P Z B Y W L i w) (N : (needs P Z B i).Hold L) (T : (tabled P Z B i).Hold L) (he : Ok e) (G : ¬(Alive P B Y e ∧ liveAt Z L i (e B.card) (e Z.head) = 1)) {hi first n} (hn : first + n ≤ P.octaves ∧ 0 < n) (y) :
    (implicit P Z B i hi first n y).val L e = 0 := sum_keys C.ok _ _ (S := ∅) (f := 0) (g := 0) nofun nofun fun a ha s hs u hu _ => (val_sum ..).trans (sum_eq_zero fun k _ => by
  rw [List.foldr_nil, val_mul, val_mul, val_whole, val_readAt (f := 0) (by simp) fun k m => by
    simpa [onPair, cell, pairIx, keyIx] using low_none C.ok (withKey_ok he ha hs hu) C.known N T (fun g => G ⟨by simpa [Alive] using g.1.1, by simpa using g.1.2.1⟩) k (by simp at m; omega)]; simp)
theorem mean_fill (n m : List ℕ → ℤ) : FillAt i meanTags fun L => (∀ W, Beside (longData P Z B) W L → (queryWords P Z B i).rules.Hold L) ∧ ∀ e, let l := vals e (tok B.toBatch [Z.head]); let f name := ((queryWords P Z B i).field name).val L e
    (2 ^ 170 ≤ n l ∧ n l ≤ 2 ^ 179) ∧ m l ≤ 2 ^ 40 ∧ 2 ^ 179 < 256 * n l + m l ∧ (P.total = false → 2 ^ 171 < n l) →
      f "factor" = (2 ^ 203 / n l :) ∧ f "above" = (2 ^ 203 / n l - 2 ^ 24 :) ∧ f "under" = (2 ^ 203 % n l :) ∧ f "over" = (n l - 2 ^ 203 % n l - 1 :) ∧ (P.total → f "margin" = (256 * n l + m l - 2 ^ 179 - 1 :)) := by
  have h := (queryWords P Z B i).fill fun l => let k := if P.total then 64 else 32; [(k, 2 ^ 203 / n l), (k, 2 ^ 203 / n l - 2 ^ 24), (192, 2 ^ 203 % n l), (192, n l - 2 ^ 203 % n l - 1), (192, 256 * n l + m l - 2 ^ 179 - 1)]
  intro nd; cases t : P.total <;> simp only [queryWords, t, if_true, Bool.false_eq_true, if_false] at h ⊢
  all_goals
    refine (h (by simp) (by simp) (nd.sublist (by simp [meanTags, queryWords, Words.tags]))).mono (fun _ => .imp_right fun a => List.Sublist.subset (by simp [meanTags, queryWords, Words.tags]) a)
      fun L ⟨_, qf, qw⟩ => ⟨fun W C => qw _ W C (by simp [longData, Bf16.longData, Words.data, queryWords, t]), fun e k => ?_⟩
    have f := qf (vals e (tok B.toBatch [Z.head]))
    simp only [forall_const, reduceCtorEq, false_imp_iff, and_true] at k; generalize n _ = n at *; generalize m _ = m at *
    have := Int.emod_nonneg (2 ^ 203) (b := n) (by omega); have := Int.emod_lt_of_pos (2 ^ 203) (b := n) (by omega)
    have lo : 2 ^ 24 ≤ 2 ^ 203 / n := Int.le_ediv_of_mul_le (by omega) (by omega)
    first | have hi : 2 ^ 203 / n < 2 ^ 32 := Int.ediv_lt_of_lt_mul (by omega) (by omega) | have hi : 2 ^ 203 / n < 2 ^ 34 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
    generalize hb : pack _ = p at f
    have z := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
    simp only [Spells, Nat.reduceAdd] at z
    simp only [List.forall_mem_cons, Nat.reduceMul, z.1 (by omega) (by omega), z.2.1 (by omega) (by omega), z.2.2.1 (by omega) (by omega), z.2.2.2.1 (by omega) (by omega), z.2.2.2.2.1 (by omega) (by omega)] at f
    reals [f, true_and, false_imp_iff]
theorem lt_cap {low : ℚ} (v) (h : 0 < low) : |v| < cap low v := by
  unfold cap; dsimp only; split_ifs; exacts [by linarith, (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)]
theorem lifts_of {low : ℚ} {v : ℕ → ℚ} {c least : ℕ} {n : ℤ} (h : 0 < low) (hc : c < 128) (k : extent low (v · * 2 ^ n) * 4 ^ least ≤ 2 ^ 56) (r : -128 ≤ least + n ∧ least + n ≤ 127) : Lifts (v c) (least + n) := by
  have a := lt_cap (v c * 2 ^ n) h; have b := single_le_sum (f := fun c => cap low (v c * 2 ^ n) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)
  refine ⟨r, abs_lt_of_sq_lt_sq ?_ (by positivity)⟩
  rw [add_comm, zpow_add₀ two_ne_zero, ← mul_assoc, mul_pow, zpow_natCast, ← pow_mul, mul_comm least, pow_mul, ← sq_abs]
  exact (mul_lt_mul_of_pos_right ((pow_lt_pow_left₀ a (abs_nonneg _) two_ne_zero).trans_le b) (by positivity)).trans_le (by norm_num at k ⊢; exact k)
theorem States.square_le (t : P.total = false) {x : States} (hl : x.l < 16) {y low : ℚ} {least floor : ℕ} (f : 0 < floor) (is : low = 2 ^ (floor - least : ℤ))
    (h : (0 < x.r → y = x.number P * 2 ^ (-7 - least : ℤ)) ∧ |y| < 2 ^ (1 + x.r - least : ℤ)) : x.square floor * low ^ 2 ≤ 64 * cap low y ^ 2 := by
  have u : x.h % 8 < 8 := Nat.mod_lt _ (by omega)
  have size (r : 0 < x.r) : |y| = (128 + 16 * (x.h % 8) + x.l : ℕ) / 16 * 2 ^ (x.r - least - 3 : ℤ) := by
    rw [h.1 r, number, show (x.r - least - 3 : ℤ) = x.r + (-7 - least) + 4 by omega, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    simp only [Setting.sign, Setting.upper, Setting.order, t, Bool.false_eq_true, if_false]; generalize x.h % 8 = u
    split_ifs <;> push_cast <;> simp only [one_mul, neg_mul, abs_neg] <;> rw [abs_of_pos (by positivity), zpow_natCast] <;> ring
  have big (r : 0 < x.r) : 2 ^ (x.r - least : ℤ) ≤ |y| := by
    rw [size r, zpow_sub₀ two_ne_zero _ 3]; generalize x.h % 8 = u; push_cast; have : (0 : ℚ) < 2 ^ (x.r - least : ℤ) := by positivity
    have : (0 : ℚ) ≤ (16 * u + x.l) * 2 ^ (x.r - least : ℤ) := by positivity
    norm_num; linarith
  rw [square, show (x.h : ℤ) % 8 = (x.h % 8 : ℕ) by omega]; unfold cap; dsimp only; generalize x.h % 8 = k at *; push_cast; split_ifs with c
  · rw [Nat.sub_eq_zero_of_le (by_contra fun n => c.not_ge (is ▸ (zpow_le_zpow_right₀ one_le_two (by omega)).trans (big (by omega))))]
    have : ((k : ℚ) + 9) ^ 2 ≤ 16 ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    nlinarith [sq_nonneg low]
  have r : floor ≤ x.r := by have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 ((is ▸ not_lt.1 c).trans_lt h.2); omega
  have pos : 0 < |y| := (zpow_pos two_pos _).trans_le (big (by omega))
  have lg : Int.log 2 |y| = x.r - least := by
    have := (Int.zpow_le_iff_le_log (b := 2) one_lt_two pos).1 (big (by omega)); have := (Int.lt_zpow_iff_log_lt (b := 2) one_lt_two pos).1 h.2; omega
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le r
  rw [lg, size (by omega), mul_div_cancel_right₀ _ (zpow_ne_zero _ two_ne_zero), show (16 : ℚ) = (16 : ℕ) from rfl, Rat.floor_natCast_div_natCast, show (((128 + 16 * k + x.l : ℕ) : ℤ) / (16 : ℕ)) = k + 8 by omega,
    e, Nat.add_sub_cancel_left, show ((floor + d : ℕ) - least - 3 : ℤ) = (floor - least) + d - 3 by omega, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, ← is, zpow_natCast, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  push_cast; apply le_of_eq; ring
/-- Also for later keys. -/
theorem any_score {W L f τ τ' vq vk q k e n} (C : Ground P Z B Y W L i w) (h : Valued P Z B i L f τ' vq vk q k) (hn : Owns B Y f n) (ht : τ' < n) (H : Row B f τ e) {Q R} (hQ : Reads P L i (queries Z B i) Q) (hR : Reads P L i (keys Z B i) R) {g} (hg : g < Z.sources)
    (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0) (m : τ ≤ τ') : fineOf P Q R (vals e (tok B.toBatch [Z.head])) (B.at' f τ' ++ [g]) = scoreOf Z w q k τ (e Z.head) τ' := by
  have o := C.ok.2.1; have st := o.seat_lt (hn _ ht).1; have ko := withKey_ok H.ok st.1 st.2 (Nat.mod_lt τ' o.rows_pos); have is := withKey_is (B := B) (e := e) (a := B.cardOf (f + τ' / B.rows)) (s := B.slotOf (f + τ' / B.rows)) (t := τ' % B.rows)
  have source (a : ℕ → ℚ) : Far.source Z w (e Z.head) a = a g := by
    rw [Far.source, sum_congr rfl fun k m => by rw [← ((copies_of C h.common H.ok).1 k (mem_range.1 m)).1, one k (mem_range.1 m)]]; simp [hg]
  have l := fine_score C h hQ hR ko hg (by simpa using one) (by rw [is.1, is.2.1, Seats.request, o.number_seat, (hn _ ht).2]; simpa using (row_of C hn (m.trans_lt ht) H).2.1.symm) (q := q τ (e Z.head)) (k := k τ' g) (fun u mu v mv => by
    simpa using (h.values τ m _ (((show Row B f τ (withKey B e _ _ _) from ⟨ko, by simpa using H.card, by simpa using H.slot, by simpa using H.row⟩).update pair (i := u) (by simp; omega)).update side (i := v) (by simp; omega))).1) fun u mu v mv => by
    have K : Row B f τ' (atKey B (update (withKey B e (B.cardOf (f + τ' / B.rows)) (B.slotOf (f + τ' / B.rows)) (τ' % B.rows)) Z.source g)) :=
      ⟨atKey_ok (ko.update (Nat.le_sub_one_of_lt hg)), by simp [atKey, withKey], by simp [atKey, withKey], by simp [atKey, withKey, row, Nat.div_add_mod]⟩
    simpa using (h.values _ le_rfl _ ((K.update pair (i := u) (by simp; omega)).update side (i := v) (by simp; omega))).2
  rw [is.2.2.2] at l; simpa [scoreOf, source, Seats.at'] using l
theorem val_same {L e} (ok : P.ok Z B) (a : B.admits Y) (K : Known P B Y L) (he : Ok e) (first n) : let f := B.request Y (e B.card) (e B.slot)
    (sameInRequest Z B i first n).val L e = spell (reachAt L i (vals e (tok B.toBatch [Z.source]))) first n - spell (reachAt L i [B.cardOf f, B.slotOf f, 0, e Z.source]) first n := by
  intro f
  have r := rows_lt ok he; have o := ok.2.1; have s0 := o.2.2.1
  have st := o.seat_lt (show f < _ from (Seats.owner_le a (o.number_lt r.2.2.1 r.2.2.2.1)).1.trans_lt (o.number_lt r.2.2.1 r.2.2.2.1))
  have lt {a s} (ha : a < B.cards) (hs : s < B.slots) : B.slots * a + s < B.count := by unfold Seats.count; nlinarith
  simp only [sameInRequest, Ex.val_sub, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, keyCard_top, keySlot_top, Nat.sub_add_cancel s0, Nat.sub_add_cancel o.1]
  rw [sum_congr rfl fun a ha => (sum_congr rfl (g := fun s => if B.seat f = B.slots * a + s then spell (reachAt L i [a, s, 0, e Z.source]) first n else 0) fun s hs => by
    have := K.first _ (lt r.2.2.1 r.2.2.2.1) _ (lt (mem_range.1 ha) (mem_range.1 hs))
    rw [Nat.mul_add_div s0, Nat.mul_add_mod, Nat.div_eq_of_lt r.2.2.2.1, Nat.mod_eq_of_lt r.2.2.2.1] at this
    simp [Batch.slot, Nat.sub_add_cancel s0, reaches, Cell.bits, eq_comm (a := B.seat f)]; simp only [Batch.slot] at this; rw [this]; simp [truth, f, Batch.slot]; unfold Cell.bits reachAt; simp).trans (sum_cut s0 _), sum_ite_eq', if_pos (show B.seat f / B.slots ∈ _ from mem_range.2 st.1), Cell.val_number]
  rfl
open Classical in
set_option maxHeartbeats 2000000 in
theorem attention_fill (ok : P.ok Z B) (a : B.admits Y) (hw : Sized Z w) {X : ℕ → ℕ → ℕ → ℕ → ℚ} (hX : ∀ a s t d, Short (X a s t d)) (fit : P.total = false → Within P Z B Y w X) : Fill (Own i attentionTags) fun L => ∀ W x, x.point = 133 → Ground P Z B Y W L i w →
    (∀ a s t e, Here B.toBatch a s t e → x.val L e = X a s t (e Z.d)) → (∀ R ∈ earlyRules P Z B i x ++ lateRules P Z B i x ++ attentionMore P Z B i x, R.Hold L) ∧
      ∀ a s t e, Here B.toBatch a s t e → (middles Z B.toBatch i).value.val L e = middleAt P Z B Y w X a s t (e Z.d) := by
  let A (key a s t g c) := line Z.width (input Z w (X a s) t) (w key) [g, c]
  let τ (a s t) := B.part Y a s * B.rows + t; let V (a s) := view B X (B.request Y a s); let K (a s t) := seen B.rows w (τ a s t); let S (a s t h) := score Z B.rows w (V a s) (τ a s t) h
  let R (a s t h) := reference Z B.rows w (V a s) (τ a s t) h; let reads (h g) := truth (w "heard" [h, g] = 1); let U (a s t h) := (B.packed = true → t / P.g * P.g < B.alive Y (B.number a s)) ∧ ∑ g ∈ range Z.sources, reads h g = 1
  let mixOf (a s t h c) := ∑ j ∈ K a s t, weight Z B.rows w (V a s) (τ a s t) h j * source Z w h (value Z w (V a s) j · c)
  let O (a s t h c) := if B.packed = true → t / P.g * P.g < B.alive Y (B.number a s) then mean Z B.rows w (V a s) (τ a s t) h * mixOf a s t h c else 0
  have pl (key a s t g c) : Grid 547 (A key a s t g c) ∧ |A key a s t g c| ≤ 2 ^ 270 := line_le ok.1.2.1 hw.norms.1 (hX a s t) (hw.short "gain1") (hw.short key) _
  have own (a s t) : τ a s t ∈ K a s t := mem_Icc.2 ⟨by split_ifs; exacts [Nat.zero_le _, Nat.div_mul_le_self ..], le_rfl⟩
  choose! N M nm using fun a s t h => mass_least (s := S a s t h) (own a s t)
  let N' (a s t h) := if U a s t h then N a s t h else 2 ^ 179; let M' (a s t h) := if U a s t h then M a s t h else 0
  choose! Λ κ nar using fun f (h : P.total = false ∧ ∃ a < B.cards, ∃ s < B.slots, B.request Y a s = f) => show Narrow Z B.rows w (view B X f) P.g P.offset B.length from let ⟨t, a, p, s, q, e⟩ := h; e ▸ (fit t).1 a p s q
  let F (l : List ℕ) := B.request Y (l.getD 0 0) (l.getD 1 0)
  obtain ⟨Q, fq⟩ := side_fill (P := P) (B := B) (i := i) "q" (v := Z.head) (.inl rfl) (.inl rfl) (.inl rfl) (E := fun l => 14 + ⌊source Z w (l.getD 3 0) (Λ (F l) ·)⌋) (fun | [a, s, t, g, c] => heat B.rows w (τ a s t) * turned (w "turn_q") t (A "q" a s t g) c | _ => 0) fun l => by
    split; swap; · exact ⟨⟨abs_zero.trans_le (by positivity), by simp [turnedEntry]⟩, 0, by simp⟩
    next a s t g c =>
    have p (c l l') := abs_le.1 (mul_le (pl "q" a s t g c).2 (add_le (hw.turn l).1 (hw.turn l').1))
    have := p c [t, c / 2, 0, 0] [t, c / 2, 0, 1]; have := p (c + 1) [t, c / 2, 1, 0] [t, c / 2, 1, 1]; have := p (c - 1) [t, c / 2, 1, 0] [t, c / 2, 1, 1]
    exact ⟨⟨(mul_le (B := 2 ^ 273) (add_le (hw.heat _).1 (hw.heat _).1) (by simp only [turned, abs_le]; split_ifs <;> constructor <;> linarith)).trans (show _ ≤ (2 : ℚ) ^ (276 : ℕ) by norm_num), by simp [turnedEntry]⟩,
      ((hw.heat _).2.add (hw.heat _).2).mul (grid_turned (hw.turn · |>.2) (fun _ => (pl ..).1) c)⟩
  obtain ⟨Q', fk⟩ := side_fill (P := P) (B := B) (i := i) "k" (v := Z.source) (.inr rfl) (.inr rfl) (.inr rfl) (E := fun l => 28 + -Λ (F l) (l.getD 3 0)) (fun | [a, s, t, g, c] => turned (w "turn_k") t (A "k" a s t g) c | _ => 0) fun l => by
    split; exacts [⟨turned_le (hw.turns · |>.2) (fun _ => (pl ..).2) _, grid_turned (fun _ => (hw.short ..).1) (fun _ => (pl ..).1) _⟩, ⟨⟨abs_zero.trans_le (by positivity), by simp [turnedEntry]⟩, 0, by simp⟩]
  let sq (Q : List ℕ → States) (floor) (l : List ℕ) := ∑ c ∈ range 128, (Q (l ++ [c])).square floor; let most (f g) := ⌊2 ^ 26 * κ f g⌋
  let top (l : List ℕ) := let h := l.getD 3 0; let r := R (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) h; let r' := if source Z w h 1 = 1 then r else 0
    pack (if P.total then [(258, r + 2 ^ 257)] else [(7, max r' 0), (7, max (-r') 0), (7, 126 - |r'|), (45, sq Q 12 l), (62, (126 - |r'|) * (126 - |r'|) * 2 ^ 48 - (∑ g ∈ range Z.sources, reads h g * most (F l) g) * sq Q 12 l)])
  let reach (l : List ℕ) := let g := l.getD 3 0; pack [(8, Λ (F l) g + 99), (34, most (F l) g), (34, most (F l) g - sq Q' 18 l)]
  have nd : attentionTags.Nodup ∧ ∀ x ∈ pushTags, x ∉ attentionTags := by decide +kernel
  refine ((((norm_fill (B := B.toBatch) (i := i) ⟨ok.1.1, ok.1.2.1⟩ "norm1" "numbers1" hw.norms.1 hX).and ((long_fill _ 547 fun | [a, s, t, g, c] => A "q" a s t g c | _ => 0).and ((long_fill _ 547 fun | [a, s, t, g, c] => A "k" a s t g c | _ => 0).and
    ((long_fill _ 117 (w "turn_q")).and ((long_fill _ 16 (w "heat")).and ((long_fill _ 0 (w "heard")).and ((FillAt.table "copies" (b := fun l k => if k = 0 then reads (l.getD 1 0) (l.getD 2 0) else truth (w "far" [0, 0] = 1)) fun l k => by
      simp only [reads, truth]; split_ifs <;> simp).and (fq.and (fk.and ((single_fill (ixs := tok B.toBatch [] ++ channel Z.source) (.tail _ (.head _)) (fun | [a, s, t, g, c] => A "v" a s t g c | _ => 0) fun _ => false).and
    ((links_fill (P := P) (Z := Z) (B := B) Q Q').and (((FillAt.table "rows" (b := top) (AllBits.small fun _ _ _ _ => pack_bit ..)).and (.table "keys" (b := reach) (AllBits.small fun _ _ _ _ => pack_bit ..))).and ((long_fill _ 133 fun | [a, s, t, h, c] => source Z w h (value Z w (X a s) t · c) | _ => 0).and
    ((long_fill _ 179 fun | [a, s, t, h] => if U a s t h then (N a s t h : ℚ) / 2 ^ 179 else 0 | _ => 0).and ((long_fill _ 312 fun | [a, s, t, h, c] => if U a s t h then mixOf a s t h c else 0 | _ => 0).and
    ((long_fill _ 179 fun | [a, s, t, h] => (M' a s t h : ℚ) / 2 ^ 179 | _ => 0).and ((mean_fill (P := P) (Z := Z) (B := B) (fun | [a, s, t, h] => N' a s t h | _ => 0) fun | [a, s, t, h] => M' a s t h | _ => 0).and
    ((coded_fill (ixs := tok B.toBatch [] ++ channel Z.head) (by simp [Bf16.entries]) fun | [a, s, t, h, c] => O a s t h c | _ => 0).and
    (single_fill (ixs := tok B.toBatch [Z.d]) (by simp [Bf16.entries]) (fun | [a, s, t, d] => X a s t d + ∑ h ∈ range Z.heads, line 128 (mixedAt P Z B Y w X a s t h) (w "o") [d, h] | _ => 0) fun _ => false))))))))))))))))))) nd.1.of_append_left).and
    (pairs_fill ok a Q Q' reads (truth (w "far" [0, 0] = 1)) top) fun n p q => q.elim (fun q => List.disjoint_of_nodup_append nd.1 p.2 q.2) fun q => nd.2 _ q.2 (List.mem_append_left _ p.2)).mono
    (fun n p => p.elim (fun p => .inl ⟨p.1, List.mem_append_left _ p.2⟩) (Or.imp_left fun p => ⟨p.1, List.mem_append_right _ p.2⟩)) ?_
  rintro L ⟨⟨n, qs, ks, ts, hs, pk, cp, fq, fk, fv, lk, ⟨rw', ky⟩, sn, tt, mm, oo, ⟨qw, qf⟩, mx, md⟩, pf⟩ W x xp C hx
  obtain ⟨d0, -, h0, h1, s0, -⟩ := id ok.1
  replace n := n W x C.basis.long (C.basis.weights ("numbers1", _) (by simp [Bf16.shapes, each])) hx
  obtain ⟨dq, hq, tq, cq, rq, zq⟩ := fq Y C.known; obtain ⟨dk, hk, tk, ck, rk, zk⟩ := fk Y C.known
  replace lk := lk Y C.known rq rk
  have hd {e} (he : Ok e) := (rows_lt ok he).2.2.2.2.2.2
  have ix (e : Env) (v) : vals e (tok B.toBatch [] ++ channel v) = [e B.card, e B.slot, row B.toBatch e, e v, 2 * e pair + e side] := by simp [channel]
  have tm {e} (he : Ok e) (key v) (m : (key, channel v ++ each [Z.d]) ∈ (Bf16.shapes Z i).filter (·.1 ≠ "sources")) (hv : v.name ≠ 6) : (times Z i (first Z B.toBatch i x) key (channel v)).val L e = A key (e B.card) (e B.slot) (row B.toBatch e) (e v) (2 * e pair + e side) :=
    (val_times C.basis (here he) (normed_forced C.basis.long d0 n (hx _ _ _) (C.basis.weights ("numbers1", _) (by simp [Bf16.shapes, each])) (C.basis.weights ("gain1", _) (by simp [Bf16.shapes, each]))) key _ m (by simp [channel, hv])).trans (by simp [channel]; rfl)
  have rd {h g} (hh : h < Z.heads) (hg : g < Z.sources) : (reads h g : ℚ) = w "heard" [h, g] := by
    simp only [reads, truth]; rcases hw.sources h hh with k | ⟨_, _, k⟩ <;> rw [k g hg] <;> clear * - <;> split_ifs <;> simp_all
  have on' (a h g) : onAt L i a h g = reads h g ∧ farAt L i a = truth (w "far" [0, 0] = 1) := ⟨congrFun (cp [.num a, .num h, .num g, .num 0] 0) 0, congrFun (cp [.num a, .num 0, .num 0, .num 0] 0) 1⟩
  replace pk {e} (he : Ok e) : (picks Z i).val L e = w "heard" [e Z.head, e Z.source] := by rw [picks, val_long, vals_each]; exact pk [_, _] (rd (hd he).1 (hd he).2 ▸ .int _)
  have z : (exactly (given Z B i x)).Hold L := fun e he => exactly_of (by
    simp only [given, common, List.forall_mem_cons, val_sub, plainSums, val_long, ix, tm he "q" Z.head (by simp [Bf16.shapes]) (by simp), tm he "k" Z.source (by simp [Bf16.shapes]) (by simp), pk he, sub_eq_zero, val_whole, Cell.val_plane, copies, cp,
      C.weights ("turn_q", each [Z.turn, pair, trig, half]) (by simp [shapes, Bf16.shapes]) e he, C.weights ("heat", each [warmth, portion]) (by simp [shapes, farShapes]) e he, C.weights ("heard", each [Z.head, Z.source]) (by simp [shapes, farShapes]) e he]
    refine ⟨qs _ (pl ..).1, ks _ (pl ..).1, ts _ (hw.turn _).2, hs _ (hw.heat _).2, by simp, by simpa using rd (hd he).1 (hd he).2, ?_, nofun⟩
    rw [show (Bf16.weights i "far" [.num 0, .num 0]).val L e = w "far" [0, 0] by simpa [Bf16.weights] using C.weights ("far", each [number, piece]) (by simp [shapes, farShapes]) _ ok_zero]
    rcases hw.far with k | k <;> simp [truth, k])
  have hv {f r e} (H : Row B f r e) : x.val L e = view B X f r (e Z.d) := hx _ _ _ e H
  have sa {e} (he : Ok e) := by
    have p := placed ok a he; have s := sums_are C n z p.2.1 (Nat.lt_succ_self _) (X := V _ _) (fun _ => hv) p.1
    rw [p.2.2.2, show input Z w (V (e B.card) (e B.slot)) _ = input Z w (X (e B.card) (e B.slot)) (row B.toBatch e) by simp only [input, V, view, ← p.1.card, ← p.1.slot, p.2.2.2]] at s
    exact And.intro (dq e (querySum Z B i) (by rw [site, ix]; exact s.1)) (And.intro (dk e (keySum Z B i) (by rw [site, ix]; exact s.2.1)) (fv e _ (show x.point + 0 + 133 + 148 + 133 ≤ 547 by omega) (by rw [ix]; exact s.2.2)
      (by rw [ix]; exact ⟨(pl ..).2.trans (show _ ≤ (2 : ℚ) ^ (276 : ℕ) by norm_num), by simp [valueEntry]⟩)))
  have un {s S e} (h : (Site.rules s S).At L e) : (unread s S).At L e := ⟨h.plain, fun a m => h.exact.zero a (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx m)), h.exact.sized, h.exact.limbs⟩
  have lv {e : Env} : liveAt Z L i (e B.card) (e Z.head) = ∑ g ∈ range Z.sources, reads (e Z.head) g := by simp only [liveAt, on']
  have src {h} (hh : h < Z.heads) (f : ℕ → ℤ) : source Z w h (f ·) = (∑ g ∈ range Z.sources, reads h g * f g : ℤ) := by push_cast; exact sum_congr rfl fun g m => by rw [rd hh (mem_range.1 m)]
  have one_of {h} (hh : h < Z.heads) : (∀ f, source Z w h f = 0) ∨ ∃ g < Z.sources, ∀ f, source Z w h f = f g := (hw.sources h hh).imp (fun k f => sum_eq_zero fun g m => by rw [k g (mem_range.1 m), zero_mul])
    fun ⟨g, m, k⟩ => ⟨g, m, fun f => (sum_congr rfl fun g m => by rw [k g (mem_range.1 m)]).trans (by simp [m])⟩
  replace nar (t : P.total = false) {e} (he : Ok e) := (nar _ ⟨t, _, (rows_lt ok he).2.2.1, _, (rows_lt ok he).2.2.2.1, rfl⟩).imp_right (· _ (placed ok a he).2.2.1 _ (hd he).1)
  have kf (a s t g) : spell (reachAt L i [a, s, t, g]) 0 8 = (Λ (B.request Y a s) g + 99) % 2 ^ 8 ∧ spell (reachAt L i [a, s, t, g]) 8 34 = most (B.request Y a s) g % 2 ^ 34 ∧
      spell (reachAt L i [a, s, t, g]) 42 34 = (most (B.request Y a s) g - sq Q' 18 [a, s, t, g]) % 2 ^ 34 := by
    rw [show reachAt L i [a, s, t, g] = reach [a, s, t, g] from ky [.num a, .num s, .num t, .num g] 0]
    exact ⟨spell_pack_head, (spell_pack_tail le_rfl).trans spell_pack_head, (spell_pack_tail (by omega)).trans ((spell_pack_tail le_rfl).trans spell_pack_head)⟩
  have kn (e : Env) (f n) : ((reaches Z B i).number f n).val L e = spell (reachAt L i [e B.card, e B.slot, row B.toBatch e, e Z.source]) f n := by rw [Cell.val_number]; unfold Cell.bits reachAt; simp [reaches]
  have lf (t : P.total = false) {e} (he : Ok e) : (lift Z B i).val L e = Λ (B.request Y (e B.card) (e B.slot)) (e Z.source) := by
    have := ((nar t he).1 _ (hd he).2).1; rw [lift, Ex.val_sub, kn, (kf ..).1]; simp; omega
  have ps {e} (he : Ok e) {y : Ex} {f : ℕ → ℤ} (h : ∀ g < Z.sources, y.val L (update e Z.source g) = f g) : (Ex.sum Z.source (picked Z B i * y)).val L e = ∑ g ∈ range Z.sources, reads (e Z.head) g * f g := by
    rw [Ex.val_sum, Frame.source_top, Nat.sub_add_cancel s0]; exact sum_congr rfl fun g m => by rw [Ex.val_mul, h g (mem_range.1 m), val_picked, (on' ..).1]; simp
  have lq (t : P.total = false) {e} (he : Ok e) : let m := ⌊source Z w (e Z.head) (Λ (B.request Y (e B.card) (e B.slot)) ·)⌋; (Ex.sum Z.source (picked Z B i * lift Z B i)).val L e = m ∧ -99 ≤ m ∧ m ≤ 113 := by
    refine ⟨by rw [src (hd he).1, Int.floor_intCast]; exact ps he fun g m => by simpa using lf t (he.update (v := Z.source) (Nat.le_sub_one_of_lt m)), ?_⟩
    rcases one_of (hd he).1 with k | ⟨g, m, k⟩ <;> rw [k]; exacts [by simp, by simpa using ((nar t he).1 g m).1]
  have qk {e} (he : Ok e) : let a := e B.card; let s := e B.slot; let t := row B.toBatch e; (∀ g c, nearest (heat B.rows w (τ a s t) * turned (w "turn_q") t (A "q" a s t g) c) = query Z B.rows w (V a s) (τ a s t) g c) ∧
      (∀ g c, nearest (turned (w "turn_k") t (A "k" a s t g) c) = key Z B.rows w (V a s) (τ a s t) g c) ∧ 2 * e pair + e side < 128 := by
    have p := placed ok a he; have := he pair; have := he side
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, by simp at *; omega⟩ <;> simp only [query, key, input, A, V, τ, view, ← p.1.card, ← p.1.slot, p.2.2.2]
  replace tq := tq 14 (.sum Z.source (picked Z B i * lift Z B i)) fun t e he => by
    have k := lq t he; have := (nar t he).2.1
    rw [site, ix]; exact ⟨congrArg _ k.1, (qk he).1 .. ▸ lifts_of (least := 14) (low := 1 / 4) (by norm_num) (qk he).2.2 (by simp only [F]; simp at this ⊢; linarith) (by simp only [F]; simp at k ⊢; omega)⟩
  replace tk := tk 28 (-lift Z B i) fun t e he => by
    have k := (nar t he).1 _ (hd he).2; have := (k.2.2 _ (placed ok a he).2.2.1).trans k.2.1
    rw [site, ix]; exact ⟨by simp [lf t he, F], (qk he).2.1 .. ▸ lifts_of (least := 28) (low := 1 / 1024) (by norm_num) (qk he).2.2 (by simp only [F]; simp at this ⊢; linarith) (by simp only [F]; simp; omega)⟩
  have sl (t : P.total = false) {e} (he : Ok e) : let a := e B.card; let s := e B.slot; let r := row B.toBatch e; let f := B.request Y a s
      (sq Q 12 [a, s, r, e Z.head] : ℚ) ≤ 1024 * extent (1 / 4) (query Z B.rows w (V a s) (τ a s r) (e Z.head) · * 2 ^ ⌊source Z w (e Z.head) (Λ f ·)⌋) ∧ sq Q' 18 [a, s, r, e Z.source] ≤ most f (e Z.source) := by
    have each (c) (m : c ∈ range 128) := by
      have m := mem_range.1 m; have o := (he.update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)
      have p := placed ok a o; have s := sums_are C n z p.2.1 (Nat.lt_succ_self _) (X := V _ _) (fun _ => hv) p.1; have k := lq t o; have k' := ((nar t o).1 _ (hd o).2).1
      have u := (tie_of C.known.small (s' := queries Z B i) rfl (stores ⟨rfl, le_rfl⟩ (un (sa o).1.1).plain) (least := 14) tq o (by omega) _ (rq _ o).toCoded).2 t (by rw [k.1, abs_le]; omega)
      have v := (tie_of C.known.small (s' := keys Z B i) rfl (stores ⟨rfl, le_rfl⟩ (un (sa o).2.1.1).plain) (least := 28) tk o le_rfl _ (rk _ o).toCoded).2 t (by rw [Ex.val_neg, lf t o, abs_le]; omega)
      rw [show worth (queries Z B i) L _ = _ from unread_stored (un (sa o).1.1), s.1, k.1] at u; rw [show worth (keys Z B i) L _ = _ from unread_stored (un (sa o).2.1.1), s.2.1, Ex.val_neg, lf t o] at v
      replace u := States.square_le t (rq _ o).sizes.2.1 (floor := 12) (low := 1 / 4) (by omega) (by norm_num) u
      replace v := States.square_le t (rk _ o).sizes.2.1 (floor := 18) (low := 1 / 1024) (by omega) (by norm_num) v
      simp only [site, ix] at u v; simp [Nat.div_add_mod, -one_div, -zpow_neg] at u v
      exact And.intro u v
    have k := ((nar t he).1 _ (hd he).2).2.2 _ (placed ok a he).2.2.1
    refine ⟨?_, Int.le_floor.2 (.trans ?_ (mul_le_mul_of_nonneg_left k (by norm_num)))⟩ <;> simp only [sq, extent, mul_sum, Int.cast_sum] <;> refine sum_le_sum fun c m => ?_
    exacts [by have := (each c m).1; simp only [query, τ, List.cons_append, List.nil_append, Nat.mul_add_mod_self_right]; linarith, by have := (each c m).2; simp only [key, V, List.cons_append, List.nil_append, Nat.mul_add_mod_self_right] at this ⊢; linarith]
  have sv (t : P.total = false) {e} (he : Ok e) := And.intro (square_val (s := queries Z B i) t C.known.small rq (v := Z.head) rfl (.inl rfl) le_rfl (N := { zero := _ }) (fun e _ => ⟨fun x m => zq e x m ▸ dvd_zero _, nofun, nofun⟩) (.refl _) he)
    (square_val (s := keys Z B i) t C.known.small rk (v := Z.source) rfl (.inr rfl) (by omega) (N := { zero := _ }) (fun e _ => ⟨fun x m => zk e x m ▸ dvd_zero _, nofun, nofun⟩) (.refl _) he)
  have ml (t : P.total = false) {e} (he : Ok e) : let m := most (B.request Y (e B.card) (e B.slot)) (e Z.source); 0 ≤ m ∧ m ≤ 2 ^ 26 :=
    ⟨by simpa using (sv t he).2.2.1.trans (by simpa [sq] using (sl t he).2), Int.floor_le_iff.2 (by have := ((nar t he).1 _ (hd he).2).2.1; push_cast; linarith)⟩
  have rs (t : P.total = false) {e} (he : Ok e) : let b := spell ((rows Z B i).bits L e); let r := if source Z w (e Z.head) 1 = 1 then R (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) else 0
      let q := sq Q 12 [e B.card, e B.slot, row B.toBatch e, e Z.head]; b 0 7 = max r 0 ∧ b 7 7 = max (-r) 0 ∧ b 14 7 = 126 - |r| ∧ b 21 45 = q ∧
      b 66 62 = (126 - |r|) * (126 - |r|) * 2 ^ 48 - (∑ g ∈ range Z.sources, reads (e Z.head) g * most (B.request Y (e B.card) (e B.slot)) g) * q := by
    intro b r q
    have z := spells_pack _ 0 (b := (rows Z B i).bits L e) fun j => by rw [zero_add, rows, rw']
    have k := (nar t he).2; have u := (sl t he).1; have q0 : 0 ≤ q := by simpa [q, sq] using (sv t he).1.2.1
    have q1 : q ≤ 2 ^ 38 := by rw [← Int.cast_le (R := ℚ)]; push_cast; linarith [k.1]
    have fits : let m := ∑ g ∈ range Z.sources, reads (e Z.head) g * most (B.request Y (e B.card) (e B.slot)) g; |r| ≤ 126 ∧ 0 ≤ m * q ∧ m * q ≤ (126 - |r|) * (126 - |r|) * 2 ^ 48 := by
      have y := src (hd he).1 (most (B.request Y (e B.card) (e B.slot)))
      rcases one_of (hd he).1 with s | ⟨g, m, s⟩ <;> simp only [s, r, Pi.one_apply, if_true] at k y ⊢
      · rw [Int.cast_eq_zero.1 y.symm]; simp
      have v := ml t (he.update (v := Z.source) (Nat.le_sub_one_of_lt m)); simp at v
      have k := (k.2 trivial).1; rw [← Int.cast_injective y]; rw [s] at u
      refine ⟨k.1, mul_nonneg v.1 q0, ?_⟩
      rw [← Int.cast_le (R := ℚ)]; push_cast at k ⊢
      have := mul_le_mul (Int.floor_le (2 ^ 26 * κ (B.request Y (e B.card) (e B.slot)) g)) u (Int.cast_nonneg q0) ((Int.cast_nonneg v.1).trans (Int.floor_le _))
      refine this.trans ?_; simp only [R, V, τ]; linarith [k.2]
    have : (126 - |r|) * (126 - |r|) ≤ 126 * 126 := mul_self_le_mul_self (sub_nonneg.2 fits.1) (sub_le_self _ (abs_nonneg r))
    have := abs_le.1 fits.1; have := abs_nonneg r
    simp only [t, Bool.false_eq_true, if_false, Spells, Nat.reduceAdd, vals_tok, F] at z
    exact ⟨z.1 (le_max_right ..) (show max r 0 < _ by omega), z.2.1 (le_max_right ..) (show max (-r) 0 < _ by omega), z.2.2.1 (show 0 ≤ 126 - |r| by omega) (show 126 - |r| < _ by omega), z.2.2.2.1 q0 (q1.trans_lt (by norm_num)),
      z.2.2.2.2.1 (sub_nonneg.2 fits.2.2) ((sub_le_self _ fits.2.1).trans_lt (show (126 - |r|) * (126 - |r|) * 2 ^ 48 < _ by omega))⟩
  have bd : (bounding P Z B i).Hold L := fun e he => ⟨List.forall_mem_cons.2 ⟨by
      rw [Ex.val_mul, Ex.val_sub, val_live ok, lv]
      rcases hw.sources _ (hd he).1 with k | ⟨g, m, k⟩ <;> rw [sum_congr rfl fun j m => by simp only [reads]; rw [k j (mem_range.1 m)]] <;> simp [truth, *], by
      cases t : P.total; swap; · nofun
      have r := rs t he; have u := sv t he; have m := ml t he; have l := (sl t he).2; have zero {x : ℤ} (e : x = 0) : prime ∣ x := e ▸ dvd_zero _
      have f : B.request Y (B.cardOf (B.request Y (e B.card) (e B.slot))) (B.slotOf (B.request Y (e B.card) (e B.slot))) = B.request Y (e B.card) (e B.slot) := by
        rw [Seats.request, ok.2.1.number_seat]; simpa using ((placed ok a he).2.1 0 (Nat.succ_pos _)).2
      simp only [vals_tok, List.map_cons, List.map_nil] at u
      simp only [Bool.false_eq_true, if_false, List.forall_mem_cons, List.forall_mem_append, Ex.val_mul, Ex.val_sub, Ex.val_add, kn, val_same ok a C.known he, vals_tok, List.map_cons, List.map_nil, kf, f, u.1.1, u.2.1, sub_self,
        ps he (f := most (B.request Y (e B.card) (e B.slot))) fun g m => by have := ml t (he.update (v := Z.source) (Nat.le_sub_one_of_lt m)); rw [kn, (kf ..).2.1, Int.emod_eq_of_lt this.1 (this.2.trans_lt (by norm_num))]; simp]
      simp only [Cell.val_number, r, Ex.val_num, Ex.val_ofNat]
      generalize (if source Z w (e Z.head) 1 = 1 then R (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) else 0) = ρ
      exact ⟨⟨⟨zero (mul_eq_zero.2 (by omega)), zero (mul_self_eq_zero.2 (by rcases abs_cases ρ with k | k <;> omega)), zero (by simp only [sq, sub_self]), zero (by
        rw [Int.emod_eq_of_lt m.1 (m.2.trans_lt (by norm_num)), Int.emod_eq_of_lt (sub_nonneg.2 l) ((sub_le_self _ u.2.2.1).trans_lt (m.2.trans_lt (by norm_num)))]; simp [sq]), zero (by ring), dvd_zero _, dvd_zero _, nofun⟩, fun x m => zero (zq e x m)⟩, fun x m => zero (zk e x m)⟩⟩,
    List.forall_mem_cons.2 ⟨fun k _ => by simp only [copies, cp]; split_ifs <;> exact truth_bit _, by
      split_ifs; exacts [List.forall_mem_singleton.2 fun k _ => rw' _ e ▸ pack_bit .., List.forall_mem_cons.2 ⟨fun k _ => rw' _ e ▸ pack_bit .., List.forall_mem_singleton.2 fun k _ => ky _ e ▸ pack_bit ..⟩]⟩, nofun⟩
  have E : Early P Z B i x L := ⟨n, z, fun e he => un (sa he).1.1, fun e he => un (sa he).2.1.1, fun e he => both_of (sa he).2.2.1 (exactly_of nofun), bd, tq, tk⟩
  have lives {e} (he : Ok e) (l : liveAt Z L i (e B.card) (e Z.head) = 1) : source Z w (e Z.head) 1 = 1 := by have := src (hd he).1 1; rw [lv] at l; simpa [l, ← Pi.one_def] using this
  have rf {e} (he : Ok e) {g} (hg : g < Z.sources) (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0) : referenceOf P ((rows Z B i).bits L e) = R (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) := by
    cases t : P.total
    · have r := rs t he; rw [if_pos (lives he (by simpa [liveAt] using sum_hot hg one 1))] at r
      rw [referenceOf, t, if_neg nofun, r.1, r.2.1]; omega
    have p := placed ok a he
    have r := least_range (s := S _ _ _ (e Z.head)) (own (e B.card) (e B.slot) (row B.toBatch e)) fun j m => by
      have le := (mem_Icc.1 m).2; have st := ok.2.1.seat_lt (p.2.1 j (Nat.lt_succ_of_le le)).1
      have ko := atKey_ok (B := B) ((withKey_ok he st.1 st.2 (Nat.mod_lt j ok.2.1.rows_pos)).update (v := Z.source) (Nat.le_sub_one_of_lt hg))
      rw [show S _ _ _ _ j = _ from (pair_score C (E.valued C p.2.1 (Nat.lt_succ_self _) fun _ _ _ => hv) p.2.1 (Nat.lt_succ_self _) p.1 rq rk hg one le).symm]
      refine fine_le t fun c m => ?_
      have u := (rq.entry (v := Z.head) rfl (.inl rfl) he m).sizes; have v := (rk.entry (v := Z.source) rfl (.inr rfl) ko m).sizes
      rw [if_pos t] at u v; rw [atKey_tok, show ∀ e, vals (update e Z.source g) (keyIx B) = vals e (keyIx B) by simp [keyIx], withKey_is.2.2.2] at v
      exact ⟨⟨u.2.1, u.2.2.1⟩, by simpa using And.intro v.2.1 v.2.2.1⟩
    rw [referenceOf, if_pos t, rows, rw']; simp only [top]; rw [if_pos t, spell_pack_head, Int.emod_eq_of_lt (by simp only [vals_tok, R, reference]; simp; linarith [r.1]) (by simp only [vals_tok, R, reference]; simp; linarith [r.2])]; simp
  obtain ⟨⟨df, tb⟩, ones⟩ := pf C.known bd lk rq rk (fun e he => ⟨fun g _ => (on' ..).1, (on' _ 0 0).2, rw' _ e⟩) fun e he G g hg one => by
    have p := placed ok a he; have r := rows_lt ok he; have live := lives he G.2.1; rw [rf he hg one]
    by_cases late : Later P B e
    · refine ⟨(absurd late ·), fun t => ⟨(fit t).2 _ (hd he).1 live, (absurd late ·), fun _ => ?_⟩⟩
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := late; have q := (placed ok a (atKey_ok (B := B) he)).2; obtain ⟨d, dv⟩ := ok.2.2.2.2.2.1
      rw [show atKey B e B.card = e B.card by simp [atKey, c1], show atKey B e B.slot = e B.slot by simp [atKey, c2], show row B.toBatch (atKey B e) = keyRow B e by simp [atKey, row, keyRow]] at q
      rw [show vals e (keyIx B) = _ from (show _ = _ by simp [keyIx, keyRow, c1, c2]).trans (ok.2.1.at_row a r.2.2.1 r.2.2.2.1 r.2.1).symm,
        any_score C (E.valued C q.1 (Nat.lt_succ_self _) fun _ _ _ => hv) q.1 (Nat.lt_succ_self _) p.1 rq rk hg one (by omega)]
      exact ((nar t he).2.2 live).2.2.2 _ q.2.1 (by omega) (by rw [dv, mul_left_comm, Nat.mul_add_div ok.2.2.2.2.1, Nat.mul_add_div ok.2.2.2.2.1, c3])
    replace G := And.intro G late
    have same : withKey B e (e (keyCard B)) (e (keySlot B)) (keyRow B e) = e := by
      have : e Axis.key ≤ 31 := he _
      simp [withKey, keyRow, show (32 * e (keyspan B.toBatch) + e Axis.key) / 32 = e (keyspan B.toBatch) by omega, show (32 * e (keyspan B.toBatch) + e Axis.key) % 32 = e Axis.key by omega]
    obtain ⟨j, m, q⟩ := (visible C (common_of z) p.2.1 (Nat.lt_succ_self _) p.1 G.1.1 G.1.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.1).1 (same.symm ▸ G)
    rw [show vals e (keyIx B) = _ from (show _ = _ by simp [keyIx, keyRow]).trans q.symm, Seats.at', pair_score C (E.valued C p.2.1 (Nat.lt_succ_self _) fun _ _ _ => hv) p.2.1 (Nat.lt_succ_self _) p.1 rq rk hg one (mem_Icc.1 m).2]
    exact ⟨fun _ => cell_nonneg (own ..) m, fun t => ⟨(fit t).2 _ (hd he).1 live, fun _ => ((nar t he).2.2 live).2.2.1 j m, (absurd · late)⟩⟩
  have nd : (needs P Z B i).Hold L := .all (by simp only [List.forall_mem_cons]; exact ⟨hq, hk, bd, df, nofun⟩)
  have al {e : Env} : U (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) ↔ Alive P B Y e ∧ liveAt Z L i (e B.card) (e Z.head) = 1 := by rw [lv]; rfl
  replace sn (e : Env) (he : e Z.head < Z.heads) (ixs a s t) (h : vals e ixs = [a, s, t]) : (seenAt Z i ixs).val L e = source Z w (e Z.head) (value Z w (X a s) t · (2 * e pair + e side)) := by
    simpa [seenAt, h, channel] using sn [a, s, t, e Z.head, 2 * e pair + e side] (hw.source he fun _ => nearest_short _).1
  have im {e} (he : Ok e) : let a := e B.card; let s := e B.slot; let t := row B.toBatch e; let h := e Z.head
      (implicit P Z B i "pairs/hi" 0 168 1).val L e = (if U a s t h then (N a s t h : ℚ) / 2 ^ 179 else 0) ∧ (implicit P Z B i "pairs/hi" 0 168 (seenAt Z i (keyIx B))).val L e = (if U a s t h then mixOf a s t h (2 * e pair + e side) else 0) ∧
      (P.total → (implicit P Z B i "pairs/more" 168 8 1).val L e = M' a s t h / 2 ^ 179) ∧ (U a s t h → mass (K a s t) (S a s t h) (R a s t h) = N a s t h / 2 ^ 179) ∧ (2 ^ 170 ≤ N' a s t h ∧ N' a s t h ≤ 2 ^ 179) ∧ 0 ≤ M' a s t h ∧ (M' a s t h ≤ 2 ^ 40 ∧ M' a s t h ≤ 2 ^ (B.length.log2 + 20)) ∧ 2 ^ 179 < 256 * N' a s t h + M' a s t h ∧ (P.total = false → 2 ^ 171 < N' a s t h) := by
    have p := placed ok a he; have oc : 168 ≤ P.octaves ∧ (P.total → 176 ≤ P.octaves) := by unfold Setting.octaves; split <;> simp [*]
    have few : (K (e B.card) (e B.slot) (row B.toBatch e)).card ≤ B.length := by simp only [K, seen, Nat.card_Icc, τ]; omega
    have := ok.2.1.2.2.2.2.2.2.2.1; have lg : (B.length : ℤ) < 2 ^ (B.length.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
    have k := nm (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) (by omega)
    by_cases u : U (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) <;> simp only [N', M', u, if_true, if_false, true_imp_iff, false_imp_iff]; swap
    · simp +contextual [implicit_none C nd tb he (u <| al.2 ·), oc]
    obtain ⟨g, hg, one⟩ := (on_bits ok he bd).1.one_hot (al.1 u).2
    have v := fun y v hy => implicit_val C (E.valued C p.2.1 (Nat.lt_succ_self _) fun _ _ _ => hv) nd tb p.2.1 (Nat.lt_succ_self _) p.1 (al.1 u).1 hg one (y := y) (v := v) hy
    simp only [rf he hg one] at v
    have v1 := v 1 1 fun _ _ _ => Dy.val_one
    exact ⟨v1.1.trans ((sum_congr rfl fun _ _ => mul_one _).trans k.1.1), (v _ _ fun j _ k => (sn _ (by simpa using (hd he).1) _ _ _ _ (by simpa [keyIx] using withKey_is.2.2.2)).trans (by simp; rfl)).1, (v1.2 · |>.trans k.1.2), k.1.1, k.2.1, k.2.2.1, ⟨k.2.2.2.1.1, k.2.2.2.1.2.trans (by rw [show B.length.log2 + 20 = B.length.log2 + 1 + 19 from rfl, pow_add]; gcongr; omega)⟩, k.2.2.2.2, fun t => by
      have := ((nar t he).2.2 (lives he (al.1 u).2)).2.1.trans_eq k.1.1; rw [← Int.cast_lt (R := ℚ)]; push_cast; linarith⟩
  have tv {e} (he : Ok e) : (total Z B i).val L e = (implicit P Z B i "pairs/hi" 0 168 1).val L e ∧ (mix Z B i).val L e = (implicit P Z B i "pairs/hi" 0 168 (seenAt Z i (keyIx B))).val L e ∧ (revived Z B i).val L e = M' (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) / 2 ^ 179 := by
    have k := im he
    exact ⟨by rw [k.1]; simpa [total] using tt [_, _, _, _] ⟨_, k.1.symm⟩, by rw [k.2.1]; simpa [mix, channel] using mm [_, _, _, _, _] ⟨_, k.2.1.symm⟩, by simpa [revived] using oo [_, _, _, _] ⟨_, rfl⟩⟩
  have id' {e} (he : Ok e) : (total Z B i).val L e + (idle P Z B i).val L e = N' (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) / 2 ^ 179 := by
    have s : (Dy.sum Z.source (picks Z i)).val L e = liveAt Z L i (e B.card) (e Z.head) := by
      rw [val_sum, Frame.source_top, Nat.sub_add_cancel s0, lv, Int.cast_sum]; exact sum_congr rfl fun g m => by rw [pk (he.update (Nat.le_sub_one_of_lt (mem_range.1 m))), rd (hd he).1 (mem_range.1 m)]; simp
    have : (idle P Z B i).val L e = 1 - liveAt Z L i (e B.card) (e Z.head) * truth (Alive P B Y e) := by unfold idle ifLiving; split_ifs with p <;> simp [s, val_living C.known he, truth, Alive, p]
    rw [this, (tv he).1, (im he).1]; simp only [N', al, truth]
    rcases (on_bits ok he bd).2.2 with l | l <;> by_cases q : Alive P B Y e <;> norm_num [l, q]
  replace qf {e} (he : Ok e) := by
    have k := (im he).2.2.2.2; have f := qf e; simp only [vals_tok, List.map_cons, List.map_nil] at f; exact f ⟨k.1, k.2.2.1.1, k.2.2.2⟩
  have ov {e} (he : Ok e) : ((queryWords P Z B i).field "factor" * two (-24) * mix Z B i).val L e = O (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) (2 * e pair + e side) ∧ |O (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) (2 * e pair + e side)| ≤ 2 ^ 128 := by
    have k := im he; rw [val_mul, val_mul, (tv he).2.1, k.2.1, show ((queryWords P Z B i).field "factor").val L e = _ from (qf he).1]; dsimp only at k
    by_cases u : U (e B.card) (e B.slot) (row B.toBatch e) (e Z.head)
    · have b := k.2.2.2.2.1; simp only [N', u, if_true, O, if_pos u.1] at b ⊢
      have m := mean_of (fun _ => decay_nonneg _) (k.2.2.2.1 u) b.1
      exact ⟨by rw [← m.1, Dy.val_two, zpow_neg]; rfl, m.2 _ fun _ => (hw.source (hd he).1 fun _ => nearest_short _).2⟩
    have : O (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) (2 * e pair + e side) = 0 := by
      simp only [O]; split_ifs with c; swap; · rfl
      have l := ((on_bits ok he bd).2.2.resolve_right fun l => u (al.2 ⟨c, l⟩)); have b := (on_bits ok he bd).1
      exact mul_eq_zero_of_right _ (sum_eq_zero fun j _ => mul_eq_zero_of_right _ (sum_eq_zero fun g m => by
        rw [← rd (hd he).1 (mem_range.1 m), ← (on' (e B.card) _ _).1, (sum_eq_zero_iff_of_nonneg fun k m => (b.le (mem_range.1 m)).1).1 l _ m]; simp))
    simp [u, this]
  replace mx {e} (he : Ok e) := mx e ((queryWords P Z B i).field "factor" * two (-24) * mix Z B i) le_rfl (by rw [ix]; exact (ov he).1) (by rw [ix]; exact ⟨(ov he).2.trans (show _ ≤ (2 : ℚ) ^ (148 : ℕ) by norm_num), by simp [farEntry]⟩)
  have mv {e} (he : Ok e) : (mixes Z B i).value.val L e = mixedAt P Z B Y w X (e B.card) (e B.slot) (row B.toBatch e) (e Z.head) (2 * e pair + e side) := by
    rw [show (mixes Z B i).value.val L e = _ from stored (mx he).1 (List.mem_of_getElem? (i := 10) rfl), (ov he).1]; simp only [O, mixedAt]; split_ifs; exacts [rfl, by norm_num [nearest, largest]]
  have ms {e} (he : Ok e) : (x + Dy.sums [Z.head, pair, side] ((mixes Z B i).value * Bf16.weights i "o" (.on [Z.d] :: channel Z.head))).val L e =
      X (e B.card) (e B.slot) (row B.toBatch e) (e Z.d) + ∑ h ∈ range Z.heads, line 128 (mixedAt P Z B Y w X (e B.card) (e B.slot) (row B.toBatch e) h) (w "o") [e Z.d, h] := by
    have H := here (B := B.toBatch) he
    rw [val_add, hx _ _ _ e H]
    exact congrArg _ (total_here H _ (Nat.sub_add_cancel h0) fun g _ H => (total_here H pair rfl fun p _ H => total_here H side rfl fun j _ H => by
      rw [List.foldr_nil, val_mul, mv H.ok, C.basis.weights ("o", _) (by simp [Bf16.shapes, each]) _ H.ok]; simp [channel]).trans (sum_range_mul _ 64 2).symm)
  replace md {e} (he : Ok e) := md e _ (show max x.point 266 ≤ 266 by omega) (by rw [(here he).tok]; exact ms he) (by
    rw [(here he).tok]; exact ⟨(Bf16.add_le (hX ..).2 (sum_le (fun _ _ => sum_le (fun _ _ => mul_le (A := 2 ^ 128) (by unfold mixedAt; split_ifs; exacts [(nearest_short _).2, by simp]) (hw.short ..).2) le_rfl) h1.le)).trans (show _ ≤ (2 : ℚ) ^ (276 : ℕ) by norm_num), by simp [streamEntry]⟩)
  refine ⟨fun F m e he => ?_, fun a s t e H => by rw [show (middles Z B.toBatch i).value.val L e = _ from stored (md H.ok).1 (List.mem_of_getElem? (i := 4) rfl), ms H.ok, H.card, H.slot, H.row]; rfl⟩
  revert F
  have s := sa he; have pn {R : Rules} (h : R.At L e) : Both.At { plain := R } L e := ⟨h, nofun, nofun, nofun⟩
  simp only [earlyRules, lateRules, attentionMore, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨n e he, z e he, E.q e he, E.k e he, E.v e he, pn (nd e he), pn (tb e he), E.tq e he, E.tk e he, pn ⟨by simp [copies, cp], nofun, nofun⟩, ?_, exactly_of ?_, exactly_of ?_, (mx he).1, both_of (md he).1 (exactly_of nofun),
    s.1.1, s.2.1.1, s.1.2.1, s.2.1.2.1, s.2.2.2.1, (md he).2.1, Site.hashed_of (mx he).2, pn (cq e he), pn (ck e he), s.1.tights, s.2.1.tights, s.2.2.tights, (md he).tights, pn (ones e he), ⟨⟨nofun, nofun, nofun⟩, nofun, ?_, nofun⟩, nofun⟩
  · exact qw W C.long e he
  · simp only [sums, List.cons_append, List.nil_append, List.forall_mem_cons, val_sub, tv he, sub_self, true_and, sub_eq_zero]
    refine ⟨(sn e (hd he).1 _ (e B.card) (e B.slot) (row B.toBatch e) (by simp)).trans (total_here (here (B := B.toBatch) he) _ (Nat.sub_add_cancel s0) fun g _ H => ?_).symm, by split_ifs with t; exacts [List.forall_mem_singleton.2 (by rw [val_sub, (tv he).2.2, (im he).2.2.1 t, sub_self]), nofun]⟩
    rw [val_mul, val_whole, val_picked, (on' ..).1, rd (hd H.ok).1 (hd H.ok).2, show (values Z B i).value.val L _ = _ from stored (sa H.ok).2.2.1 (.tail _ (.head _)), tm H.ok "v" Z.source (by simp [Bf16.shapes]) (by simp)]; simp; exact .inl rfl
  · have f := qf he; have u := id' he; have v := (tv he).2.2; have := congrArg (Int.cast (R := ℚ)) (Int.mul_ediv_add_emod (2 ^ 203) (N' (e B.card) (e B.slot) (row B.toBatch e) (e Z.head)))
    simp only [means, List.cons_append, List.nil_append, List.forall_mem_cons, val_sub, val_add, val_mul, Dy.val_two, Dy.val_one, Dy.val_ofNat, f, u, v, zpow_ofNat] at this ⊢
    generalize 2 ^ 203 / N' _ _ _ _ = F at this ⊢; generalize 2 ^ 203 % N' _ _ _ _ = G at this ⊢
    push_cast at this ⊢
    exact ⟨by ring, by linear_combination this + F * 2 ^ 179 * u, by linear_combination this, by split_ifs with t; exacts [by simp only [List.forall_mem_singleton, val_sub, val_add, val_mul, Dy.val_two, Dy.val_one, Dy.val_ofNat, (qf he).2.2.2.2 t, id' he, v, zpow_ofNat]; push_cast; ring, nofun]⟩
  · have k := im he; have v := tv he; have b := (Int.cast_le (R := ℚ)).2 k.2.2.2.2.1.2; have b0 := (Int.cast_le (R := ℚ)).2 k.2.2.2.2.1.1; have c := (Int.cast_le (R := ℚ)).2 k.2.2.2.2.2.2.1.2; have c0 := (Int.cast_le (R := ℚ)).2 k.2.2.2.2.2.1
    simp only [List.forall_mem_cons, val_mul, Dy.val_two, zpow_ofNat, v, k.1, k.2.1, pk he, ← rd (hd he).1 (hd he).2, val_long, ts _ (hw.turn _).2, hs _ (hw.heat _).2]; push_cast at b b0 c c0 ⊢
    refine ⟨?_, ?_, by rw [div_mul_cancel₀ _ (by positivity), abs_of_nonneg c0]; exact c, by rcases truth_bit (w "heard" [e Z.head, e Z.source] = 1) with k | k <;> simp [reads, k], (hw.turn _).1, (hw.heat _).1, nofun⟩ <;> split_ifs with u <;> try simp only [abs_zero, zero_le_one, Nat.ofNat_nonneg]
    · simp only [N', if_pos u] at b b0; exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => mul_le (abs_of_nonneg (decay_nonneg _)).le (hw.source (hd he).1 fun _ => nearest_short _).2)).trans ?_
      rw [← sum_mul, show ∑ j ∈ _, _ = _ from k.2.2.2.1 u]; simp only [N', if_pos u] at b; linarith
end KL.Far
