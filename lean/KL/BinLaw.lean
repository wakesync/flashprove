-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinLaw.lean: binary coins are independent and uniform on their sets. -/
import KL.BinKit
import KL.Zero
import KL.Draws
set_option linter.unusedSectionVars false
namespace KL.Bin
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
theorem ofBits_inj {n n' : ℕ → Bool} (e : ofBits n = ofBits n') : ∀ k < 64 * (extTop + 1), n k = n' k := fun k hk => by
  have := apart (b := fun h i => (if n (64 * h + i) then 1 else 0) - if n' (64 * h + i) then 1 else 0)
    (fun h _ i _ => by split_ifs <;> simp [CharTwo.neg_eq]) (by simp only [mul_sub, sum_sub_distrib]; exact sub_eq_zero.2 e) (k / 64) (by omega) (k % 64) (by omega)
  rw [Nat.div_add_mod] at this
  revert this; cases n k <;> cases n' k <;> simp
theorem ofBits_unit {n : ℕ → Bool} (h : n coinBits) : ofBits n ≠ 0 ∧ ofBits n ≠ 1 := by
  have a : ofBits (fun _ => false) = 0 := by simp [ofBits]
  have b : ofBits (fun k => k = 0) = 1 := by simp [ofBits, ite_and]
  exact ⟨fun e => by simpa [h] using ofBits_inj (e.trans a.symm) coinBits (by decide), fun e => by simpa [h, show coinBits ≠ 0 by decide] using ofBits_inj (e.trans b.symm) coinBits (by decide)⟩
theorem coinE_inj {w : ℕ} (h : w ≤ 64 * (extTop + 1)) : Injective (coinE w) := fun v v' e => funext fun k => by simpa using ofBits_inj e k (k.2.trans_le h)
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem ext_val {n i : ℕ} (h : i < n) (s : ℕ → ℕ) : ext ((Made.ext n).val gen s) [i] = coinE coinBits fun b => (s ((256 * i + b) / 256)).testBit ((256 * i + b) % 256) := by
  unfold ext coinE ofBits
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have := Big.low (p := p); have := ext_top; have : coinBits = 64 * extTop + 63 := rfl
  have lt : extWord (s i) j < 2 ^ 64 := by unfold extWord; split <;> omega
  rw [show (Made.ext n).val gen s ([i] ++ [j]) = (extWord (s i) j : ℕ) from if_pos (show In [i, j] [n - 1, extTop] from .cons (by omega) (.cons (by omega) .nil)), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), word_bits, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_range.1 hb
  rw [mul_assoc, mul_comm (x ^ b)]
  refine congrArg (fun u : Bool => y ^ j * ((if u then 1 else 0) * x ^ b)) ?_
  dsimp only
  rw [show (256 * i + (64 * j + b)) / 256 = i by omega, show (256 * i + (64 * j + b)) % 256 = 64 * j + b by omega]
  unfold extWord
  by_cases e : j = extTop
  · subst e
    by_cases g : b = 63
    · subst g; rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]; simp [this]
    · rw [if_pos rfl, Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, dif_pos (by omega)]; simp [show b < 63 by omega, add_comm]
  · rw [if_neg e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, dif_pos (by omega)]; simp [hb, add_comm]
theorem ext_unit {n i : ℕ} (h : i < n) (s : ℕ → ℕ) : ext ((Made.ext n).val gen s) [i] ≠ 0 ∧ ext ((Made.ext n).val gen s) [i] ≠ 1 := by
  rw [ext_val gen h]; exact ofBits_unit (by simp)
theorem column_val {n i : ℕ} (h : i < n) (s : ℕ → ℕ) : ∑ k ∈ range 128, ((Made.lanes n).val gen s [k, i]).valMinAbs * (y ^ (k / 64) * x ^ (k % 64)) =
    coinE 128 fun b => (s (lane b i / 256)).testBit (lane b i % 256) := by
  rw [show 128 = 2 * 64 from rfl, sum_range_mul, coinE, ofBits, ← sum_subset (range_mono (show 2 ≤ extTop + 1 by decide)) fun j _ out => sum_eq_zero fun i _ => by
    rw [dif_neg (by rw [mem_range] at out; omega), decide_eq_false (by decide)]; simp]
  refine sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
  have hj := mem_range.1 hj; have hb := mem_range.1 hb
  rw [lanes_val gen (.cons (by omega) (.cons (by omega) .nil)), dif_pos (by omega), show (64 * j + b) / 64 = j by omega, show (64 * j + b) % 64 = b by omega, mul_comm]
  congr 1; split_ifs
  · rw [least_one]; simp
  · simp
open Classical in
theorem law_coins {ι : Type} [Fintype ι] {w : ℕ} (hw : w ≤ 64 * (extTop + 1)) (place : ι × Fin w → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < 256 * counts.getD (place i).1 0)
    (P : (ι → E) → Prop) : Pr counts (fun raw => P fun i => coinE w fun b => (raw (place (i, b)).1 ((place (i, b)).2 / 256)).testBit ((place (i, b)).2 % 256)) =
      up (#{v ∈ Fintype.piFinset fun _ : ι => univ.image (coinE w) | P v} / (2 ^ w) ^ Fintype.card ι) := by
  rw [law_bits place inj inside fun v => P fun i => coinE w fun b => v (i, b), Fintype.card_prod, Fintype.card_fin, mul_comm, pow_mul]
  congr 3
  refine card_bij (fun v _ i => coinE w fun b => v (i, b)) (fun v h => by simpa using h) (fun v _ v' _ e => funext fun q => congrFun (coinE_inj hw (congrFun e q.1)) q.2) fun u h => ?_
  simp only [mem_filter, Fintype.mem_piFinset, mem_image, mem_univ, true_and] at h
  choose v hv using h.1
  obtain rfl : (fun i => coinE w (v i)) = u := funext hv
  exact ⟨fun q => v q.1 q.2, by simpa using h.2, rfl⟩

/-- Bit b of coin i of the leaf j. -/
def spot (made : List (ℕ × ℕ × Made)) (j i b : ℕ) : ℕ × ℕ := match made.lookup (j / 8) with
  | some (l, .ext _) => (l, 256 * i + b) | some (l, _) => (l, lane b i) | none => (0, 0)
variable {made : List (ℕ × ℕ × Made)} {σ : Raw → Leaves (ZMod p)} (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
  (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0))
include hσ fit
theorem coin_spot {j i w : ℕ} (hi : i < (coinRoom made j).1) (hw : w = (coinRoom made j).2) : w ≤ 64 * (extTop + 1) ∧ j % 8 = (if w = coinBits then 2 else 3) ∧
    (∀ raw, view (σ raw) j [i] = coinE w fun b => (raw (spot made j i b).1 ((spot made j i b).2 / 256)).testBit ((spot made j i b).2 % 256)) ∧
    ∃ q, made.lookup (j / 8) = some q ∧ ∀ b < w, (spot made j i b).1 = q.1 ∧ (spot made j i b).2 < 256 * counts.getD q.1 0 ∧
      ∀ i', ∀ b' < w, (spot made j i b).2 = (spot made j i' b').2 → i = i' ∧ b = b' := by
  have := ext_top; have : coinBits = 64 * extTop + 63 := rfl
  unfold coinRoom at hi hw
  split at hi <;> (try split at hi) <;> (try exact absurd hi (Nat.not_lt_zero _))
  all_goals
    rename_i l n h v
    simp only [h, v, if_true] at hw; subst hw
    have f := of_decide_eq_true (fit _ _ h)
    refine ⟨by omega, v, fun raw => ?_, _, h, fun b hb => ?_⟩ <;> simp only [spot, h]
  · unfold view; simp only [v, hσ raw _ _ h]; exact ext_val gen hi _
  · exact ⟨trivial, by dsimp only at f hi; omega, fun _ _ _ _ => by omega⟩
  · unfold view; simp only [v, hσ raw _ _ h]; exact column_val gen hi _
  · unfold lane; exact ⟨trivial, by dsimp only at f hi; omega, fun _ _ _ _ => by omega⟩
/-- One coin falls into a set. -/
theorem coin_in {j w : ℕ} (h : coinRoom made j = (1, w)) (S : Finset E) {d : ℕ} (few : #S ≤ d) : Pr counts (fun raw => view (σ raw) j [0] ∈ S) ≤ up (d / 2 ^ w) := by
  classical
  obtain ⟨hw, -, val, q, -, at'⟩ := coin_spot gen hσ fit (i := 0) (j := j) (w := w) (by simp [h]) (by simp [h])
  simp only [val]
  refine (law_coins (ι := Unit) hw (fun q => spot made j 0 q.2) (fun a b e => Prod.ext rfl (Fin.ext ((at' _ a.2.2).2.2 _ _ b.2.2 (congrArg Prod.snd e)).2))
    (fun a => (at' _ a.2.2).1 ▸ (at' _ a.2.2).2.1) fun v => v () ∈ S).trans_le (up_mono ?_)
  rw [Fintype.card_unit, pow_one]
  gcongr
  exact (card_le_card_of_injOn (fun v : Unit → E => v ()) (fun v h => by simp only [coe_filter, Set.mem_ofPred_eq] at h; exact h.2) fun _ _ _ _ e => funext fun _ => e).trans few
/-- A false claim over E stays false. -/
theorem settle_catch {now w : ℕ} {c : Claim} {τ : Leaves E} (no : ¬ c.On τ now) (hw : w ≤ 64 * (extTop + 1)) (fits : Luck.fits made w (.settle now c))
    (apart : ∀ k ∈ names c.terms, ∀ k' ∈ names c.terms, k.1 = now → k'.1 = now → ∀ q ∈ made.lookup (k.2 / 8), ∀ q' ∈ made.lookup (k'.2 / 8), q.1 = q'.1 → k.2 / 8 = k'.2 / 8)
    (old : ∀ raw, ∀ i ∈ ids c.terms ++ ((names c.terms).filter (·.1 < now)).map (·.2), view (σ raw) i = τ i) :
    Pr counts (fun raw => c.On (view (σ raw)) (now + 1)) ≤ up (c.deg now / 2 ^ w) := by
  classical
  have fits := of_decide_eq_true fits
  simp only [Claim.On, Claim.Holds, not_forall] at no
  obtain ⟨e, he, r, hr, hne⟩ := no
  let room (j : ℕ) := if (now, j) ∈ names c.terms then (coinRoom made j).1 else 0
  let S : Finset (ℕ × ℕ) := (names c.terms).toFinset.biUnion fun k => {k.2} ×ˢ range (room k.2)
  have named {j i} (h : i < room j) : (now, j) ∈ names c.terms ∧ i < (coinRoom made j).1 := by
    dsimp only [room] at h; split at h; exacts [⟨‹_›, h⟩, absurd h (Nat.not_lt_zero _)]
  have mem {j i} : (j, i) ∈ S ↔ i < room j := ⟨fun h => by simp [S] at h; exact h.2, fun h => mem_biUnion.2 ⟨_, List.mem_toFinset.2 (named h).1, by simpa using h⟩⟩
  let at' (n : Fin #S) := (S.equivFin.symm n).1
  have key (n) := coin_spot gen hσ fit (named (mem.1 (S.equivFin.symm n).2)).2 (w := w) (by
    obtain ⟨t, a, f, b, d⟩ := mem_names.1 (named (mem.1 (S.equivFin.symm n).2)).1; exact (fits t a f b _ d rfl).2)
  let R (x : Fin #S → E) : Coins E := fun k i => if h : k.1 = now ∧ (k.2, i) ∈ S then x (S.equivFin ⟨_, h.2⟩) else r k i
  obtain ⟨P, hP, hv⟩ := deg_cube (σ := τ) (e := e) (c.le_deg now) c.pending R fun k i => by
    by_cases h : k.1 = now ∧ (k.2, i) ∈ S
    · simp only [R, dif_pos h, if_pos h.1]; exact .var _
    · simp only [R, dif_neg h]; exact .const _
  have ne : P ≠ 0 := by
    rintro rfl
    refine hne (Eq.trans (congrArg _ (funext fun k => funext fun i => ?_)) ((hv fun n => r (now, (at' n).1) (at' n).2).trans (map_zero _)))
    simp only [R, at']
    split_ifs with h
    · simp [← h.1]
    · rfl
  refine (Pr_mono fun raw H => ?_).trans ((law_coins hw (fun q : Fin #S × Fin w => spot made (at' q.1).1 (at' q.1).2 q.2) (fun a b g => ?_)
    (fun a => let ⟨_, _, _, _, _, h⟩ := key a.1; (h _ a.2.2).1 ▸ (h _ a.2.2).2.1) fun v => MvPolynomial.eval v P = 0).trans_le (up_mono ?_))
  · rw [← hv, ← funext fun n => (key n).2.2.1 raw]
    have H := Claim.holds_coins (now' := now + 1) (ρ' := drawAt r now fun j i => view (σ raw) j [i]) (fun k a b => ⟨b, by
      unfold drawAt; split; · rfl
      have : k.1 < now := by omega
      rw [hr k this]; unfold coinsAt; rw [old raw _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true this⟩)))]⟩)
      ((c.holds_congr fun i a => old raw i (List.mem_append_left _ a)).1 H) e he _ (.refl _ _)
    refine (covered_congr (now := now) room (fun t a f b k d g => ?_) he fun k i hi => ?_).trans H
    · subst g; dsimp only [room]; rw [if_pos (mem_names.2 ⟨t, a, f, b, d⟩)]; exact (fits t a f b k d rfl).1
    · by_cases hk : k.1 = now
      · simp [R, drawAt, hk, mem.2 (hi hk)]
      · simp [R, drawAt, hk]
  · obtain ⟨-, v, -, q, l, h⟩ := key a.1
    obtain ⟨-, v', -, q', l', h'⟩ := key b.1
    have := apart _ (named (mem.1 (S.equivFin.symm a.1).2)).1 _ (named (mem.1 (S.equivFin.symm b.1).2)).1 rfl rfl q l q' l'
      ((h _ a.2.2).1.symm.trans ((congrArg Prod.fst g).trans (h' _ b.2.2).1))
    have j : (at' a.1).1 = (at' b.1).1 := (Nat.div_add_mod _ 8).symm.trans ((congrArg₂ (8 * · + ·) this (v.trans v'.symm)).trans (Nat.div_add_mod _ 8))
    have := (h _ a.2.2).2.2 (at' b.1).2 _ b.2.2 ((congrArg Prod.snd g).trans (congrArg (fun u => (spot made u _ _).2) j.symm))
    exact Prod.ext (S.equivFin.symm.injective (Subtype.ext (Prod.ext j this.1))) (Fin.ext this.2)
  · have := MvPolynomial.schwartz_zippel_totalDegree ne (univ.image (coinE w))
    rw [card_image_of_injective _ (coinE_inj hw), card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    rw [Fintype.card_fin]
    push_cast at this
    refine le_trans ?_ (this.trans (by gcongr))
    convert le_rfl
end KL.Bin
