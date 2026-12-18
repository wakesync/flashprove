-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription
open Statements
namespace Check
section
variable {F G : Type} [CommRing F] [CommRing G] (ψ : F →+* G)
theorem sumOver_eq (vs : List KL.Var) (f : (KL.Var → ℕ) → F) (g : KL.Env → G) (h : ∀ e, ψ (f e) = g e) (e) :
    ψ (sumOver vs f e) = KL.sumOver vs g e := by
  induction vs generalizing e with
  | nil => exact h e
  | cons v vs ih =>
    simp only [List.map_cons, sumOver, KL.sumOver, map_sum, ih]
theorem terms_eq (σ : Arrays F) (κ : CoinTable F) (ts : List KL.Term) (e) :
    ψ (valueOfTerms σ κ ts e) = KL.sumT (fun i l => ψ (σ i l)) e ts (fun k i => ψ (κ k i)) := by
  simp only [valueOfTerms, KL.sumT, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, KL.Term.val, map_mul, map_intCast]
  refine congrArg _ (sumOver_eq ψ _ _ _ (fun e => ?_) e)
  simp only [KL.prodF, map_list_prod, List.map_map]
  refine congrArg _ (List.map_congr_left ?_)
  rintro ⟨h, ix⟩ _
  have k : ix.map (fun form => form.c + (form.ms.map fun m => m.1 * e m.2).sum) = ix.map (KL.Aff.val e) := rfl
  simp only [Function.comp_apply, k]
  generalize ix.map (KL.Aff.val e) = l
  have hd : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
  cases h <;> simp only [factorValue, KL.Head.val, hd, map_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, apply_ite ψ, map_sub, map_one, map_zero]
theorem tops_eq (vs : List KL.Var) : vs.map (·.top) = KL.tops vs := rfl
theorem defined_eq (σ : Arrays F) (κ : CoinTable F) (vs : List KL.Var) (ts l) :
    ψ (definedArray σ κ vs ts l) = KL.bodyVal (fun i l => ψ (σ i l)) (fun k i => ψ (κ k i)) vs [] ts l := by
  simp only [definedArray, KL.bodyVal, within, KL.clip, tops_eq, KL.cube]
  split_ifs
  · rw [terms_eq]; rfl
  · exact map_zero ψ
theorem defined_id (σ : Arrays F) (κ : CoinTable F) (vs : List KL.Var) (ts) :
    definedArray σ κ vs ts = KL.bodyVal σ κ vs [] ts := funext (defined_eq (RingHom.id F) σ κ vs ts)
theorem within_clip {s} {f g : List ℕ → F} (h : ∀ l, List.Forall₂ (· ≤ ·) l s → f l = g l) : within s f = KL.clip s g := by
  funext l; unfold within KL.clip; split_ifs with k; exacts [h l k, rfl]
end

theorem twos_eq (n) : KL.twos n = padicValNat 2 n := by
  by_cases h : n = 0
  · subst h; rw [KL.twos]; simp
  obtain ⟨d, odd, e⟩ := KL.twos_spec n h
  conv_rhs => rw [e]
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega)]; rfl
theorem climbs_eq (c s y) : KL.climbs c s (y % c) ↔ ∃ i < s, y ^ 2 ^ i % c = c - 1 := by
  induction s generalizing y with
  | zero => simp [KL.climbs]
  | succ s ih =>
    rw [KL.climbs, Bool.or_eq_true, ← Nat.mul_mod, ih, Nat.exists_lt_succ_left]
    have e : ∀ i, (y * y) ^ 2 ^ i = y ^ 2 ^ (i + 1) := fun i => by ring
    simp only [beq_iff_eq, pow_zero, pow_one, e]
theorem strong_eq (c b) : KL.strong c b ↔ (b ^ ((c - 1) / 2 ^ padicValNat 2 (c - 1)) % c = 1 ∨ ∃ i < padicValNat 2 (c - 1), b ^ (2 ^ i * ((c - 1) / 2 ^ padicValNat 2 (c - 1))) % c = c - 1) := by
  simp only [KL.strong, twos_eq, KL.powMod_eq, Bool.or_eq_true, climbs_eq, beq_iff_eq, ← pow_mul']
theorem from_eq (x : ℕ → ℕ) (n i) : KL.primeFrom x n (209 * i) = (((List.range' i n).find? fun i => KL.passesAt x (209 * i)).map fun i => KL.candidate (x (209 * i))).getD (2 ^ 125 + 27) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [KL.primeFrom, List.range'_succ, List.find?_cons, ← Nat.mul_succ, ih]
    cases KL.passesAt x (209 * i) <;> rfl
theorem prime_eq (x) : drawnPrime x = KL.primeOf x := by
  unfold drawnPrime KL.primeOf
  generalize 16384 = n
  refine Eq.trans ?_ (from_eq x n 0).symm
  dsimp only
  rw [List.range_eq_range']
  refine congrArg (fun p => ((List.find? p (List.range' 0 n)).map fun i => KL.candidate (x (209 * i))).getD (2 ^ 125 + 27)) (funext fun i => ?_)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, KL.passesAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, strong_eq, bne_iff_ne, KL.candidate]
theorem cells_eq (n cell x i) : cellPlace n cell x i = KL.cellPlace n cell x i := by
  have this : ∀ k, cellPlace.cellList n cell x k = KL.cellList n cell x k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [cellPlace.cellList, KL.cellList, ih]
  simp only [cellPlace, KL.cellPlace, this]
theorem flat_eq (s l) : flatIndex s l = KL.flat s l := by
  induction s generalizing l with
  | nil => cases l <;> rfl
  | cons a s ih => cases l; rfl; simp only [flatIndex, KL.flat, ih, KL.volume]
variable [KL.Big modulus]
theorem drawn_eq (gen : ℕ → (ℕ → ℕ) → List ℕ → Scalar) (x) (m : KL.Made) : drawnArray gen x m = m.val gen x := by
  cases m <;> refine within_clip fun l h => ?_
  case prime => exact congrArg _ (prime_eq x)
  case wires => exact if_congr (Eq.congr_right (Nat.add_mod_mod ..).symm) rfl rfl
  case bits => dsimp only; rw [flat_eq]
  case cells => dsimp only; rw [cells_eq]
  case ext n =>
    obtain _ | ⟨_, _ | ⟨hb, _⟩⟩ := h
    rename_i a _ b _ _
    refine congrArg Nat.cast ?_
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, KL.extWord, KL.extTop]
    interval_cases b <;> simp <;> omega
  case third n =>
    refine congrArg (fun k : ℕ => ((k / 2 ^ (64 * l.getD 1 0) % 2 ^ 64 : ℕ) : Scalar)) ?_
    unfold KL.coinG
    generalize x (l.headD 0) % 2 ^ 127 = a, x (l.headD 0) / 2 ^ 128 % 2 ^ 127 = b
    by_cases ha : 1 < a <;> by_cases hb : 1 < b <;> simp [ha, hb]
  all_goals rfl
end Check
