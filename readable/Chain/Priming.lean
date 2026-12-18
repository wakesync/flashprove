-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The lead of the prime's stage. -/
import Chain.PrimeRun
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open Direct Finset Model
open scoped Classical
open Bfloat (heads)
variable [Setting] [M : Far] {T : Tiling} {y : Folds.V} {P : Tabs Direct.F → Pairs} {held : List ℕ} {x : Rest}
open Dy in
theorem modest_fold (f : Framed) (cards : cardCount = M.cards) (z : Fold.V) (P : Pairs) (layer) {keys : Place → Dya} {s} (le : 700 ≤ s)
    (small : ∀ η, InRange η → Modest s (keys η)) {old : Integers} (short : ∀ y l, |old y l| < 2 ^ 127) :
    Modest (s + 2 * (volume heads).size + 500) (z.summed P layer keys - z.number (R := Dya) (old · ·)) := by
  obtain ⟨tok, -, -, -, -, all⟩ := framed_volumes f
  have two n {s x} (h : Modest s x) : Modest (n + s) (2 ^ n * x) := .mul (by simpa using Modest.int (s := n) (m := 2 ^ n) (by simp)) h
  have num n card : Modest (4 + 498) (Direct.numberOf (fun l => (old n l : Dya)) card) := Modest.range (s := 498) fun k lt => by
    have := Modest.scaled (s := 498) (k := 133) (m := old n [card, k] * 2 ^ (72 * k)) (by
      rw [abs_mul, abs_pow, abs_two, show 498 + 133 = 127 + 72 * 7 from rfl, pow_add]; gcongr
      exacts [(short ..).le, one_le_two, by omega]) (by omega)
    simpa using this
  have w x k : P.weight x k ≤ 2 ^ 187 := by
    have : (curves[k]!).length ≤ 2 ^ 8 ∧ ∀ j : ℕ, (curves[k]!)[j]! ≤ 2 ^ 167 := by
      suffices ∀ l ∈ [] :: curves, l.length ≤ 2 ^ 8 ∧ ∀ j : ℕ, l[j]! ≤ 2 ^ 167 from this _ (by
        by_cases h : k < curves.length <;> simp [h, default])
      have top (n) (le : n ≤ 168) (j : ℕ) : ((List.range n).map fun j => 2 ^ (n - 1 - j))[j]! ≤ 2 ^ 167 := by
        by_cases h : j < n
        · simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map, Option.getD] using Nat.pow_le_pow_right two_pos (by omega)
        · rw [getElem!_neg _ _ (by simpa using h)]; exact zero_le
      refine List.forall_mem_cons.2 ⟨by simp, List.forall_mem_map.2 fun n m => ?_⟩
      have : n ≤ 168 := by split at m <;> simp at m <;> omega
      exact ⟨by simp; omega, top n this⟩
    exact (sum_le_card_nsmul _ _ _ fun j _ => Nat.mul_le_mul (this.2 j) ((P.low_le ..).trans curve_le)).trans
      ((Nat.mul_le_mul_right _ ((card_range _).trans_le this.1)).trans_eq (by norm_num))
  replace w x k : Modest 187 (P.weight x k : Dya) := by simpa using Modest.int (m := P.weight x k) (by exact_mod_cast w x k)
  have sizes : bands.size + g.size ≤ 20 ∧ curves.length.size ≤ 2 ∧ (bands * g).size = 18 ∧ (volume (tokens ++ heads)).size ≤ 17 + (volume heads).size := by
    refine ⟨?_, by unfold curves; split <;> decide, by rw [all]; decide, Nat.size_le.2 ?_⟩
    · unfold bands; rw [tok]; rcases f.g with e | e <;> rw [e] <;> decide
    · rw [Direct.volume_append, tok, pow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
  have c : cardCount.size = 4 := by rw [cards, f.cards]; decide
  refine (Modest.sub (s := s + 2 * (volume heads).size + 499) (.mono (.range fun _ _ => .range fun _ _ => .range fun _ _ =>
    ((Modest.lift _).mul (.lift _)).mul (.add (s := s + (volume heads).size + 222) (.mono (.range fun k _ => (Modest.lift _).mul (t := 205) ?_) (by omega))
      (.mono (.range fun _ _ => (w ..).mul (.sumOn (s := s) .zero (fun η r => ?_) le_rfl)) (by omega)))) (by omega))
    (.mono (.range fun _ _ => .add ((two 133 (num ..)).mono (by omega)) (two (133 + 512) (num ..))) (by omega))).mono (le_of_eq (add_comm ..))
  · simpa [Pairs.implicit, sizes] using Modest.range (n := bands * g) fun _ _ => w ⟨_, _, _, _⟩ k
  · split; exacts [small η r, .zero]
theorem map_fold {R S} [CommRing R] [Halved R] [CommRing S] [Halved S] (φ : R →+* S) (z : Fold.V) (P : Pairs) (layer keys words) :
    φ (z.summed P layer keys - z.number words) = z.summed P layer (φ <| keys ·) - z.number (φ <| words · ·) := by
  simp only [Fold.V.summed, Fold.V.weigh, Fold.V.number, keysAt, Dy.map_sumOn, map_numberOf, apply_ite φ, map_ofNat, map_sub, map_sum, map_add, map_mul,
    map_pow, map_intCast, map_natCast, map_zero]
variable (T y P held)
def priming.V : Lead.V := ⟨@fun q n => letI := lateAt q n; Mod.Chain.primeRun.V T y,
  largest (700 :: y.all.map (Dy.Tensor.size.V ·.1)) + 2 * (volume heads).size + 500,
  y.all.flatMap (·.2.words), held⟩
def primeDuty : Duty := ⟨y.all.mapIdx fun i z Θ old => z.2.summed (P (onlyBits Θ)) i (z.1.val Θ) - z.2.number (R := Dya) (old · ·), 0, Primed T y,
  fun x Θ u _ => ∀ k i j, u k i j = uOfRow T (P (onlyBits Θ)).low x.left.head! k i j⟩
variable {T y P held}
@[den] theorem den_priming {ω a b c a' b' c'} (h : den ω a a') (g : den ω b b') (k : den ω c c') : den ω (priming a b c) (priming.V a' b' c') := by
  cases den_eq h; cases den_eq k
  refine ⟨fun q n => letI := lateAt q n; Mod.Chain.primeRun.den _ le_rfl _ _ (Mod.den_refl ..) _ le_rfl _ _ g, den_eq (ω := ω) ?_⟩
  unfold priming priming.V; dsimp only; twin
omit M in
theorem onlyBits_exactly (named) (θ : Tabs Direct.F) : onlyBits (exactly named θ) = onlyBits θ := funext fun i => onlyBits_iff fun l e => by
    rw [exactly, if_neg (by omega)]; exact ⟨fun h => by simpa using congrArg (Dya.into Direct.F) h, fun h => by simp [h, Dya.lift]⟩
variable (h : Folded y P held)
include h
theorem Primed.at (p : Primed T y x) (θ k i j) : x.at θ k i j = uOfRow T (P (onlyBits θ)).low x.left.head! k i j ∧
    uOfRow T (P (onlyBits θ)).low x.left.head! k i j ≤ g * largest KL.Far.curve * 2 ^ 42 := by
  refine (and_iff_right_of_imp fun le => ?_).2 (cell_le p.small)
  have := room h.framed
  rw [Rest.at, p.unseen, uOfLots, if_pos (by rfl), h.lows, lowOf_lows, ← Int.cast_natCast]; exact least_word (by simp; omega)
theorem does_priming (tiles : T.Tiles) : (priming.V T y held).Does (primeDuty T y P) where
  runs q modulus n := by
    let _ := lateAt q n
    refine ⟨_, _, Mod.runs_prime h tiles, fun Θ old bits => ?_⟩
    have : Fact (1 < Mod.Setting.q) := ⟨lt_of_lt_of_le (by decide) modulus.2.1⟩
    have e : P (onlyBits (Mod.beside Θ old)) = P (onlyBits Θ) := h.pairs _ _ fun i m => onlyBits_iff fun l u => by
      rw [Mod.beside_off _ _ (by omega), Dy.tabsM]; rcases bits i m l u with v | v <;> simp [v]
    refine ⟨List.ext_getElem (by simp [primeDuty]) fun i _ _ => ?_, fun x u _ _ _ _ o k i j => by simp [e, o k]⟩
    simp only [primeDuty, List.getElem_map, List.getElem_mapIdx, Mod.foldGap, map_fold, e, funext (Mod.rule_beside _)]
    simp only [Fold.V.number, Direct.numberOf, Mod.kept_beside, map_intCast]
  size lt Θ old small short _ m := by
    obtain ⟨i, a, rfl⟩ := List.mem_mapIdx.1 m; have m := List.getElem_mem a
    have le := Dy.le_largest' (List.mem_cons_of_mem 700 (List.mem_map_of_mem (f := (Dy.Tensor.size.V ·.1)) m))
    exact modest_fold h.framed h.cards _ _ _ (Dy.le_largest' (.head _)) (fun η r => (Dy.modest_tensor small (h.keys _ m).1.terms
      (le.trans_lt (by unfold priming.V at lt; dsimp only at lt; omega)) r).mono le) short
  reads _ m Θ Θ' old old' e u := by
    obtain ⟨i, a, rfl⟩ := List.mem_mapIdx.1 m; have m := List.getElem_mem a
    have k n (v : n ∈ y.all[i].2.words) card (lt : card ∈ range cardCount) : Direct.numberOf (fun l => (old n l : Dya)) card = Direct.numberOf (R := Dya) (old' n ·) card :=
      sum_congr rfl fun j b => by simp only [u n (List.mem_flatMap.2 ⟨_, m, v⟩) _ (mem_range.1 lt) _ (mem_range.1 b)]
    beta_reduce; rw [h.pairs (onlyBits Θ) (onlyBits Θ') fun i m => onlyBits_congr (e i m), show y.all[i].1.val Θ = y.all[i].1.val Θ' from
      funext fun η => (h.keys _ m).1.val_reads fun j v => e j ((h.keys _ m).2.1 v)]
    exact congrArg _ (sum_congr rfl fun _ b => by rw [k _ (.head _) _ b, k _ (.tail _ (.head _)) _ b])
  small x p θ k z m i _ j _ := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m; have e : x.cells[k].2.2 = _ := (p.cells.get (p.cells.length_eq ▸ lt) lt).2.2
    rw [(p.at h ..).1, e, Nat.abs_cast]; exact_mod_cast (p.at h ..).2
theorem kept_priming {L : Ledger} {θ Θ} (leafy : ∀ i ∈ held, L.Leafy (θ · i)) (bits : ∀ u, L.path u → Bitwise held (Θ u)) (same : ∀ u, onlyBits (Θ u) = onlyBits (θ u))
    (right : L.Noted (y.all.flatMap (·.2.words)) fun u v => ∀ z ∈ y.all.zipIdx, z.1.2.Summed (P (onlyBits (θ u))) z.2 (z.1.1.val (Θ u)) v) :
    (primeDuty T y P).Kept (priming.V T y held) L θ Θ where
  held := leafy
  bits := bits
  gaps := right.imp fun _ => .imp_right (.imp_right fun a u p => (a u p).imp_right fun b _ m => by
    obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; beta_reduce; rw [same]; exact sub_eq_zero.2 (b (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))).symm)
  owed x p := ⟨fun u u' a b e => by
      simp only [p.unseen, h.lows]; unfold uOfLots; simp only [h.pairs (onlyBits (θ u)) (onlyBits (θ u')) fun i m => onlyBits_congr (leafy i m u u' a b e)],
    fun u _ => ⟨by simp [p.unseen, uOfLots], fun _ _ k i j => same u ▸ (p.at h ..).1⟩⟩
end Readable.Chain
