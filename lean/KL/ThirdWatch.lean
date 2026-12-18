-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdWatch.lean: what the draws make, and that what they are to make true fails with at most its error. -/
import KL.ThirdLaw
import KL.NetLaw
import KL.FoldLaw
import KL.ExactLaw
import KL.ThirdKit
set_option linter.unusedSectionVars false
namespace KL
open Finset Function Bin RulesKit
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem halves_val (x j : ℕ) : ((x / 2 ^ (64 * j) % 2 ^ 64 : ℕ) : ZMod p).val = x / 2 ^ (64 * j) % 2 ^ 64 := by
  have := Big.low (p := p); have := Nat.mod_lt (x / 2 ^ (64 * j)) (show 0 < 2 ^ 64 by positivity)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
theorem third_val {n i : ℕ} (h : i < n) (s : ℕ → ℕ) : pairOf ((Made.third n).val gen s) [i] = .ofNat (coinG (s i)) := by
  have := (coinG_range (s i)).2
  simp only [pairOf, Made.val, Made.shape, List.cons_append, List.nil_append]
  rw [clip_inside (.cons (by omega) (.cons (by omega) .nil)), clip_inside (.cons (by omega) (.cons le_rfl .nil)), halves_val, halves_val, Gf.ofWords]
  exact congrArg _ (by simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]; omega)
theorem expo_val {σ : Leaves (ZMod p)} {t n i : ℕ} (h : i < n) {s : ℕ → ℕ} (e : σ t = (Made.expo n).val gen s) : viewL σ (8 * t + 1) [i] = expoOf (s i) := by
  have := (expoOf_range (s i)).2
  have one (x j : ℕ) : ((x / 2 ^ (64 * j) % 2 ^ 64 : ℕ) : ZMod p).valMinAbs = (x / 2 ^ (64 * j) % 2 ^ 64 : ℕ) := by
    have := Nat.mod_lt (x / 2 ^ (64 * j)) (show 0 < 2 ^ 64 by positivity)
    rw [← Int.cast_natCast, least_cast (by omega) (by omega)]
  rw [viewL_halves, e]
  simp only [Made.val, Made.shape, List.cons_append, List.nil_append]
  rw [clip_inside (.cons (by omega) (.cons (by omega) .nil)), clip_inside (.cons (by omega) (.cons le_rfl .nil)), one, one, Int.cast_natCast, Int.cast_natCast, show (2 : ZMod ell) ^ 64 = (2 ^ 64 : ℕ) from (Nat.cast_pow 2 64).symm, ← Nat.cast_mul, ← Nat.cast_add]
  exact congrArg _ (by simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]; unfold ell at this; omega)
theorem third_unit {n i : ℕ} (h : i < n) (s : ℕ → ℕ) : pairOf ((Made.third n).val gen s) [i] ≠ 0 ∧ pairOf ((Made.third n).val gen s) [i] ≠ 1 := third_val gen h s ▸ coinG_unit _
theorem expo_within (n x) : withinF ((Made.expo n).val gen x) [n - 1, 1] 0 (2 ^ 64 - 1) := fun l hl =>
  ⟨(expoOf (x (l.headD 0)) / 2 ^ (64 * l.getD 1 0) % 2 ^ 64 : ℕ), by positivity, by omega, (clip_inside hl _).trans (Int.cast_natCast _).symm⟩
theorem wires_val {R q count s : ℕ} (h : (Made.wires R q).fits count) (hs : s < R * (q - 1)) (x) (i) : (Made.wires R q).val gen x [s, i] = if i = wireOf q x s then 1 else 0 :=
  hot_val hs (Nat.mod_lt _ (by have := (of_decide_eq_true h).2.2.1; omega)) _ _ rfl
theorem wires_oneHot {R q count : ℕ} (h : (Made.wires R q).fits count) (x) : oneHotF ((Made.wires R q).val gen x) (R * (q - 1)) q :=
  fun _ hs => ⟨_, Nat.mod_lt _ (by have := (of_decide_eq_true h).2.2.1; omega), wires_val gen h hs x⟩
theorem wires_wired {R q count : ℕ} (h : (Made.wires R q).fits count) (x) : let M := (Made.wires R q).val gen x
    ∀ r < R, ∀ b, ∀ j < q - 1, ∀ j' < q - 1, M [r * (q - 1) + j, b] * M [r * (q - 1) + j', b] = if j = j' then M [r * (q - 1) + j, b] else 0 := by
  intro M r hr b j hj j' hj'
  have inside {j} (hj : j < q - 1) : r * (q - 1) + j < R * (q - 1) := by have := Nat.mul_le_mul_right (q - 1) (Nat.succ_le_of_lt hr); rw [Nat.succ_mul] at this; omega
  have at' {j} (hj : j < q - 1) : wireOf q x (r * (q - 1) + j) = (j + x r % q) % q := by
    rw [wireOf, Nat.mul_add_mod_of_lt hj, add_comm (r * _), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  simp only [M, wires_val gen h (inside hj), wires_val gen h (inside hj'), at' hj, at' hj']
  by_cases e : j = j'
  · subst e; split_ifs <;> simp_all
  · rw [if_neg e]
    split_ifs with a c <;> simp
    exact e (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ (a.symm.trans c)) (by omega) (by omega))
/-- A net over any ring, whose leaves read the wires and the bits. -/
theorem net_ring {F : Type} [CommRing F] {τ : Raw → Leaves F} {τ₀ : Leaves F} {M P rows l l' : ℕ} {tr b i x : Var} {ts : List Term} (few : counts.sum ≤ 2 ^ 60) (ne : l ≠ l')
    (fit : (Made.wires ((tr.top + 1) * rows) (b.top + 1)).fits (counts.getD l 0)) (fit' : (Made.bits [b.top, tr.top, i.top]).fits (counts.getD l' 0)) (prime : (b.top + 1).Prime)
    (hM : ∀ raw, ∀ s < (tr.top + 1) * rows * b.top, ∀ k, τ raw M [s, k] = if k = wireOf (b.top + 1) (raw l) s then 1 else 0)
    (hP : ∀ raw u, In u [b.top, tr.top, i.top] → τ raw P u = if (raw l' (flat [b.top, tr.top, i.top] u / 256)).testBit (flat [b.top, tr.top, i.top] u % 256) then 1 else 0)
    (old : ∀ raw, ∀ j ∈ ids ts, τ raw j = τ₀ j) (low : x.top < rows * b.top) (nd : [x, tr, b, i].Nodup) (free : ∀ t ∈ ts, x ∉ t.bound ∧ ∀ v ∈ [tr, b, i], v ∉ t.bound ∧ v ∉ t.vars)
    (no : ¬ ∀ e, Ok e → ∀ r, sumT τ₀ e ts r = 0) : Pr counts (fun raw => ∀ e, Ok e → ∀ r,
      sumT (τ raw) e (ts.map (Term.inside ⟨1, [x, b], [(.leaf M, [⟨0, [(rows * b.top, tr), (1, x)]⟩, var b]), leaf P [b, tr, i]]⟩)) r = 0) ≤ up (errNet (b.top + 1) (i.top + 1) (tr.top + 1)) := by
  simp only [not_forall] at no
  obtain ⟨e, he, r, no⟩ := no
  obtain ⟨-, room, two, top⟩ := of_decide_eq_true fit
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
  obtain ⟨⟨xt, xb, xi, -⟩, ⟨tb, ti, -⟩, ⟨bi, -⟩, -⟩ := nd
  have rows_eq : netRows (rows * b.top) (b.top + 1) = rows := by
    rw [netRows, Nat.add_sub_cancel, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have pos : 0 < rows := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt low)
  have many : counts.getD l 0 ≤ counts.sum := by
    rw [List.getD_eq_getElem?_getD]; cases u : counts[l]? ; exacts [Nat.zero_le _, List.le_sum_of_mem (List.mem_of_getElem? u)]
  refine (Pr_mono fun raw h t ht k hk => ?_).trans (net_catch (n := rows * b.top) (v := fun j => if j ≤ x.top then sumT τ₀ (update e x j) ts r else 0) (i₀ := e x) ne prime top
    ((Nat.le_mul_of_pos_right _ pos).trans (room.trans (many.trans few))) (rows_eq.symm ▸ room) (of_decide_eq_true fit') ((he x).trans_lt low) (by rwa [if_pos (he x), update_eq_self]))
  have := h _ ((he.update (v := tr) (Nat.le_of_lt_succ ht)).update (v := i) (Nat.le_of_lt_succ hk)) r
  rw [sumT_inside _ _ fun u hu v hv => by
    simp [Term.vars, varsOf, leaf, Aff.vars, var] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    exacts [((free u hu).2 _ (by simp)).1, (free u hu).1, ((free u hu).2 _ (by simp)).1, ((free u hu).2 _ (by simp)).1, ((free u hu).2 _ (by simp)).1], Int.cast_one, one_mul] at this
  refine Eq.trans ?_ this
  rw [sumOver, ← sum_subset (range_subset_range.2 (Nat.succ_le_of_lt low)) fun j _ out => by simp only [if_neg (by simpa using out : ¬ j ≤ x.top), ite_self]]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range_succ_iff.1 hj
  have line : rows * b.top * t + j < (tr.top + 1) * rows * b.top := by have := Nat.mul_le_mul_left (rows * b.top) (Nat.succ_le_of_lt ht); rw [Nat.mul_succ] at this; nlinarith
  have wire : wireOf (b.top + 1) (raw l) (rows * b.top * t + j) = bucketOf (rows * b.top) (b.top + 1) (raw l) t j := by
    rw [wireOf, bucketOf, rows_eq, Nat.add_sub_cancel, show rows * b.top * t + j = j + t * rows * b.top by ring, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), add_comm (j / _)]
  have inside := bucketOf_lt b.top.succ_pos (rows * b.top) (raw l) t j
  have same (c) : sumT (τ raw) (update (update (update (update e tr t) i k) x j) b c) ts r = sumT τ₀ (update e x j) ts r :=
    sumT_congr _ (old raw) (fun _ _ => rfl) fun u hu v hv => by
      have hv := (List.mem_filter.1 hv).1
      have ne (y) (m : y ∈ [tr, b, i]) : v ≠ y := fun c => ((free u hu).2 y m).2 (c ▸ hv)
      rw [update_of_ne (ne b (by simp)), update_apply, update_apply e, update_of_ne (ne i (by simp)), update_of_ne (ne tr (by simp))]
  simp only [sumOver, same, prodF_cons, prodF_nil, Head.val_leaf, val_leaf, List.map_cons, List.map_nil, Aff.val, var, List.sum_cons, List.sum_nil, update_self, update_of_ne tb, update_of_ne (Ne.symm xt), update_of_ne ti,
    update_of_ne xb, update_of_ne (Ne.symm bi), update_of_ne (Ne.symm xi), zero_add, add_zero, one_mul, mul_one, hM raw _ line, wire, if_pos hj, ite_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_range.2 inside), hP raw _ (.cons (Nat.le_of_lt_succ inside) (.cons (Nat.le_of_lt_succ ht) (.cons (Nat.le_of_lt_succ hk) .nil)))]
  simp only [Nat.add_sub_cancel, ite_mul, one_mul, zero_mul]
variable {made : List (ℕ × ℕ × Made)} {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)} (few : counts.sum ≤ 2 ^ 60) (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
  (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) {qs : List (ℕ × Made)} {w : ℕ}
include few hσ fit
theorem third_bound {log now c} (old : ∀ raw, ∀ i ∈ (Luck.third log now c).old, σ raw i = σ₀ i) (labels : (Luck.third log now c).new.mapM (made.lookup ·) = some qs) (apart : (qs.map (·.1)).Nodup)
    (fits : (Luck.third log now c).fits made w) : Pr counts (fun raw => ¬ (Luck.third log now c).Says (σ raw)) ≤ up ((Luck.third log now c).err p w) := by
  have key {n} {at' : Fin n → ℕ × ℕ} (inj : Injective at') (inside : ∀ a, (now, (at' a).1) ∈ names c.terms ∧ (at' a).2 < thirdRoom made log (at' a).1) :
      ∃ l m : Fin n → ℕ, (Injective fun a => (l a, (at' a).2)) ∧ ∀ a, made.lookup ((at' a).1 / 8) = some (l a, if log then .expo (m a) else .third (m a)) ∧ (at' a).1 % 8 = (if log then 1 else 2) ∧
        (at' a).2 < m a ∧ (at' a).2 < counts.getD (l a) 0 := by
    have each a : ∃ l m, made.lookup ((at' a).1 / 8) = some (l, if log then .expo m else .third m) ∧ (at' a).1 % 8 = (if log then 1 else 2) ∧ (at' a).2 < m ∧ (at' a).2 < counts.getD l 0 := by
      have := (inside a).2
      unfold thirdRoom at this; split at this <;> (try split at this) <;> (try exact absurd this (Nat.not_lt_zero _))
      all_goals rename_i found h; obtain ⟨rfl, h⟩ := h; exact ⟨_, _, found, h, this, this.trans_le (of_decide_eq_true (fit _ _ found)).2⟩
    choose l m all using each
    have mem a : (at' a).1 / 8 ∈ (Luck.third log now c).new := List.mem_map_of_mem (List.mem_dedup.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(inside a).1, decide_eq_true rfl⟩, rfl⟩))
    refine ⟨l, m, fun a b g => inj (Prod.ext ?_ (congrArg Prod.snd g :)), all⟩
    have := labels_apart labels apart (mem a) (mem b) (all a).1 (all b).1 (congrArg Prod.fst g :)
    have := (all a).2.1; have := (all b).2.1; omega
  refine (Pr_mono (E' := fun raw => c.Third (σ raw) log (now + 1) ∧ ¬ c.Third σ₀ log now) fun raw h => ?_).trans (Pr_unless fun no => ?_)
  · simp only [Luck.Says, Classical.not_imp] at h
    exact ⟨h.1, fun g => h.2 ((Claim.third_congr (old raw)).2 g)⟩
  cases log
  · refine settle_core no (thirdRoom made false) (of_decide_eq_true fits) (fun raw => viewG_congr (old raw)) fun k at' inj inside P ne deg => ?_
    obtain ⟨l, m, one, all⟩ := key inj inside
    refine (Pr_mono fun raw h => ?_).trans (law_fair_deg (fun a => (l a, (at' a).2)) one (fun a => (all a).2.2.2) few (fun _ => fair_coin) card_unitsG ne deg)
    refine Eq.trans (congrArg (MvPolynomial.eval · P) (funext fun a => ?_)) h
    rw [show (at' a).1 = 8 * ((at' a).1 / 8) + 2 by have : _ = 2 := (all a).2.1; omega, viewG_pair, hσ raw _ _ (all a).1]
    exact (third_val gen (all a).2.2.1 _).symm
  · refine settle_core no (thirdRoom made true) (of_decide_eq_true fits) (fun raw => viewL_congr (old raw)) fun k at' inj inside P ne deg => ?_
    obtain ⟨l, m, one, all⟩ := key inj inside
    refine (Pr_mono fun raw h => ?_).trans (law_fair_deg (fun a => (l a, (at' a).2)) one (fun a => (all a).2.2.2) few (fun _ => fair_expo) card_unitsZ ne deg)
    refine Eq.trans (congrArg (MvPolynomial.eval · P) (funext fun a => ?_)) h
    rw [show (at' a).1 = 8 * ((at' a).1 / 8) + 1 by have : _ = 1 := (all a).2.1; omega]
    exact (expo_val gen (all a).2.2.1 (hσ raw _ _ (all a).1)).symm
theorem round_bound {C B t c x lam} (old : ∀ raw, ∀ i ∈ (Luck.round C B t c x lam).old, σ raw i = σ₀ i)
    (fits : (Luck.round C B t c x lam).fits made w) : Pr counts (fun raw => ¬ (Luck.round C B t c x lam).Says (σ raw)) ≤ up ((Luck.round C B t c x lam).err p w) := by
  obtain ⟨room, -, -⟩ := of_decide_eq_true fits
  obtain ⟨l, n, found, room⟩ : ∃ l n, made.lookup t = some (l, .expo n) ∧ min c.top 1 < n := by
    unfold thirdRoom at room; rw [(view_at t (show 1 < 8 by decide)).1] at room
    split at room <;> (try split at room) <;> (try exact absurd room (Nat.not_lt_zero _))
    exacts [absurd (And.left ‹true = false ∧ _›) (by decide), ⟨_, _, ‹_›, room⟩]
  let a := bodyVal (viewL σ₀) 0 [c, x] [] lam
  refine (Pr_mono fun raw => mt fun h said => ?_).trans (round_catch l c.top (x.top + 1) (room.trans_le (of_decide_eq_true (fit _ _ found)).2) few
    fun j i => if i = 0 then if j = 0 then pairOf (σ₀ C) [] else 0 else pairOf (σ₀ B) [j, i - 1] * Gf.exp (a [j, i - 1]))
  have e : bodyVal (viewL (σ raw)) 0 [c, x] [] lam = a := congrArg (clip _) (funext fun _ => sumT_congr _ (viewL_congr fun i m => old raw i (.tail _ (.tail _ m))) (fun _ _ => rfl) fun _ _ _ _ => rfl)
  rw [old raw C (.head _), old raw B (.tail _ (.head _)), e, expo_val gen (Nat.zero_lt_of_lt room) (hσ raw _ _ found)] at said
  rw [old raw C (.head _), old raw B (.tail _ (.head _))]
  replace h := h (Eq.trans ?_ said)
  · exact ⟨by simpa using h 0 (Nat.zero_le _) 0 (Nat.zero_le _), fun j hj i hi => by simpa [Gf.exp_ne] using h j hj (i + 1) (by omega)⟩
  simp only [sum_range_succ' _ (x.top + 1), sum_add_distrib, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, pow_zero, one_mul, ite_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_range.2 (Nat.succ_pos _)), pow_zero, mul_one, add_comm]
  refine congrArg _ (sum_congr rfl fun j hj => sum_congr rfl fun i _ => ?_)
  have : Gf.exp (viewL (σ raw) (8 * t + 1) [1] * j) = Gf.exp (expoOf (raw l (min c.top 1))) ^ j := by
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · simp [Gf.exp_zero]
    · have := mem_range.1 hj
      rw [show min c.top 1 = 1 by omega] at room ⊢
      rw [expo_val gen room (hσ raw _ _ found), mul_comm, Gf.exp_mul]
  rw [Gf.exp_add, Gf.exp_add, this, mul_comm (expoOf _ : ZMod ell), ← Nat.cast_succ, Gf.exp_mul, Nat.succ_eq_add_one]; ring
theorem net_bound {M P rows tr b i all} (old : ∀ raw, ∀ j ∈ (Luck.net M P rows tr b i all).old, σ raw j = σ₀ j) (labels : (Luck.net M P rows tr b i all).new.mapM (made.lookup ·) = some qs) (apart : (qs.map (·.1)).Nodup)
    (fits : (Luck.net M P rows tr b i all).fits made w) : Pr counts (fun raw => ¬ (Luck.net M P rows tr b i all).Says (σ raw)) ≤ up ((Luck.net M P rows tr b i all).err p w) := by
  obtain ⟨a, a', prime, each⟩ := of_decide_eq_true fits
  obtain ⟨⟨l, m⟩, a, e⟩ := (Option.any_eq_true _ _).1 a
  obtain rfl : m = _ := of_decide_eq_true e
  obtain ⟨⟨l', m⟩, a', e'⟩ := (Option.any_eq_true _ _).1 a'
  obtain rfl : m = _ := of_decide_eq_true e'
  have ne : l ≠ l' := fun c => by
    have := labels_apart labels apart (.head _) (.tail _ (.head _)) a a' c
    subst this; cases a.symm.trans a'
  have old raw x (m : x ∈ all) := List.forall_mem_flatMap.1 (old raw) x m
  refine (Pr_mono (E' := fun raw => (∀ x ∈ all, (x.sums M P (rows * b.top) tr b i).Ring (σ raw) x.1) ∧ ¬ ∀ x ∈ all, Claim.Ring σ₀ x.1 ⟨[], x.2.2⟩) fun raw h => ?_).trans (Pr_unless fun no => ?_)
  · simp only [Luck.Says, Classical.not_imp] at h
    exact ⟨h.1, fun g => h.2 fun x m => (Claim.ring_congr (old raw x m)).2 (g x m)⟩
  simp only [not_forall] at no
  obtain ⟨⟨ring, x, ts⟩, m, no⟩ := no
  obtain ⟨low, nd, free⟩ := each _ m
  have hM raw s (hs : s < (tr.top + 1) * rows * b.top) k := (congrFun (hσ raw _ _ a) [s, k]).trans (wires_val gen (fit _ _ a) hs _ k)
  have hP raw u (hu : In u [b.top, tr.top, i.top]) : σ raw P u = if (raw l' (flat [b.top, tr.top, i.top] u / 256)).testBit (flat [b.top, tr.top, i.top] u % 256) then 1 else 0 := (congrFun (hσ raw _ _ a') u).trans (clip_inside hu _)
  replace old raw := old raw _ m
  rcases ring with _ | _ | _
  · exact (Pr_mono fun raw h e he r => h _ m e he r nofun).trans (net_ring (M := 1 * M) (P := 1 * P) few ne (fit _ _ a) (fit _ _ a') prime (by rwa [one_mul]) (by rwa [one_mul]) old low nd free fun g => no fun e he r _ => g e he r)
  · exact (Pr_mono fun raw h => on_zero.1 (h _ m)).trans (net_ring (τ := fun raw => viewG (σ raw)) (M := 8 * M) (P := 8 * P) few ne (fit _ _ a) (fit _ _ a') prime
      (fun raw s hs k => by rw [viewG_int, hM raw s hs]; split_ifs <;> simp [least_one]) (fun raw u hu => by rw [viewG_int, hP raw u hu]; split_ifs <;> simp [least_one])
      (fun raw => viewG_congr (old raw)) low nd free fun g => no (on_zero.2 g))
  · exact (Pr_mono fun raw h => on_zero.1 (h _ m)).trans (net_ring (τ := fun raw => viewL (σ raw)) (M := 8 * M) (P := 8 * P) few ne (fit _ _ a) (fit _ _ a') prime
      (fun raw s hs k => by rw [viewL_int, hM raw s hs]; split_ifs <;> simp [least_one]) (fun raw u hu => by rw [viewL_int, hP raw u hu]; split_ifs <;> simp [least_one])
      (fun raw => viewL_congr (old raw)) low nd free fun g => no (on_zero.2 g))
theorem foldOutside_bound {O} (old : ∀ raw, ∀ i ∈ (Luck.foldOutside O).old, σ raw i = σ₀ i)
    (fits : (Luck.foldOutside O).fits made w) : Pr counts (fun raw => ¬ (Luck.foldOutside O).Says (σ raw)) ≤ up ((Luck.foldOutside O).err p w) := by
  obtain ⟨ok, room⟩ := of_decide_eq_true fits
  obtain ⟨l, found⟩ : ∃ l, made.lookup O.z = some (l, .ext (foldTop + 1)) := by
    unfold coinRoom at room; rw [(view_at O.z (show 2 < 8 by decide)).1, (view_at O.z (show 2 < 8 by decide)).2] at room
    split at room <;> simp_all
  simp only [Luck.Says, old _ O.f (.head _), hσ _ _ _ found]
  exact Fold.outside_catch gen ok _ l (fit _ _ found)
theorem foldCells_bound {all} (old : ∀ raw, ∀ i ∈ (Luck.foldCells all).old, σ raw i = σ₀ i)
    (fits : (Luck.foldCells all).fits made w) : Pr counts (fun raw => ¬ (Luck.foldCells all).Says (σ raw)) ≤ up ((Luck.foldCells all).err p w) := by
  have old raw s (m : s ∈ all) := List.forall_mem_cons.1 (List.forall_mem_flatMap.1 (old raw) s m)
  have tree raw s (m : s ∈ all) (k : ℕ) u (a : u ∈ s.trees[k]?) : σ raw u.1 = σ₀ u.1 := (old raw s m).2 _ (List.mem_map_of_mem (List.mem_of_getElem? a))
  have row raw s (m : s ∈ all) : s.row (σ raw) = s.row σ₀ := by unfold Shelf.row; rw [(old raw s m).1]
  by_cases no : ∀ s ∈ all, ∀ k, ∀ u ∈ s.trees[k]?, s.row σ₀ k ∈ Fold.lst s.code (leafWords (σ₀ u.1))
  · exact (Pr_mono fun raw h => h fun _ s m k u a => by rw [tree raw s m k u a, row raw s m]; exact no s m k u a).trans (Pr_false.trans_le zero_le)
  simp only [not_forall] at no
  obtain ⟨s, m, k, u, a, off⟩ := no
  obtain ⟨found, le⟩ := of_decide_eq_true fits s m
  obtain ⟨⟨l, y⟩, found, e⟩ := (Option.any_eq_true _ _).1 found
  obtain rfl : y = _ := of_decide_eq_true e
  refine le_trans (Pr_mono fun raw h => ?_) ((Fold.leaves_catch [()] (fun _ => s.code) (fun _ => leafWords (σ₀ u.1)) (fun _ => s.row σ₀ k) (fit _ _ found) few (fun _ _ => ⟨rfl, le⟩)
    fun _ _ i hi => if_neg (not_lt.2 hi)).trans (up_mono (max_le (List.le_max_of_le (List.mem_map_of_mem m) le_rfl) zero_le)))
  refine Classical.not_imp.2 ⟨fun _ _ q hq => ?_, fun g => off (g () (.head _))⟩
  have lt := cellPlace_lt (fit _ _ found) (raw l) hq
  have := (Classical.not_imp.1 h).1 s m k u a q hq _ lt (by rw [hσ raw _ _ found]; exact (hot_val hq lt _ _ rfl).trans (if_pos rfl))
  rwa [tree raw s m k u a, row raw s m] at this
end KL
