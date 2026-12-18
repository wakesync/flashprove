-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the two nets show of starts and ends. -/
import Chain.States
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset KL Direct
local notation "𝔽" => Direct.F
section
variable {α R : Type} [AddCommMonoid R]
/-- By the page among all. -/
def along (l : List (Lot × α)) (f : Lot × α → ℕ → R) (page : ℕ) : R :=
  (l.map fun q => if q.1.first ≤ page ∧ page < q.1.first + q.1.pages then f q (page - q.1.first) else 0).sum
theorem along_eq {f : Lot × α → ℕ → R} {q i} (lt : i < q.1.pages) : ∀ {l n}, EndToEnd n (l.map (·.1)) → q ∈ l → along l f (q.1.first + i) = f q i
  | x :: l, n, ⟨e, h⟩, m => by
    have a := List.forall_mem_map.1 h.apart.1
    rw [along, List.map_cons, List.sum_cons]; obtain rfl | m := List.mem_cons.1 m
    · rw [if_pos (by omega), List.sum_eq_zero (List.forall_mem_map.2 fun y u => if_neg (by have := a y u; dsimp only at *; omega))]; simp
    · rw [if_neg (by have := a q m; dsimp only at *; omega), zero_add]; exact along_eq lt h m
theorem EndToEnd.find {page} : ∀ {l n}, EndToEnd n l → n ≤ page → page < n + (l.map (·.pages)).sum → ∃ x ∈ l, ∃ i < x.pages, page = x.first + i
  | [], _, _, _, _ => by simp at *; omega
  | x :: l, n, ⟨e, h⟩, a, b => if c : page < n + x.pages then ⟨x, .head _, page - n, by omega, by omega⟩ else
    (h.find (by omega) (by simp at b; omega)).imp fun _ => .imp_left (.tail _)
end
theorem exp_sum {ι} (s : Finset ι) (f : ι → ZMod ell) : Gf.exp (∑ i ∈ s, f i) = ∏ i ∈ s, .exp (f i) := by
  induction s using Finset.cons_induction <;> simp [Gf.exp_add, *]
variable [M : Far] {T : Tiling} {S : Sieve} {θ : Tabs 𝔽} {P : Pairs} {L : Logs} {lot : Lot} {card unit page item p : ℕ}
theorem takes_lt (h : p ∈ S.takes item) : p < Chain.page := mem_range.1 (mem_filter.1 h).1
theorem sum_takes {f : ℕ → ℕ} {n} (h : ∀ p < Chain.page, f p ≤ n) : ∑ p ∈ S.takes item, f p ≤ 2 ^ 18 * n :=
  (sum_le_card_nsmul _ _ n fun _ m => h _ (takes_lt m)).trans (Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _)))
theorem Tiling.Ok.cell (ok : T.Ok) (m : lot ∈ T.lots) (a : card < M.cards) (b : unit < units) (c : page < lot.pages) (d : p < Chain.page) :
    (card, unit, lot.first + page, p) ∈ T.cells := by
  have := (ok.apart.1 _ m).2; simp [Tiling.cells, Tiling.pages, *]; omega
theorem Tiling.Ok.cells (ok : T.Ok) {Q : Spot → Prop} (h : ∀ x ∈ T.lots, ∀ card < M.cards, ∀ unit < units, ∀ page < x.pages, ∀ p < Chain.page,
    Q (card, unit, x.first + page, p)) : ∀ c ∈ T.cells, Q c := fun (_, _, _, _) m => by
  simp only [Tiling.cells, mem_product, mem_range] at m
  obtain ⟨x, u, i, v, rfl⟩ := ok.find (Nat.zero_le _) (m.2.2.1.trans_eq (zero_add _).symm); exact h x u _ m.1 _ m.2.1 _ v _ m.2.2.2
/-- The sums are those of n(k, cell). -/
def Sieve.Counts (S : Sieve) (T : Tiling) (θ : Tabs 𝔽) (n : ℕ → Spot → ℕ) : Prop := ∀ x ∈ T.lots, x.All fun card unit page item =>
  ∀ k < S.ks, S.number θ x card unit k page item = ∑ p ∈ S.takes item, n k (card, unit, x.first + page, p)
def Sieve.counts (S : Sieve) (T : Tiling) (n : ℕ → Spot → ℕ) : Values := S.fill T fun card unit k page item => ∑ p ∈ S.takes item, n k (card, unit, page, p)
def Tiling.fold (T : Tiling) (ks : ℕ) (w : ℕ → ℕ → ℕ → ℕ → 𝔽) (n : ℕ → Spot → 𝔽) (p : ℕ) : 𝔽 :=
  T.rows ks fun card unit k page => w card unit k page * n k (card, unit, page, p)
/-- Where W is 0, and how its logarithm differs from v. -/
def Tiling.faults (T : Tiling) (W : Spot → Gf) (v : Spot → ZMod ell) (p : ℕ) (q : ℕ × ℕ × ℕ) : ℤ × ZMod ell :=
  let c := (q.1, q.2.1, q.2.2, p); if c ∈ T.cells then (if W c = 0 then 1 else 0, (W c).log - v c) else 0
variable (ok : T.Ok) {n : ℕ → Spot → ℕ} {W : Spot → Gf} {log : ℕ → ZMod ell} {w : ℕ → ℕ → ℕ → ℕ → 𝔽}
include ok
theorem counts_fill (fine : S.Fine T) (e : θ S.id = S.counts T n) {b} (room : 2 ^ 18 * b < 2 ^ S.bits) (small : ∀ k < S.ks, ∀ c ∈ T.cells, n k c ≤ b) :
    S.Counts T θ n := fun _ m _ a _ b _ c _ d k u => (Sieve.number_fill ok fine m e u _ a _ b _ c _ d).trans
  (Nat.mod_eq_of_lt ((sum_takes fun _ z => small k u _ (ok.cell m a b c z)).trans_lt room))
theorem Sieve.Counts.sums (h : S.Counts T θ n) (bits : ∀ l, Bit (θ S.id l)) : S.Sums T θ w (T.fold S.ks w (n · ·)) := fun item lt => by
  simp only [Tiling.fold, ok.rows, ← sum_lists, Lot.rows, sum_comm (s := S.takes item), ← mul_sum, Sieve.value_eq bits]
  refine congrArg _ (List.map_congr_left fun x m => sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ u => sum_congr rfl fun _ c => ?_)
  rw [mem_range] at *; rw [h x m _ a _ b _ c _ lt _ u, Nat.cast_sum]
omit ok in
theorem Sieve.Counts.logs (h : S.Counts T θ n) (m : lot ∈ T.lots) : lot.All fun card unit page item => ∑ k ∈ range S.ks,
    S.number θ lot card unit k page item * log k = ∑ p ∈ S.takes item, ∑ k ∈ range S.ks, n k (card, unit, lot.first + page, p) * log k :=
  fun _ a _ b _ c _ d => (sum_congr rfl fun k u => by rw [h _ m _ a _ b _ c _ d k (mem_range.1 u), Nat.cast_sum, sum_mul]).trans sum_comm
theorem Sieve.Counts.powers (h : S.Counts T θ n) (e : ∀ c ∈ T.cells, W c = .exp (∑ k ∈ range S.ks, n k c * log k)) (m : lot ∈ T.lots) :
    S.Powers θ lot log (lot.of W) := fun _ a _ b _ c _ d => by
  have := h.logs (log := log) m _ a _ b _ c _ d
  dsimp only at *; rw [this, exp_sum]; exact prod_congr rfl fun _ u => e _ (ok.cell m a b c (takes_lt u))
theorem sum_faults {v} (h : ∀ x ∈ T.lots, x.All fun card unit page item =>
    ∏ p ∈ S.takes item, x.of W card unit page p = .exp (∑ p ∈ S.takes item, v (card, unit, x.first + page, p))) (lt : item < 160) :
    ∑ p ∈ S.takes item, T.faults W v p = 0 := by
  funext q; rw [Finset.sum_apply]; by_cases m : (q.1, q.2.1, q.2.2, 0) ∈ T.cells; swap
  · exact sum_eq_zero fun p _ => if_neg fun u => m (by simp only [Tiling.cells, mem_product, mem_range] at u ⊢; omega)
  refine ok.cells (Q := fun c => ∑ p ∈ S.takes item, T.faults W v p (c.1, c.2.1, c.2.2.1) = 0) (fun x m _ a _ b _ c _ _ => ?_) (q.1, q.2.1, q.2.2, 0) m
  have e := h x m _ a _ b _ c _ lt; have ne := prod_ne_zero_iff.1 (e.trans_ne (Gf.exp_ne _)); dsimp only at e
  rw [← prod_congr rfl fun p u => Gf.exp_log (ne p u), ← exp_sum] at e
  simp only [Tiling.faults]; rw [sum_congr rfl fun p u => if_pos (ok.cell m a b c (takes_lt u)), ← prod_mk_sum, sum_sub_distrib]
  exact Prod.mk_eq_zero.2 ⟨sum_eq_zero fun p u => if_neg (ne p u), sub_eq_zero.2 (Gf.exp_inj e)⟩
omit ok in
theorem of_faults {v} (h : ∀ p < Chain.page, T.faults W v p = 0) : ∀ c ∈ T.cells, W c = .exp (v c) := fun c m => by
  have := (if_pos m).symm.trans (congrFun (h c.2.2.2 (by simp [Tiling.cells] at m; tauto)) (c.1, c.2.1, c.2.2.1))
  simp only [Pi.zero_apply, Prod.mk_eq_zero, ite_eq_right_iff, one_ne_zero, sub_eq_zero] at this
  rw [← this.2, Gf.exp_log this.1]

namespace Pairs
omit ok
variable (P T S θ) (limbs t : Values)
abbrev us (k : ℕ) (c : Spot) : ℕ := P.u T c.1 c.2.1 k c.2.2.1 c.2.2.2 limbs
abbrev links (k : ℕ) (c : Spot) : 𝔽 := P.linked T c.1 c.2.1 k c.2.2.1 c.2.2.2 t
/-- What the first net is to catch. -/
def wrong (w : ℕ → ℕ → ℕ → ℕ → 𝔽) (U : ℕ → 𝔽) (p : ℕ) := (U p - T.fold 3 w (P.us T limbs · ·) p, T.faults (P.state T ⟨0, 0, 0⟩ 0) 0 p)
/-- What the bases are to catch. -/
def gap (x : Lot) (card unit page item k : ℕ) : ZMod ell :=
  S.number θ x card unit k page item - (∑ p ∈ S.takes item, P.us T limbs k (card, unit, x.first + page, p) : ℕ)
def Based (log : ℕ → ZMod ell) : Prop := (∀ x ∈ T.lots, x.All (∑ k ∈ range 3, P.gap T S θ limbs x · · · · k * log k = 0)) →
  ∀ x ∈ T.lots, x.All (∀ k < 3, P.gap T S θ limbs x · · · · k = 0)
variable {P T S θ limbs t} (cov : T.Covers) (s : Sane) (bits : ∀ l, Bit (θ S.id l))
theorem state_zero {c} : P.state T L 0 c = P.state T ⟨0, 0, 0⟩ 0 c * .exp (∑ k ∈ range 3, P.us T L.limbs k c * L.base k) := by simp [state, logAt]
include ok cov s bits
/-- **Steps 2 and 3.** -/
theorem starts_sound (size : S.ks = 3 ∧ S.bits = 96) (small : ∀ l, (L.limbs l).val < 2 ^ 42) {U} (net : S.Catches (P.wrong T L.limbs w U))
    (sums : S.Sums T θ w U) (based : P.Based T S θ L.limbs L.base) (pow : ∀ x ∈ T.lots, S.Powers θ x L.base (x.of (P.state T L 0))) :
    (∀ p < Chain.page, U p = T.fold 3 w (P.us T L.limbs · ·) p) ∧ P.Tabled := by
  have one x (m : x ∈ T.lots) : x.All fun card unit page item => ∀ p ∈ S.takes item, x.of (P.state T ⟨0, 0, 0⟩ 0) card unit page p = 1 :=
    fun _ a _ b _ c _ d p u => by
      have := prod_ne_zero_iff.1 ((pow x m _ a _ b _ c _ d).trans_ne (Gf.exp_ne _)) p u
      simpa [Lot.of, state, logAt, Gf.exp_ne] using this
  have counts : S.Counts T θ (P.us T L.limbs) := fun x m _ a _ b _ c _ d k u => by
    refine (ZMod.natCast_eq_natCast_iff ..).1 (sub_eq_zero.1 (based (fun x m _ a _ b _ c _ d => ?_) x m _ a _ b _ c _ d k (size.1 ▸ u))) |>.eq_of_lt_of_lt
      ((size.2 ▸ Sieve.number_lt).trans (by decide)) ((sum_takes fun _ _ => u_lt s small).trans_lt (by decide))
    have e := pow x m _ a _ b _ c _ d; simp only [Lot.of] at e one
    rw [prod_congr rfl fun p u => state_zero.trans ((congrArg (· * _) (one x m _ a _ b _ c _ d p u)).trans (one_mul _)), ← exp_sum, size.1] at e
    simp only [gap, sub_mul, sum_sub_distrib, ← Gf.exp_inj e, Nat.cast_sum, sum_mul]; rw [sum_comm, sub_self]
  have := net fun item lt => by
    unfold wrong; rw [← prod_mk_sum, sum_sub_distrib, sums item lt, ← size.1, counts.sums ok bits item lt, sub_self,
      sum_faults ok (fun x m _ a _ b _ c _ d => by simpa using prod_eq_one (one x m _ a _ b _ c _ d)) lt]; rfl
  refine ⟨fun p u => sub_eq_zero.1 (congrArg Prod.fst (this p u)), (tabled_iff cov).2 fun c m => ?_⟩
  simpa [state, logAt] using of_faults (fun p u => congrArg Prod.snd (this p u)) c m
omit s bits in
theorem starts_honest (size : S.ks = 3) (h : S.Counts T θ (P.us T L.limbs)) (tabled : P.Tabled) (m : lot ∈ T.lots) :
    S.Powers θ lot L.base (lot.of (P.state T L 0)) := h.powers ok (fun c u => by
  rw [state, if_pos fun r a => (tabled_iff cov).1 tabled c u r (mem_Ico.1 a).2, size]; simp [logAt]) m
omit ok cov s bits in
theorem state_end (h : L.Halved t) (c) : P.state T L rounds c = .exp (∑ k ∈ range 2, P.whole T c k t * (2 : ZMod ell) ^ (64 * k)) := by
  rw [state, if_pos (by simp), logAt_end h]
/-- **Step 6.** -/
theorem ends_sound (size : S.ks = 2 ∧ S.bits = 120) (h : L.Halved t) (tame : P.Tame) (net : S.Catches (T.faults W (P.logAt T L rounds)))
    (sums : ∀ x ∈ T.lots, x.All fun card unit page item => ∀ k < 2, S.value θ x card unit k page item =
      ∑ p ∈ S.takes item, P.e T card unit k (x.first + page) p t) (pow : ∀ x ∈ T.lots, S.Powers θ x (fun k => 2 ^ (64 * k)) (x.of W)) :
    ∀ c ∈ T.cells, W c = P.state T L rounds c := by
  have counts : S.Counts T θ fun k c => P.whole T c k t := fun x m _ a _ b _ c _ d k u => by
    rw [size.1] at u
    refine (ZMod.natCast_eq_natCast_iff ..).1 ((Sieve.value_eq bits).symm.trans ((sums x m _ a _ b _ c _ d k u).trans ?_)) |>.eq_of_lt_of_lt
      ((size.2 ▸ Sieve.number_lt).trans (by decide)) ((sum_takes fun _ z => tame.whole_le cov (ok.cell m a b c z) s h u).trans_lt (by decide))
    rw [Nat.cast_sum]; exact sum_congr rfl fun _ z => (tame.whole_cast cov (ok.cell m a b c (takes_lt z))).symm
  intro c m; rw [state, if_pos (by simp)]
  refine of_faults (net fun _ => sum_faults ok fun x m _ a _ b _ c _ d => ?_) c m
  simp only [pow x m _ a _ b _ c _ d, counts.logs m _ a _ b _ c _ d, logAt_end h]; rw [size.1]
end Pairs
end Readable.Chain
