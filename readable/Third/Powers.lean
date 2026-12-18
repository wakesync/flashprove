-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The power constraint, for both judges. -/
import Third.Levels
import Chain.Net
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL hiding Lot Sieve netRows
open Finset Readable.Chain Thd.Chain Thd.Sumcheck OnLevel.V
variable [Setting] [M : Far] {T : Chain.Tiling} {S : Sums.V} {lot : Lot}
theorem root_iff (fine : S.Fine T) {W θ card unit page item} {log : ℕ → ZMod ell} (lt : item < 160) {inverses : Values}
    (e : ∀ k < S.ks, ∀ n < S.bits, inverses [k, n] = .exp (-(2 ^ n * log k))) : ∏ row ∈ range (buckets + S.ks * S.bits),
      byItem S.sieve W inverses (S.sieve.bit θ lot card unit · page) (item.pair row) - 1 = 0 ↔
    ∏ p ∈ S.sieve.takes item, W p = .exp (∑ k ∈ range S.ks, S.sieve.number θ lot card unit k page item * log k) := by
  have zero : Gf.exp 0 = 1 := by simpa using Gf.exp_nat 0
  have all (f : ℕ → ZMod ell) (s : Finset ℕ) : Gf.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Gf.exp (f i) :=
    s.cons_induction_on zero fun _ _ _ ih => by rw [sum_cons, prod_cons, Gf.exp_add, ih]
  rw [prod_range_add, sum_mul_range, ← Sieve.prod_takes fine.1 whole (by simp [whole]) (by rw [whole, show (1 : Direct.F).valMinAbs = 1 by decide +kernel, Int.cast_one])
    W lt, sub_eq_zero, ← mul_left_inj' (Gf.exp_ne _), one_mul, mul_assoc]
  refine iff_of_eq (congrArg (· = _) ((mul_right_eq_self₀.2 (.inl ?_)).trans (prod_congr rfl fun b m => by simp [byItem, mem_range.1 m])))
  simp only [Sieve.number, Nat.cast_sum, sum_mul, all, ← prod_mul_distrib]
  refine prod_eq_one fun k a => prod_mul_distrib.symm.trans (prod_eq_one fun n b => ?_)
  rw [mem_range] at a b; replace b : n < S.bits := b
  simp only [byItem, Nat.unpair_pair, add_lt_iff_neg_left, not_lt_zero, if_false, add_tsub_cancel_left, show S.sieve.bits = S.bits from rfl,
    Nat.mul_add_div (Nat.zero_lt_of_lt b), Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, add_zero, e k a n b, bitInG]
  split <;> simp [zero, ← Gf.exp_add]
variable [Judge] [Walk] {Φ : Deck} {P : Prop} {w : Walk.W} {r : Load} {bases : Option LeafV} {W : Load (Chain.Spot → Gf)}
variable (fine : S.Fine T) (opens : Φ.Open S.table.id) (reads : ∀ θ θ', (∀ i, Φ.Open i → θ i = θ' i) → W θ = W θ')
include fine opens reads
theorem goes_powerRule (given : Φ.Given fun θ => S.sieve.Powers θ lot (logsOf bases) (lot.of (W θ))) (h : Φ.I P w r) :
    go (Sums.powerRule.V S bases W lot) w fun y w' => Ruled S lot y ∧ Φ.I (P ∧ S.sieve.Powers Φ.θ lot (logsOf bases) (lot.of (W Φ.θ))) w'
      fun θ => r θ + (y.1.worth θ + OnValues.V.worth y.2 lot (W θ)) := by
  refine Walk.bind (go_define fun inv _ e => Walk.bind ?_)
  let Y θ (x : Chain.Spot) := byItem S.sieve (lot.of (W θ) x.1 x.2.1 x.2.2.1) inv (S.sieve.bit θ lot x.1 x.2.1 · x.2.2.1) x.2.2.2
  let R θ a b c i := ∏ row ∈ range (buckets + S.ks * S.bits), Y θ (a, b, c, Nat.pair i row) - 1
  have iff θ : S.sieve.Powers θ lot (logsOf bases) (lot.of (W θ)) ↔ lot.All (R θ · · · · = 0) := forall₄_congr fun _ _ _ _ => forall₄_congr fun _ _ _ lt =>
    (root_iff fine lt fun _ a _ b => e _ (.cons a (.cons b .nil))).symm
  have coins {n J w} (a : J → ℕ → F) (h : Φ.I P w r) := Φ.idle (m := V.coins n (degreeRisk 1)) (Q := fun k => Strictly →
    (∀ j, ∑ i ∈ range n, k i * a j i = 0) → ∀ j, ∀ i < n, a j i = 0) (fun s f => wp_luckyBatch 0 a fun _ _ _ _ l =>
      ⟨fun s z j => (l s (by simpa using z) j).2, (Gains.refl f).to_at ..⟩) h
  let k n : GV CoinV := StateT.lift (V.coins n (degreeRisk 1))
  rw [show StateT.lift _ = k M.cards >>= fun a => k units >>= fun b => k lot.pages >>= fun c => k 160 >>= fun d => pure [Coin.shaped.V a [M.cards],
    Coin.shaped.V b [units], Coin.shaped.V c [lot.pages], Coin.shaped.V d [160]] by simp [coinArray.V, k]; rfl]
  refine Walk.then (coins (fun (j : Fin units × Fin lot.pages × Fin 160) a => R Φ.θ a j.1 j.2.1 j.2.2) h) fun a _ ⟨la, h⟩ =>
    Walk.then (coins (fun (j : Fin lot.pages × Fin 160) b => ∑ i ∈ range M.cards, a i * R Φ.θ i b j.1 j.2) h) fun b _ ⟨lb, h⟩ =>
    Walk.then (coins (fun (j : Fin 160) c => ∑ i ∈ range units, b i * ∑ i' ∈ range M.cards, a i' * R Φ.θ i' i c j) h) fun c _ ⟨lc, h⟩ => ?_
  let u := [Coin.shaped.V a [M.cards], Coin.shaped.V b [units], Coin.shaped.V c [lot.pages]]
  have s : u.map Arr.size.V = [M.cards, units, lot.pages] := by simp [u, Arr.size.V, Coin.shaped.V]
  refine Walk.then (Φ.batches (R := fun i θ => onPages u lot.pages (R θ · · · i)) (Φ.hence given fun θ z i m => sum_eq_zero fun _ x => sum_eq_zero fun _ y =>
    sum_eq_zero fun _ v => mul_eq_zero_of_right _ ((iff θ).1 z _ (mem_range.1 x) _ (mem_range.1 y) _ (mem_range.1 v) _ m)) h) fun d _ ⟨_, h⟩ => Walk.pure ?_
  replace h := Φ.mono (P' := P ∧ S.sieve.Powers Φ.θ lot (logsOf bases) (lot.of (W Φ.θ))) h fun t => .imp_right fun z => (iff _).2 fun _ x _ y _ v _ m =>
    la t (fun j => lb t (fun j => lc t (fun j => .trans ?_ (z j j.2)) j.2 _ j.1.2) j.2 _ j.1.2) (⟨_, y⟩, ⟨_, v⟩, ⟨_, m⟩) _ x
  swap
  · simp only [mul_sum]; rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
    simp [onPages, u, OnPages.entry.V, Coin.shaped.V, digits.V]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine Walk.then (Φ.known (Φ.congr h fun θ => ?_)) fun _ _ h => Walk.then (go_descendTree (r := r) (u := u) (y := Y) (a := Coin.shaped.V d [160]) s
    (buckets_prime.2.1.le.trans le_self_add) (fun θ θ' q => by unfold Y Sieve.bit Sieve.bitAt; rw [reads _ _ q, show θ S.sieve.id = _ from q _ opens]) h) ?_
  · simp only [R, onPages_sub, onPages_sum, onPages_mul, onPages_const s, mul_sub, sum_sub_distrib, add_assoc, ← sub_eq_add_neg]
    simp [u, OnPages.total.V, OnPages.entry.V, Coin.shaped.V, digits.V, Arr.size.V, ← mul_sum, ← sum_mul]; ring
  rintro x _ ⟨z, le, point, h⟩; replace z : x.Sized lot.pages 160 := z
  let N θ := nodes (Y θ) (buckets + S.ks * S.bits) 0
  refine Walk.then (go_ones z (r := fun θ => r θ + x.strip lot.pages buckets (S.ks * S.bits) (N θ - 1) + x.strip lot.pages 0 buckets (N θ - 1) + _ + _)
    (Φ.congr h fun θ => ?_)) fun _ _ h => Walk.then (go_ones z h) fun _ _ h => Walk.then (go_ones z h) fun _ _ h => Walk.bind (go_define fun o so eo => ?_)
  · conv_rhs => rw [show Arr.size.V x.onRow = buckets + S.ks * S.bits + (Arr.size.V x.onRow - buckets - S.ks * S.bits) by omega, strip_add, strip_add,
      strip_sub 0, strip_sub (0 + buckets), strip_congr (first := 0 + (buckets + S.ks * S.bits)) (y := N θ) (y' := 1) fun _ _ _ _ _ _ _ => node_zero.trans (if_neg (by omega))]
    simp only [zero_add]; ring
  let L θ (x : Chain.Spot) := byLine S.sieve (lot.of (W θ) x.1 x.2.1 x.2.2.1) x.2.2.2
  have q := buckets_prime.1.pos
  have size : Arr.size.V o.toArrV = trials * buckets := by rw [Arr.size.V, so, List.prod_singleton]
  refine Walk.then (Φ.known (Φ.congr h fun θ => ?_)) fun _ _ h => Walk.bind (go_define fun v sv ev => Walk.then (go_descendTree (y := L) z.1 page_le.2
    (r := fun θ => r θ + x.strip lot.pages buckets (S.ks * S.bits) (N θ - 1)) (fun θ θ' q => by simp only [L, reads _ _ q]) h) ?_)
  · rw [add_assoc, ← onPages_const z.1, ← sub_eq_add_neg, ← onPages_sub]
    refine congrArg (_ + onPages _ _ ·) (funext₃ fun card unit page => ?_)
    simp only [Chain.Arr.total.V, size, z.2, zero_add, ← sum_sub_distrib, ← mul_sub_one]
    rw [sum_range_mul, show 160 = trials * items from rfl, sum_range_mul]
    refine sum_congr rfl fun t a => (sum_congr rfl fun b m => ?_).trans sum_comm
    rw [mem_range] at a m
    rw [eo _ (.cons (by nlinarith) .nil)]; simp only [onFirst_cons, onNone_nil]
    rw [sum_eq_single_of_mem t (mem_range.2 a) fun t' _ n => sum_eq_zero fun b' m' => sum_eq_zero fun _ _ => by
        rw [if_neg fun e => n (by simpa [Nat.mul_add_div q, Nat.div_eq_of_lt m, Nat.div_eq_of_lt (mem_range.1 m')] using congrArg (· / buckets) e.symm)]; ring,
      sum_eq_single_of_mem b (mem_range.2 m) fun _ _ n => by simp [n.symm], sum_mul]
    refine sum_congr rfl fun i y => ?_; replace y : i < 16 := mem_range.1 y
    simp [N, L, Y, nodes, node_zero, byItem, byLine, m, m.trans_le, Nat.mul_add_div q, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, y, items,
      LeafV.of, Sums.V.sieve]; ring
  rintro y _ ⟨z', le', -, h⟩; rw [size] at z'
  refine Walk.bind (go_define fun a _ ea => Walk.bind (go_define fun b _ eb => Walk.bind (go_define fun c sc ec => Walk.then (go_ones z' (Φ.congr h fun θ =>
    (add_assoc ..).trans (congrArg _ (strip_sub ..).symm))) fun _ _ h => Walk.then (Φ.known (Φ.congr h fun θ => ?_)) fun _ _ h => Walk.pure ⟨⟨rfl, rfl, sv, z'.1⟩, h⟩)))
  rw [add_assoc, add_assoc, add_assoc]; congr 2
  · simp only [OnBits.V.worth, OnBits.V.byBit, ← onPages_mul, ← onPages_sum]
    refine congrArg _ (funext₃ fun card unit page => ?_)
    rw [z.2, sum_comm (s := range 160), sum_range_mul _ S.ks]
    refine sum_congr rfl fun k a => ?_
    rw [← sum_subset (range_subset_range.2 (show S.bits ≤ _ from fine.bits)) fun b m n => by
      rw [ev _ (.cons (mem_range.1 a) (.cons (mem_range.1 m) .nil))]; simp [mt mem_range.2 n]]
    refine sum_congr rfl fun n m => ?_; rw [mem_range] at a m
    rw [ev _ (.cons a (.cons (m.trans_le fine.bits) .nil)), mul_sum]
    refine sum_congr rfl fun i y => ?_
    have : S.bits * k + n < S.ks * S.bits := by nlinarith
    simp [N, Y, nodes, node_zero, byItem, m, this, point i (mem_range.1 y), Nat.mul_add_div (Nat.zero_lt_of_lt m), Nat.div_eq_of_lt, Nat.mod_eq_of_lt,
      show S.sieve.bits = S.bits from rfl, add_assoc]; ring
  simp only [OnValues.V.worth, ← onPages_mul, ← onPages_sum, ← onPages_const z'.1, ← sub_eq_add_neg, ← onPages_sub]
  refine congrArg _ (funext₃ fun card unit page => ?_)
  simp only [Chain.Arr.total.V, show Arr.size.V _ = Chain.page from (congrArg List.prod sc).trans List.prod_singleton, zero_add, ← sum_sub_distrib, ← mul_sub_one, z'.2]
  rw [sum_comm, ← sum_subset (range_subset_range.2 le') fun j _ n => sum_eq_zero fun _ _ => by simp [nodes, node_zero, mt mem_range.2 n],
    show range Chain.page = (range (netRows * (buckets - 1))).filter (· < Chain.page) by ext; simpa [lines] using fun h => lt_of_lt_of_le h page_le.1,
    sum_filter, sum_range_mul]
  refine sum_congr rfl fun row m => ?_
  simp only [nodes, node_zero, mem_range.1 m, if_true, Pi.sub_apply, Pi.one_apply, L, byLine, Nat.unpair_pair, Sieve.line, add_sub_cancel_left, mul_sum]
  refine .trans (sum_congr rfl fun j n => ?_) sum_comm
  split; swap; · simp
  have := lt_of_lt_of_le ‹_› page_le.1
  rw [(ec _ (.cons ‹_› .nil)).trans (eb _ (.cons this .nil)), sum_range_mul]
  simp only [onFirst_cons, onNone_nil, ea _ (.cons this .nil), sum_mul (range trials), sum_mul (range buckets)]
  rw [sum_eq_single_of_mem row m fun _ _ u => sum_eq_zero fun _ n' => by
      rw [mem_range] at n n'
      rw [if_neg fun e => u (by simpa [Nat.mul_add_div (Nat.zero_lt_of_lt n), Nat.div_eq_of_lt, n, n'] using congrArg (· / (buckets - 1)) e.symm), zero_mul],
    sum_eq_single_of_mem j n fun _ _ u => by simp [u.symm]]
  refine sum_congr rfl fun t _ => sum_congr rfl fun b u => ?_
  simp [Nat.mul_add_div q, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, mem_range.1 u, LeafV.of, Sums.V.sieve]; ring
theorem goes_powerRules (given : Φ.Given fun θ => ∀ x ∈ T.lots, S.sieve.Powers θ x (logsOf bases) (x.of (W θ)))
    (h : Φ.I P w r) : go (Sums.powerRules.V S bases W T) w fun l w' => List.Forall₂ (Ruled S) T.lots l ∧
      Φ.I (P ∧ ∀ x ∈ T.lots, S.sieve.Powers Φ.θ x (logsOf bases) (x.of (W Φ.θ))) w' fun θ => r θ + (onBits (l.map (·.1)) θ + onValues l (W θ)) :=
  Walk.mapM (fun done l w' => List.Forall₂ (Ruled S) done l ∧ Φ.I (P ∧ ∀ x ∈ done, S.sieve.Powers Φ.θ x (logsOf bases) (x.of (W Φ.θ))) w'
    fun θ => r θ + (onBits (l.map (·.1)) θ + onValues l (W θ))) ⟨.nil, Φ.congr (Φ.mono h fun _ p => ⟨p, nofun⟩) (by simp [onBits, onValues])⟩
    fun _ x _ _ _ e ⟨a, h⟩ => Walk.mono (goes_powerRule fine opens reads (Φ.hence given fun _ z => z x (by simp [e])) h) fun y _ ⟨b, h⟩ =>
      ⟨List.rel_append a (.cons b .nil), Φ.congr (Φ.mono h fun _ p => ⟨p.1.1, List.forall_mem_append.2 ⟨p.1.2, List.forall_mem_singleton.2 p.2⟩⟩)
        fun _ => by simp [onBits, onValues, b.2.1]; ring⟩
end Readable.Direct.Thd
