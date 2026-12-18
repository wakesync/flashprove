-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Nets, and the sums under them over p, for both judges. -/
import Chain.NetTwins
import Direct.StackMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open Finset KL Direct Sumcheck
local notation "𝔽" => Direct.F
variable [Setting] [M : Far] [J : Judge] {T : Tiling} {S : Sums.V}
structure Sums.V.Fine (S : Sums.V) (T : Tiling) : Prop extends S.sieve.Fine T where
  table : S.table = ⟨S.table.id, "bucket sums", S.table.J1, S.table.A, 5, 1, 128, [], 0, 4, true, false, none, [], true⟩
theorem wp_drawNet {A : Type} [AddCommGroup A] (v : ℕ → A) {s Q} (h : ∀ (N : Net.V) u o, (∀ l, Bit (N.picks l)) →
    (∃ x, ∀ s < trials * lines, ∀ b, N.wires [s, b] = if b = wireOf buckets x s then 1 else 0) →
    (Strictly → ∀ S : Sieve, S.wires = N.wires → S.picks = N.picks → S.Catches v) → Q N (s.at u o)) : wp drawNet.V s Q := by
  have bits x l : Bit ((Made.bits (tops [buckets, trials, items])).val Setting.ground.gen x l) := by
    simp only [Made.val, clip, Bit]; split_ifs <;> simp
  have wires x s (m : s < trials * lines) := wires_val (count := trials * netRows) (R := trials * netRows) (q := buckets) (s := s)
    Setting.ground.gen (by unfold netRows buckets; split <;> decide) (by rwa [mul_assoc]) x
  refine wp_bind (wp_work fun u o => ?_)
  by_cases e : J = strict
  · subst e
    have made {k : CoinV} {how : Made} {s} {R : Raw → LeafV → _ → Prop} (h : ∀ x, R x ⟨⟨how.shape.map (· + 1), how.val Setting.ground.gen k.raw⟩, some how⟩ s) : Draws (V.made k how) s [] R := draws_quiet (fun _ => (em _).imp (if_pos ·) (if_neg ·)) h
    exact wp_joint _ (Sieve.luck v Setting.ground.gen) (pays_strings fun x _ _ => draws_skip (made fun _ => draws_cons (draws_strings_all fun y =>
      draws_skip (made fun _ => draws_pure fun _ l => h _ u o (bits _) ⟨_, wires _⟩ fun _ => l))))
  · exact wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun _ _ a _ _ => wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made
      fun _ _ b _ _ => wp_pure (h _ u o (b ▸ bits _) ⟨_, a ▸ wires _⟩ (absurd · e))))))
/-- v is fixed ahead of the net. -/
theorem wp_newSums {A : Type} [AddCommGroup A] (v : ℕ → A) {ks bits} {s : Direct.State} (cards : 0 < M.cards) (short : bits ≤ 128) (fine : s.Fine) :
    wp (newSums.V T ks bits) s fun S s' => Gains s s' 0 ∧ S.Fine T ∧ (S.ks = ks ∧ S.bits = bits) ∧
      (s.count ≤ S.table.id ∧ S.table.id < s'.count) ∧ (Strictly → S.sieve.Catches v) := by
  refine wp_bind (wp_fresh fun n le => wp_bind (wp_drawNet v fun N u o a b luck => wp_pure ⟨(fine.more (by omega)).to_at .., ⟨⟨b, a, ?_, short⟩, rfl⟩,
    ⟨rfl, rfl⟩, ⟨le, n.lt_succ_self⟩, fun l => luck l _ rfl rfl⟩))
  have up {n m} (h : 0 < m) : n ≤ m * ceilDiv n m := by have := Nat.div_add_mod (n + m - 1) m; have := Nat.mod_lt (n + m - 1) h; unfold ceilDiv; omega
  exact up ((lt_max_of_lt_left one_pos).trans_le ((up cards).trans_eq (mul_comm ..)))
variable [Walk] {Φ : Vault} {P : Prop} {w : Walk.W} {r : Load}
/-- A vector of coins takes R into the claim. -/
def _root_.Readable.Direct.Vault.Batches (Φ : Vault) : Prop := ∀ {P w n} {r : Load} {R : ℕ → Load}, Φ.Given (fun θ μ => ∀ i < n, R i θ μ = 0) →
  Φ.I P w r → go (fromP (V.coins n (degreeRisk 1))) w fun k w' =>
    Φ.I (P ∧ ∀ i < n, R i Φ.θ Φ.μ = 0) w' fun θ μ => r θ μ + ∑ i ∈ range n, k i * R i θ μ
omit M in
/-- For the honest prover. -/
theorem _root_.Readable.Direct.Vault.batches_free (free : ∀ {P P' w r}, Φ.I P w r → Φ.I P' w r) : Φ.Batches := fun given h => Walk.mono
  (Φ.idle (Q := ⊤) (fun _ f => wp_coins_all fun _ _ _ _ _ => ⟨trivial, (Gains.refl f).to_at ..⟩) h) fun _ _ q =>
    free (Φ.swap given (fun _ _ e => add_eq_left.2 (sum_eq_zero fun i m => mul_eq_zero_of_right _ (e i (mem_range.1 m)))) q.2)
theorem go_define {a : ArrV} {Q} (h : ∀ y : LeafV, y.shape = a.shape → (∀ l, InBox l a.shape → y l = a l) → Q y w) : go (fromP (V.define a)) w Q :=
  Walk.pure (h _ rfl fun l m => if_pos (List.forall₂_map_right_iff.2 (m.imp fun _ _ => Nat.le_sub_one_of_lt)))
theorem under_rows (ok : T.Ok) (fine : S.Fine T) (c : ℕ → 𝔽) (θ) (onRows : ℕ → ℕ → ℕ → ℕ → 𝔽) :
    ∑ card ∈ range M.cards, ∑ j1 ∈ range S.table.J1, ∑ a ∈ range S.table.A, (T.lots.map fun x => ∑ unit ∈ range units, ∑ k ∈ range S.ks,
      ∑ page ∈ range x.pages, (if S.table.A * j1 + a = Sums.row.V S x unit k page then 1 else 0) * onRows card unit k (x.first + page)).sum *
      S.sieve.under c θ [card, j1, a] = ∑ item ∈ range 160, c item * (T.lots.map fun x => x.rows S.ks fun card unit k page =>
        onRows card unit k (x.first + page) * S.sieve.value θ x card unit k page item).sum := by
  simp only [← List.sum_map_mul_left, ← List.sum_map_mul_right, ← sum_lists]
  refine congrArg _ (List.map_congr_left fun x m => ?_)
  simp only [Lot.rows, mul_sum, sum_comm (s := range 160)]
  refine sum_congr rfl fun card _ => ?_
  refine (sum_range_mul (fun row => (∑ unit ∈ range units, ∑ k ∈ range S.ks, ∑ page ∈ range x.pages, (if row = Sums.row.V S x unit k page then 1 else 0) *
    onRows card unit k (x.first + page)) * ∑ item ∈ range 160, c item * ∑ b ∈ range S.bits, 2 ^ b * S.sieve.bitAt θ card row item b) ..).symm.trans ?_
  simp only [sum_mul, sum_comm (s := range (_ * _))]
  refine sum_congr rfl fun unit a => sum_congr rfl fun k b => sum_congr rfl fun page d => ?_
  have : Sums.row.V S x unit k page = S.sieve.row x unit k page := by simp [Sums.row.V, digits.V, Sieve.row, Sums.V.sieve]
  simp only [this, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range] at *
  rw [if_pos (show _ < S.table.J1 * S.table.A from Sieve.row_lt ok fine.1 m a b d), mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
/-- **The sums are right**, and the caller owes the term on v. -/
theorem go_join {onRows} {v : Load (ℕ → 𝔽)} (cards : cardCount = M.cards) (ok : T.Ok) (fine : S.Fine T) (B : Φ.Batches) (opens : Φ.Opens S.table.id)
    (given : Φ.Given fun θ μ => S.sieve.Sums T θ onRows (v θ μ)) (h : Φ.I P w r) : go (Sums.join.V S T onRows) w fun y w' => y.shape = [page] ∧
      Φ.I (P ∧ S.sieve.Sums T Φ.θ onRows (v Φ.θ Φ.μ)) w' fun θ μ => r θ μ + ∑ p ∈ range page, y [p] * v θ μ p := by
  refine Walk.bind (Walk.mono (Φ.idle (Q := (·.val 0 ≠ 0)) (fun s f => wp_coins_all fun _ _ _ _ d => ⟨(d.ne 0).1, (Gains.refl f).to_at ..⟩) h) fun coin _ ⟨ne, h⟩ => ?_)
  refine Walk.bind (Walk.mono (B (R := fun i θ μ => coin.val 0 * (_ - _)) (Φ.hence given fun _ _ e i m => mul_eq_zero_of_right _ (sub_eq_zero.2 (e i m))) h) fun k _ h => ?_)
  replace h := Φ.mono (P' := P ∧ S.sieve.Sums T Φ.θ onRows (v Φ.θ Φ.μ)) h fun _ => .imp_right fun e i m => sub_eq_zero.1 ((mul_eq_zero.1 (e i m)).resolve_left ne)
  extract_lets c; let r₁ : Load := fun θ μ => r θ μ + ∑ i ∈ range (trials * items), c i * ∑ p ∈ S.sieve.takes i, v θ μ p
  refine Walk.bind (go_define fun y _ e => Walk.bind (Walk.mono (Φ.move (r := r₁)
    (List.forall_mem_singleton.2 rfl) (Φ.congr h fun θ μ => ?_)) fun _ _ m => Walk.bind (Walk.mono m ?_)))
  · rw [valueAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, value_dense rfl, sum_congr rfl fun card a => sum_congr rfl fun j1 b =>
      sum_congr rfl fun i d => by
        rw [show ArrV.entry _ [card, j1, i] = y [card, S.table.A * j1 + i] from rfl, e _ (.cons (mem_range.1 a) (.cons (by rw [mem_range] at b d; nlinarith) .nil))]]
    simp only [onFirst_cons, onNone_nil, neg_mul, sum_neg_distrib, under_rows ok fine, mul_sub, sum_sub_distrib, c, r₁, mul_assoc, mul_left_comm (k _)]
    exact add_assoc .. |>.trans (congrArg _ (sub_eq_add_neg ..).symm)
  rintro ⟨_, _ | ⟨z, _ | _⟩, _⟩ w ⟨-, h⟩; rotate_right; iterate 2 exact Walk.fail
  let part (q : ℕ × ℕ × ℕ) θ := ∑ card ∈ range M.cards, ∑ j1 ∈ range S.table.J1, ∑ a ∈ range S.table.A, ∑ item ∈ range 160, ∑ n ∈ range 4, ∑ l ∈ range 32,
    Reduced.coef.V z 0 * (c item * ((if (q.1 ≤ n ∧ n < q.1 + q.2.1) ∧ l < q.2.2 then 2 ^ (32 * n + l) else 0) *
      S.sieve.bitAt θ card (S.table.A * j1 + a) item (32 * n + l)) * (Reduced.eq.V z 0 card * (Reduced.eq.V z 1 j1 * Reduced.eq.V z 2 a)))
  refine Walk.bind ?_
  generalize e : (fun (x : ℕ × ℕ × ℕ) (_ : PUnit) => (_ : SV (ForInStep PUnit))) = f
  have step q {P w} {r : Load} (h : Φ.I P w fun θ μ => r θ μ + part q θ) : go (f q ⟨⟩) w fun b w' => b = .yield ⟨⟩ ∧ Φ.I P w' r := by
    subst e; dsimp only; split; swap
    · exact Walk.pure ⟨rfl, Φ.congr h fun _ _ => by simp [part, show q.2.2 = 0 by omega]⟩
    have consts {xs w r} (h : Φ.I P w r) := Φ.idle (m := constants.V xs) (fun s f => wp_constants fun y _ e => ⟨e, .refl f⟩) h
    refine Walk.bind (Walk.mono (consts h) fun a _ ⟨ea, h⟩ => Walk.bind (Walk.mono (consts h) fun b _ ⟨eb, h⟩ => Walk.bind (go_define fun u _ eu =>
      Walk.bind (Walk.mono (Φ.rows (.inr ⟨_, _, rfl, rfl⟩) opens (by linear_sum) (Φ.congr h fun θ μ => congrArg _ ?_))
        fun _ _ m => Walk.bind (Walk.mono m fun _ _ h => Walk.pure ⟨rfl, h⟩)))))
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at ea eb
    have five : S.table.J2 = 5 ∧ Table.rows.V S.table = 128 := by rw [fine.table]; exact ⟨rfl, show roundUp 128 4 = 128 by decide⟩
    refine sum_congr rfl fun card h₁ => sum_congr rfl fun j1 h₂ => ?_
    rw [sum_comm (t := range 160), five.1, sum_range_mul _ 5 32]
    refine sum_congr rfl fun j2 h₃ => (sum_range_mul _ 32 4).trans (sum_congr rfl fun i h₄ => (sum_congr rfl fun n h₅ => ?_).trans sum_comm)
    rw [mem_range] at h₁ h₂ h₃ h₄ h₅
    rw [eu _ (.cons (five.1 ▸ h₃) (.cons (by omega) .nil)), Slab.read, clip_in, mul_sum]; swap
    · simp only [Table.V.slab, five, cards]; repeat first | exact .nil | refine .cons (by omega) ?_
    refine sum_congr rfl fun p h₆ => (mul_sum ..).trans (sum_congr rfl fun l h₇ => ?_)
    rw [mem_range] at h₆ h₇; replace h₆ : p < S.table.A := h₆
    have one : ∑ i' ∈ range 32, ∑ n' ∈ range 4, (if 4 * i + n = 4 * i' + n' then 1 else 0) * Reduced.coef.V z 0 * c (32 * j2 + i') * a [n'] =
        Reduced.coef.V z 0 * c (32 * j2 + i) * a [n] := by
      rw [sum_eq_single_of_mem i (mem_range.2 h₄) fun i' _ ne => sum_eq_zero fun n' m => by rw [if_neg (by rw [mem_range] at m; omega)]; ring,
        sum_eq_single_of_mem n (mem_range.2 h₅) fun n' _ ne => by rw [if_neg (by omega)]; ring, if_pos rfl, one_mul]
    simp only [onFirst_cons, onNone_nil, one, ea n h₅, eb l h₇, Slab.entry, Table.V.slab, five, List.getD_cons_zero, List.getD_cons_succ, Sieve.bitAt,
      Sums.V.sieve, Nat.mul_add_div (Nat.zero_lt_of_lt h₆), Nat.mul_add_div (show 0 < 32 by decide), Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt,
      h₄, h₆, h₇, add_zero, add_assoc, ite_and, pow_add]
    split_ifs <;> push_cast <;> ring
  rw [List.forIn_cons]
  refine Walk.bind (Walk.mono (step _ (r := fun θ μ => r₁ θ μ + part (S.bits / 32, 1, S.bits % 32) θ) (Φ.congr h fun θ μ => ?_)) ?_); swap
  · rintro _ _ ⟨rfl, h⟩; dsimp only; rw [List.forIn_cons]
    refine Walk.bind (Walk.mono (step _ h) ?_); rintro _ _ ⟨rfl, h⟩
    refine Walk.pure (Walk.bind (go_define fun a _ ea => Walk.bind (go_define fun b _ eb => Walk.bind (Walk.pure (go_define fun u e eu =>
      ⟨e, Φ.congr h fun θ μ => congrArg _ ((sum_congr rfl fun p m => ?_).trans (Sieve.on_places fine.1 id rfl rfl c _))⟩)))))
    rw [mem_range] at m
    rw [(eu _ (.cons m .nil)).trans (eb _ (.cons (m.trans_le page_le.1) .nil))]
    simp only [onFirst_cons, onNone_nil]
    exact congrArg (· * _) (sum_congr rfl fun t x => sum_congr rfl fun b y => by rw [ea _ (.cons (mem_range.1 x) (.cons (mem_range.1 y) .nil))]; rfl)
  rw [owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, List.getElem!_cons_zero, owed_dense rfl, add_assoc]
  simp only [part, ← sum_add_distrib, ← mul_add, ← add_mul, Sieve.under, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
  have := fine.bits
  rw [show range S.sieve.bits = (range (4 * 32)).filter (· < S.bits) by ext; simp [Sums.V.sieve] at this ⊢; omega, sum_filter, sum_range_mul]
  refine sum_congr rfl fun n _ => sum_congr rfl fun l m => ?_
  rw [mem_range] at m; split_ifs <;> first | omega | simp [Sums.V.sieve]
end Readable.Chain
