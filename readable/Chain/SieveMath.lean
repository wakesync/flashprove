-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The net's luck, its weights, and products along trees. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Chain.Sieve
import Direct.Luck
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset KL Direct
local notation "𝔽" => Direct.F
variable {K : Type} [CommRing K]
/-- Node j of level l over these leaves. -/
def node (rows : ℕ) (leaf : ℕ → K) (l j : ℕ) : K := ∏ i ∈ range (2 ^ l), if 2 ^ l * j + i < rows then leaf (2 ^ l * j + i) else 1
variable {rows l j : ℕ} {leaf : ℕ → K}
theorem node_succ : node rows leaf (l + 1) j = node rows leaf l (2 * j) * node rows leaf l (2 * j + 1) := by
  simp only [node, pow_succ, mul_two (2 ^ l), prod_range_add]; congr! 4 <;> ring
theorem node_out (h : ceilDiv rows (2 ^ l) ≤ j) : node rows leaf l j = 1 := prod_eq_one fun i _ => if_neg <| by
  have := (Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos l)).1 h; have := Nat.two_pow_pos l; omega
theorem node_root : node rows leaf (log2 rows) 0 = ∏ r ∈ range rows, leaf r := by
  simp only [node, mul_zero, zero_add, ← prod_filter]
  exact prod_congr (by ext; simpa using fun h => h.trans_le (Nat.le_pow_clog one_lt_two _)) fun _ _ => rfl
theorem node_zero : node rows leaf 0 j = if j < rows then leaf j else 1 := by simp [node]
theorem sum_mul_range {A : Type} [CommMonoid A] (f : ℕ → A) (n) : ∀ m, ∏ s ∈ range (m * n), f s = ∏ a ∈ range m, ∏ b ∈ range n, f (n * a + b)
  | 0 => by simp
  | m + 1 => by rw [add_one_mul, prod_range_add, prod_range_succ, sum_mul_range, mul_comm m]
variable [M : Far]
theorem buckets_prime : buckets.Prime ∧ 2 < buckets ∧ buckets < 2 ^ 12 := by unfold buckets; split <;> norm_num
theorem page_le : page ≤ lines ∧ 2 ≤ netRows := by unfold lines netRows buckets; split <;> decide
namespace Sieve
variable {S : Sieve} {x : ℕ → ℕ} {item p t : ℕ} (h : ∀ s < trials * lines, ∀ b, S.wires [s, b] = if b = wireOf buckets x s then 1 else 0)
theorem wire_lt (s) : wireOf buckets x s < buckets := Nat.mod_lt _ buckets_prime.1.pos
theorem line_lt (a : t < 10) (b : p < lines) : lines * t + p < trials * lines := by unfold trials; nlinarith
include h
theorem mem_takes (lt : item < 160) :
    p ∈ S.takes item ↔ p < page ∧ S.picks [wireOf buckets x (lines * (item / 16) + p), item / 16, item % 16] = 1 := by
  rw [takes, mem_filter, mem_range]; refine and_congr_right fun u => ?_
  simp only [h _ (line_lt (show item / 16 < 10 by omega) (u.trans_le page_le.1)), ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun ⟨_, _, e, v⟩ => e ▸ v, fun v => ⟨_, wire_lt _, rfl, v⟩⟩
omit h
variable {T} (fine : S.Fine T) (φ : 𝔽 → K) (φ0 : φ 0 = 0) (φ1 : φ 1 = 1)
include fine φ0 φ1
theorem on_places (c v : ℕ → K) : ∑ p ∈ range page, (∑ t ∈ range trials, ∑ b ∈ range buckets,
    (∑ i ∈ range items, c (items * t + i) * φ (S.picks [b, t, i])) * φ (S.wires [lines * t + p, b])) * v p =
    ∑ item ∈ range (trials * items), c item * ∑ p ∈ S.takes item, v p := by
  obtain ⟨x, h⟩ := fine.wires
  rw [sum_range_mul]; simp only [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun t a => ?_; replace a : t < 10 := mem_range.1 a
  rw [sum_congr rfl fun p u => sum_eq_single_of_mem _ (mem_range.2 (wire_lt (x := x) (lines * t + p))) fun b _ n => by
    simp [h _ (line_lt a ((mem_range.1 u).trans_le page_le.1)), n, φ0], sum_comm]
  refine sum_congr rfl fun i u => ?_; replace u : i < 16 := mem_range.1 u
  have e p := mem_takes h (item := 16 * t + i) (p := p) (by omega)
  rw [show (16 * t + i) / 16 = t by omega, show (16 * t + i) % 16 = i by omega] at e
  rw [mul_sum, ← sum_subset (fun p m => mem_range.2 ((e p).1 m).1) fun p m n => by
    rw [(fine.picks _).resolve_right fun z => n ((e p).2 ⟨mem_range.1 m, z⟩), φ0]; ring]
  exact sum_congr rfl fun p m => by rw [((e p).1 m).2, h _ (line_lt a (((e p).1 m).1.trans_le page_le.1)), if_pos rfl, φ1, mul_one, mul_one]
omit fine φ0 φ1
variable (S) in
/-- The leaf of bucket b in a row of trial t. -/
def line (W : ℕ → K) (t b row : ℕ) : K := 1 + ∑ j ∈ range (buckets - 1), let s := (buckets - 1) * row + j
  if s < page then φ (S.wires [lines * t + s, b]) * (W s - 1) else 0
include fine φ0 φ1
theorem prod_takes (W : ℕ → K) (lt : item < 160) : ∏ b ∈ range buckets, (1 + φ (S.picks [b, item / 16, item % 16]) *
    (∏ row ∈ range netRows, S.line φ W (item / 16) b row - 1)) = ∏ p ∈ S.takes item, W p := by
  obtain ⟨x, h⟩ := fine.wires; have e p := mem_takes h (p := p) lt
  generalize item % 16 = i at e; have a : item / 16 < 10 := by omega
  generalize item / 16 = t at a e; have q := buckets_prime.2.1
  have one b row (r : row ∈ range netRows) : S.line φ W t b row = ∏ j ∈ range (buckets - 1), let s := (buckets - 1) * row + j
      if s < page ∧ wireOf buckets x (lines * t + s) = b then W s else 1 := by
    have at' j (u : j ∈ range (buckets - 1)) : wireOf buckets x (lines * t + ((buckets - 1) * row + j)) = (j + x (netRows * t + row) % buckets) % buckets := by
      rw [wireOf, lines, show netRows * (buckets - 1) * t + ((buckets - 1) * row + j) = (buckets - 1) * (netRows * t + row) + j by ring,
        Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt (mem_range.1 u), Nat.div_eq_of_lt (mem_range.1 u), add_zero]
    rw [line, sum_congr rfl (g := fun j => let s := (buckets - 1) * row + j
      if s < page ∧ wireOf buckets x (lines * t + s) = b then W s - 1 else 0) fun j _ => by
        dsimp only; split; swap; · simp [*]
        rw [h _ (line_lt a (lt_of_lt_of_le ‹_› page_le.1))]; simp [*, eq_comm (a := b), apply_ite φ]]
    by_cases z : ∃ j ∈ range (buckets - 1), wireOf buckets x (lines * t + ((buckets - 1) * row + j)) = b
    · obtain ⟨j, m, rfl⟩ := z
      have off j' (m' : j' ∈ range (buckets - 1)) (n : j' ≠ j) e : False := n (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _
        ((at' _ m').symm.trans (Eq.trans e (at' _ m)))) ((mem_range.1 m').trans_le (Nat.sub_le ..)) ((mem_range.1 m).trans_le (Nat.sub_le ..)))
      rw [sum_eq_single_of_mem j m fun j' m' n => if_neg (off j' m' n ·.2), prod_eq_single_of_mem j m fun j' m' n => if_neg (off j' m' n ·.2)]
      split <;> ring
    · rw [sum_eq_zero fun j m => if_neg fun u => z ⟨j, m, u.2⟩, prod_eq_one fun j m => if_neg fun u => z ⟨j, m, u.2⟩, add_zero]
  rw [← prod_fiberwise_of_maps_to (s := S.takes item) (t := range buckets) (g := fun p => wireOf buckets x (lines * t + p)) fun _ _ => mem_range.2 (wire_lt _)]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_congr rfl (one b), ← sum_mul_range fun s => if s < page ∧ wireOf buckets x (lines * t + s) = b then W s else 1, ← prod_filter]
  rcases fine.picks [b, t, i] with z | z
  · rw [z, φ0, zero_mul, add_zero, prod_eq_one fun p m => ?_]
    rw [mem_filter, e] at m; exact absurd (m.2 ▸ m.1.2) (z ▸ zero_ne_one)
  · rw [z, φ1, one_mul, add_sub_cancel]
    refine prod_congr (ext fun p => ?_) fun _ _ => rfl
    simp only [mem_filter, e, mem_range]
    exact ⟨fun u => ⟨⟨u.2.1, u.2.2 ▸ z⟩, u.2.2⟩, fun u => ⟨u.1.1.trans_le page_le.1, u.1.1, u.2⟩⟩
omit fine φ0 φ1
theorem luck {A : Type} [AddCommGroup A] (v : ℕ → A) (gen) : Pr [trials * netRows, ceilDiv (buckets * trials * items) 256] (fun raw =>
    ¬ ∀ S : Sieve, S.wires = (Made.wires (trials * netRows) buckets).val gen (raw 0) →
      S.picks = (Made.bits (tops [buckets, trials, items])).val gen (raw 1) → S.Catches v) ≤
    up (slack * (1 / buckets + 1 / 2 ^ items) ^ trials) := by
  by_cases z : ∀ p < page, v p = 0; · exact (Pr_mono fun _ h _ => h fun _ _ _ _ => z).trans luck_sure
  push Not at z; obtain ⟨p, lt, ne⟩ := z; have q := buckets_prime
  have rows : KL.netRows page buckets = netRows := by unfold KL.netRows netRows ceilDiv; congr 1; omega
  refine (Pr_mono fun raw h t a i u => ?_).trans (net_catch (l := 0) (l' := 1) nofun q.1 (by omega) (by decide) (rows ▸ le_rfl)
    (by show _ ≤ 256 * ceilDiv _ _; unfold buckets; split <;> decide) lt ne)
  simp only [not_forall, Catches] at h; obtain ⟨S, w, y, zero, -⟩ := h
  replace a : t < 10 := a; replace u : i < 16 := u
  have e p := mem_takes (S := S) (x := raw 0) (item := 16 * t + i) (p := p) (fun s m b => w ▸ wires_val (count := trials * netRows) gen
    (by unfold netRows buckets; split <;> decide) (by rwa [mul_assoc]) _ _) (by omega)
  rw [show (16 * t + i) / 16 = t by omega, show (16 * t + i) % 16 = i by omega] at e
  refine (sum_filter ..).symm.trans ((sum_congr (ext fun p => ?_) fun _ _ => rfl).trans (zero (16 * t + i) (by omega)))
  have wire : wireOf buckets (raw 0) (lines * t + p) = bucketOf page buckets (raw 0) t p := by
    rw [wireOf, bucketOf, rows, lines, show netRows * (buckets - 1) * t + p = p + t * netRows * (buckets - 1) by ring,
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), add_comm (p / _)]
  rw [e, mem_filter, mem_range, y, Made.val, clip_in, wire]; · simp [tops]
  exact .cons (Nat.le_sub_one_of_lt (wire_lt _)) (.cons (Nat.le_of_lt_succ a) (.cons (Nat.le_of_lt_succ u) .nil))
end Sieve
end Readable.Chain
