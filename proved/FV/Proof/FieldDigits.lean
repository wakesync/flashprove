-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- field_digits.rs: exact sums of words that bytes or bits pick. The results are pick_totals_spec, subset_totals_spec and Exact.number. -/
import FV.Proof.FieldLoop
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
namespace FV.FieldDigits
open field_digits (Digits Rows)

/-- Byte k of row i. -/
def _root_.fv.field_digits.Rows.byte (r : Rows) (i k : ℕ) : ℕ := nats r.data.val (r.first.val + r.stride.val * i + k)

/-- d is the number v, as a sum of at most k words, unless k is so large that a digit may have wrapped around. -/
def Holds (d : Digits) (k v : ℕ) : Prop := k ≤ 2^31 → d.x.a.val ≤ k * 2^32 ∧ d.x.b.val ≤ k * 2^32 ∧ d.x.c.val ≤ k * 2^32 ∧ d.x.d.val ≤ k * 2^32 ∧
  d.x.a.val + 2^32 * d.x.b.val + 2^64 * d.x.c.val + 2^96 * d.x.d.val = v
/-- d is the number v. -/
def Exact (d : Digits) (v : ℕ) : Prop := Holds d (2^31) v

theorem Holds.mono {d k l v w} (h : Holds d k v) (le : k ≤ l) (e : v = w) : Holds d l w := fun c => by
  obtain ⟨h0, h1, h2, h3, hv⟩ := h (le.trans c); have m := Nat.mul_le_mul_right (2^32) le
  exact ⟨h0.trans m, h1.trans m, h2.trans m, h3.trans m, hv.trans e⟩

theorem base : field_digits.BASE.val = 4294967296 := by unfold field_digits.BASE; rfl
theorem div_spec (x : U64) : (x / field_digits.BASE) ⦃ r => r.val = x.val / 4294967296 ⦄ok := ospec_mono (o_div _ _) fun _ h => base ▸ h.2
theorem rem_spec (x : U64) : (x % field_digits.BASE) ⦃ r => r.val = x.val % 4294967296 ⦄ok := ospec_mono (o_rem _ _) fun _ h => base ▸ h.2

theorem of_spec (x : U128) : Digits.of x ⦃ r => Holds r 1 x.val ⦄ok := by
  simp only [Digits.of, simd.four, bind_tc_ok]
  ob (low_spec _) => l hl; ob (rem_spec _) => a ha; ob (div_spec _) => b hb; ob (high_spec _) => h hh; ob (rem_spec _) => c hc; ob (div_spec _) => d hd
  oend; intro _; have := lt64 h; dsimp only; omega

theorem Holds.plus {x y k l v w} (hx : Holds x k v) (hy : Holds y l w) : x.plus y ⦃ r => Holds r (k + l) (v + w) ⦄ok := by
  simp only [Digits.plus, simd.add4, lift, bind_tc_ok]; oend; intro c
  obtain ⟨x0, x1, x2, x3, rfl⟩ := hx (by omega); obtain ⟨y0, y1, y2, y3, rfl⟩ := hy (by omega)
  have e {a b : U64} (ha : a.val ≤ k * 2^32) (hb : b.val ≤ l * 2^32) : (core.num.U64.wrapping_add a b).val = a.val + b.val := by rw [wa64]; omega
  simp only [e x0 y0, e x1 y1, e x2 y2, e x3 y3]; omega

theorem Exact.number {x v} (h : Exact x v) : x.number ⦃ r => r.1.val + 2^128 * r.2.val = v ⦄ok := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := h le_rfl
  have add {a b c : U64} (ha : a.val ≤ 2^31 * 2^32) (hb : b.val = c.val / 4294967296) :
      lift (core.num.U64.wrapping_add a b) ⦃ r => r.val = a.val + b.val ⦄ok := (ospec_ok _).2 (by have := lt64 c; rw [wa64]; omega)
  simp only [Digits.number, simd.all_four, bind_tc_ok, uncurry_apply_pair]
  ob (div_spec _) => i hi; ob (add x1 hi) => b hb; ob (div_spec _) => j hj; ob (add x2 hj) => c hc; ob (div_spec _) => k hk; ob (add x3 hk) => d hd
  ob (rem_spec _) => a0 ha0; ob (rem_spec _) => b0 hb0; ob (o_mul _ _) => _ e1; ob (o_add _ _) => _ e2
  ob (rem_spec _) => c0 hc0; ob (rem_spec _) => d0 hd0; ob (o_mul _ _) => _ e3; ob (o_add _ _) => _ e4
  ob (join_spec _ _) => _ e5; ob (div_spec _) => t ht; oend
  dsimp only; rw [e5, e4, e3, e2, e1, base]; clear * - hi hb hj hc hk hd ha0 hb0 hc0 hd0 ht; omega

/-- Entry i is v i, as a sum of at most c words. -/
def All (l : List Digits) (c : ℕ) (v : ℕ → ℕ) : Prop := ∀ i d, l[i]? = some d → Holds d c (v i)
/-- Entry x of table k is t k x, likewise. -/
def Tables (l : List Digits) (n size c : ℕ) (t : ℕ → ℕ → ℕ) : Prop := ∀ k < n, ∀ x < size, ∀ d, l[size * k + x]? = some d → Holds d c (t k x)

theorem All.mono {l c c' v w} (h : All l c v) (le : c ≤ c') (e : ∀ i, v i = w i) : All l c' w := fun i d m => (h i d m).mono le (e i)

theorem of_set {α : Type} {l : List α} {i j x y} (h : (l.set i x)[j]? = some y) : j = i ∧ y = x ∨ j ≠ i ∧ l[j]? = some y := by grind

theorem zeros_spec (n : Usize) : field_digits.zeros n ⦃ r => All r.val 0 fun _ => 0 ⦄ok := by
  simp only [field_digits.zeros, simd.four, bind_tc_ok]
  exact ospec_mono (oo (alloc.vec.from_elem_spec _ _ n rfl)) fun r h i d e _ => by
    rw [h.1] at e; rw [List.eq_of_mem_replicate (List.mem_of_getElem? e)]; simp

/-! ## Picks -/

section
variable {n unit size : Usize} {totals tables : Slice Digits} {c e : ℕ} {t : ℕ → ℕ → ℕ} {v : ℕ → ℕ}

theorem row_picks_spec {total : Digits} {w} (row : Slice U8) {byte : ℕ → ℕ} (h : Holds total c w) (ht : Tables tables.val n.val size.val e t)
    (room : size.val * n.val ≤ Usize.max) (hr : ∀ k x, row.val[k]? = some x → x.val = byte k) :
    field_digits.row_picks total n unit size tables row ⦃ r => Holds r (c + e * n.val) (w + ∑ k ∈ range n.val, t k (byte k / unit.val % size.val)) ⦄ok := by
  refine for_inv (fun m r => Holds r (c + e * m) (w + ∑ k ∈ range m, t k (byte k / unit.val % size.val))) h ?_
  rintro k s - le h
  unfold field_digits.row_picks_loop.body; for_next hk
  · simp only [lift, bind_tc_ok]
    ob (o_sidx _ _) => b hb; ob (o_div _ _) => q ⟨-, hq⟩; ob (o_rem _ _) => x ⟨pos, hx⟩
    have lt : x.val < size.val := hx ▸ Nat.mod_lt _ (by omega)
    ob (place_spec (by have := (Nat.mul_add_lt_mul_of_lt_of_lt hk lt).trans_eq (Nat.mul_comm ..); unfold Places; omega)) => p hp; ob (o_sidx _ _) => d hd
    rw [hp, Nat.add_comm] at hd
    ob (h.plus (ht _ hk _ lt d hd)) => r h; oend
    exact ⟨hk, ‹_›, rfl, h.mono (by rw [Nat.mul_succ]; omega) (by rw [sum_range_succ, hx, hq, U8.cast_Usize_val_eq, hr _ _ hb, Nat.add_assoc])⟩
  · oend; rwa [show n.val = k.val by scalar_tac]

variable (bytes : Rows) (skip : Usize) (h : All totals.val c v) (ht : Tables tables.val n.val size.val e t)
include h ht

theorem rows_picks_spec : field_digits.rows_picks totals n unit size tables bytes skip ⦃ r =>
    All r.val (c + e * n.val) fun i => v i + ∑ k ∈ range n.val, t k (bytes.byte i (skip.val + k) / unit.val % size.val) ⦄ok := by
  unfold field_digits.rows_picks; ob (o_mul _ _) => m hm; ob (o_assert _) => _ -; ob (o_add _ _) => first hf
  refine for_inv (fun m s => s.2.val = first.val + bytes.stride.val * m ∧ s.1.val.length = totals.val.length ∧ ∀ i d, s.1.val[i]? = some d →
    (m ≤ i → Holds d c (v i)) ∧ (i < m → Holds d (c + e * n.val) (v i + ∑ k ∈ range n.val, t k (bytes.byte i (skip.val + k) / unit.val % size.val))))
    ⟨rfl, rfl, fun i d m => ⟨fun _ => h i d m, nofun⟩⟩ ?_
  rintro i ⟨s, p⟩ - le ⟨hp, len, hs⟩
  dsimp only at hp len hs
  unfold field_digits.rows_picks_loop.body; for_next hi
  · ob (o_sidx _ _) => d hd; ob (o_add _ _) => _ -; ob (o_srange' _ _) => row ⟨-, -, hrow⟩
    refine ospec_bind (row_picks_spec row (byte := fun k => bytes.byte i.val (skip.val + k)) ((hs _ _ hd).1 le_rfl) ht (hm ▸ le_max m) fun k x hx => ?_) fun y hy => ?_
    · rw [hrow] at hx; rw [nats_of_some (some_of_part hx), Rows.byte]; congr 1; dsimp only; omega
    ob (o_supdate _ _ _) => r ⟨-, hr⟩; ob (o_add _ _) => q hq; oend
    refine ⟨hi, ‹_›, rfl, by rw [Nat.mul_succ]; dsimp only; omega, by simp [hr, len], fun j x hx => ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨ne, hx⟩ := of_set (hr ▸ hx)
    · exact ⟨by omega, fun _ => hy⟩
    · exact ⟨fun _ => (hs j x hx).1 (by omega), fun _ => (hs j x hx).2 (by omega)⟩
  · oend; exact fun j d m => (hs j d m).2 (by have := (List.getElem?_eq_some_iff.1 m).1; scalar_tac)

theorem picks_spec : field_digits.picks totals n unit size tables bytes skip ⦃ r =>
    All r.val (c + e * n.val) fun i => v i + ∑ k ∈ range n.val, t k (bytes.byte i (skip.val + k) / unit.val % size.val) ⦄ok := by
  have one (unit size) : field_digits.some_picks totals n unit size tables bytes skip = field_digits.rows_picks totals n unit size tables bytes skip :=
    ite_eq_right_iff.2 fun e => by rw [e]
  have : field_digits.picks totals n unit size tables bytes skip = field_digits.rows_picks totals n unit size tables bytes skip := by
    simp only [field_digits.picks, one, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with c c c c <;> first | rfl | rw [c.1, c.2]
  exact this ▸ rows_picks_spec bytes skip h ht
end

theorem spread_spec (tables : Slice Digits) (words : Slice field.F) : field_digits.spread tables words ⦃ r =>
    ∀ i < words.val.length, ∀ d, r.val[i]? = some d → ∃ x, words.val[i]? = some x ∧ Holds d 1 x.val ⦄ok := by
  refine for_inv (fun m r => ∀ i < m, ∀ d, r.val[i]? = some d → ∃ x, words.val[i]? = some x ∧ Holds d 1 x.val) nofun ?_
  rintro i s - le hs
  unfold field_digits.spread_loop.body; for_next hi
  · ob (o_sidx _ _) => x hx; ob (of_spec _) => d hd; ob (o_supdate _ _ _) => r ⟨-, hr⟩; oend
    refine ⟨hi, ‹_›, rfl, fun j hj y hy => ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨ne, hy⟩ := of_set (hr ▸ hy)
    exacts [⟨x, hx, hd⟩, hs j (by omega) y hy]
  · oend; exact fun j hj => hs j (by scalar_tac)

theorem all_picks_spec {totals : Slice Digits} (h : All totals.val 0 fun _ => 0) (len size : Usize) (words : Slice field.F) (o : Usize) (bytes : Rows) (tables) :
    field_digits.all_picks totals len size words o bytes tables ⦃ r =>
      All r.1.val len.val fun i => ∑ k ∈ range len.val, nats words.val (o.val + size.val * k + bytes.byte i k % size.val) ⦄ok := by
  refine loop_inv (fun s => s.2.2.val ≤ len.val ∧
    All s.1.val s.2.2.val fun i => ∑ k ∈ range s.2.2.val, nats words.val (o.val + size.val * k + bytes.byte i k % size.val)) ⟨Nat.zero_le _, h⟩ ?_
  rintro ⟨s, t, j⟩ ⟨le, h⟩
  dsimp only at le h ⊢
  unfold field_digits.all_picks_loop.body; split <;> rename_i lt <;> rw [UScalar.lt_equiv] at lt
  · ob (o_sub _ _) => d ⟨-, hd⟩; ob (min_spec _ _) => n hn; ob (o_mul _ _) => _ e1; ob (o_add _ _) => p hp; ob (o_mul _ _) => _ e2; ob (o_add _ _) => q hq
    ob (o_srange' _ _) => part ⟨-, room, hpart⟩; ob (spread_spec _ _) => t ht
    dsimp only at room hpart
    have ht : Tables t.val n.val size.val 1 fun k x => nats words.val (p.val + (size.val * k + x)) := fun k hk x hx d m => by
      obtain ⟨y, e, hy⟩ := ht _ (by have := (Nat.mul_add_lt_mul_of_lt_of_lt hk hx).trans_eq (Nat.mul_comm ..); rw [hpart, List.length_take, List.length_drop]; omega) d m
      rw [hpart] at e; exact hy.mono le_rfl (nats_of_some (some_of_part e))
    ob (picks_spec bytes j h ht) => r hr; ob (o_add _ _) => j' hj; oend
    refine ⟨by dsimp only; omega, hr.mono (by dsimp only; omega) fun i => ?_⟩
    simp [hj, sum_range_add, hp, e1, Nat.mul_add, Nat.add_assoc]
  · oend; rwa [show len.val = j.val by omega]

@[step] theorem pick_totals_spec (rows len size : Usize) (words : Slice field.F) (o : Usize) (bytes : Rows) :
    field_digits.pick_totals rows len size words o bytes ⦃ r => ∀ i d, r.val[i]? = some d →
      Exact d (∑ k ∈ range len.val, nats words.val (o.val + size.val * k + bytes.byte i k % size.val)) ⦄ok := by
  unfold field_digits.pick_totals; simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob (o_assert _) => _ short; ob (zeros_spec _) => v hv; ob (min_spec _ _) => _ -; ob (o_mul _ _) => _ -; ob (zeros_spec _) => _ -
  ob (all_picks_spec (totals := v.slice) hv _ _ _ _ _ _) => ⟨r, _⟩ hr; oend
  exact hr.mono (by scalar_tac) fun _ => rfl

/-! ## Subsets -/

/-- The sum of w over the bits of x. -/
def sumAt (w : ℕ → ℕ) (k x : ℕ) : ℕ := ∑ b ∈ range k, x / 2 ^ b % 2 * w b

/-- new has the n numbers g from place o on, and is old before that. -/
def Made (old new : List Digits) (o n c : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ j < o, new[j]? = old[j]?) ∧ ∀ i < n, ∀ d, new[o + i]? = some d → Holds d c (g i)

theorem Made.succ {old new o n c g d} (h : Made old new o n c g) (hd : Holds d c (g n)) : Made old (new.set (o + n) d) o (n + 1) c g := by
  refine ⟨fun j hj => by rw [List.getElem?_set_ne (by omega), h.1 j hj], fun i hi x hx => ?_⟩
  obtain ⟨e, rfl⟩ | ⟨ne, hx⟩ := of_set hx
  exacts [by rwa [show i = n by omega], h.2 i (by omega) x hx]

theorem Made.nothing {l o c g} : Made l l o 0 c g := ⟨fun _ _ => rfl, nofun⟩

theorem extend_spec {old} {tables : Slice Digits} {o n : Usize} {c g x w} (h : Made old tables.val o.val n.val c g) (hx : Holds x 1 w) :
    field_digits.extend tables o n x ⦃ r => Made tables.val r.val (o.val + n.val) n.val (c + 1) fun i => g i + w ⦄ok := by
  unfold field_digits.extend; ob (o_add _ _) => above ha
  refine for_inv (fun k s => Made tables.val s.val (o.val + n.val) k (c + 1) fun i => g i + w) .nothing ?_
  rintro i s - le m
  unfold field_digits.extend_loop.body; for_next hi
  · ob (o_add _ _) => p hp; ob (o_sidx _ _) => d hd
    rw [m.1 _ (by omega), hp] at hd
    ob ((h.2 _ hi d hd).plus hx) => y hy; ob (o_add _ _) => q hq; ob (o_supdate _ _ _) => r ⟨-, hr⟩; oend
    rw [hq, ha] at hr
    exact ⟨hi, ‹_›, rfl, hr ▸ m.succ hy⟩
  · oend; rwa [show i.val = n.val by scalar_tac] at m

theorem subset_table_spec (tables : Slice Digits) (o bits : Usize) (w : field_loop.View) (skip : Usize) :
    field_digits.subset_table tables o bits w skip ⦃ r =>
      Made tables.val r.val o.val (2 ^ bits.val) bits.val (sumAt (fun b => w.word (skip.val + b)) bits.val) ⦄ok := by
  unfold field_digits.subset_table; ob (of_spec _) => d hd; ob (o_supdate _ _ _) => s ⟨-, hs⟩
  have hd : Holds d 0 0 := fun _ => by have := hd (by decide); have : (0#u128).val = 0 := rfl; omega
  refine for_inv (fun k s => s.2.val = 2 ^ k ∧ Made tables.val s.1.val o.val (2 ^ k) k (sumAt (fun b => w.word (skip.val + b)) k))
    ⟨rfl, hs ▸ Made.nothing.succ (n := 0) hd⟩ ?_
  rintro k ⟨s, n⟩ - le ⟨hn, m⟩
  dsimp only at hn m
  unfold field_digits.subset_table_loop.body; for_next hk
  · ob (o_add _ _) => j hj; ob (entry_spec w _) => x ⟨hx, -⟩; ob (of_spec _) => y hy; ob (extend_spec (hn ▸ m) hy) => r hr; ob (o_mul _ _) => l hl; oend
    rw [hn] at hr hl
    refine ⟨hk, ‹_›, rfl, hl, fun j hj => (hr.1 j (by omega)).trans (m.1 j hj), fun i hi d e => ?_⟩
    by_cases c : i < 2 ^ k.val
    · exact (m.2 i c d (hr.1 (o.val + i) (by omega) ▸ e)).mono (by omega) (by simp [sumAt, sum_range_succ, Nat.div_eq_of_lt c])
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have lt : i < 2 ^ k.val := by omega
      refine (hr.2 i lt d (Nat.add_assoc .. ▸ e)).mono le_rfl ?_
      simp only [sumAt]; rw [sum_range_succ, bit_top lt, hx, hj, one_mul]
      exact congrArg (· + _) (sum_congr rfl fun b hb => by rw [bit_under (mem_range.1 hb)])
  · oend; rwa [show bits.val = k.val by scalar_tac]

theorem subset_tables_spec (tables : Slice Digits) (n : Usize) {bits size : Usize} (hs : size.val = 2 ^ bits.val) (w : field_loop.View) (skip : Usize) :
    field_digits.subset_tables tables n bits size w skip ⦃ r =>
      Tables r.val n.val size.val bits.val fun k => sumAt (fun b => w.word (skip.val + 8 * k + b)) bits.val ⦄ok := by
  refine for_inv (fun m r => Tables r.val m size.val bits.val fun k => sumAt (fun b => w.word (skip.val + 8 * k + b)) bits.val) nofun ?_
  rintro k s - le h
  unfold field_digits.subset_tables_loop.body; for_next hk
  · ob (o_mul _ _) => o ho; ob (o_mul _ _) => _ e1; ob (o_add _ _) => _ e2; ob (subset_table_spec _ _ _ w _) => r m; oend
    rw [ho, e2, e1, ← hs] at m
    refine ⟨hk, ‹_›, rfl, fun j hj x hx d e => ?_⟩
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
    exacts [h j lt x hx d (m.1 _ ((Nat.mul_add_lt_mul_of_lt_of_lt lt hx).trans_eq (Nat.mul_comm ..)) ▸ e), m.2 x hx d e]
  · oend; rwa [show n.val = k.val by scalar_tac]

theorem bit_part {x l k b : ℕ} (h : b < k) : x / 2 ^ l % 2 ^ k / 2 ^ b % 2 = x / 2 ^ (l + b) % 2 := by
  simp only [← Nat.toNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, h, decide_true, Bool.true_and, Nat.add_comm]

theorem add_part_spec {totals : Slice Digits} {c v} (h : All totals.val c v) {len : Usize} {w : field_loop.View} {bytes : Rows} {tables}
    (lowest unit bits size : Usize) (hu : unit.val = 2 ^ lowest.val) (hs : size.val = 2 ^ bits.val) :
    field_digits.add_part totals len w bytes lowest unit bits size tables ⦃ r => All r.1.val (c + bits.val * len.val) fun i =>
      v i + ∑ k ∈ range len.val, ∑ b ∈ range bits.val, bytes.byte i k / 2 ^ (lowest.val + b) % 2 * w.word (8 * k + (lowest.val + b)) ⦄ok := by
  refine loop_inv (fun s => s.2.2.val ≤ len.val ∧ All s.1.val (c + bits.val * s.2.2.val) fun i =>
    v i + ∑ k ∈ range s.2.2.val, ∑ b ∈ range bits.val, bytes.byte i k / 2 ^ (lowest.val + b) % 2 * w.word (8 * k + (lowest.val + b))) ⟨Nat.zero_le _, h⟩ ?_
  rintro ⟨s, t, j⟩ ⟨le, h⟩
  dsimp only at le h ⊢
  unfold field_digits.add_part_loop.body; split <;> rename_i lt <;> rw [UScalar.lt_equiv] at lt
  · ob (o_sub _ _) => d ⟨-, hd⟩; ob (min_spec _ _) => n hn; ob (o_mul _ _) => p hp; ob (o_add _ _) => q hq
    have hp : p.val = 8 * j.val := hp
    ob (subset_tables_spec _ _ hs w _) => t ht; ob (picks_spec bytes j h ht) => r hr; ob (o_add _ _) => j' hj; oend
    refine ⟨by dsimp only; omega, hr.mono (by dsimp only; rw [hj, Nat.mul_add]; omega) fun i => ?_⟩
    dsimp only; rw [hj, sum_range_add, Nat.add_assoc]
    refine congrArg _ (congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun b hb => ?_))
    rw [hu, hs, bit_part (mem_range.1 hb), show 8 * (j.val + k) + (lowest.val + b) = q.val + 8 * k + b by omega]
  · oend; rwa [show len.val = j.val by omega]

theorem sum_bits (byte w : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (8 * n), bitAt byte j * w j = ∑ k ∈ range n, ∑ b ∈ range 8, byte k / 2 ^ b % 2 * w (8 * k + b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    have := mem_range.1 hb
    rw [bitAt, show (8 * n + b) / 8 = n by omega, show (8 * n + b) % 8 = b by omega]

theorem add_parts_spec {totals : Slice Digits} (h : All totals.val 0 fun _ => 0) (len : Usize) (w : field_loop.View) (bytes : Rows) :
    field_digits.add_parts totals len w bytes ⦃ r =>
      All r.val (8 * len.val) fun i => ∑ b ∈ range (8 * len.val), bitAt (bytes.byte i) b * w.word b ⦄ok := by
  unfold field_digits.add_parts; simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, sum_bits]
  split
  · ob (zeros_spec _) => _ -
    ob (add_part_spec h 0#usize 1#usize 4#usize 16#usize rfl rfl) => ⟨s, _⟩ hs
    ob (add_part_spec hs 4#usize 16#usize 4#usize 16#usize rfl rfl) => ⟨r, _⟩ hr; oend
    exact hr.mono (by simp; omega) fun i => by simp [sum_range_add _ 4 4, sum_add_distrib]
  · ob (min_spec _ _) => _ -; ob (o_mul _ _) => _ -; ob (zeros_spec _) => _ -
    ob (add_part_spec h 0#usize 1#usize 8#usize 256#usize rfl rfl) => ⟨r, _⟩ hr; oend
    exact hr.mono (by simp) fun i => by simp

@[step] theorem subset_totals_spec (rows len : Usize) (w : field_loop.View) (bytes : Rows) :
    field_digits.subset_totals rows len w bytes ⦃ r => ∀ i d, r.val[i]? = some d →
      Exact d (∑ b ∈ range (8 * len.val), bitAt (bytes.byte i) b * w.word b) ⦄ok := by
  unfold field_digits.subset_totals; simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob (o_assert _) => _ short; ob (zeros_spec _) => v hv; ob (add_parts_spec (totals := v.slice) hv _ _ _) => r hr; oend
  exact hr.mono (by scalar_tac) fun _ => rfl

end FV.FieldDigits
