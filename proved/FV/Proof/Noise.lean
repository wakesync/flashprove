-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- noise.rs computes FV.Op.Noise.eval. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import FV.Gen.Funs
import FV.Op.Noise
import FV.Proof.Value
import FV.Proof.CoinLists
import FV.Proof.FieldVec
import FV.Proof.NoiseRun
import FV.Proof.Par
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
open FV.ByteIo (bytes)
open HashCore (le)
namespace FV.Noise
open Op.Noise (leadBy noiseBy)

theorem nats_eq (l : List Usize) (i) : nats l i = (l.map (·.val)).getD i 0 := by simp [nats]

theorem scaled_spec (values : Slice Usize) (first temperature : Usize) : noise.scaled values first temperature ⦃ r =>
    ∀ i < 65536, nats r.val i = nats values.val (first.val + i) * temperature.val / 256 ∧ nats r.val i < 32768 ⦄ok := by
  refine for_inv (fun k (s : Std.Array U16 65536#usize) => ∀ i < k, nats s.val i = nats values.val (first.val + i) * temperature.val / 256 ∧ nats s.val i < 32768)
    (fun _ h => absurd h (Nat.not_lt_zero _)) ?_
  rintro i s - - done
  unfold noise.scaled_loop.body; for_next hi
  · simp only [lift, bind_tc_ok]
    ob (o_add _ _) => a ha; ob (o_sidx _ _) => b hb; ob (o_mul _ _) => c hc; ob (o_div _ _) => x ⟨-, hx⟩; ob (o_assert _) => _ (small : x.val < 32768)
    ob (o_aupdate _ _ _) => r ⟨-, hr⟩; oend
    refine ⟨hi, ‹_›, rfl, fun k hk => ?_⟩
    by_cases same : i.val = k
    · subst same
      rw [← ha, ← nats_of_some hb, ← hc, nats, hr, List.getElem?_set_self (by simpa using hi)]
      have e : (UScalar.cast .U16 x).val = x.val := (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt (small.trans (by decide)))
      exact ⟨e.trans hx, e.trans_lt small⟩
    · rw [nats, hr, List.getElem?_set_ne same]; exact done k (by omega)
  · oend; exact fun k hk => done k (by scalar_tac)

/-- The number with these words of 32 bits, the lowest first. -/
def joined (l : List ℕ) : ℕ := l.foldr (fun word rest => word + 2 ^ 32 * rest) 0
theorem byte_joined {b : ℕ} (hb : b < 4) : ∀ {l : List ℕ} (k), (∀ j ≤ k, l.getD j 0 < 2 ^ 32) →
    joined l / 2 ^ (32 * k) / 2 ^ (8 * b) % 256 = l.getD k 0 / 2 ^ (8 * b) % 256
  | [], _, _ => by simp [joined]
  | x :: l, 0, _ => by rw [show joined (x :: l) = x + 2 ^ 32 * joined l from rfl, List.getD_cons_zero]; interval_cases b <;> omega
  | x :: l, k + 1, h => by
    have : x < 2 ^ 32 := h 0 (by omega)
    rw [show joined (x :: l) = x + 2 ^ 32 * joined l from rfl, mul_add, add_comm (32 * k), pow_add, ← Nat.div_div_eq_div_mul,
      show (x + 2 ^ 32 * joined l) / 2 ^ (32 * 1) = joined l by omega]
    exact byte_joined hb k fun j hj => h (j + 1) (by omega)

theorem seed_of_spec (prompt : Slice Usize) : noise.seed_of prompt ⦃ r => bytes r.val = le 32 (joined ((prompt.val.map (·.val)).tail.take 8)) ⦄ok := by
  have word {j} (h : j < 8) : ((prompt.val.map (·.val)).tail.take 8).getD j 0 = nats prompt.val (1 + j) := by simp [nats, h, add_comm]
  generalize (prompt.val.map (·.val)).tail.take 8 = l at word
  refine for_inv (fun k (s : Std.Array U8 32#usize) => (bytes s.val).take k = le k (joined l) ∧ ∀ j, 4 * j < k → l.getD j 0 < 2 ^ 32) ⟨rfl, by simp⟩ ?_
  rintro i s - top ⟨done, short⟩
  unfold noise.seed_of_loop.body; for_next hi
  · simp only [lift, bind_tc_ok]
    ob (o_div _ _) => a ⟨-, ha⟩; ob (o_add _ _) => b hb; ob (o_sidx _ _) => x hx; ob (o_assert _) => _ small
    ob (o_rem _ _) => c ⟨-, hc⟩; ob (o_mul _ _) => d hd; ob (o_shr _ _) => y ⟨-, hy⟩; ob (o_aupdate _ _ _) => r ⟨-, hr⟩; oend
    have under : i.val < 32 := hi
    have wide : (UScalar.cast .U64 x).val = x.val := by simp
    have value : l.getD (i.val / 4) 0 = x.val := by rw [word (by omega), nats_of_some hx, hb, ha]; rfl
    have more (j) (h : 4 * j < i.val + 1) : l.getD j 0 < 2 ^ 32 := by
      by_cases old : 4 * j < i.val
      · exact short j old
      · rw [show j = i.val / 4 by omega, value]; scalar_tac
    refine ⟨hi, ‹_›, rfl, ?_, more⟩
    have byte := byte_joined (b := i.val % 4) (by omega) (i.val / 4) fun j hj => more j (by omega)
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (i.val / 4) + 8 * (i.val % 4) = 8 * i.val by omega, value] at byte
    rw [hr, bytes, List.map_set, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by simpa using under),
      le, List.range_succ, List.map_append]
    refine congrArg₂ _ done (congrArg (· :: []) (UInt8.toNat_inj.1 ?_))
    rw [ByteIo.toNat_u8, UScalar.cast_val_eq, hy, wide, hd, hc]
    simpa [Nat.shiftRight_eq_div_pow] using byte.symm
  · oend; rwa [show i.val = 32 by scalar_tac, List.take_of_length_le (by simp)] at done

theorem vanishes_spec (w : Slice field.F) : noise.vanishes w ⦃ r => r = true → ∀ v, zs w.val v = 0 ⦄ok := by
  refine for_inv0 (fun k => ∀ v < k, zs w.val v = 0) (by simp) ?_
  rintro i - - done
  unfold noise.vanishes_loop.body; for_next hi
  · ob (o_sidx _ _) => x hx; ob (is_zero_spec _) => b hb
    split <;> oend
    · exact ⟨hi, ‹_›, rfl, Nat.forall_lt_succ_right.2 ⟨done, by rw [← zs_of_some hx]; simp_all⟩⟩
    · simp
  · oend; exact fun _ v => (lt_or_ge v i.val).elim (done v) fun h => zs_past (by scalar_tac)

theorem running_spec (w : Slice field.F) : noise.running w ⦃ r => ∀ {k x}, r.val[k]? = some x → z x = ∑ v ∈ range k, zs w.val v ⦄ok := by
  unfold noise.running
  ob (o_add _ _) => _ -; ob (o_push _ _) => first hfirst
  refine for_inv (fun k (s : alloc.vec.Vec field.F × field.F) => s.1.val.map z = (List.range (k + 1)).map (∑ v ∈ range ·, zs w.val v) ∧
    z s.2 = ∑ v ∈ range k, zs w.val v) (by simp [hfirst, z]) ?_
  rintro i ⟨s, sum⟩ - - ⟨done, hsum⟩
  unfold noise.running_loop.body; for_next hi
  · ob (o_sidx _ _) => x hx; ob (Field.add_spec _ _) => y hy; ob (o_push _ _) => r hr; oend
    rw [hsum, zs_of_some hx, ← sum_range_succ] at hy
    exact ⟨hi, ‹_›, rfl, by rw [List.range_succ, List.map_append, ← done]; simp [hr, hy], hy⟩
  · oend; intro k x hx
    have := congrArg (·[k]?) done
    by_cases h : k < i.val + 1 <;> simp [hx, h] at this
    exact this

/-- Entry v of the vector that has these two factors. -/
def weight (high low : Slice field.F) (v : ℕ) : Z := zs high.val (v / low.val.length) * zs low.val (v % low.val.length)

theorem sum_weight {high low : Slice field.F} (wide : 0 < low.val.length) (h : ℕ) {l} (hl : l ≤ low.val.length) :
    ∑ v ∈ range (low.val.length * h + l), weight high low v =
      (∑ v ∈ range h, zs high.val v) * ∑ v ∈ range low.val.length, zs low.val v + zs high.val h * ∑ v ∈ range l, zs low.val v := by
  have part (h) {l} (hl : l ≤ low.val.length) : ∑ v ∈ range l, weight high low (low.val.length * h + v) = zs high.val h * ∑ v ∈ range l, zs low.val v := by
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have under := (mem_range.1 hv).trans_le hl
    rw [weight, Nat.mul_add_div wide, Nat.mul_add_mod, Nat.div_eq_of_lt under, Nat.mod_eq_of_lt under, add_zero]
  rw [sum_range_add, part h hl, add_left_inj]
  induction h with
  | zero => simp
  | succ h ih => rw [mul_add_one, sum_range_add, ih, part h le_rfl, sum_range_succ, add_mul]

theorem before_spec {high low a b : Slice field.F} (ha : ∀ {k x}, a.val[k]? = some x → z x = ∑ v ∈ range k, zs high.val v)
    (hb : ∀ {k x}, b.val[k]? = some x → z x = ∑ v ∈ range k, zs low.val v) (n : Usize) :
    noise.before a b low.len n ⦃ r => z r = ∑ v ∈ range n.val, weight high low v ⦄ok := by
  unfold noise.before
  ob (o_div _ _) => h ⟨wide, hh⟩; ob (o_rem _ _) => l ⟨-, hl⟩; ob (o_sidx _ _) => x hx; ob (o_sidx _ _) => y hy; ob (Field.mul_spec _ _) => whole hwhole
  replace wide : 0 < low.val.length := by scalar_tac
  rw [Slice.len_val] at hh hl hy
  rw [← Nat.div_add_mod n.val low.val.length, sum_weight wide _ (Nat.mod_lt _ wide).le, ← hh, ← hl, ← ha hx, ← hb hy, ← hwhole]
  split
  · oend; subst l; simp
  · ob (o_add _ _) => k hk; ob (o_sidx _ _) => u hu; ob (Field.sub_spec _ _) => d hd; ob (o_sidx _ _) => v hv; ob (Field.mul_spec _ _) => part hpart
    refine ospec_mono (Field.add_spec _ _) fun r hr => ?_
    rw [hr, hpart, hd, hb hv, ha hu, ha hx, hk]; simp [sum_range_succ]

theorem laid_spec (high low : Slice field.F) (n : Usize) :
    noise.laid high low n ⦃ r => r.val.length = n.val ∧ ∀ v < n.val, zs r.val v = weight high low v ⦄ok := by
  refine ospec_mono (CoinLists.listed_spec z (weight high low) fun v _ => ?_) fun r hr => ⟨hr.length, fun v hv => ?_⟩
  · closure
    ob (o_div _ _) => h ⟨-, hh⟩; ob (o_sidx _ _) => x hx; ob (o_rem _ _) => l ⟨-, hl⟩; ob (o_sidx _ _) => y hy
    refine ospec_mono (Field.mul_spec _ _) fun r hr => ?_
    rw [hr, zs_of_some hx, zs_of_some hy, hh, hl, Slice.len_val, weight]
  · have there := List.getElem?_eq_getElem (hr.length ▸ hv : v < r.val.length)
    rw [← zs_of_some there, hr.get there]

theorem spread_one (o n : ℕ) (g : ℕ → Z) (k) : spread o 1 n g k = if o ≤ k ∧ k - o < n then g (k - o) else 0 := by
  split <;> rename_i h
  · rw [← spread_at (o := o) (g := g) one_pos h.2]; congr 1; omega
  · exact spread_other fun i _ => by omega

theorem least_spec (a b) : noise.least a b ⦃ r => r.val = min a.val b.val ⦄ok := by unfold noise.least; split <;> oend <;> scalar_tac

theorem sum_runs (size n : ℕ) (g : ℕ → Z) : ∑ k ∈ range n, ∑ l ∈ range size, g (size * k + l) = ∑ v ∈ range (size * n), g v := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, mul_add_one, sum_range_add]
theorem sum_past {l : List field.F} {o m n} (le : m ≤ n) (past : m < n → l.length ≤ o + m) (g : ℕ → Z) :
    ∑ v ∈ range n, zs l (o + v) * g v = ∑ v ∈ range m, zs l (o + v) * g v :=
  (sum_subset (range_subset_range.2 le) fun v a b => by rw [mem_range] at a b; rw [zs_past (by omega), zero_mul]).symm
theorem zs_part (l : List field.F) (o) {n i} (h : i < n) : zs ((l.drop o).take n) i = zs l (o + i) := by simp [zs, h]

theorem add_table_spec (out : Slice field.F) (o n : Usize) (table : Slice field.F) :
    noise.add_table out o n table ⦃ r => Added out.val r.val (spread o.val 1 n.val (zs table.val)) ⦄ok := by
  refine accumulate_spec (d := 1#usize) fun i x _ => ?_
  closure; ob (o_sidx _ _) => y hy
  exact ospec_mono (Field.add_spec _ _) fun r hr => by rw [hr, zs_of_some hy]

theorem add_ties_spec {high low a b : Slice field.F} (ha : ∀ {k x}, a.val[k]? = some x → z x = ∑ v ∈ range k, zs high.val v)
    (hb : ∀ {k x}, b.val[k]? = some x → z x = ∑ v ∈ range k, zs low.val v) (out) (o n : Usize) (output) : noise.add_ties out o a b low.len n output ⦃ r =>
    Added out.val r.val (spread o.val 1 output.val.length fun i => ∑ v ∈ range n.val, (if v < nats output.val i then 1 else 0) * weight high low v) ⦄ok := by
  refine accumulate_spec (d := 1#usize) (n := output.len) fun i x _ => ?_
  closure; ob (o_sidx _ _) => next hnext; ob (least_spec _ _) => m hm; ob (before_spec ha hb _) => y hy
  refine ospec_mono (Field.add_spec _ _) fun r hr => ?_
  rw [hr, hy, ← nats_of_some hnext, hm, show range (min next.val n.val) = (range n.val).filter (· < next.val) by ext; simp [and_comm], sum_filter]
  simp

section
variable {r : noise.Rows} {S : ℕ} (hS : bytes r.seed.val = le 32 S) (small : ∀ i < 65536, nats r.table.val i < 32768) (out : Slice field.F) (o : Usize)
  (high : Slice field.F) {low : Slice field.F} {part : ℕ} {d : Std.Array U128 128#usize}
  (hd : ∀ i < 128, nats d.val i = nats (ty := .U128) low.val (128 * part + NoiseRun.token i))

/-- The noise of row i at token v. -/
abbrev N (r : noise.Rows) (S i v : ℕ) : Z := NoiseRun.noise r.table S (r.first.val + i) v
/-- That of a run of tokens, under a part of low. -/
def runSum (r : noise.Rows) (S : ℕ) (low : Slice field.F) (part i run : ℕ) : Z := ∑ v ∈ range 128, zs low.val (128 * part + v) * N r S i (128 * run + v)
include hS

theorem add_own_spec (all output) : noise.add_own out o r all output ⦃ s =>
    Added out.val s.val (spread o.val 1 r.n.val fun i => -(N r S i (nats output.val i) * z all)) ⦄ok := by
  refine accumulate_spec (d := 1#usize) fun i x _ => ?_
  closure; ob (o_add _ _) => t ht; ob (o_sidx _ _) => next hnext; ob (NoiseRun.noise_at_spec hS _ _ _) => own hown
  ob (of_u64_spec _) => b hb; ob (Field.mul_spec _ _) => c hc
  exact ospec_mono (Field.sub_spec _ _) fun s hs => by rw [hs, hc, hb, hown, ← nats_of_some hnext, ht, sub_eq_add_neg]

include small hd

theorem add_run_spec (f) (run : Usize) : noise.add_run out r d f run ⦃ s => Added out.val s.val (spread 0 1 r.n.val fun i => z f * runSum r S low part i run.val) ⦄ok := by
  refine accumulate_spec (o := 0#usize) (d := 1#usize) fun i x _ => ?_
  closure; ob (o_add _ _) => t ht; ob (NoiseRun.weighed_spec hS small _ _ _) => y hy
  refine ospec_mono (mul_add_spec _ _ _) fun s hs => ?_
  rw [hs, hy, add_comm, runSum, ← NoiseRun.sum_token fun v => zs low.val (128 * part + v) * N r S i.val (128 * run.val + v), ht]
  refine congrArg (z x + z f * ·) (sum_congr rfl fun k hk => ?_)
  rw [hd k (mem_range.1 hk), mul_comm, nats, zs, List.getD_eq_getElem?_getD]; cases low.val[128 * part + NoiseRun.token k]? <;> rfl

theorem share_spec (first step k : Usize) : noise.share r d high first step k ⦃ s => ∀ i < r.n.val,
    zs s.val i = ∑ h ∈ range 16, zs high.val (16 * k.val + h) * runSum r S low part i (first.val + step.val * (16 * k.val + h)) ⦄ok := by
  unfold noise.share
  ob (FieldVec.zeros_spec _) => zero hz; ob (o_mul _ _) => a (ha : _ = 16 * _); ob (o_add _ _) => b (hb : _ = _ + 16); ob (least_spec _ _) => c (hc : _ = min _ high.val.length)
  rw [← ha]
  refine for_inv (fun j (s : alloc.vec.Vec field.F) => ∀ i < r.n.val,
    zs s.val i = ∑ h ∈ range (j - a.val), zs high.val (a.val + h) * runSum r S low part i (first.val + step.val * (a.val + h))) (by simp [hz]) ?_
  rintro j s le top done
  simp only [noise.share_loop.body, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]; for_next hj
  · ob (o_sidx _ _) => f hf; ob (o_mul _ _) => p hp; ob (o_add _ _) => q hq; ob (add_run_spec hS small _ hd _ _) => t (ht : Added s.val _ _); oend
    refine ⟨hj, ‹_›, rfl, fun i hi => (ht.entry i).trans ?_⟩
    rw [spread_one, if_pos (by omega), done i hi, Nat.succ_sub le, sum_range_succ, Nat.add_sub_cancel' le, zs_of_some hf, hq, hp]; rfl
  · oend; exact fun i hi => (done i hi).trans (sum_past (by omega) (by omega) _).symm

theorem add_part_spec (first step : Usize) : noise.add_part out o r d high first step ⦃ s => Added out.val s.val (spread o.val 1 r.n.val fun i =>
    ∑ h ∈ range high.val.length, zs high.val h * runSum r S low part i (first.val + step.val * h)) ⦄ok := by
  unfold noise.add_part
  ob (o_add _ _) => a (ha : _ = high.val.length + 15); ob (o_div _ _) => n ⟨-, (hn : _ = _ / 16)⟩
  let g (i h : ℕ) := zs high.val h * runSum r S low part i (first.val + step.val * h)
  ob (Par.map_spec (fun k (s : alloc.vec.Vec field.F) => ∀ i < r.n.val, zs s.val i = ∑ h ∈ range 16, g i (16 * k + h))
    fun k _ => by closure; exact share_spec hS small high hd _ _ _) => shares hs
  have count : n.val = shares.val.length := by simpa using hs.length_eq
  refine for_inv (fun k (s : Slice field.F) => Added out.val s.val (spread o.val 1 r.n.val fun i => ∑ h ∈ range (16 * k), g i h)) (.nothing fun _ => by simp [spread]) ?_
  rintro k s - - done
  unfold noise.add_part_loop.body; for_next hk
  · ob (o_vidx _ _) => v hv; ob (add_table_spec _ _ _ _) => t ht; oend
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hv
    have := hs.get (i := k.val) (by simpa [count]) lt
    refine ⟨hk, ‹_›, rfl, done.trans ht (spread_add fun i hi => ?_)⟩
    rw [mul_add_one, sum_range_add, o_deref]; exact congrArg _ (by simpa using this i hi)
  · oend
    refine done.congr (congrFun (congrArg _ (funext fun i => ?_)))
    simpa using sum_past (l := high.val) (o := 0) (m := high.val.length) (n := 16 * k.val) (by scalar_tac) (by simp) _
omit hd

theorem add_blocks_spec (low : Slice field.F) (first : Usize) : noise.add_blocks out o r high low first ⦃ s => Added out.val s.val (spread o.val 1 r.n.val fun i =>
    ∑ h ∈ range high.val.length, ∑ l ∈ range low.val.length, zs low.val l * (zs high.val h * N r S i (128 * (first.val + (low.val.length + 127) / 128 * h) + l))) ⦄ok := by
  unfold noise.add_blocks
  ob (o_add _ _) => a (ha : _ = low.val.length + 127); ob (o_div _ _) => parts ⟨-, (hp : _ = _ / 128)⟩
  rw [← ha, ← hp]
  refine for_inv (fun k (s : Slice field.F) => Added out.val s.val (spread o.val 1 r.n.val fun i => ∑ h ∈ range high.val.length, ∑ l ∈ range (128 * k),
    zs low.val l * (zs high.val h * N r S i (128 * (first.val + parts.val * h) + l)))) (.nothing fun _ => by simp [spread]) ?_
  rintro k s - - done
  unfold noise.add_blocks_loop.body; for_next hk
  · ob (o_mul _ _) => b (hb : _ = 128 * _); ob (o_add _ _) => c (hc : _ = _ + 128); ob (least_spec _ _) => e (he : _ = min _ low.val.length)
    ob (o_srange' _ _) => w ⟨-, -, hw⟩; ob (vanishes_spec _) => nothing zero
    split
    · oend
      refine ⟨hk, ‹_›, rfl, done.congr (congrFun (congrArg _ (funext fun i => sum_congr rfl fun h _ => ?_)))⟩
      rw [mul_add_one, sum_range_add, sum_past (m := e.val - b.val) (by omega) (by omega), left_eq_add]
      exact sum_eq_zero fun v hv => by rw [← hb, ← zs_part _ _ (mem_range.1 hv), ← hw, zero ‹_›, zero_mul]
    · ob (NoiseRun.weights_spec _ _) => d hd; ob (o_add _ _) => q hq; ob (add_part_spec hS small _ _ _ hd _ _) => t ht; oend
      refine ⟨hk, ‹_›, rfl, done.trans ht (spread_add fun i _ => ?_)⟩
      rw [← sum_add_distrib]; refine sum_congr rfl fun h _ => ?_
      rw [mul_add_one, sum_range_add, runSum, mul_sum, hq]
      exact congrArg _ (sum_congr rfl fun v _ => by rw [mul_left_comm]; congr 3; ring)
  · oend
    refine done.congr (congrFun (congrArg _ (funext fun i => sum_congr rfl fun h _ => ?_)))
    simpa using sum_past (l := low.val) (o := 0) (m := low.val.length) (n := 128 * k.val) (by omega) (by simp) _

theorem add_noise_spec (low : Slice field.F) (n : Usize) : noise.add_noise out o r high low n ⦃ s =>
    Added out.val s.val (spread o.val 1 r.n.val fun i => ∑ v ∈ range n.val, N r S i v * weight high low v) ⦄ok := by
  simp only [noise.add_noise, lift, bind_tc_ok]
  ob (o_rem _ _) => a ⟨-, (ha : _ = low.val.length % 128)⟩
  split
  · ob (o_div _ _) => h ⟨(wide : low.val.length ≠ 0), (hh : _ = _ / low.val.length)⟩; ob (o_rem _ _) => l ⟨-, (hl : _ = _ % low.val.length)⟩
    ob (o_srange' _ _) => x ⟨-, (room : h.val ≤ high.val.length), (hx : _ = (List.drop 0 _).take h.val)⟩; ob (add_blocks_spec hS small _ _ _ _ _) => s hs
    ob (o_add _ _) => b (hb : _ = _ + 1); ob (least_spec _ _) => c (hc : _ = min _ high.val.length); ob (o_srange' _ _) => y ⟨-, -, (hy : _ = (List.drop h.val _).take (c.val - h.val))⟩
    ob (o_srange' _ _) => w ⟨-, (fits : l.val ≤ low.val.length), (hw : _ = (List.drop 0 _).take l.val)⟩
    ob (o_div _ _) => p ⟨-, (hp : _ = low.val.length / 128)⟩; ob (o_mul _ _) => q hq
    refine ospec_mono (add_blocks_spec hS small _ _ _ _ _) fun t ht => hs.trans ht (spread_add fun i _ => ?_)
    have even : low.val.length = 128 * p.val := by subst a; change 0 = _ at ha; omega
    have at_ (h) {v} (hv : v < low.val.length) : weight high low (low.val.length * h + v) = zs high.val h * zs low.val v := by
      rw [weight, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv, add_zero]
    rw [← Nat.div_add_mod n.val low.val.length, ← hh, ← hl, sum_range_add, ← sum_runs, show x.val.length = h.val by simpa [hx], show w.val.length = l.val by simpa [hw]]
    congr 1
    · refine sum_congr rfl fun k hk => sum_congr rfl fun v hv => ?_
      rw [at_ _ (mem_range.1 hv), hx, zs_part _ _ (mem_range.1 hk), show (low.val.length + 127) / 128 = p.val by omega, even]
      simp only [UScalar.ofNatCore_val_eq, zero_add, mul_assoc]; ring
    · rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
      rw [at_ _ ((mem_range.1 hv).trans_le fits), hw, zs_part _ _ (mem_range.1 hv), ← mul_sum, show y.val.length = c.val - h.val by simp [hy]; omega,
        sum_congr rfl fun k hk => by rw [hy, zs_part _ _ (mem_range.1 hk)], ← sum_past (n := 1) (by omega) (by omega), hq, even]
      simp only [sum_range_one, mul_zero, zero_add, add_zero, mul_assoc]; ring
  · ob (laid_spec _ _ _) => w ⟨length, hw⟩
    refine ospec_mono (add_blocks_spec hS small _ _ _ _ _) fun t ht => ht.congr (congrFun (congrArg _ (funext fun i => ?_)))
    simp only [Array.val_to_slice, Array.make_val, o_deref, length, List.length_singleton, sum_range_one]
    exact sum_congr rfl fun v hv => by rw [hw v (mem_range.1 hv)]; simp [zs, z, mul_comm]
end

/-- Row t's entry, for a request with these words, when next is the token that follows. -/
def lead (words prompt : Slice Usize) (high low : Slice field.F) (n t next : ℕ) : Z := let r := KL.Ends.request (prompt.val.map (·.val)) []
  ∑ v ∈ range n, leadBy (noiseBy ((words.val.map (·.val)).drop 5) r.seed r.temperature t) next v * weight high low v

theorem add_leads_spec (out : Slice field.F) (o first : Usize) (words prompt output : Slice Usize) (high low : Slice field.F) (n : Usize) :
    noise.add_leads out o first words prompt output high low n ⦃ s =>
      Added out.val s.val (spread o.val 1 output.val.length fun i => lead words prompt high low n.val (first.val + i) (nats output.val i)) ⦄ok := by
  simp only [noise.add_leads, lead, lift, bind_tc_ok]
  ob (o_sidx _ _) => T hT; ob (running_spec _) => highs hhigh; ob (running_spec _) => lows hlow
  rw [← o_deref] at hhigh hlow
  ob (add_ties_spec hhigh hlow _ _ _ _) => s ties
  set r := KL.Ends.request (prompt.val.map (·.val)) []
  have heat : r.temperature = T.val := ((nats_of_some hT).trans (nats_eq ..)).symm
  split
  · ob (scaled_spec _ _ _) => table htable; ob (seed_of_spec _) => seed (hS : _ = le 32 r.seed); ob (before_spec hhigh hlow _) => all hall
    ob (add_own_spec hS _ _ _ _) => t own
    refine ospec_mono (add_noise_spec hS (fun i hi => (htable i hi).2) _ _ _ _ _) fun u rest => ?_
    have same : NoiseRun.noise table r.seed = noiseBy ((words.val.map (·.val)).drop 5) r.seed r.temperature := by
      funext t v
      rw [NoiseRun.noise, (htable _ (KL.Ends.slot_lt _)).1, noiseBy, heat, nats_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; rfl
    refine (ties.trans own (spread_add fun i _ => rfl)).trans rest (spread_add fun i _ => ?_)
    simp only [N, same, hall, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => by simp only [leadBy]; push_cast; ring
  · oend
    have cold : r.temperature = 0 := by rw [heat]; scalar_tac
    exact ties.congr fun k => by simp [leadBy, noiseBy, cold]

theorem add_some_spec (out : Slice field.F) (start : Usize) (words prompt output : Slice Usize) (high low : Slice field.F) (n : Usize) :
    noise.add_some out start words prompt output high low n ⦃ s => ∃ first, prompt.val.length = first + 11 ∧ Added out.val s.val fun t =>
      if (nats words.val 65541 ≤ t ∧ t < out.val.length) ∧ start.val + first ≤ t ∧ t - (start.val + first) < output.val.length
      then lead words prompt high low n.val (t - start.val) (nats output.val (t - (start.val + first))) else 0 ⦄ok := by
  have under (p o n) : noise.under p o n ⦃ r => r.val = min (p.val - o.val) n.val ⦄ok := by
    unfold noise.under; ob (least_spec _ _) => a ha; ob (o_sub _ _) => b ⟨-, hb⟩
    exact ospec_mono (least_spec _ _) fun r hr => by omega
  unfold noise.add_some
  ob (o_sub _ _) => first hfirst; ob (o_add _ _) => o ho
  ob (show _ ⦃ (r : Usize) => r.val = nats words.val 65541 ⦄ok by
    split
    · exact ospec_mono (o_sidx _ _) fun _ => nats_of_some
    · oend; rw [nats, List.getElem?_eq_none (by scalar_tac)]; rfl) => lo hlo
  ob (under _ _ _) => a (ha : _ = min _ output.val.length); ob (under _ _ _) => b (hb : _ = min (out.val.length - _) output.val.length)
  split <;> rename_i some <;> rw [UScalar.lt_equiv] at some
  · ob (o_add _ _) => p hp; ob (o_add _ _) => q hq; ob (o_srange' _ _) => part ⟨-, -, (hpart : _ = (List.drop a.val _).take (b.val - a.val))⟩
    refine ospec_mono (add_leads_spec _ _ _ _ _ _ _ _ _) fun s hs => ⟨first.val, by scalar_tac, hs.congr fun t => ?_⟩
    rw [spread_one, show part.val.length = b.val - a.val by simp [hpart]; omega]
    refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
    rw [show q.val + (t - p.val) = t - start.val by omega, show t - (start.val + first.val) = a.val + (t - p.val) by omega, hpart, nats, nats,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · oend; exact ⟨first.val, by scalar_tac, .nothing fun t => if_neg (by omega)⟩

theorem table_eq {l : List field.F} {n} {g : ℕ → Z} (length : l.length = n) (h : ∀ t < n, zs l t = g t) : Val.prime (l.map z) = Val.table .F n g :=
  congrArg Val.prime (List.ext_getElem (by simp [length]) fun t a _ => by
    rw [List.length_map] at a; simpa [zs, a] using h t (length ▸ a))

@[step] theorem times_spec (x : value.Args) (w : Slice Usize) : noise.times x w ⦃ v => v.abs = Op.Noise.eval x.vals (w.val.map (·.val)) ⦄ok := by
  unfold noise.times
  ob (o_sidx _ _) => columns hcolumns; ob (o_sidx _ _) => n hn; ob (o_assert _) => _ fits
  ob (Value.get_spec _ _) => x3 h3; ob (Value.fs_spec _) => high hhigh; ob (o_sidx _ _) => width hwidth; ob (o_assert _) => _ wide
  ob (Value.get_spec _ _) => x4 h4; ob (Value.fs_spec _) => all hall; ob (o_srange _ _) => low ⟨-, room, hlow⟩
  ob (o_sidx _ _) => rows hrows; ob (FieldVec.zeros_spec _) => out hout; ob (vanishes_spec _) => b zero
  simp only [UScalar.ofNatCore_val_eq] at hcolumns hn hrows hwidth h3 h4
  have length : low.val.length = width.val := by simpa [hlow] using room
  have weights (g : ℕ → ℤ) (c : Prop) [Decidable c] : ∑ v ∈ range columns.val, ((if c ∧ v < n.val then g v else 0 : ℤ) : Z) *
      (x3.abs.f (v / width.val) * x4.abs.f (v % width.val)) = if c then ∑ v ∈ range n.val, g v * weight high low v else 0 := by
    split; swap; simp [*]
    rw [← sum_subset (range_subset_range.2 (show n.val ≤ columns.val from fits)) fun v _ hv => by simp [mem_range.not.1 hv]]
    exact sum_congr rfl fun v hv => by
      simp [← Value.zs_eq hall, ← Value.zs_eq hhigh, weight, length, mem_range.1 hv, ‹c›,
        show zs low.val (v % width.val) = zs all.val (v % width.val) by simp [zs, hlow, Nat.mod_lt v (show 0 < width.val from wide)]]
  simp only [Op.Noise.eval, ← nats_eq, ← nats_of_some hcolumns, ← nats_of_some hn, ← nats_of_some hrows, ← nats_of_some hwidth, ← h3, ← h4,
    Op.Noise.entryBy, ← and_assoc, weights]
  split
  · oend; exact table_eq (by simp [hout]) fun t _ => by simp [hout, weight, zero ‹_›]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob (Value.get_spec _ _) => x0 h0; ob (Value.nats_spec _) => slots hslots; ob (o_sidx _ _) => slot hslot; ob (o_sidx _ _) => spans hspans
  ob (o_rem _ _) => span ⟨-, hspan⟩; ob (o_mul _ _) => o ho
  ob (Value.get_spec _ _) => x1 h1; ob (Value.nats_spec _) => prompt hprompt; ob (Value.get_spec _ _) => x2 h2; ob (Value.nats_spec _) => output houtput
  ob (add_some_spec _ _ _ _ _ _ _ _) => s ⟨first, hfirst, added⟩; oend
  simp only [UScalar.ofNatCore_val_eq] at h0 h1 h2 hslot hspans ho
  rw [← h0, ← h1, ← h2, ← hprompt, ← houtput, ← Value.nat_eq hslots, ← nats_of_some hslot, ← nats_of_some hspans, ← hspan, ← ho]
  change Added out.val _ _ at added
  refine table_eq (l := s.val) (by simp [added.length, hout]) fun t ht => ?_
  set r := KL.Ends.request (prompt.val.map (·.val)) (output.val.map (·.val)) with hr
  have asked : r.promptLength = first + 1 := by simp [hr, KL.Ends.request, hfirst]
  have whole : r.length = first + 1 + output.val.length := by simp [hr, KL.Ends.request, KL.Ends.Request.length, hfirst]
  have next (i) : r.token (first + i + 1) = nats output.val i := by
    rw [nats_eq, hr, KL.Ends.Request.token, KL.Ends.request, List.getD_append_right _ _ _ _ (by simp [hfirst])]; simp [hfirst]
  rw [added.entry, hout, zs_zeros, zero_add, show out.slice.val.length = rows.val by rw [← List.length_replicate (n := rows.val), ← hout]; rfl, eq_comm, ← ite_not, ← ite_and]
  refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
  rw [← next, show first + (t - (o.val + first)) = t - o.val by omega]; rfl
end FV.Noise
