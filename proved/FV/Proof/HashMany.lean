-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- hash_many.rs computes KL.Hash.blake true of each message. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.HashLanes
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Blake FV.Simd FV.Hash FV.HashLanes
namespace FV.HashMany

section
variable (m : hash_many.Messages)
def headOf (i : ℕ) : List UInt8 := ((bytes m.heads.val).drop (i * m.stride.val)).take m.size.val
def tailOf (i : ℕ) : List UInt8 := ((bytes m.tails.val).drop (i * m.extra.val)).take m.extra.val
def messageOf (i : ℕ) : List UInt8 := headOf m i ++ tailOf m i

theorem head_spec (i) : hash_many.head m i ⦃ r => bytes r.val = headOf m i.val ⦄ok := by
  unfold hash_many.head
  ob o_mul _ _ => a ha; ob o_add _ _ => b hb
  exact ospec_mono (o_srange' _ _) fun r h => by simp [h.2.2, headOf, hb, ha]

theorem tail_spec (i) : hash_many.tail m i ⦃ r => bytes r.val = tailOf m i.val ⦄ok := by
  unfold hash_many.tail
  ob o_mul _ _ => a ha; ob o_add _ _ => b hb
  exact ospec_mono (o_srange' _ _) fun r h => by simp [h.2.2, tailOf, hb, ha]

theorem edge_spec (a b o) : hash_many.edge a b o ⦃ r => ∀ j < 64, (bytes r.val).getD j 0 = (bytes a.val ++ bytes b.val).getD (o.val + j) 0 ⦄ok := by
  simp only [hash_many.edge, lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  ob min_spec _ _ => lo hlo; ob o_add _ _ => e (he : _ = _ + 64); ob min_spec _ _ => hi hhi
  ob o_srange' _ _ => x ⟨-, -, hx⟩; ob put_array _ _ _ => s ⟨-, hs⟩
  ob o_sub _ _ => n ⟨-, hn⟩; ob o_sub _ _ => p ⟨-, hp⟩; ob min_spec _ _ => p' hp'; ob o_sub _ _ => q ⟨-, hq⟩; ob min_spec _ _ => q' hq'
  ob o_srange' _ _ => y ⟨-, -, hy⟩; ob put_array _ _ _ => t ⟨-, ht⟩
  simp only [Slice.len_val, Slice.length] at hlo hhi hp' hq' hx hy
  have lx : x.val.length = n.val := by rw [hx, List.length_take, List.length_drop]; omega
  have ly : y.val.length = q'.val - p'.val := by rw [hy, List.length_take, List.length_drop]; omega
  have get {u : Std.Array U8 64#usize} {k} (v : List U8) (j) (h : k ≤ 64) : ((bytes u.val).take k ++ bytes v ++ (bytes u.val).drop (k + v.length)).getD j 0 =
      if k ≤ j ∧ j < k + v.length then (bytes v).getD (j - k) 0 else (bytes u.val).getD j 0 := by
    simp only [getD_append, getD_take, getD_drop, List.length_append, List.length_take, bytes_length, show min k u.val.length = k by simpa]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  refine (ospec_ok _).2 fun j lt => ?_
  rw [ht, get _ _ (by omega), hs, get _ _ (by simp), getD_repeat, lx, ly, show (0#usize).val = 0 from rfl]
  simp only [hx, hy, bytes_take, bytes_drop, getD_append, getD_take, getD_drop, bytes_length]
  clear hs ht hx hy get lx ly
  split_ifs <;> first | omega | exact (getD_past (by rw [bytes_length]; omega)).symm | exact congrArg (List.getD _ · 0) (by omega)

theorem row_spec {x : Std.Array U8 64#usize} {l o} (h : ∀ j < 64, (bytes x.val).getD j 0 = List.getD l (o + j) 0) :
    simd.load_bytes x ⦃ r => row r = half l o ⦄ok := ospec_mono (load_bytes_spec x) fun r e => by
  rw [← half_congr (a := bytes x.val) (o := 0) fun j lt => by rw [Nat.zero_add, h j lt]]
  simp [row, half, e]

theorem inner_row_spec (i o) : hash_many.inner_row m i o ⦃ r => row r = half (messageOf m i.val) o.val ⦄ok := by
  unfold hash_many.inner_row
  ob head_spec _ _ => a ha; ob take_spec _ _ _ => x ⟨(le : _ + 64 ≤ _), (hx : _ = List.take 64 _)⟩
  refine row_spec fun j lt => ?_
  rw [hx, bytes_take, bytes_drop, getD_take, if_pos lt, getD_drop, messageOf, ← ha, getD_append, if_pos (by rw [bytes_length]; omega)]

theorem outer_row_spec (i o) : hash_many.outer_row m i o ⦃ r => row r = half (messageOf m i.val) o.val ⦄ok := by
  unfold hash_many.outer_row
  ob head_spec _ _ => a ha; ob tail_spec _ _ => b hb; ob edge_spec _ _ _ => x hx
  exact row_spec (by rwa [messageOf, ← ha, ← hb])

theorem half_spec (g o) : hash_many.half m g o ⦃ r => ∀ l, lanes r l = half (messageOf m (entry g l).val) o.val ⦄ok := by
  simp only [hash_many.half, hash_many.inner_rows, hash_many.outer_rows, bind_assoc, bind_tc_ok]
  ob o_add _ _ => _ -
  split
  · iterate 8 ob inner_row_spec _ _ _ => _ _
    exact ospec_mono (transpose_spec _) fun r h l => (h l).trans (by fin_cases l <;> simp only [entry] <;> with_reducible assumption)
  · iterate 8 ob outer_row_spec _ _ _ => _ _
    exact ospec_mono (transpose_spec _) fun r h l => (h l).trans (by fin_cases l <;> simp only [entry] <;> with_reducible assumption)

theorem row_bytes (i o) : hash_many.row m i o ⦃ r => half (bytes r.val) 0 = half (messageOf m i.val) o.val ⦄ok := by
  unfold hash_many.row
  ob o_add _ _ => _ -
  split <;> ob head_spec _ _ => a ha
  · refine ospec_mono (take_spec _ _ _) fun x ⟨(le : _ + 64 ≤ _), (hx : _ = List.take 64 _)⟩ => half_congr fun j lt => ?_
    rw [Nat.zero_add, hx, bytes_take, bytes_drop, getD_take, if_pos lt, getD_drop, messageOf, ← ha, getD_append, if_pos (by rw [bytes_length]; omega)]
  · ob tail_spec _ _ => b hb
    exact ospec_mono (edge_spec _ _ _) fun x hx => half_congr fun j lt => by rw [Nat.zero_add, hx j lt, messageOf, ha, hb]

section
variable {W M : Type} {φ} {J : blake_core.Word W} (S : Sees J φ) {I : blake_core.Halves M W} {x : M} {text : List UInt8}
  (reads : ∀ o, I.half x o ⦃ r => view φ r = half text o.val ⦄ok)
include S reads

theorem block_of_spec (h o length mark) : blake_ref.block_of J I h x o length mark ⦃ r =>
    view φ r = F (view φ h) (half text o.val) (half text (o.val + 64)) (.ofNat length.val) (u64 mark) ⦄ok := by
  simp only [blake_ref.block_of, lift, bind_tc_ok]
  ob reads _ => a ha; ob o_add _ _ => p (hp : _ = _ + 64); ob reads _ => b hb
  exact ospec_mono (compress_sees S _ _ _ _ _) fun r e => by rw [e, ha, hb, hp, u64_eq (UScalar.cast _ _), cast_val]

theorem whole_spec (n : Usize) (full : text.length = n.val) : blake_ref.whole J I x n ⦃ r => view φ r = HashCore.blake2bWide text ⦄ok := by
  simp only [blake_ref.whole, lift, bind_tc_ok]
  ob first_sees S => h0 e0
  let Inv (r : Usize × blake_core.Eight W × Usize) (k : ℕ) := r.2.2.val = 128 * k ∧ r.2.2.val + r.1.val = n.val ∧ view φ r.2.1 = chain text k
  refine ospec_bind (P := (Inv · ((n.val - 1) / 128))) (loop_inv (fun r => ∃ k ≤ (n.val - 1) / 128, Inv r k) ⟨0, by omega, rfl, Nat.zero_add _, e0⟩ ?_) ?_
  · rintro ⟨i, h, o⟩ ⟨k, le, (ho : o.val = _), (hi : o.val + i.val = _), hh⟩
    simp only [blake_ref.whole_loop.body]
    split
    · have : 128 < i.val := by scalar_tac
      ob o_add _ _ => p (hp : _ = _ + 128); ob block_of_spec S reads _ _ _ _ => h' e; ob o_sub _ _ => j ⟨-, (hj : _ = _ - 128)⟩
      exact (ospec_ok _).2 ⟨k + 1, by omega, by simp only; omega, by simp only; omega, by rw [e, hh, hp, ho, chain]; rfl⟩
    · have : i.val ≤ 128 := by scalar_tac
      exact (ospec_ok _).2 ((show k = (n.val - 1) / 128 by omega) ▸ ⟨ho, hi, hh⟩)
  rintro ⟨i, h, o⟩ ⟨(ho : o.val = _), (hi : o.val + i.val = _), hh⟩
  simp only [uncurry_apply_pair]
  ob o_add _ _ => p hp
  exact ospec_mono (block_of_spec S reads _ _ _ _) fun e he => by
    rw [he, hp, hi, hh, wide_eq (by rw [full, ← cast_val n]; exact BitVec.isLt _) rfl, full, ho]; rfl

theorem standard_spec (n : Usize) (full : text.length = n.val) : hash_many.standard J I x n ⦃ r => out (view φ r) = standard text ⦄ok := by
  simp only [hash_many.standard, lift, bind_tc_ok]
  split
  · exact ospec_mono (whole_spec S reads n full) fun _ => congrArg out
  · have : n.val ≤ 64 := by scalar_tac
    ob first_sees S => h hh; ob reads _ => a ha; ob zeros_sees S => b hb
    refine ospec_mono (compress_sees S _ _ _ _ _) fun e he => congrArg out ?_
    rw [he, hh, ha, hb, wide_eq (k := 0) (by omega) (by omega), half_past (o := 128 * 0 + 64) (by omega), u64_eq (UScalar.cast _ _), cast_val, full]; rfl
end

theorem byte_spec (a b o) : hash_many.byte a b o ⦃ r => (bytes a.val ++ bytes b.val).getD o.val 0 = u8 r ⦄ok := by
  simp only [hash_many.byte, getD_append, bytes_length]
  split
  · rw [if_pos (by scalar_tac)]; exact ospec_mono (o_sidx _ _) fun _ => bytes_getD
  · ob o_sub _ _ => p ⟨-, hp⟩
    rw [if_neg (by scalar_tac), show o.val - a.val.length = p.val by scalar_tac]; exact ospec_mono (o_sidx _ _) fun _ => bytes_getD

theorem alone_spec (a b) : hash_many.alone a b ⦃ r => bytes r.val = H (bytes a.val ++ bytes b.val) ⦄ok := by
  unfold hash_many.alone
  ob new_spec => _ h0; ob update_spec _ _ => _ h1; ob update_spec _ _ => _ h2
  exact ospec_mono (finish_spec _) fun _ h => h _ (h2 _ (h1 _ h0))

theorem mended_spec (i : Usize) (d : Std.Array U8 32#usize) (full : (messageOf m i.val).length = m.size.val + m.extra.val)
    (hd : bytes d.val = standard (messageOf m i.val)) : hash_many.mended m i d ⦃ r => bytes r.val = H (messageOf m i.val) ⦄ok := by
  unfold hash_many.mended
  ob o_add _ _ => n hn; ob o_rem _ _ => odd ⟨-, (ho : _ = _ % 2)⟩
  rw [← hn] at full
  split
  · have : odd.val = 0 := by scalar_tac
    oend; rw [hd, H_plain (by omega), plain_standard (by omega)]
  ob head_spec _ _ => a ha; ob tail_spec _ _ => b hb; ob o_sub _ _ => p ⟨-, (hp : _ = _ - 1)⟩; ob byte_spec _ _ _ => x hx
  rw [messageOf, ← ha, ← hb] at full hd ⊢
  split; exact alone_spec a b
  rw [← plain_standard fun c => ‹¬ x = _› (u8_inj.1 (by rw [← hx, hp, ← full]; exact c.2))] at hd
  split; swap
  · oend; rw [hd, H_plain fun c => ‹¬ n = _› (UScalar.eq_of_val_eq (full.symm.trans c.1))]
  ob byte_spec _ _ _ => y hy
  split; exact alone_spec a b
  oend; rw [hd, H_plain_of_bytes fun c => ‹¬ y = _› (u8_inj.1 (hy.symm.trans c.2.1))]

theorem group_spec (i last) : hash_many.group i last ⦃ g => ∀ l, (entry g l).val = min (i.val + l.val) last.val ⦄ok := by
  unfold hash_many.group
  ob min_spec _ _ => _ _
  iterate 7 ob o_add _ _ => _ _; ob min_spec _ _ => _ _
  exact (ospec_ok _).2 fun l => by fin_cases l <;> simp only [entry, *] <;> rfl

theorem chunk {α : Type} {f : α → List UInt8} (h : ∀ a, (f a).length = 32) : ∀ (l : List α) (i) (lt : i < l.length), ((l.flatMap f).drop (32 * i)).take 32 = f l[i]
  | a :: l, 0, _ => List.take_left' (h a)
  | a :: l, i + 1, lt => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a)]; exact chunk h l i _

/-- The hashes of the first k messages. -/
def Has (k : ℕ) (r : alloc.vec.Vec (Std.Array U8 32#usize)) : Prop := r.val.map (bytes ·.val) = (List.range k).map fun j => H (messageOf m j)

variable {m} {n : Usize} (full : ∀ j < n.val, (messageOf m j).length = m.size.val + m.extra.val)
include full

theorem push_some_spec {out} {i k : Usize} {all : Slice U8} {w} (h : Has m i.val out) (hk : k.val = min (n.val - i.val) w)
    (hall : bytes all.val = (List.finRange w).flatMap fun l => standard (messageOf m (min (i.val + l.val) (n.val - 1)))) :
    hash_many.push_some out m i k all ⦃ r => Has m (i.val + k.val) r ⦄ok := by
  refine for_inv (fun l => Has m (i.val + l)) h fun l r _ (top : _ ≤ max 0 _) ih => ?_
  simp only [hash_many.push_some_loop.body]
  for_next lt
  · ob o_add _ _ => j hj; ob o_mul _ _ => o (ho : _ = 32 * _); ob take_spec _ _ _ => x ⟨-, (hx : _ = List.take 32 _)⟩
    have e : bytes x.val = standard (messageOf m j.val) := by
      rw [hx, bytes_take, bytes_drop, hall, ho, chunk (fun _ => by rw [standard, out_length]) (List.finRange w) l.val (by simp; omega)]
      refine congrArg (fun j => standard (messageOf m j)) ?_; simp; omega
    ob mended_spec m j x (full _ (by omega)) e => y hy; ob o_push _ _ => r' hr
    rw [Has] at ih
    exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, by simp only [Has, hr, List.map_append, ih, ← Nat.add_assoc, List.range_succ, List.map_singleton, hy, hj]⟩
  · exact (ospec_ok _).2 ((show l.val = k.val by omega) ▸ ih)

theorem by_eights_spec {out} (h : Has m 0 out) : hash_many.by_eights out m n ⦃ r => Has m n.val r ⦄ok := by
  unfold hash_many.by_eights
  ob o_add _ _ => a (ha : _ = _ + 7); ob o_div _ _ => b ⟨-, (hb : _ = _ / 8)⟩
  refine for_inv (fun k => Has m (min (8 * k) n.val)) (by simpa) fun k r _ _ ih => ?_
  simp only [hash_many.by_eights_loop.body, lift, bind_tc_ok]
  for_next lt
  swap; exact (ospec_ok _).2 ((show min (8 * k.val) n.val = n.val by omega) ▸ ih)
  ob o_mul _ _ => i (hi : _ = 8 * _); ob o_sub _ _ => d ⟨-, hd⟩; ob min_spec _ _ => c (hc : _ = min _ 8); ob o_sub _ _ => last ⟨-, (hl : _ = _ - 1)⟩
  ob group_spec _ _ => g hg; ob o_add _ _ => t ht
  ob ospec_forall (fun l => standard_spec (sees_lane l) (fun o => ospec_mono (half_spec m g o) fun _ e => e l) t (by rw [ht, hg]; exact full _ (by omega))) => e he
  ob digests_spec _ => x hx
  ob push_some_spec full (w := 8) ((show min (8 * k.val) n.val = i.val by omega) ▸ ih) (hd ▸ hc) (by simp only [Array.val_to_slice, hx, he, hg, hl]) => r hr
  exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, (show i.val + c.val = min (8 * (k.val + 1)) n.val by omega) ▸ hr⟩

theorem by_twos_spec {out} (h : Has m 0 out) : hash_many.by_twos out m n ⦃ r => Has m n.val r ⦄ok := by
  unfold hash_many.by_twos
  ob o_add _ _ => a (ha : _ = _ + 1); ob o_div _ _ => b ⟨-, (hb : _ = _ / 2)⟩
  refine for_inv (fun k => Has m (min (2 * k) n.val)) (by simpa) fun k r _ _ ih => ?_
  simp only [hash_many.by_twos_loop.body, lift, bind_tc_ok]
  for_next lt
  swap; exact (ospec_ok _).2 ((show min (2 * k.val) n.val = n.val by omega) ▸ ih)
  ob o_mul _ _ => i (hi : _ = 2 * _); ob o_sub _ _ => d ⟨-, hd⟩; ob min_spec _ _ => c (hc : _ = min _ 2); ob o_add _ _ => p (hp : _ = _ + 1)
  ob o_sub _ _ => last ⟨-, (hl : _ = _ - 1)⟩; ob min_spec _ _ => j hj; ob o_add _ _ => t ht
  have reads (l : Fin 2) (o) : hash_many.Two.Insts.FvBlake_coreHalvesP.half ⟨m, i, j⟩ o ⦃ r =>
      view (·.side l) r = half (messageOf m (min (i.val + l.val) (n.val - 1))) o.val ⦄ok := by
    unfold hash_many.Two.Insts.FvBlake_coreHalvesP.half
    ob row_bytes _ _ _ => x hx; ob row_bytes _ _ _ => y hy
    refine ospec_mono (paired_spec _ _ l) fun r e => e.trans ?_
    fin_cases l
    · exact hx.trans (by congr 2; simp only; omega)
    · exact hy.trans (by congr 2; simp only; omega)
  ob ospec_forall (fun l => standard_spec (sees_side l) (reads l) t (by rw [ht]; exact full _ (by omega))) => e he
  ob two_digests_spec _ => x hx
  ob push_some_spec full (w := 2) ((show min (2 * k.val) n.val = i.val by omega) ▸ ih) (hd ▸ hc) (by simp only [Array.val_to_slice, hx, he]) => r hr
  exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, (show i.val + c.val = min (2 * (k.val + 1)) n.val by omega) ▸ hr⟩

theorem by_ones_spec {out} (h : Has m 0 out) : hash_many.by_ones out m n ⦃ r => Has m n.val r ⦄ok := by
  refine for_inv (Has m) h fun i r _ (top : _ ≤ max 0 _) ih => ?_
  simp only [hash_many.by_ones_loop.body, lift, bind_tc_ok]
  for_next lt
  swap; exact (ospec_ok _).2 ((show i.val = n.val by omega) ▸ ih)
  have reads (o) : hash_many.One.Insts.FvBlake_coreHalvesU64.half ⟨m, i⟩ o ⦃ r => view u64 r = half (messageOf m i.val) o.val ⦄ok := by
    simp only [hash_many.One.Insts.FvBlake_coreHalvesU64.half, lift, bind_tc_ok]
    ob row_bytes _ _ _ => x hx
    exact ospec_mono (words_spec _ _) fun r e => by rw [e, Array.val_to_slice]; exact hx
  ob o_add _ _ => t ht; ob standard_spec sees_word reads t (ht ▸ full _ lt) => e he; ob digest_spec _ => x hx
  ob push_some_spec full (w := 1) ih (show 1 = _ by omega) (by simp [hx, he, List.finRange_succ, show min i.val (n.val - 1) = i.val by omega]) => r hr
  exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, hr⟩
end

@[step] theorem many_spec (heads : Slice U8) (stride size : Usize) (tails : Slice U8) (extra n : Usize) :
    hash_many.many heads stride size tails extra n ⦃ r => r.val.map (bytes ·.val) = (List.range n.val).map fun i =>
      H (((bytes heads.val).drop (i * stride.val)).take size.val ++ ((bytes tails.val).drop (i * extra.val)).take extra.val) ⦄ok := by
  unfold hash_many.many
  ob o_mul _ _ => a ha; ob o_add _ _ => b hb; ob o_add _ _ => c hc; ob o_assert _ => _ h1; ob o_mul _ _ => d hd; ob o_assert _ => _ (h2 : d.val ≤ tails.len.val)
  have full (j) (lt : j < n.val) : (messageOf ⟨heads, stride, size, tails, extra⟩ j).length = size.val + extra.val := by
    have h1 : b.val ≤ c.val := by scalar_tac
    have := Nat.mul_le_mul_right stride.val lt
    have := Nat.mul_le_mul_right extra.val lt
    simp only [messageOf, headOf, tailOf, List.length_append, List.length_take, List.length_drop, bytes_length, Slice.len_val, Slice.length, Nat.succ_mul] at *; omega
  ob o_any _ => _ -
  split; exact by_twos_spec full rfl
  ob o_any _ => _ -
  split; exact by_ones_spec full rfl
  exact by_eights_spec full rfl

@[step] theorem runs_spec (x : Slice U8) (size : Usize) : hash_many.runs x size ⦃ r =>
    r.val.map (bytes ·.val) = (List.range (x.val.length / size.val)).map fun i => H (((bytes x.val).drop (i * size.val)).take size.val) ⦄ok := by
  unfold hash_many.runs
  ob o_div _ _ => n ⟨-, hn⟩
  exact ospec_mono (many_spec _ _ _ _ _ _) fun r h => by simpa [hn] using h

end FV.HashMany
