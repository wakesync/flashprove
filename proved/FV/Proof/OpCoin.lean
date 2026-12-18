-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_coin.rs computes FV.Op.Coin.eval. -/
import FV.Gen.Funs
import FV.Op.Coin
import FV.Proof.Value
import FV.Proof.CoinPlaces
import FV.Proof.CoinPrime
import FV.Proof.CoinSixes
import FV.Proof.ExtBytes
import FV.Proof.HashCoins
open Aeneas Aeneas.Std Result Tie fv FV.CoinLists FV.ByteIo
open FV.FieldBytes (numberAt)
open HashCore.F128 (p128)
namespace FV.OpCoin

/-- The bytes are n strings with the numbers s. -/
structure Strings (l : List U8) (n : ℕ) (s : ℕ → ℕ) : Prop where
  length : l.length = 32 * n
  entry : ∀ j < n, numberAt (bytes l) (32 * j) 32 = s j

theorem Strings.byte {l n s} (h : Strings l n s) : CoinSixes.From l (KL.byteOf s) 0 := fun {b x} e => by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have part := Ext.numAt_part l (32 * (b / 32)) (m := 32) (p := b % 32) (n := 1) (by omega)
  rw [Nat.div_add_mod, Ext.numAt_eq, bytes_take, bytes_drop] at part
  rw [Nat.zero_add, KL.byteOf, ← h.entry _ (by have := h.length; omega)]
  refine Eq.trans ?_ part.symm
  rw [Ext.numAt, ← bytes_drop, List.drop_eq_getElem_cons lt]; rfl

theorem word_eq {w : List Usize} {i : ℕ} {x} (h : w[i]? = some x) : (w.map (·.val)).getD i 0 = x.val := by simp [h]

theorem num_eq (seed : Std.Array U8 32#usize) (i) : FlashProve.Compiler.number (Hash.string (bytes seed.val) i) = Op.Coin.num (bytes seed.val) i := by
  refine Eq.trans ?_ (Hash.drawn_num true (by rw [← Quick.Run.L_length, Quick.Run.L_toByteArray]; simp) (Nat.lt_succ_self _)).symm
  rw [Quick.Run.L_toByteArray]

theorem drawn_spec (x : value.Args) (w : Slice Usize) (n : Usize) : op_coin.drawn x w n ⦃ r =>
    Strings r.val n.val fun j => Op.Coin.num (x.vals.getD 0 .none).bytes ((w.val.map (·.val)).getD 0 0 + j) ⦄ok := by
  unfold op_coin.drawn; simp only [lift, bind_tc_ok]
  ob Value.get_spec _ _ => v (hv : _ = x.vals.getD 0 _); ob Value.bytes_spec _ => seed hs; ob o_assert _ => _ len
  ob take_spec _ _ _ => a ⟨-, ha⟩; ob o_sidx _ _ => first (hf : w.val[0]? = _)
  have len : seed.val.length = 32 := congrArg UScalar.val len
  have ha : a.val = seed.val := ha.trans (List.take_of_length_le len.le)
  refine ospec_mono (HashCoins.strings_spec _ _ _) fun r h => ⟨by simpa using congrArg List.length h, fun j hj => ?_⟩
  rw [h, numberAt, Hash.strings_get _ _ hj, UScalar.cast_val_eq, Nat.mod_eq_of_lt (b := 2 ^ UScalarTy.U64.numBits) (CoinPlaces.small first), word_eq hf, ← hv, ← hs, ← ha, num_eq]

section
variable {l : Slice U8} {n : Usize} {s : ℕ → ℕ} (h : Strings l.val n.val s)
include h

theorem coins_spec : op_coin.coins l n ⦃ r => Has Field.z r.val n.val fun j => KL.coinOf p128 (s j) ⦄ok :=
  listed_spec _ _ fun j hj => h.entry _ hj ▸ FieldBytes.coin_spec j l

theorem far_spec (g : Usize) : op_coin.far l n g ⦃ r => Has Field.z r.val n.val fun j => g.val * KL.coinOf p128 (s j) ^ 2 ⦄ok := by
  refine listed_spec _ _ fun j hj => ?_
  closure; ob FieldBytes.coin_spec _ _ => c hc; ob Field.of_usize_spec _ => a ha; ob Field.mul_spec _ _ => b hb
  exact ospec_mono (Field.mul_spec _ _) fun r e => by rw [e, hb, ha, hc, h.entry _ hj, pow_two]

theorem binary_spec : op_coin.binary l n ⦃ r => Has (·.val) r.val n.val fun j => Op.Coin.binary (s j) ⦄ok :=
  listed_spec _ _ fun j hj => h.entry _ hj ▸ Ext.coin_spec l j

theorem late_spec : op_coin.late l n ⦃ r => Has Field.z r.val n.val fun j => KL.lateCoin (s j) ⦄ok :=
  listed_spec _ _ fun j hj => h.entry _ hj ▸ CoinPrime.late_coin_spec l j

/-- f takes the halves of a string. -/
theorem halves_spec {f : U128 → U128 → Result U128} {φ : ℕ → ℕ} (hf : ∀ a b, f a b ⦃ r => r.val = φ (a.val + 2 ^ 128 * b.val) ⦄ok) {j : Usize} (hj : j.val < n.val) :
    (do let k ← 32#usize * j; let a ← field_bytes.take_128 l k; let k' ← k + 16#usize; let b ← field_bytes.take_128 l k'; let c ← f a b; third.G.of c)
      ⦃ r => Third.g r = .ofNat (φ (s j.val)) ⦄ok := by
  ob o_mul _ _ => k (hk : _ = 32 * _); ob FieldBytes.take_128_spec _ _ => a ⟨-, ha⟩; ob o_add _ _ => k' (hk' : _ = _ + 16); ob FieldBytes.take_128_spec _ _ => b ⟨-, hb⟩
  ob hf _ _ => c hc
  exact ospec_mono (Third.of_spec _) fun r e => by rw [e, hc, ha, hb, hk', hk, ← h.entry _ hj, FieldBytes.numberAt_add _ _ 16 16]

theorem thirds_spec : op_coin.thirds l n ⦃ r => Has Third.g r.val n.val fun j => .ofNat (KL.coinG (s j)) ⦄ok := by
  refine listed_spec _ _ fun j => halves_spec h (f := op_coin.third_coin) fun a b => ?_
  unfold op_coin.third_coin KL.coinG
  ob Third.rem_spec _ => c hc; ob Third.rem_spec _ => d hd
  have := Field.lt128 a
  simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
  split_ifs <;> oend <;> first | omega | rfl

theorem exponents_spec : op_coin.exponents l n ⦃ r => Has Third.g r.val n.val fun j => .ofNat (KL.expoOf (s j)) ⦄ok := by
  refine listed_spec _ _ fun j => halves_spec h (f := op_coin.exponent) fun a b => ?_
  unfold op_coin.exponent KL.expoOf
  ob o_rem _ _ => _ ⟨-, h1⟩; ob o_rem _ _ => _ ⟨-, h2⟩; ob o_mul _ _ => _ h3; ob o_rem _ _ => _ ⟨-, h4⟩; ob o_mul _ _ => _ h5; ob o_rem _ _ => _ ⟨-, h6⟩
  ob o_add _ _ => _ h7; ob o_rem _ _ => _ ⟨-, h8⟩
  refine ospec_mono (o_add _ _) fun r h9 => ?_
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h3 h4 h5 h6 h8 h9; omega
end

theorem prime_spec (x : value.Args) (w : Slice Usize) (n : Usize) : op_coin.prime x w n ⦃ r =>
    Field.z r = KL.primeFrom (fun j => Op.Coin.num (x.vals.getD 0 .none).bytes ((w.val.map (·.val)).getD 0 0 + j)) (n.val / 209) 0 ⦄ok := by
  unfold op_coin.prime; simp only [lift, bind_tc_ok]
  ob Value.get_spec _ _ => v (hv : _ = x.vals.getD 0 _); ob Value.bytes_spec _ => seed hs; ob o_assert _ => _ len
  ob take_spec _ _ _ => a ⟨-, ha⟩; ob o_div _ _ => k ⟨-, (hk : _ = _ / 209)⟩; ob o_sidx _ _ => first (hf : w.val[0]? = _)
  have len : seed.val.length = 32 := congrArg UScalar.val len
  have ha : a.val = seed.val := ha.trans (List.take_of_length_le len.le)
  have place : (UScalar.cast .U64 first).val = first.val + 0 := (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt (CoinPlaces.small first))
  rw [word_eq hf, ← hv, ← hs, ← ha, ← hk]
  ob CoinPrime.prime_from_spec (fun j => num_eq a _) place _ => q hq
  oend; exact congrArg Nat.cast hq

theorem digits_eq {v : alloc.vec.Vec U8} {n packed s} (h : Has (·.val) v.val n (KL.digitAt packed (KL.byteOf s))) :
    (value.Val.Bytes v).abs = Op.Coin.digits packed s n := by
  have := congrArg (List.map UInt8.ofNat) h
  rw [List.map_map, List.map_map] at this
  exact congrArg Val.ofBytes (.trans (List.map_congr_left fun x _ => (UInt8.ofNat_toNat (x := u8 x)).symm) this)

theorem made_spec {l : alloc.vec.Vec U8} {n : Usize} {s} (h : Strings l.val n.val s) (code : Usize) (w : Slice Usize) : op_coin.made code l n w ⦃ v =>
    v.abs = Op.Coin.made code.val s n.val ((w.val.map (·.val)).getD 2 0) ((w.val.map (·.val)).getD 3 0) ⦄ok := by
  have g : Strings l.deref.val n.val s := by rwa [deref_val]
  unfold op_coin.made
  split <;> try (rename_i c; rw [c])
  · ob coins_spec g => v hv; oend; exact congrArg Val.prime hv
  · ob o_sidx _ _ => a (ha : w.val[2]? = _); ob far_spec g _ => v hv; oend; rw [word_eq ha]; exact congrArg Val.prime hv
  · ob binary_spec g => v hv; oend; exact congrArg Val.binary hv
  · oend
    refine digits_eq (List.ext_getElem (by simp [h.length]) fun i hi _ => ?_)
    simpa [KL.digitAt] using h.byte (List.getElem?_eq_getElem (i := i) (by simpa using hi))
  · ob o_div _ _ => k ⟨-, hk⟩; ob CoinSixes.sixes_spec g.byte _ => v hv; oend; rw [hk] at hv; exact digits_eq hv
  · ob o_sidx _ _ => a (ha : w.val[2]? = _); ob CoinPlaces.spots_spec g.entry _ => v hv; oend; rw [word_eq ha]; exact congrArg Val.numbers hv
  · ob o_sidx _ _ => a (ha : w.val[2]? = _); ob o_sidx _ _ => b (hb : w.val[3]? = _); ob CoinPlaces.cells_spec g.entry _ _ => v hv; oend
    rw [word_eq ha, word_eq hb]; exact congrArg Val.numbers hv
  · ob late_spec g => v hv; oend; exact congrArg Val.prime hv
  · ob thirds_spec g => v hv; oend; exact congrArg Val.third hv
  · ob exponents_spec g => v hv; oend; exact congrArg Val.third hv
  · simp

theorem picked_spec (x : value.Args) (w : Slice Usize) : op_coin.picked x w ⦃ r =>
    Has Field.z r.val w.val.length fun j => (x.vals.getD j .none).f ((w.val.map (·.val)).getD j 0) ⦄ok := by
  refine listed_spec (n := w.len) _ _ fun j _ => ?_
  closure; ob Value.get_spec _ _ => v hv; ob Value.fs_spec _ => l hl; ob o_sidx _ _ => i hi
  exact ospec_mono (o_sidx _ _) fun r e => by rw [word_eq hi, ← hv, ← Value.zs_eq hl]; simp [Field.zs, e]

theorem piece_spec (out) (l : Slice U8) (x n k : Usize) : op_coin.piece out l x n k ⦃ r =>
    r.1.val = Op.Step.size x.val ∧ r.2.val.map Field.z = out.val.map Field.z ++ Op.Coin.piece (bytes l.val) x.val n.val k.val ⦄ok := by
  unfold op_coin.piece Op.Step.size Op.Coin.piece
  ob o_rem _ _ => odd ⟨-, (hodd : _ = _ % 2)⟩
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, hodd]
  split
  · refine ospec_bind (append_spec Field.z (fun j => (Op.View.entry (bytes l.val) 16 j : Z)) fun j _ => ?_) fun r hr => ?_
    · closure; ob o_mul _ _ => i (hi : _ = 16 * _); ob FieldBytes.take_128_spec _ _ => a ⟨-, ha⟩; oend; rw [Field.z, ha, hi]; rfl
    ob o_div _ _ => m ⟨-, hm⟩; oend; exact ⟨hm, hr⟩
  · ob take_spec _ _ _ => a ⟨-, ha⟩
    ob (show op_coin.larger n k ⦃ m => n.val ≤ m.val ∧ k.val ≤ m.val ⦄ok by unfold op_coin.larger; split <;> oend <;> scalar_tac) => m ⟨hn, hk⟩
    ob HashCoins.strings_spec _ _ _ => s hs
    have entry (j) (hj : j < m.val) : numberAt (bytes s.deref.val) (32 * j) 32 = Op.Coin.num ((bytes l.val).take 32) j := by
      rw [deref_val, hs, numberAt, Hash.strings_get _ _ hj, num_eq, ha]; simp
    unfold op_coin.both; simp only [bind_assoc]
    ob append_spec Field.z (fun j => KL.coinOf p128 (Op.Coin.num ((bytes l.val).take 32) j)) (fun j hj => entry _ (hj.trans_le hn) ▸ FieldBytes.coin_spec j _) => u hu
    ob append_spec Field.z (fun j => KL.lateCoin (Op.Coin.num ((bytes l.val).take 32) j)) (fun j hj => entry _ (hj.trans_le hk) ▸ CoinPrime.late_coin_spec _ j) => v hv
    oend; exact ⟨rfl, by rw [hv, hu, List.append_assoc]⟩

theorem heard_spec (l : Slice U8) (w : Slice Usize) : op_coin.heard l w ⦃ r => r.val.map Field.z = Op.Coin.heard (bytes l.val) (w.val.map (·.val)) ⦄ok := by
  unfold op_coin.heard
  ob o_div _ _ => count ⟨-, (hc : _ = w.val.length / 3)⟩
  refine for_inv (fun i s => s.1.val.map Field.z ++ Op.Coin.heard ((bytes l.val).drop s.2.val) ((w.val.drop (3 * i)).map (·.val)) = _) (by simp; rfl) ?_
  rintro i ⟨out, first⟩ - le h
  unfold op_coin.heard_loop.body; for_next lt
  · ob o_srange' _ _ => s ⟨-, -, hs⟩; ob o_mul _ _ => a (ha : _ = 3 * _); ob o_sidx _ _ => x hx; ob o_add _ _ => b (hb : _ = _ + 1); ob o_sidx _ _ => n hn
    ob o_add _ _ => c (hc : _ = _ + 2); ob o_sidx _ _ => k hk; ob piece_spec _ _ _ _ _ => ⟨size, more⟩ ⟨hsize, hmore⟩; ob o_add _ _ => next hnext; oend
    have cons {j y} (e : w.val[j]? = some y) : w.val.drop j = y :: w.val.drop (j + 1) := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact List.drop_eq_getElem_cons lt
    rw [hb, ha] at hn; rw [hc, ha] at hk; rw [ha] at hx
    rw [← h, cons hx, cons hn, cons hk]
    have : bytes s.val = (bytes l.val).drop first.val := by simp [hs]
    exact ⟨lt, ‹_›, rfl, by simp only [hmore, hnext, hsize, this, List.map_cons, Op.Coin.heard, List.drop_drop, List.append_assoc]; rfl⟩
  · oend
    have : (w.val.drop (3 * i.val)).length < 3 := by simp at lt ⊢; omega
    revert h this; rcases w.val.drop (3 * i.val) with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [Op.Coin.heard]

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_coin.run code x w ⦃ v => v.abs = Op.Coin.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_coin.run Op.Coin.eval
  by_cases c : code = 0#usize
  · rw [if_pos c, if_pos (by scalar_tac)]
    ob picked_spec _ _ => a ha; ob inverses_spec _ => v hv; oend
    rw [deref_val, ha.length] at hv
    refine congrArg Val.prime (Eq.trans hv ?_)
    rw [List.length_map]
    refine List.map_congr_left fun j hj => congrArg _ ?_
    have lt : j < a.val.length := ha.length ▸ List.mem_range.1 hj
    exact Eq.trans (by simp [Field.zs, lt]) (ha.get (List.getElem?_eq_getElem lt))
  · rw [if_neg c, if_neg (show code.val ≠ 0 by scalar_tac)]
    by_cases d : code = 12#usize
    · rw [if_pos d, if_pos (by scalar_tac)]
      ob Value.get_spec _ _ => v (hv : _ = x.vals.getD 0 _); ob Value.bytes_spec _ => l hl; ob heard_spec _ _ => r hr; oend
      rw [← hv, ← hl]; exact congrArg Val.prime hr
    rw [if_neg d, if_neg (by scalar_tac)]
    ob o_sidx _ _ => n (hn : w.val[1]? = _)
    rw [word_eq hn]
    split
    · subst_vars
      ob prime_spec _ _ _ => q hq; ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => v ⟨hv, -⟩; oend
      exact congrArg Val.prime ((congrArg (List.map Field.z) hv).trans (congrArg ([·]) hq))
    · ob drawn_spec _ _ _ => l hl; exact made_spec hl _ _
end FV.OpCoin
