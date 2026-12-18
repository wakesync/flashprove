/-
Copyright 2012, Samuel Neves <sneves@dei.uc.pt>. CC0, the OpenSSL Licence, or the Apache Public License 2.0, at your option.
Adapted from the BLAKE2 reference source code package (https://github.com/BLAKE2/BLAKE2), files blake2b-ref.c, blake2.h, blake2-impl.h, commit 54f4faa4.
Licence: CC0-1.0, see ThirdParty/BLAKE2/LICENSE.
Modified by Anthropic, December 2026 (written in Lean). Changes are under this file's licence.
-/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: CC0-1.0
/- Adapted from the BLAKE2 reference source code package (Copyright 2012, Samuel Neves; CC0 1.0), by way of FlashProve 0.16.0. -/
import HashCoreProof.Hash.Blake2b.SpecThm

set_option autoImplicit false
namespace KL.Eval

namespace Blake2b

/-! **The chaining value: eight 64-bit words.** The BLAKE2b chaining value, one field per word. The definitions of this section follow RFC 7693. They are adapted from the BLAKE2 reference source code package (Copyright 2012, Samuel Neves; CC0 1.0), by way of FlashProve 0.16.0. -/
structure ChainingValue where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64

/-! **One message block: sixteen 64-bit words.** One BLAKE2b message block as sixteen words. -/
structure MessageBlock where
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64
  m8 : UInt64
  m9 : UInt64
  m10 : UInt64
  m11 : UInt64
  m12 : UInt64
  m13 : UInt64
  m14 : UInt64
  m15 : UInt64

/-! **The work vector: sixteen 64-bit words.** BLAKE2b's work vector of sixteen words. -/
structure WorkVector where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  v4 : UInt64
  v5 : UInt64
  v6 : UInt64
  v7 : UInt64
  v8 : UInt64
  v9 : UInt64
  v10 : UInt64
  v11 : UInt64
  v12 : UInt64
  v13 : UInt64
  v14 : UInt64
  v15 : UInt64

/-! **The four output words of G.** The four words that BLAKE2b's function G changes. -/
structure Quad where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

/-! **The eight constants of BLAKE2b's initialization vector.** BLAKE2b's eight initial constants. -/
def IV : ChainingValue :=
  { h0 := 0x6a09e667f3bcc908, h1 := 0xbb67ae8584caa73b,
    h2 := 0x3c6ef372fe94f82b, h3 := 0xa54ff53a5f1d36f1,
    h4 := 0x510e527fade682d1, h5 := 0x9b05688c2b3e6c1f,
    h6 := 0x1f83d9abfb41bd6b, h7 := 0x5be0cd19137e2179 }

/-! **Right rotation of a 64-bit word.** The 64-bit word w rotated right by c bits. -/
def rotr64 (w c : UInt64) : UInt64 :=
  (w >>> c) ||| (w <<< (64 - c))

/-! **The mixing function G.** The mixing function: additions, exclusive-ors and rotations by 32, 24, 16 and 63 bits, on four words of the work vector and two message words. -/
def G (s0 s1 a b c d : UInt64) : Quad :=
  let a := a + b + s0
  let d := rotr64 (d ^^^ a) 32
  let c := c + d
  let b := rotr64 (b ^^^ c) 24
  let a := a + b + s1
  let d := rotr64 (d ^^^ a) 16
  let c := c + d
  let b := rotr64 (b ^^^ c) 63
  ⟨a, b, c, d⟩

/-! **One round: eight calls of G.** One round: eight calls of G, on the four columns and then the four diagonals of the work vector, with sixteen message words in the order that the caller gives. -/
def ROUND (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : UInt64)
    (v : WorkVector) : WorkVector :=
  let ⟨v0, v4, v8, v12⟩ := G s0 s1 v.v0 v.v4 v.v8 v.v12
  let ⟨v1, v5, v9, v13⟩ := G s2 s3 v.v1 v.v5 v.v9 v.v13
  let ⟨v2, v6, v10, v14⟩ := G s4 s5 v.v2 v.v6 v.v10 v.v14
  let ⟨v3, v7, v11, v15⟩ := G s6 s7 v.v3 v.v7 v.v11 v.v15
  let ⟨v0, v5, v10, v15⟩ := G s8 s9 v0 v5 v10 v15
  let ⟨v1, v6, v11, v12⟩ := G s10 s11 v1 v6 v11 v12
  let ⟨v2, v7, v8, v13⟩ := G s12 s13 v2 v7 v8 v13
  let ⟨v3, v4, v9, v14⟩ := G s14 s15 v3 v4 v9 v14
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-! **The hashing state.** The hashing state: the chaining value, a two-word counter of the bytes processed, and two flag words. The first flag word marks the last block; the second is 0 here. -/
structure State where
  h : ChainingValue
  t0 : UInt64
  t1 : UInt64
  f0 : UInt64
  f1 : UInt64

/-! **The compression function.** The compression function: the work vector from the state and the constants, twelve rounds, each with the message words in the order of its row of the schedule, and the new chaining value. -/
def compress (S : State) (m : MessageBlock) : State :=
  let v : WorkVector :=
    { v0 := S.h.h0, v1 := S.h.h1, v2 := S.h.h2, v3 := S.h.h3,
      v4 := S.h.h4, v5 := S.h.h5, v6 := S.h.h6, v7 := S.h.h7,
      v8 := IV.h0,
      v9 := IV.h1,
      v10 := IV.h2,
      v11 := IV.h3,
      v12 := IV.h4 ^^^ S.t0,
      v13 := IV.h5 ^^^ S.t1,
      v14 := IV.h6 ^^^ S.f0,
      v15 := IV.h7 ^^^ S.f1 }
  let v := ROUND m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
    m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 v
  let v := ROUND m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
    m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3 v
  let v := ROUND m.m11 m.m8 m.m12 m.m0 m.m5 m.m2 m.m15 m.m13
    m.m10 m.m14 m.m3 m.m6 m.m7 m.m1 m.m9 m.m4 v
  let v := ROUND m.m7 m.m9 m.m3 m.m1 m.m13 m.m12 m.m11 m.m14
    m.m2 m.m6 m.m5 m.m10 m.m4 m.m0 m.m15 m.m8 v
  let v := ROUND m.m9 m.m0 m.m5 m.m7 m.m2 m.m4 m.m10 m.m15
    m.m14 m.m1 m.m11 m.m12 m.m6 m.m8 m.m3 m.m13 v
  let v := ROUND m.m2 m.m12 m.m6 m.m10 m.m0 m.m11 m.m8 m.m3
    m.m4 m.m13 m.m7 m.m5 m.m15 m.m14 m.m1 m.m9 v
  let v := ROUND m.m12 m.m5 m.m1 m.m15 m.m14 m.m13 m.m4 m.m10
    m.m0 m.m7 m.m6 m.m3 m.m9 m.m2 m.m8 m.m11 v
  let v := ROUND m.m13 m.m11 m.m7 m.m14 m.m12 m.m1 m.m3 m.m9
    m.m5 m.m0 m.m15 m.m4 m.m8 m.m6 m.m2 m.m10 v
  let v := ROUND m.m6 m.m15 m.m14 m.m9 m.m11 m.m3 m.m0 m.m8
    m.m12 m.m2 m.m13 m.m7 m.m1 m.m4 m.m10 m.m5 v
  let v := ROUND m.m10 m.m2 m.m8 m.m4 m.m7 m.m6 m.m1 m.m5
    m.m15 m.m11 m.m9 m.m14 m.m3 m.m12 m.m13 m.m0 v
  let v := ROUND m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
    m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 v
  let v := ROUND m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
    m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3 v
  { S with
    h :=
      { h0 := S.h.h0 ^^^ v.v0 ^^^ v.v8,
        h1 := S.h.h1 ^^^ v.v1 ^^^ v.v9,
        h2 := S.h.h2 ^^^ v.v2 ^^^ v.v10,
        h3 := S.h.h3 ^^^ v.v3 ^^^ v.v11,
        h4 := S.h.h4 ^^^ v.v4 ^^^ v.v12,
        h5 := S.h.h5 ^^^ v.v5 ^^^ v.v13,
        h6 := S.h.h6 ^^^ v.v6 ^^^ v.v14,
        h7 := S.h.h7 ^^^ v.v7 ^^^ v.v15 } }

/-! **A byte of an array as a word.** Byte i as a 64-bit word, or 0 past the end. -/
def byteOrZero (a : ByteArray) (i : Nat) : UInt64 :=
  if h : i < a.size then a[i].toUInt64 else 0

/-! **The 64-bit word of eight little-endian bytes.** The 64-bit little-endian word at offset k; missing bytes are read as 0. -/
def load64Plain (a : ByteArray) (k : Nat) : UInt64 :=
  (byteOrZero a (k + 0) <<< 0) |||
  (byteOrZero a (k + 1) <<< 8) |||
  (byteOrZero a (k + 2) <<< 16) |||
  (byteOrZero a (k + 3) <<< 24) |||
  (byteOrZero a (k + 4) <<< 32) |||
  (byteOrZero a (k + 5) <<< 40) |||
  (byteOrZero a (k + 6) <<< 48) |||
  (byteOrZero a (k + 7) <<< 56)

/-! **The 128 bytes at an offset as sixteen words.** The 128 bytes at an offset as sixteen words, zero-padded. -/
def MessageBlock.ofBytesPlain (a : ByteArray) (off : Nat) : MessageBlock :=
  { m0 := load64Plain a (off + 8 * 0),
    m1 := load64Plain a (off + 8 * 1),
    m2 := load64Plain a (off + 8 * 2),
    m3 := load64Plain a (off + 8 * 3),
    m4 := load64Plain a (off + 8 * 4),
    m5 := load64Plain a (off + 8 * 5),
    m6 := load64Plain a (off + 8 * 6),
    m7 := load64Plain a (off + 8 * 7),
    m8 := load64Plain a (off + 8 * 8),
    m9 := load64Plain a (off + 8 * 9),
    m10 := load64Plain a (off + 8 * 10),
    m11 := load64Plain a (off + 8 * 11),
    m12 := load64Plain a (off + 8 * 12),
    m13 := load64Plain a (off + 8 * 13),
    m14 := load64Plain a (off + 8 * 14),
    m15 := load64Plain a (off + 8 * 15) }

/-! **The counter increment.** The state with a number added to its two-word counter, with carry. -/
def incrementCounter (S : State) (inc : UInt64) : State :=
  let t0 := S.t0 + inc
  { S with t0 := t0, t1 := S.t1 + (if t0 < inc then (1 : UInt64) else 0) }

/-! **The last-block flag.** The state with the next block marked as the last. -/
def setLastblock (S : State) : State :=
  { S with f0 := 0xffffffffffffffff }

/-! **The state of the initialization vector.** The state whose chaining value is the initialization vector and whose other words are all 0. -/
def init0 : State :=
  { h := IV, t0 := 0, t1 := 0, f0 := 0, f1 := 0 }

/-! **The state of a parameter block.** The state after the eight words of the parameter block are XORed into the initialization vector. -/
def initParam (p0 p1 p2 p3 p4 p5 p6 p7 : UInt64) : State :=
  let S := init0
  { S with
    h :=
      { h0 := S.h.h0 ^^^ p0,
        h1 := S.h.h1 ^^^ p1,
        h2 := S.h.h2 ^^^ p2,
        h3 := S.h.h3 ^^^ p3,
        h4 := S.h.h4 ^^^ p4,
        h5 := S.h.h5 ^^^ p5,
        h6 := S.h.h6 ^^^ p6,
        h7 := S.h.h7 ^^^ p7 } }

/-! **The first word of the parameter block: output length, key length, fanout 1, depth 1.** The first word of the parameter block: output length, key length, fanout 1, depth 1. -/
def parameterBlockFirstWord (keylen outlen : Nat) : UInt64 :=
  (outlen.toUInt64 <<< 0) |||
  (keylen.toUInt64 <<< 8) |||
  ((1 : UInt64) <<< 16) |||
  ((1 : UInt64) <<< 24)

/-! **The first state, for an output length, a salt and a personalization.** The first state, for an output length, a salt and a personalization. -/
def firstStateSaltedPlain (outlen : Nat) (salt personal : ByteArray) : State :=
  initParam (parameterBlockFirstWord 0 outlen) 0 0 0
    (load64Plain salt 0) (load64Plain salt 8) (load64Plain personal 0) (load64Plain personal 8)

/-! **The state after a number of non-final blocks.** The state after a number of blocks, none of them the last, are compressed: the counter is increased by 128 before each block. -/
def updateBlocks (blk : Nat → MessageBlock) : (n i : Nat) → State → State
  | 0, _, S => S
  | n + 1, i, S => updateBlocks blk n (i + 1) (compress (incrementCounter S 128) (blk i))

/-! **The state after the last block.** The state after the last block is compressed: the counter is increased by the block's length, and the block is marked as the last. -/
def finalBlock (S : State) (buf : MessageBlock) (buflen : Nat) : State :=
  compress (setLastblock (incrementCounter S buflen.toUInt64)) buf

/-! **The state after a whole message.** The state after a whole message. -/
def message (blk : Nat → MessageBlock) (inlen : Nat) (S : State) : State :=
  let n := (inlen - 1) / 128
  finalBlock (updateBlocks blk n 0 S) (blk n) (inlen - 128 * n)

/-! **The final state from the first state.** The state after a whole message, starting from the first state. -/
def stateSaltedPlain (salt personal data : ByteArray) (outlen : Nat) : State :=
  message (fun j => MessageBlock.ofBytesPlain data (128 * j)) data.size
    (firstStateSaltedPlain outlen salt personal)

/-! **The little-endian bytes of a word.** Appends the eight little-endian bytes of a word to an array. -/
def store64 (o : ByteArray) (x : UInt64) : ByteArray :=
  let o := o.push (x >>> 0).toUInt8
  let o := o.push (x >>> 8).toUInt8
  let o := o.push (x >>> 16).toUInt8
  let o := o.push (x >>> 24).toUInt8
  let o := o.push (x >>> 32).toUInt8
  let o := o.push (x >>> 40).toUInt8
  let o := o.push (x >>> 48).toUInt8
  o.push (x >>> 56).toUInt8

/-! **The 64 bytes of the chaining value.** The state's eight words as 64 little-endian bytes. -/
def ChainingValue.bytes64 (s : ChainingValue) : ByteArray :=
  let buffer := ByteArray.emptyWithCapacity 64
  let buffer := store64 buffer s.h0
  let buffer := store64 buffer s.h1
  let buffer := store64 buffer s.h2
  let buffer := store64 buffer s.h3
  let buffer := store64 buffer s.h4
  let buffer := store64 buffer s.h5
  let buffer := store64 buffer s.h6
  store64 buffer s.h7

/-! **The digest: a prefix of the chaining value's 64 bytes.** The digest: a given number of the first of the state's 64 bytes. -/
def ChainingValue.bytes (s : ChainingValue) (outlen : Nat) : ByteArray :=
  s.bytes64.extract 0 outlen

/-! **BLAKE2b of a byte string with a salt and a personalization and no key.** BLAKE2b of a byte string with a salt, a personalization and no key. The result is the empty array if the output length is 0 or greater than 64. -/
def blake2bSaltedPlain (salt personal data : ByteArray)
    (outlen : Nat) : ByteArray :=
  if outlen = 0 ∨ outlen > 64 then ByteArray.empty
  else (stateSaltedPlain salt personal data outlen).h.bytes outlen

end Blake2b

/-! **BLAKE2b.** This is BLAKE2b (`Blake2b.blake2bSaltedPlain`) with a digest of $64$ bytes, and with no key, salt or personalization. -/
def blake2b (input : List UInt8) : List UInt8 :=
  (Blake2b.blake2bSaltedPlain .empty .empty ⟨input.toArray⟩ 64).data.toList

/-! **It is the library's function.** -/
namespace Blake2b.Same
def chaining (s : ChainingValue) : _root_.Run.Blake2b.ChainingValue := ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7⟩
def block (m : MessageBlock) : _root_.Run.Blake2b.MessageBlock :=
  ⟨m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15⟩
def work (v : WorkVector) : _root_.Run.Blake2b.WorkVector :=
  ⟨v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7, v.v8, v.v9, v.v10, v.v11, v.v12, v.v13, v.v14, v.v15⟩
def unwork (v : _root_.Run.Blake2b.WorkVector) : WorkVector :=
  ⟨v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7, v.v8, v.v9, v.v10, v.v11, v.v12, v.v13, v.v14, v.v15⟩
def state (S : State) : _root_.Run.Blake2b.State := ⟨chaining S.h, S.t0, S.t1, S.f0, S.f1⟩
def unquad (q : _root_.Run.Blake2b.Quad) : Quad := ⟨q.a, q.b, q.c, q.d⟩
theorem G_eq : G = fun s t a b c d => unquad (_root_.Run.Blake2b.G s t a b c d) := rfl
theorem round_eq : ROUND = fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 v =>
    unwork (_root_.Run.Blake2b.ROUND s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 (work v)) := by
  delta ROUND _root_.Run.Blake2b.ROUND
  rw [G_eq]
  generalize _root_.Run.Blake2b.G = g
  as_aux_lemma => rfl
theorem compress_eq (S m) : state (compress S m) = _root_.Run.Blake2b.compress (state S) (block m) := by
  delta compress _root_.Run.Blake2b.compress
  rw [round_eq]
  generalize _root_.Run.Blake2b.ROUND = r
  have back (v) : work (unwork v) = v := by cases v; rfl
  as_aux_lemma => simp only [back]; rfl
theorem update_eq (blk : Nat → MessageBlock) (n i S) :
    state (updateBlocks blk n i S) = _root_.Run.Blake2b.updateBlocks (fun j => block (blk j)) n i (state S) := by
  induction n generalizing i S with
  | zero => rfl
  | succ n ih =>
    rw [updateBlocks, _root_.Run.Blake2b.updateBlocks, ih, compress_eq,
      show state (incrementCounter S 128) = _root_.Run.Blake2b.incrementCounter (state S) 128 from rfl]
theorem message_eq (blk : Nat → MessageBlock) (n S) :
    state (message blk n S) = _root_.Run.Blake2b.message (fun j => block (blk j)) n (state S) := by
  have last (S k) : state (setLastblock (incrementCounter S k)) =
    _root_.Run.Blake2b.setLastblock (_root_.Run.Blake2b.incrementCounter (state S) k) := rfl
  simp only [message, _root_.Run.Blake2b.message, finalBlock, _root_.Run.Blake2b.finalBlock, compress_eq, last, update_eq]
theorem block_eq (a off) : block (MessageBlock.ofBytesPlain a off) = _root_.Run.Blake2b.MessageBlock.ofBytes a off := by
  simp only [_root_.Run.Blake2b.MessageBlock.ofBytes, _root_.Run.Blake2b.load64_eq_plain]; rfl
theorem state_eq (data) : state (stateSaltedPlain .empty .empty data 64) = _root_.Run.Blake2b.state ⟨#[]⟩ data 64 := by
  have first : state (firstStateSaltedPlain 64 .empty .empty) = _root_.Run.Blake2b.firstState (ByteArray.mk #[]).size 64 := by
    decide +kernel
  simp only [stateSaltedPlain, message_eq, block_eq, first, _root_.Run.Blake2b.state]
  rw [if_neg (by decide)]
theorem blake2b_eq (bytes : List UInt8) : blake2b bytes = (_root_.Run.Blake2b.Spec.blake2b #[] bytes.toArray 64).toList := by
  rw [_root_.Run.Blake2b.spec_eq_state _ _ _ (by decide) (Nat.le_refl _) (by decide), ← state_eq, blake2b, blake2bSaltedPlain,
    if_neg (by decide)]
  generalize stateSaltedPlain _ _ _ _ = S
  rw [ChainingValue.bytes, ByteArray.data_extract, show (state S).h.bytes64 = S.h.bytes64 from rfl]
end Blake2b.Same
def blake2bStored (bytes : List UInt8) : List UInt8 := (_root_.Run.Blake2b.Spec.blake2b #[] bytes.toArray 64).toList
@[csimp] theorem blake2b_stored : @blake2b = @blake2bStored := funext Blake2b.Same.blake2b_eq

end KL.Eval
