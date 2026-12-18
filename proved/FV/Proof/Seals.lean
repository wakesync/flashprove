-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- seals.rs against KL/Desk.lean. -/
import FV.Gen.Funs
import FV.Proof.TreePaths
import KL.Desk
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Hash FV.TreeKit
open KL.File (takeL pathL)
open KL.Hash (blake)
open FlashProve.Compiler (number littleEndian tagged wordBytes)
namespace FV.Seals

theorem cut_eq (f : Slice U8) (o n : Usize) : seals.cut f o n ⦃ r => o.val + n.val ≤ f.val.length ∧ r.val = (f.val.drop o.val).take n.val ⦄ok := by
  unfold seals.cut
  step*

theorem cut_spec (f : Slice U8) (o n : Usize) : seals.cut f o n ⦃ r => takeL (arr f.val) n.val o.val = some (bytes r.val, o.val + n.val) ⦄ok := by
  intro r e
  obtain ⟨fits, same⟩ := cut_eq f o n r e
  have : n.val ≤ f.val.length - o.val := by omega
  simp [takeL, KL.File.take, Functor.map, StateT.map, this, KL.File.L_cut, same]

theorem number_spec (x : Slice U8) : seals.number x ⦃ r => r.val = number (bytes x.val) ⦄ok := by
  unfold seals.number
  ob o_assert _ => _ len
  obtain ⟨a, b, c, d, e⟩ := List.length_eq_four.1 (show x.val.length = 4 by simpa using congrArg UScalar.val len)
  step*
  simp_all [number]

theorem seal_spec (a b : Slice U8) (u : U8) : seals.seal a b u ⦃ r => bytes r.val = H (tagged u.val (bytes a.val ++ bytes b.val)) ⦄ok := by
  unfold seals.seal
  ob new_spec => _ h₀
  ob update_spec _ _ => _ h₁
  ob update_spec _ _ => _ h₂
  ob tag_spec _ _ => _ h₃
  exact fun r e => finish_spec _ r e _ (h₃ _ (h₂ _ (h₁ _ h₀)))

theorem put_word_spec (s : hash.Hasher) (w : U64) : seals.put_word s w ⦃ t => ∀ l, Holds s l → Holds t (l ++ littleEndian 4 w.val) ⦄ok := by
  unfold seals.put_word
  ob word_bytes_spec _ => a ha
  simp only [lift, bind_tc_ok]
  ob cut_eq _ _ _ => x ⟨-, hx⟩
  have : bytes x.val = littleEndian 4 w.val := by simp [hx, ha, littleEndian, ← List.map_take]
  exact this ▸ update_spec s x

theorem put_words_spec (s : hash.Hasher) (words : Slice U32) :
    seals.put_words s words ⦃ t => ∀ l, Holds s l → Holds t (l ++ wordBytes (words.val.map (·.val))) ⦄ok := by
  unfold seals.put_words
  simp only [lift, bind_tc_ok]
  ob put_word_spec _ _ => first h
  refine for_inv (fun i t => ∀ l, Holds s l → Holds t (l ++ littleEndian 4 words.val.length ++ (words.val.take i).flatMap (littleEndian 4 ·.val)))
    (by simpa using h) fun i t _ _ inv => ?_
  unfold seals.put_words_loop.body
  for_next lt
  · ob o_sidx _ _ => w hw
    simp only [lift, bind_tc_ok]
    ob put_word_spec _ _ => u hu
    oend
    exact ⟨lt, ‹_›, rfl, fun l h => by simpa [List.take_add_one, hw] using hu _ (inv l h)⟩
  · oend
    rw [List.take_of_length_le (by simpa using lt)] at inv
    simpa [wordBytes, List.flatMap_map] using inv

theorem client_seal_spec (salt masks reply : Slice U8) (prompt output : Slice U32) : seals.client_seal salt masks reply prompt output ⦃ r => bytes r.val =
    H (tagged 6 (bytes salt.val ++ bytes masks.val ++ [] ++ bytes reply.val ++ wordBytes (prompt.val.map (·.val)).tail ++ wordBytes (output.val.map (·.val)))) ⦄ok := by
  unfold seals.client_seal
  ob new_spec => _ h₀
  ob update_spec _ _ => _ h₁
  ob update_spec _ _ => _ h₂
  ob update_spec _ _ => _ h₃
  ob o_srange' _ _ => rest ⟨-, -, tail⟩
  ob put_words_spec _ _ => _ h₄
  ob put_words_spec _ _ => _ h₅
  ob tag_spec _ _ => _ h₆
  rw [List.take_of_length_le (by simp)] at tail
  exact fun r e => by simpa [tail] using finish_spec _ r e _ (h₆ _ (h₅ _ (h₄ _ (h₃ _ (h₂ _ (h₁ _ h₀))))))

/-! ## Reading a file -/

/-- From position o on, the parser x takes the rest of the file and gives a. -/
def Ends {α : Type} (f : Slice U8) (x : KL.File.Cur α) (o : ℕ) (a : α) : Prop := x o = some (a, f.val.length)

section
variable {α β : Type} {f : Slice U8} {x : KL.File.Cur α} {a : α}
theorem Ends.whole (h : Ends f x 0 a) : KL.File.whole (arr f.val) x = some a := by simp [KL.File.whole, show x 0 = _ from h]
theorem Ends.bind {k : α → KL.File.Cur β} {o o' p b} (h : x o' = some (a, p)) (g : Ends f (k a) p b) (same : o = o' := by scalar_tac) : Ends f (x >>= k) o b := by
  show (x o).bind _ = _
  rw [same, h]; exact g
end

theorem path_spec (f : Slice U8) (pos slots : Usize) (root : Std.Array U8 32#usize) (slot : Usize) {leaf : Std.Array U8 32#usize} {x} (h : bytes leaf.val = H x) :
    seals.path f pos slots root slot leaf ⦃ _ => pathL (blake true) (arr f.val) slots.val (bytes root.val) slot.val x pos.val = some ((), f.val.length) ⦄ok := by
  unfold seals.path
  ob o_push _ _ => places hp
  ob o_push _ _ => nodes hn
  ob TreePaths.paths_spec _ _ _ _ _ _ => last climbs
  intro _ e
  have := congrArg UScalar.val (o_assert _ _ e)
  simp only [hp, hn, TreePaths.known, this] at climbs
  rw [pathL, ← arr_eq (a := blake true x.toByteArray) h]
  simpa [arr] using climbs

variable (slots n : Usize) (root : Std.Array U8 32#usize) (q : KL.File.Tests ℕ)

theorem receipt_spec (prompt output : Slice U32) (f : Slice U8) : seals.receipt slots n root prompt output f ⦃ r =>
    r.1.val = number (((bytes f.val).drop 1).take 4) ∧ (q.holds r.1.val (bytes r.2.val) (prompt.val.map (·.val)) (output.val.map (·.val)) = true →
    KL.File.receipt (blake true) slots.val n.val (bytes root.val, q) (prompt.val.map (·.val)) (output.val.map (·.val)) (arr f.val) = some ()) ⦄ok := by
  unfold seals.receipt
  ob o_any _ => form got
  have hForm := cut_spec _ _ _ _ got
  ob o_sidx _ _ => _ first
  ob o_assert _ => _ rfl
  ob o_any _ => _ four
  have hSlot := cut_spec _ _ _ _ four
  ob number_spec _ => slot same
  ob cut_spec _ _ _ => _ hOthers
  ob cut_spec _ _ _ => _ hSalt
  ob cut_spec _ _ _ => masks hMasks
  ob o_add _ _ => _ _
  ob cut_spec _ _ _ => _ hSalt'
  ob o_add _ _ => _ _
  ob cut_spec _ _ _ => _ hMask
  ob seal_spec _ _ _ => _ reply
  simp only [lift, bind_tc_ok]
  ob client_seal_spec _ _ _ _ _ => _ mine
  ob seal_spec _ _ _ => _ leaf
  ob o_add _ _ => _ _
  ob path_spec _ _ _ _ _ leaf => _ path
  oend
  refine ⟨by rw [same, (cut_eq _ _ _ _ four).2, bytes_take, bytes_drop]; rfl, fun holds => ?_⟩
  have zero : bytes form.val = [0] := by
    obtain ⟨a, e⟩ := List.length_eq_one_iff.1 (show form.val.length = 1 by obtain ⟨fits, e⟩ := cut_eq _ _ _ _ got; simpa [e] using fits)
    simp only [e] at first ⊢; cases first; rfl
  simp only [Array.val_to_slice, mine, reply, same] at path holds
  refine Ends.whole (.bind hForm (.bind hSlot (.bind hOthers (.bind hSalt (.bind hMasks ?_)))))
  simp only [if_pos zero, bind_assoc, pure_bind]
  refine .bind hSalt' (.bind hMask (.bind path ?_))
  simp only [holds, guard_true]; rfl

theorem opening_spec (f : Slice U8) : seals.opening slots n root f ⦃ r => ∀ v, q.verdict r.1.val (bytes r.2.val) = some v →
    KL.File.shownBits (blake true) slots.val n.val (bytes root.val, q) (arr f.val) = some (r.1.val, v) ⦄ok := by
  unfold seals.opening
  ob cut_spec _ _ _ => _ hSlot
  ob number_spec _ => slot same
  ob cut_spec _ _ _ => _ hOthers
  ob cut_spec _ _ _ => _ hSalt
  ob cut_spec _ _ _ => masks hMasks
  ob seal_spec _ _ _ => _ mine
  simp only [lift, bind_tc_ok]
  ob seal_spec _ _ _ => _ leaf
  ob o_add _ _ => _ _
  ob path_spec _ _ _ _ _ leaf => _ path
  oend
  intro v reads
  simp only [Array.val_to_slice, mine, same] at path reads ⊢
  refine Ends.whole (.bind hSlot (.bind hOthers (.bind hSalt (.bind hMasks (.bind path ?_)))))
  simp only [reads]; rfl
end FV.Seals
