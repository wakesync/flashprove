-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- own_leaves.rs computes FV.Op.Client.first and ofRequest. -/
import FV.Gen.Funs
import FV.Proof.Request
import FV.Proof.Value
open Aeneas Aeneas.Std Result Tie fv
open FV.Request
namespace FV.OwnLeaves

theorem all_zero_spec (x : value.Args) (v : Usize) : own_leaves.all_zero x v ⦃ b => b = x.vals.all (·.f v.val = 0) ⦄ok := by
  have len : x.vals.length = x.which.val.length := List.length_map _
  refine for_inv (fun i b => b = (x.vals.take i).all (·.f v.val = 0)) (by simp) fun i b _ _ inv => ?_
  unfold own_leaves.all_zero_loop.body
  for_next lt
  · ob Value.get_spec _ _ => a (ha : _ = x.vals.getD _ _)
    ob Value.fs_spec _ => s hs
    ob o_sidx _ _ => f hf
    ob Field.is_zero_spec _ => c hc
    oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    have lt' : i.val < x.vals.length := len ▸ lt
    have : Field.z f = x.vals[i.val].f v.val := by rw [← List.getD_eq_getElem _ .none, ← ha, ← Value.zs_eq hs]; simp [Field.zs, hf]
    rw [List.take_succ_eq_append_getElem lt', List.all_append, ← inv, hc, this]; simp
  · oend
    rwa [List.take_of_length_le (by rw [len]; simpa using lt)] at inv

theorem first_zero_spec (x : value.Args) (n : Usize) : own_leaves.first_zero x n ⦃ v =>
    (List.range n.val).find? (fun v => x.vals.all (·.f v = 0)) = some v.val ⦄ok := by
  refine loop_inv (fun v : Usize => ∀ u < v.val, x.vals.all (·.f u = 0) = false) (by simp) fun v inv => ?_
  unfold own_leaves.first_zero_loop.body own_leaves.passes
  rw [bind_assoc]
  ob o_assert _ => _ (lt : v.val < n.val)
  ob all_zero_spec x _ => b hb
  cases b
  · rw [if_neg (by simp)]
    ob o_add _ _ => u (hu : _ = _ + 1)
    oend
    intro w hw
    obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 (hu ▸ hw)
    exacts [inv w h, hb.symm]
  · rw [if_pos rfl]; oend
    exact List.find?_range_eq_some.2 ⟨hb.symm, List.mem_range.2 lt, fun u hu => by rw [inv u hu]; rfl⟩

theorem first_spec (x : value.Args) (n : Usize) : own_leaves.first x n ⦃ v => v.abs = Op.Client.first x.vals n.val ⦄ok := by
  unfold own_leaves.first
  ob first_zero_spec _ _ => v found
  ob o_push _ _ => out e
  oend
  rw [Op.Client.first, found, value.Val.abs, e]; rfl

theorem single_spec (n : Usize) : own_leaves.single n ⦃ v => v.abs = .prime [(n.val : Z)] ⦄ok := by
  unfold own_leaves.single
  ob Field.of_usize_spec _ => f hf
  ob o_push _ _ => out e
  oend
  rw [value.Val.abs, e, ← hf]; rfl

theorem spot_spec (slot n : Usize) : own_leaves.spot slot n ⦃ v => v.val.map Field.z = (List.range n.val).map fun i => if i = slot.val then 1 else 0 ⦄ok := by
  refine for_inv (fun i (v : alloc.vec.Vec field.F) => v.val.map Field.z = (List.range i).map fun i => if i = slot.val then 1 else 0) (by simp) fun i v _ le inv => ?_
  unfold own_leaves.spot_loop.body
  for_next lt
  · have same : own_leaves.same i slot ⦃ x => x.val = if i.val = slot.val then 1 else 0 ⦄ok := by
      simp only [own_leaves.same, UScalar.eq_equiv]; split <;> oend <;> rfl
    ob same => x hx
    ob Field.of_usize_spec _ => f hf
    ob o_push _ _ => out e
    oend
    exact ⟨lt, ‹_›, rfl, by simp [e, inv, List.range_succ, hf, hx]⟩
  · oend; rwa [show i.val = n.val by scalar_tac] at inv

variable (slot : Usize) (prompt output w : Slice Usize)

theorem valid_spec : own_leaves.valid slot prompt output w ⦃ _ => Op.Client.Valid slot.val (ns prompt) (ns output) (ns w) ⦄ok := by
  unfold own_leaves.valid
  ob index_spec _ _ => w0 ⟨-, (e0 : _ = (ns w).getD 0 0)⟩
  ob check_words_spec _ _ _ => _ words
  ob index_spec _ _ => w1 ⟨-, (e1 : _ = (ns w).getD 1 0)⟩
  ob index_spec _ _ => w2 ⟨-, (e2 : _ = (ns w).getD 2 0)⟩
  ob check_text_spec _ _ _ _ => _ text
  ob length_spec _ _ => n hn
  ob index_spec _ _ => w3 ⟨-, (e3 : _ = (ns w).getD 3 0)⟩
  ob o_assert _ => _ (most : n.val ≤ w3.val)
  ob index_spec _ _ => w4 ⟨-, (e4 : _ = (ns w).getD 4 0)⟩
  ob o_rem _ _ => a ⟨-, ha⟩
  ob o_mul _ _ => b (hb : _ = 32 * _)
  ob o_add _ _ => c hc
  ob index_spec _ _ => w5 ⟨-, (e5 : _ = (ns w).getD 5 0)⟩
  ob o_assert _ => _ (rows : c.val ≤ w5.val)
  ob index_spec _ _ => w6 ⟨-, (e6 : _ = (ns w).getD 6 0)⟩
  refine ospec_mono (o_assert _) fun _ (low : slot.val < w6.val) => ?_
  rw [Op.Client.Valid, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← hn, ← ha, ← hb, ← hc]
  exact ⟨words, text, most, rows, low⟩

theorem shifted_spec (t : Usize) : own_leaves.shifted slot prompt output w t ⦃ x =>
    x.val = Op.Client.shifted slot.val (KL.Ends.request (ns prompt) (ns output)) (ns w) t.val ⦄ok := by
  unfold own_leaves.shifted Op.Client.shifted
  ob index_spec _ _ => w1 ⟨-, (e1 : _ = (ns w).getD 1 0)⟩
  ob o_rem _ _ => a ⟨-, ha⟩
  ob o_mul _ _ => o (ho : _ = 32 * _)
  rw [← e1, ← ha, ← ho]
  simp only [UScalar.le_equiv]
  split
  · ob index_spec _ _ => w2 ⟨-, (e2 : _ = (ns w).getD 2 0)⟩
    ob index_spec _ _ => w3 ⟨-, (e3 : _ = (ns w).getD 3 0)⟩
    ob index_spec _ _ => w4 ⟨-, (e4 : _ = (ns w).getD 4 0)⟩
    ob o_sub _ _ => u ⟨-, hu⟩
    rw [← e2, ← e3, ← e4, ← hu]
    exact entry_spec _ _ _ _ _ _
  · oend; rfl

theorem rows_spec (n : Usize) : own_leaves.rows slot prompt output w n ⦃ v =>
    v.val.map Field.z = (List.range n.val).map fun t => (Op.Client.shifted slot.val (KL.Ends.request (ns prompt) (ns output)) (ns w) t : Z) ⦄ok := by
  refine for_inv (fun i (v : alloc.vec.Vec field.F) =>
    v.val.map Field.z = (List.range i).map fun t => (Op.Client.shifted slot.val (KL.Ends.request (ns prompt) (ns output)) (ns w) t : Z)) (by simp) fun i v _ le inv => ?_
  unfold own_leaves.rows_loop.body
  for_next lt
  · ob shifted_spec _ _ _ _ _ => x hx
    ob Field.of_usize_spec _ => f hf
    ob o_push _ _ => out e
    oend
    exact ⟨lt, ‹_›, rfl, by simp [e, inv, List.range_succ, hf, hx]⟩
  · oend; rwa [show i.val = n.val by scalar_tac] at inv

theorem block_spec (width : Usize) : own_leaves.block slot width ⦃ v => v.abs = .numbers [slot.val / width.val] ⦄ok := by
  unfold own_leaves.block
  step*
  simp_all [value.Val.abs]

theorem low_byte_spec : own_leaves.low_byte slot ⦃ v => v.abs = .ofBytes [.ofNat slot.val] ⦄ok := by
  simp only [own_leaves.low_byte, lift, bind_tc_ok]
  ob o_push _ _ => out e
  oend
  have : ByteIo.u8 (UScalar.cast .U8 slot) = .ofNat slot.val := UInt8.toNat_inj.1 (UScalar.cast_val_eq .U8 slot)
  simp [value.Val.abs, e, ByteIo.bytes, this]

theorem of_request_spec (code : Usize) : own_leaves.of_request code slot prompt output w ⦃ v =>
    v.abs = Op.Client.ofRequest code.val slot.val (ns prompt) (ns output) (ns w) ⦄ok := by
  unfold own_leaves.of_request Op.Client.ofRequest
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  split
  · ob index_spec _ _ => n ⟨-, e⟩
    ob spot_spec _ _ => v hv
    oend; exact congrArg Val.prime (hv.trans (by rw [e]; rfl))
  split
  · ob valid_spec _ _ _ _ => _ valid
    exact ospec_mono (single_spec _) fun v h => by simp [h, valid]
  split
  · ob index_spec _ _ => c ⟨-, e⟩
    ob gaps_spec prompt output e => g hg
    exact hg ▸ single_spec _
  split
  · ob index_spec _ _ => c ⟨-, e⟩
    ob clipped_spec prompt output e => g hg
    exact hg ▸ single_spec _
  split
  · ob index_spec _ _ => n ⟨-, (e : _ = (ns w).getD 0 0)⟩
    exact e ▸ block_spec _ _
  split
  · exact low_byte_spec _
  ob index_spec _ _ => n ⟨-, e⟩
  ob rows_spec _ _ _ _ _ => v hv
  oend; exact congrArg Val.prime (hv.trans (by rw [e]; rfl))

theorem run_spec (code : Usize) (x : value.Args) : own_leaves.run code x w ⦃ v => v.abs = if code.val = 1 then Op.Client.first x.vals ((ns w).getD 0 0)
    else Op.Client.ofRequest code.val ((x.vals.getD 0 .none).nat 0) (x.vals.getD 1 .none).nats (x.vals.getD 2 .none).nats (ns w) ⦄ok := by
  unfold own_leaves.run
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  split
  · ob index_spec _ _ => n ⟨-, (e : _ = (ns w).getD 0 0)⟩
    exact e ▸ first_spec _ _
  ob Value.get_spec _ _ => a (ha : _ = x.vals.getD 0 _)
  ob Value.nats_spec _ => s hs
  ob index_spec _ _ => slot ⟨-, e⟩
  ob Value.get_spec _ _ => b (hb : _ = x.vals.getD 1 _)
  ob Value.nats_spec _ => prompt hp
  ob Value.get_spec _ _ => c (hc : _ = x.vals.getD 2 _)
  ob Value.nats_spec _ => output ho
  refine ospec_mono (of_request_spec _ _ _ _ _) fun v h => ?_
  rw [h, e, ← ha, ← hb, ← hc, Val.nat, ← hs, ← hp, ← ho]; rfl
end FV.OwnLeaves
