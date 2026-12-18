-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- steps.rs computes the steps of Op/Step.lean. -/
import FV.Gen.Funs
import FV.Op.Step
import FV.Proof.Value
import FV.Proof.Transcript
import FV.Proof.Trees
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Hash FV.TreeKit
open Quick.Run (L)
open FlashProve.Compiler (number)
namespace FV.Steps
variable (proof : Slice U8) (t : value.Transcript)

theorem copy_spec (x : Slice U8) : steps.copy x ⦃ r => r.val = x.val ⦄ok := ospec_mono (o_extend _ _) fun _ h => by simpa using h

theorem chain_spec (text : String) (state : Std.Array U8 32#usize) (label data : Slice U8) (same : bytes label.val = Chain.letters text) :
    transcript.chain state label data ⦃ r => bytes r.val = Op.Step.chain (bytes state.val) text (bytes data.val) ⦄ok :=
  ospec_mono (Chain.chain_spec _ _ _) fun _ h => (L_arr _).symm.trans (congrArg L (h text same))

local macro "spelled" : tactic => `(tactic| (simp only [Array.val_to_slice, Array.make_val]; decide))

theorem part_spec (a b : Usize) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof ⟨a, b⟩ ⦃ r =>
    b.val ≤ (bytes proof.val).length ∧ bytes r.val = Op.Step.part (bytes proof.val) a.val (b.val - a.val) ⦄ok :=
  ospec_mono (o_srange' _ _) fun _ h => ⟨by simpa using h.2.1, by simp [h.2.2, Op.Step.part]⟩

theorem flushed_spec : steps.flushed proof t ⦃ r => bytes r.val = Op.Step.flushed (bytes proof.val) t.abs ⦄ok := by
  simp only [steps.flushed, lift, bind_tc_ok]
  ob part_spec _ _ _ => x ⟨-, hx⟩
  rw [Op.Step.flushed, show Op.Step.pending _ t.abs = bytes x.val from hx.symm]
  have empty : bytes x.val = [] ↔ x.len = 0#usize := by rw [← List.length_eq_zero_iff, bytes_length, UScalar.eq_equiv]; simp
  simp only [empty]
  split
  · oend; rfl
  · exact chain_spec "m" _ _ _ (by spelled)

theorem send_spec (n : Usize) : steps.send proof n t ⦃ r => Op.Step.send (bytes proof.val) n.val t.abs = some r.abs ⦄ok := by
  unfold steps.send
  ob o_assert _ => _ order; ob o_add _ _ => pos hpos; ob o_assert _ => _ -; ob part_spec _ _ _ => x ⟨room, hx⟩; ob copy_spec _ => got hgot
  oend
  rw [hpos] at room
  rw [Op.Step.send, if_pos ⟨order, room⟩]
  simp [value.Transcript.abs, hgot, hx, hpos]

theorem commit_spec : steps.commit proof t ⦃ r => Op.Step.commit (bytes proof.val) t.abs = some r.abs ⦄ok := by
  simp only [steps.commit, lift, bind_tc_ok]
  ob o_add _ _ => pos hpos; ob part_spec _ _ _ => x ⟨room, hx⟩; ob flushed_spec _ _ => a ha
  ob chain_spec "root" _ _ _ (by spelled) => b hb; ob copy_spec _ => got hgot
  oend
  rw [hpos] at room
  rw [Op.Step.commit, if_pos (by exact room)]
  simp [value.Transcript.abs, hgot, hx, hpos, hb, ha]

theorem draw_spec : steps.draw proof t ⦃ r => Op.Step.draw (bytes proof.val) t.abs = some r.abs ⦄ok := by
  simp only [steps.draw, lift, bind_tc_ok]
  ob flushed_spec _ _ => a ha; ob chain_spec "drawn" _ _ _ (by spelled) => b hb; ob copy_spec _ => got hgot
  oend
  simp [Op.Step.draw, value.Transcript.abs, hgot, hb, ha, Std.Array.empty]

theorem H_passes {x n} (h : number (plain x) % n = 0) : number (H x) % n = 0 := by
  by_cases c : x.length = 41 ∧ x.getD 40 0 = 44; swap; · rwa [H_plain_of_bytes fun k => c ⟨k.1, k.2.2⟩]
  have e := parts41 c.1; have size : (x.take 32).length = 32 := by simp [c.1]
  have lt : number ((x.drop 32).take 8) < 2 ^ 64 := (Quick.Run.ofLE_take _ 8).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [c.2] at e; generalize x.take 32 = state, number ((x.drop 32).take 8) = v at e size lt; subst e
  by_cases ends : EndsSearch state v
  · rw [H_of_ends size ends]; exact Nat.zero_mod _
  · exact H_of_not_ends size lt ends ▸ h

theorem worked_spec (state : Std.Array U8 32#usize) (nonce : Slice U8) (bits : Usize) (short : (bytes nonce.val).length ≤ 8) :
    steps.worked state nonce bits ⦃ r => r = true → Op.Step.Worked (bytes state.val) (bytes nonce.val) bits.val ⦄ok := by
  simp only [steps.worked, lift, bind_tc_ok]
  ob take_word_spec _ _ => v ⟨-, hv⟩; ob o_add _ _ => k hk; ob o_shr _ _ => high ⟨-, hhigh⟩
  split; · oend; nofun
  obtain rfl : high = 0#u64 := by scalar_tac
  ob new_spec => _ h0; ob update_spec _ _ => _ h1; ob update_spec _ _ => _ h2; ob tag_spec _ _ => _ h3; ob finish_plain_spec _ => d hd
  ob take_word_spec _ _ => w ⟨-, hw⟩; ob o_shl _ _ => odds ⟨few, hodds⟩; ob o_rem _ _ => rest ⟨-, hrest⟩
  oend
  replace hd := hd _ (h3 _ (h2 _ (h1 _ h0)))
  replace few : bits.val < 64 := few
  simp only [Array.val_to_slice, List.nil_append] at hd hw
  replace hw : w.val = number (bytes d.val) % 2 ^ 64 := hw.trans (Quick.Run.ofLE_take _ 8)
  replace hv : v.val = number (bytes nonce.val) := hv.trans (congrArg number (List.take_of_length_le short))
  replace hodds : odds.val = 2 ^ bits.val :=
    hodds.trans ((congrArg (· % 2 ^ 64) (Nat.one_shiftLeft _)).trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) few)))
  rw [hw, hodds, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 few.le), hd] at hrest
  rw [hv, hk, Nat.shiftRight_eq_div_pow] at hhigh
  rw [decide_eq_true_iff]
  rintro rfl
  exact ⟨(Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hhigh.symm, H_passes hrest.symm⟩

theorem work_spec (bits : Usize) : steps.work proof bits t ⦃ r => Op.Step.work (bytes proof.val) bits.val t.abs = some r.abs ⦄ok := by
  simp only [steps.work, lift, bind_tc_ok]
  ob flushed_spec _ _ => a ha; ob o_add _ _ => pos hpos; ob part_spec _ _ _ => x ⟨room, hx⟩
  rw [hpos] at room
  replace hx : bytes x.val = Op.Step.part (bytes proof.val) t.pos.val 8 := by simpa [hpos] using hx
  ob worked_spec _ _ _ (hx ▸ List.length_take_le _ _) => yes worked; ob o_assert _ => _ hyes; ob chain_spec "c" _ _ _ (by spelled) => b hb
  oend
  rw [Op.Step.work, if_pos ⟨room, ha ▸ hx ▸ worked hyes⟩]
  simp [value.Transcript.abs, hx, hpos, hb, ha]

theorem turn_spec (x : Usize) : steps.turn proof x t ⦃ r => Op.Step.turn (bytes proof.val) x.val t.abs = some r.abs ∧ r.abs.got.length = Op.Step.size x.val ⦄ok := by
  have drawn (t) : steps.draw proof t ⦃ r => Op.Step.draw (bytes proof.val) t.abs = some r.abs ∧ r.abs.got.length = 32 ⦄ok := fun r e => ⟨draw_spec _ _ r e, by
    revert r; change ospec _ _
    simp only [steps.draw, lift, bind_tc_ok]
    ob o_any _ => a -; ob o_any _ => b -; ob copy_spec _ => got hgot; oend; simp [value.Transcript.abs, hgot]⟩
  unfold steps.turn steps.worked_if Op.Step.turn Op.Step.size
  ob o_rem _ _ => odd ⟨-, (hodd : _ = _ % 2)⟩
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, hodd]
  split <;> ob o_div _ _ => n ⟨-, (hn : _ = _ / 2)⟩ <;> rw [← hn]
  · refine ospec_mono (send_spec _ _ _) fun r h => ⟨h, ?_⟩
    obtain ⟨⟨-, room⟩, e⟩ := Option.ite_none_right_eq_some.1 h
    rw [← Option.some.inj e, Op.Step.part, List.length_take, List.length_drop]; omega
  · split; exact drawn _
    ob work_spec _ _ _ => u hu; rw [hu]; exact drawn _

theorem turns_spec (w : Slice Usize) : steps.turns proof w t ⦃ r => Op.Step.turns (bytes proof.val) (w.val.map (·.val)) { t.abs with got := [] } = some r.abs ⦄ok := by
  let I (i) (s : _ × _ × _ × _) := Op.Step.turns (bytes proof.val) ((w.val.take i).map (·.val)) { t.abs with got := [] } = some (value.Transcript.abs ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩)
  refine ospec_bind (P := I w.val.length) (for_inv I rfl ?_) ?_
  · rintro i ⟨a, b, c, got⟩ - le h
    unfold steps.turns_loop.body; for_next lt
    · ob o_sidx _ _ => x hx; ob turn_spec _ _ _ => u ⟨hu, long⟩; ob o_extend _ _ => more hmore; oend
      refine ⟨lt, ‹_›, rfl, ?_⟩
      simp only [I, Op.Step.turns, List.take_add_one, hx, Option.toList_some, List.map_append, List.foldlM_append] at h ⊢
      rw [h]; simp [hu, Option.filter, long]; simp [value.Transcript.abs, hmore]
    · oend; rwa [show w.val.length = i.val by scalar_tac]
  · rintro ⟨a, b, c, got⟩ h; oend; simpa only [I, List.take_length] using h

theorem gathered_spec (starts : Slice Usize) (size : Usize) : steps.gathered proof starts size ⦃ r =>
    let parts := starts.val.map fun first => Op.Step.part (bytes proof.val) first.val size.val
    (∀ c ∈ parts, c.length = size.val) ∧ bytes r.val = parts.flatten ⦄ok := by
  unfold steps.gathered
  ob o_mul _ _ => _ -
  generalize hp : (starts.val.map fun first => Op.Step.part (bytes proof.val) first.val size.val) = parts
  refine for_inv (fun i s => (∀ c ∈ parts.take i, c.length = size.val) ∧ bytes s.val = (parts.take i).flatten) (by simp) fun i s _ _ h => ?_
  unfold steps.gathered_loop.body
  for_next lt
  · rename_i j hj
    ob o_sidx _ _ => first hfirst; ob o_add _ _ => last hlast; ob part_spec _ _ _ => x ⟨room, hx⟩; ob o_extend _ _ => out hout
    oend
    rw [hlast, Nat.add_sub_cancel_left] at hx
    have here : parts.take (i.val + 1) = parts.take i.val ++ [bytes x.val] := by rw [List.take_add_one, hx, ← hp]; simp [hfirst]
    refine ⟨lt, hj, rfl, ?_, by simp [here, hout, h.2]⟩
    rw [here, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨h.1, by rw [hx, Op.Step.part, List.length_take, List.length_drop]; omega⟩
  · oend; rwa [List.take_of_length_le (by simpa [← hp] using lt)] at h

theorem lookup_zip (p : ℕ) : ∀ (places : List ℕ) (found : List ByteArray), p ∈ places →
    L (((places.zip found).lookup p).getD .empty) = (found.map L).getD (places.idxOf p) []
  | _ :: _, [], _ => rfl
  | q :: places, x :: found, h => by
    simp only [List.map, List.zip_cons_cons, List.lookup_cons, List.idxOf_cons, BEq.comm (a := q)]
    cases g : p == q
    exacts [lookup_zip p places found (by simp_all), rfl]

theorem query_spec (shape) (root : Std.Array U8 32#usize) (places : Slice Usize) (size : Usize) : steps.query proof shape root places size t ⦃ r =>
    Op.Step.query (bytes proof.val) (Trees.toShape shape) (bytes root.val) (places.val.map (·.val)) size.val t.abs = some r.abs ⦄ok := by
  unfold steps.query
  ob o_assert _ => _ fits; ob Trees.query_spec _ _ _ _ _ => ⟨starts, pos⟩ ⟨found, opened, same⟩
  ob flushed_spec _ _ => a ha; ob gathered_spec _ _ _ => got ⟨whole, hgot⟩
  oend
  replace fits : size.val ≤ shape.leaf_length.val := fits
  rw [(KL.File.lasts_eq _).1] at opened same
  have columns : Op.Step.columns (places.val.map (·.val)) size.val (found.map L) =
      starts.deref.val.map fun first => Op.Step.part (bytes proof.val) first.val size.val := by
    have := congrArg (List.map fun c => (L c).take size.val) same
    rw [List.map_map] at this
    refine .trans (List.map_congr_left fun p hp => ?_) (this.trans ?_)
    · rw [Function.comp, KL.File.tab_get, lookup_zip _ _ _ (List.mem_dedup.2 hp)]
    · simp only [o_deref, Distinct.nums, List.map_map, Function.comp_def, KL.File.L_cut, L_arr, List.take_take, min_eq_left fits, Op.Step.part]
  refine (congrArg (Option.bind · _) opened).trans ?_
  simp only [Option.bind_some, columns]
  rw [if_pos whole, ← hgot, ← ha]; rfl
end FV.Steps
