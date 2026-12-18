-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- judge.rs against KL.Entry.Judge. -/
import FV.Gen.Funs
import FV.Lower.Judge
import FV.Proof.Layout
import FV.Proof.OnceProof
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo FV.TreeKit FV.Low
open KL.Entry.Judge (renamed asking Room)
open KL.Klv.Papers (entries)
open Quick.Run (L)
namespace FV.Judge
variable {T : KL.Ends.Terms} {n : ℕ} {start : Option ℕ}

theorem o_extend32 (v : alloc.vec.Vec U32) (s : Slice U32) : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ w => w.val = v.val ++ s.val ⦄ok := by
  obtain ⟨t, e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  split; swap; simp
  split <;> rename_i m <;> rw [e, Result.match.ok] at m <;> cases m
  simp [h]

theorem renamed_spec (text : alloc.vec.Vec U32) (first : U32) (long : 2 ≤ text.val.length) (h : first.val = T.start.getD 0) :
    judge.renamed text (start.isSome && T.start.isSome) first ⦃ r => r.val.map (·.val) = renamed T start (text.val.map (·.val)) ⦄ok := by
  unfold judge.renamed
  obtain ⟨x, rest, e⟩ := List.exists_cons_of_length_pos (l := text.val) (by omega)
  split <;> rename_i c
  · ob o_vidxm _ _ => ⟨_, back⟩ ⟨-, put⟩
    oend; rw [put, e, renamed]; revert c h; cases start <;> cases T.start <;> simp
  · oend; rw [e, renamed]; revert c; cases start <;> cases T.start <;> simp

theorem asking_eq (text) : asking T n start text = let x := renamed T start text
    ([20, 0, 0, 0, 0, 0, 0, 0, 0, 0, T.start.getD 0] ++ List.replicate (n - 1) 0 ++ x.dropLast, [x.getLastD 0]) := rfl

theorem unknown_spec (text : Slice U32) (v : Usize) : judge.unknown text v ⦃ b => b = false ↔ ∀ x ∈ text.val, x.val < v.val ⦄ok := by
  refine for_inv0 (fun i => ∀ x ∈ text.val.take i, x.val < v.val) nofun fun i _ _ inv => ?_
  unfold judge.unknown_loop.body
  for_next lt; swap; · oend; rw [List.take_of_length_le (by simpa using lt)] at inv; exact iff_of_true rfl inv
  ob o_sidx _ _ => x hx
  simp only [lift, bind_tc_ok]
  split <;> oend
  · exact iff_of_false nofun fun all => by have := all x (List.mem_of_getElem? hx); scalar_tac
  · refine ⟨lt, ‹_›, rfl, fun y m => ?_⟩
    rw [List.take_add_one, hx] at m
    exact (List.mem_append.1 m).elim (inv y) fun m => by cases List.mem_singleton.1 m; scalar_tac

theorem room {text} (first : T.start.getD 0 < T.vocabulary) : Room T n start text ↔ (∀ x ∈ renamed T start text, x < T.vocabulary) ∧ 1 + (n - 1) + (renamed T start text).length ≤ longest T := by
  have whole : (KL.Ends.request (asking T n start text).1 (asking T n start text).2).text = T.start.getD 0 :: List.replicate (n - 1) 0 ++ renamed T start text := by
    have : (renamed T start text).dropLast ++ [(renamed T start text).getLastD 0] = renamed T start text := List.dropLast_append_getLast (l := renamed T start text) nofun
    exact Eq.trans (List.append_assoc (T.start.getD 0 :: List.replicate (n - 1) 0) ..) (congrArg _ this)
  have ahead : (KL.Ends.request (asking T n start text).1 (asking T n start text).2).promptLength = 1 + (n - 1) + ((renamed T start text).length - 1) := by
    rw [asking_eq]; simp [KL.Ends.request]; omega
  have some' : 0 < (renamed T start text).length := Nat.succ_pos _
  rw [Room, KL.Ends.Request.Valid, KL.Ends.Request.length, KL.Ends.Request.token, whole, ahead, longest]
  simp only [List.length_append, List.length_cons, List.length_replicate, le_min_iff]
  refine ⟨fun ⟨_, _, _, tokens, ⟨_, prompted⟩, rows, shut⟩ => ⟨fun x m => tokens x (List.mem_append_right _ m), by omega, ?_, ?_⟩,
    fun ⟨tokens, rows, prompted, shut⟩ => ⟨by omega, by omega, Nat.zero_le _, fun x m => ?_, ⟨fun s e => by rw [show T.start = _ from e]; rfl, fun m e => ?_⟩, by omega, fun c => ?_⟩⟩
  · cases e : T.prompted with
    | none => dsimp only [Option.elim]; omega
    | some m => have := prompted m e; dsimp only [Option.elim]; omega
  · split <;> rename_i c; omega
    have := shut c; omega
  · obtain m | m := List.mem_append.1 m; swap; exact tokens x m
    obtain rfl | m := List.mem_cons.1 m; exact first
    rw [List.eq_of_mem_replicate m]; omega
  · rw [show T.prompted = _ from e] at prompted; dsimp only [Option.elim] at prompted; omega
  · rw [if_neg c] at shut; omega

attribute [local irreducible] Batch.words in
theorem asked_spec {sealed own k} {terms : Slice U8} (read : KL.Klv.readKept sealed = some k) (x : lowerJudge sealed own start = some (arr terms.val)) (text) : judge.asked terms text ⦃ r =>
      let Z := KL.Entry.Judge.within k.papers.terms own; let n := (KL.Says.Judging.ofText own).length; let words := text.val.map (·.val)
      2 ≤ words.length ∧ r.elim (¬Room Z n start words) fun q => Room Z n start words ∧ (q.1.val.map (·.val), q.2.val.map (·.val)) = asking Z n start words ⦄ok := by
  rw [lowerJudge, read, Option.bind_some] at x
  obtain ⟨⟨small, ha⟩, e⟩ := Option.ite_none_right_eq_some.1 x
  rw [Option.some.inj e] at ha; clear x e; rw [lt_min_iff] at small
  generalize KL.Entry.Judge.within k.papers.terms own = T at *; generalize (KL.Says.Judging.ofText own).length = n at *
  unfold judge.asked; simp only [lift, bind_tc_ok]
  ob o_assert _ => _ long
  replace long : 2 ≤ text.val.length := by scalar_tac
  ob Layout.entries_spec _ => w hw
  rw [ha] at hw
  have get {i : ℕ} {x : Usize} (h : w.val[i]? = some x) := (hw ▸ Layout.getD_val h :).symm
  ob o_vidx _ _ => w4 h4; ob o_vidx _ _ => w1 h1
  have h1 : w1.val = (start.isSome && T.start.isSome).toNat := get h1
  rw [show decide (w1 = 1#usize) = (start.isSome && T.start.isSome) by revert h1; cases (start.isSome && T.start.isSome) <;> simp [UScalar.eq_equiv] <;> omega]
  have first : (UScalar.cast .U32 w4).val = T.start.getD 0 := by rw [UScalar.cast_val_eq, get h4]; exact Nat.mod_eq_of_lt small.2
  ob renamed_spec _ _ long first => given htext
  ob o_vidx _ _ => w0 h0; ob o_sub _ _ => zeros ⟨some', hzeros⟩; ob o_sub _ _ => last ⟨-, hlast⟩
  replace hlast : last.val = given.val.length - 1 := by simpa using hlast
  ob o_vidx _ _ => w5 h5; ob unknown_spec _ _ => odd hodd; ob o_add _ _ => sum hsum; ob o_vidx _ _ => w6 h6
  have h0 : w0.val = n := get h0
  have h5 : w5.val = T.vocabulary := get h5
  have h6 : w6.val = longest T := get h6
  have fits : Room T n start (text.val.map (·.val)) ↔ ¬(odd || decide (sum > w6)) = true := by
    rw [room small.1, ← htext, List.forall_mem_map, ← h5, ← o_deref given, ← hodd, o_deref, List.length_map, Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq]
    refine and_congr_right' ?_; clear * - h0 h6 hsum some'; scalar_tac
  split <;> rename_i full
  · oend; exact ⟨by simpa, fun has => fits.1 has full⟩
  ob o_extend32 _ _ => p hp
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨hz, -⟩
  ob o_extend32 _ _ => p' hp'; ob o_vrange _ _ => s ⟨-, -, hs⟩; ob o_extend32 _ _ => prompt hprompt
  ob o_vidx _ _ => x hx; ob Once.single_spec _ => output houtput
  oend
  refine ⟨by simpa, fits.2 full, ?_⟩
  rw [asking_eq, ← htext]; rw [hlast] at hx; dsimp only
  rw [hprompt, hp', hp, hs, o_deref, hz, ← first, hzeros, h0, hlast]
  simp [Array.make, List.dropLast_eq_take, houtput, List.getLast?_eq_getElem?, hx]
end FV.Judge
