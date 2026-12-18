-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- request.rs against KL.Ends.request. -/
import FV.Gen.Funs
import FV.Ok
import FV.Op.Client
open Aeneas Aeneas.Std Result Tie
open KL.Ends (Request)
namespace FV.Request

def ns (s : Slice Usize) : List ℕ := s.val.map (·.val)
@[simp] theorem length_ns (s) : (ns s).length = s.val.length := List.length_map _
theorem index_spec (s : Slice Usize) (i : Usize) : Slice.index_usize s i ⦃ x => i.val < s.val.length ∧ x.val = (ns s).getD i.val 0 ⦄ok :=
  ospec_mono (o_sidx s i) fun x h => ⟨(List.getElem?_eq_some_iff.1 h).1, by simp [ns, h]⟩

variable (prompt output : Slice Usize)
local notation "R" => KL.Ends.request (ns prompt) (ns output)

theorem length_eq : (R).length = prompt.val.length - 10 + output.val.length := by simp [KL.Ends.request, Request.length]
theorem reply_eq : (R).replyLength = output.val.length := by rw [Request.replyLength, length_eq]; simp [KL.Ends.request]
theorem class_eq : (R).scoreClass = (ns prompt).getD 0 0 := by simp only [KL.Ends.request]; cases ns prompt <;> rfl

theorem length_spec : fv.request.length prompt output ⦃ n => n.val = (R).length ⦄ok := by
  unfold fv.request.length
  step*
  simp_all [length_eq]

theorem token_spec (t : Usize) : fv.request.token prompt output t ⦃ x => x.val = (R).token t.val ⦄ok := by
  unfold fv.request.token
  ob o_sub _ _ => first ⟨-, (e : _ = prompt.val.length - 10)⟩
  simp only [Request.token, KL.Ends.request]
  split
  · ob o_add _ _ => i (hi : _ = 10 + _)
    refine ospec_mono (index_spec _ _) fun x h => ?_
    rw [List.getD_append _ _ _ _ (by simp; scalar_tac)]; simp [h.2, hi]
  · ob o_sub _ _ => i ⟨le, hi⟩
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_drop, length_ns, ← e, ← hi]
    split
    · exact ospec_mono (index_spec _ _) fun x h => h.2
    · oend; rw [List.getD_eq_default _ _ (by simp; scalar_tac)]; rfl

theorem least_spec (a b : Usize) : fv.request.least a b ⦃ x => x.val = min a.val b.val ⦄ok := by
  unfold fv.request.least; split <;> oend <;> scalar_tac

theorem gaps_spec {c : Usize} (h : c.val = (ns prompt).getD 0 0) : fv.request.gaps c (Slice.len output) ⦃ x => x.val = (R).G ⦄ok := by
  unfold fv.request.gaps
  ob o_mul _ _ => a (ha : _ = output.val.length * 2816)
  ob o_add _ _ => b (hb : _ = output.val.length + 128)
  ob o_rem _ _ => k ⟨-, (hk : _ = _ % 7)⟩
  ob o_aidx _ _ => x hx
  ob o_mul _ _ => d hd
  refine ospec_mono (least_spec _ _) fun r hr => ?_
  rw [hr, hd, ha, hb, Request.G, reply_eq, class_eq, ← h, ← hk]
  have : k.val < 7 := by omega
  generalize k.val = j at *
  interval_cases j <;> cases hx <;> rfl

theorem clipped_spec {c : Usize} (h : c.val = (ns prompt).getD 0 0) : fv.request.clipped c (Slice.len output) ⦃ x => x.val = (R).K ⦄ok := by
  unfold fv.request.clipped
  ob o_div _ _ => a ⟨-, (ha : _ = output.val.length / 1024)⟩
  ob o_add _ _ => b (hb : _ = 1 + _)
  ob o_div _ _ => d ⟨-, (hd : _ = _ / 7)⟩
  ob o_rem _ _ => k ⟨-, (hk : _ = _ % 3)⟩
  ob o_aidx _ _ => x hx
  refine ospec_mono (least_spec _ _) fun r hr => ?_
  rw [hr, Request.K, reply_eq, class_eq, ← h, ← hd, ← hk, ← ha, ← hb]
  have : k.val < 3 := by omega
  generalize k.val = j at *
  interval_cases j <;> cases hx <;> rfl

theorem full_spec (i : Usize) : fv.request.full prompt i ⦃ b =>
    i.val < (ns prompt).length ∧ (ns prompt).getD i.val 0 ≤ 4294967295 ∧ (b ↔ (ns prompt).getD i.val 0 = 4294967295) ⦄ok := by
  unfold fv.request.full
  ob index_spec _ _ => x ⟨lt, e⟩
  ob o_assert _ => _ le
  oend
  rw [← e, decide_eq_true_eq]
  exact ⟨by simpa using lt, le, by scalar_tac⟩

theorem piece_spec : fv.request.piece prompt ⦃ b => (b ↔ (R).piece) ⦄ok := by
  unfold fv.request.piece
  ob full_spec _ _ => b1 ⟨-, l1, e1⟩; ob full_spec _ _ => b2 ⟨-, l2, e2⟩; ob full_spec _ _ => b3 ⟨-, l3, e3⟩; ob full_spec _ _ => b4 ⟨-, l4, e4⟩
  ob full_spec _ _ => b5 ⟨-, l5, e5⟩; ob full_spec _ _ => b6 ⟨-, l6, e6⟩; ob full_spec _ _ => b7 ⟨-, l7, e7⟩; ob full_spec _ _ => b8 ⟨(long : 8 < _), l8, e8⟩
  oend
  simp only [Bool.and_eq_true, e1, e2, e3, e4, e5, e6, e7, e8, Request.piece, KL.Ends.request]
  clear e1 e2 e3 e4 e5 e6 e7 e8
  generalize ns prompt = p at *
  match p, long with
  | _ :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: _, _ =>
    change a1 ≤ _ at l1; change a2 ≤ _ at l2; change a3 ≤ _ at l3; change a4 ≤ _ at l4; change a5 ≤ _ at l5; change a6 ≤ _ at l6; change a7 ≤ _ at l7; change a8 ≤ _ at l8
    simp
    omega

theorem when_spec (b : Bool) (x : Usize) : fv.request.when b x ⦃ r => r.val = if b then x.val else 0 ⦄ok := by
  unfold fv.request.when; split <;> oend <;> rfl

theorem entry_spec (question marked key t : Usize) : fv.request.entry prompt output question marked key t ⦃ x =>
    x.val = Op.Client.entry R question.val marked.val key.val t.val ⦄ok := by
  unfold fv.request.entry Op.Client.entry
  ob length_spec _ _ => n hn
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, ← hn]
  split
  · exact token_spec _ _ _
  split
  · ob o_add _ _ => i (hi : _ = _ + 1)
    exact hi ▸ token_spec _ _ _
  split
  · ob o_sub _ _ => a ⟨-, (ha : _ = prompt.val.length - 11)⟩
    ob o_sub _ _ => b ⟨-, (hb : _ = _ - 1)⟩
    exact ospec_mono (when_spec _ _) fun r hr => hr.trans (if_congr (by simp [KL.Ends.request]; omega) rfl rfl)
  split
  · ob o_sub _ _ => a ⟨-, (ha : _ = _ - 2)⟩
    ob index_spec _ _ => c ⟨-, hc⟩
    ob o_div _ _ => d ⟨-, hd⟩
    ob o_rem _ _ => e ⟨-, he⟩
    exact ospec_mono (when_spec _ _) fun r hr => hr.trans (if_congr (by simp [ha]) (by rw [he, hd, hc, Request.E, class_eq]; rfl) rfl)
  ob o_add _ _ => a ha
  ob o_sub _ _ => b ⟨-, (hb : _ = _ - 1)⟩
  rw [← ha, ← hb]
  split
  · ob piece_spec _ output => p hp
    ob when_spec _ _ => c hc
    refine ospec_mono (o_add _ _) fun r hr => ?_
    rw [hr, hc]; simp only [Bool.and_eq_true, decide_eq_true_eq, hp]; split <;> rfl
  · oend; rfl

theorem at_most_spec (words : Slice Usize) (first top : Usize) : fv.request.at_most words first top ⦃ _ => ∀ x ∈ (ns words).drop first.val, x ≤ top.val ⦄ok := by
  refine for_inv0 (fun i => ∀ j, first.val ≤ j → j < i → (ns words).getD j 0 ≤ top.val) (by omega) fun i _ _ inv => ?_
  unfold fv.request.at_most_loop.body
  for_next lt
  · ob index_spec _ _ => x ⟨-, e⟩
    ob o_assert _ => _ (le : x.val ≤ top.val)
    oend
    refine ⟨lt, ‹_›, rfl, fun j a b => ?_⟩
    obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 b
    exacts [inv j a h, e ▸ le]
  · oend
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hx
    rw [← List.getD_eq_getElem _ 0]
    exact inv _ (by omega) (by simp at hj lt; omega)

theorem check_words_spec (classes : Usize) : fv.request.check_words prompt output classes ⦃ _ => Op.Client.Words (ns prompt) (ns output) classes.val ⦄ok := by
  unfold fv.request.check_words
  ob index_spec _ _ => c ⟨-, hc⟩
  ob o_assert _ => _ (lt : c.val < classes.val)
  ob o_assert _ => _ (a : 10 < prompt.val.length)
  ob o_assert _ => _ (b : 0 < output.val.length)
  ob o_add _ _ => n (hn : _ = prompt.val.length + output.val.length)
  ob o_assert _ => _ (short : n.val ≤ 4294967295)
  ob at_most_spec _ _ _ => _ p
  refine ospec_mono (at_most_spec _ _ _) fun _ o => ⟨?_, by simpa, by simpa, by simp; omega, fun x h => Nat.lt_succ_of_le (p x h), fun x h => Nat.lt_succ_of_le (o x h)⟩
  exact ((class_eq prompt output).trans hc.symm).trans_lt lt

theorem check_text_spec (vocabulary start : Usize) : fv.request.check_text prompt output vocabulary start ⦃ _ =>
    Op.Client.Text (ns prompt) (ns output) vocabulary.val start.val ⦄ok := by
  unfold fv.request.check_text
  ob index_spec _ _ => c ⟨-, hc⟩
  ob o_assert _ => _ (le : c.val ≤ 320)
  ob index_spec _ _ => s ⟨-, (hs : _ = (ns prompt).getD 10 0)⟩
  ob o_add _ _ => n (hn : _ = _ + 1)
  ob o_assert _ => _ first
  ob o_sub _ _ => top ⟨(pos : 1 ≤ _), (ht : _ = _ - 1)⟩
  ob at_most_spec _ _ _ => _ p
  refine ospec_mono (at_most_spec _ _ _) fun _ o => ⟨hc.symm.trans_le le, ?_, fun x h => by have := p x h; omega, fun x h => by have := o x h; omega⟩
  rw [← hs, ← hn]; simpa [UScalar.eq_equiv] using first
end FV.Request
