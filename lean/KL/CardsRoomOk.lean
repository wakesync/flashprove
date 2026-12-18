-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsRoomOk.lean: all tensors in a class's format that are 0 where their masks are shut and, without budgets, have their neurons in the fewest parts are the weights of a secret. -/
import KL.CardsRoom
import KL.LotsOk
import KL.LotsBudgetOk
import KL.NarrowSound
import KL.CcLeverOk
namespace KL.Cards
open _root_.KL.Even Spec Ends Klv Bridge
theorem gated_used [Menu.Depth] {D w} (h : Menu.Sparse D w) : Lots.Used gated (fun n => (Std.HashSet.ofList ((Menu.ungated D).map fun q => (q.1, q.2.1))).contains (n.layer, n.key)) w := fun i k l no z => by
  obtain ⟨t, m, -⟩ | ⟨s, t, m, on, o⟩ | ⟨_, _, _, m, s, o⟩ := h i k l z; · exact (no (by simpa using ⟨t, m⟩)).elim
  · obtain ⟨e, he, b⟩ := (Menu.Extent.opened (w := w) (s := t.map .all) (List.forall₂_map_left_iff.2 o.flip)).2
    exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), rfl, e, he, (b e fun _ _ => rfl).1, List.forall_mem_singleton.2 on⟩
  obtain ⟨e, he, b⟩ := (Menu.Extent.opened o).2; have := b e fun _ _ => rfl
  exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem m), rfl, e, he, this.1, List.forall_mem_cons.2 ⟨s, this.2⟩⟩
variable (T : Papers) (laid : Bridge.Setup) {P : Menu.Depth} {D} (e : laid.lineup = .menu P D) (c : roomFaults T laid = [])
include e c
theorem room_lie : Shapes.Lie (Menu.shapes D) (proper (laid.laid.getD 0 [])) ∧ laid.word = [] ∧ Menu.aloof D := by
  have hS : (pair T laid)[0]? = some ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).player := by rw [pair, pairAt, Setup.members, e]; rfl
  by_cases shut : T.part.door.lets True
  · simp only [roomFaults, e, hS, Door.spares_open shut] at c; exact c.1
  simp only [roomFaults, roomAt, Door.spares_shut shut, e, hS, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  exact ⟨Shapes.lie_ok c.2.1.1.2, c.1.1.2, c.2.1.1.1.1.2⟩
/-- **The layout has room for all tensors in the format** that are 0 where their masks are shut and, without budgets, have their neurons in the fewest parts. -/
theorem roomed (formed : Formed T laid) (y : (pairOf T laid).Secrets) {w} (small : ∀ i k l, 2 * |w i k l| < prime) (f : ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).Format w) (sparse : Menu.Sparse D w)
    (lean : P.budgets = [] → Menu.Afford.Lean (Menu.families D) w) : ∃ x : (pairOf T laid).Secrets, x.2 = y.2 ∧ Agree (proper (laid.laid.getD 0 [])) (read T laid x) w := by
  have hS : (pair T laid)[0]? = some ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).player := by rw [pair, pairAt, Setup.members, e]; rfl
  obtain ⟨back, forth⟩ := formed _ (List.mem_of_getElem? hS); obtain ⟨sets, p⟩ := forth w f
  have common := (Menu.format_is (D := D) ▸ f.1.1 :).1; have more := f.1.2
  generalize Model.player _ = S at hS back p
  by_cases shut : T.part.door.lets True
  · simp only [roomFaults, e, hS, Door.spares_open shut] at c; exact c.2 formed y w small f sparse lean
  simp only [roomFaults, roomAt, Door.spares_shut shut, e, hS, show T.pair.modulus = HashCore.F128.p128 from rfl, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨⟨r, word⟩, one, kinds⟩, ⟨⟨⟨⟨ok, -⟩, some⟩, -⟩, c⟩, paid⟩ := c
  obtain ⟨l, k, fine⟩ := (Option.any_eq_true ..).1 some; obtain ⟨lines, V, s, budget⟩ := Menu.more_passes k more
  replace p := p.elim id (fills_pass one kinds small)
  have ⟨W, B, u, hold⟩ := p; subst u
  have keeps := Menu.budgeted (s ▸ Menu.countable ok common) budget; rw [s] at keeps; rw [k] at paid
  obtain ⟨x, a, tidy, agree, zero⟩ := Lots.lots_ok prime_eq c B.small hold ((Menu.laws_hold ok common).more B.small hold) (Menu.Afford.met paid ok common hold (Narrow.lines_hold Menu.Levers.sound (List.all_eq_true.1 fine) lines) keeps lean) (gated_used sparse)
  have d : laid.branch x = 0 := by simp [Layout.branch, word]
  have v := agree_passes r agree (fun i k l => least_small prime_eq _) (fun q m => (kinds q m).1) sets p
  refine ⟨(⟨x, a, ⟨⟨_, by rw [d, List.getElem?_map, hS]; rfl, back _ (by rw [Layout.at, d]; exact v.1) (by rw [Layout.at, d]; exact v.2)⟩, by rwa [Layout.tidy, List.headD_eq_head?_getD, List.head?_eq_getElem?]⟩,
    fun e he => by simp [word, d], fun q hq j hj r hr => ?_⟩, y.2), rfl, show Agree _ (laid.at .weight x x) _ by rwa [Layout.at, d]⟩
  rw [d] at hq; simpa using zero _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr) _ (List.mem_map_of_mem hq)
end KL.Cards
