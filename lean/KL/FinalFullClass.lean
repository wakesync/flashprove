-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalFullClass.lean: what attention keeps in every room of a long class. -/
import KL.FinalExit
import KL.FinalPlaced
import KL.SaysFullClass
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
/-- Behind the tests of curves, the program that weights of a long class hold (that of overTheStatementOfAClass) meets the bars of Says.Menu.Numbers.Full on 8,192 rows (on 2^17 in the class far), so on all requests of its rooms.
Up to 8K this is full attention in ints and Super's kinds. In wide it isn't: a layer sees all earlier keys, or those of a window of 1,024 or more.
In the class far Super's kinds and the far layers of ints see all earlier keys, the other layers of ints see their chunk of 8,192, and each whole group of four has a far one; up to three last layers may lack it. -/
theorem longClassIsFull {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) [depth : Menu.Depth] {dial} (isClass : setup.layout.lineup = .menu depth dial) (long : depth.reach.long) (tests : Says.Menu.nearOk dial)
    (weights : setup.Weights) : let held := Says.Menu.held dial (Says.Menu.whole setup.schedules setup.layout dial) weights.tensors
    let rows := if depth.far then 2 ^ 17 else 8192; held.2.Full held.1 rows ∧ Says.rows setup.schedules setup.layout ≤ rows ∧ (depth.broad → 1024 ≤ @Menu.shortest depth.reach depth) ∧ Menu.Windowed weights.tensors := by
  have s : Says.Menu.suits setup.schedules setup.layout ∧ (pairMeaning setup.schedules setup.layout).Format weights.1 := by
    have r := read.stated; have f := weights.2.2; generalize weights.1 = w at f ⊢; unfold PublicFiles.meaning at f; split_ifs at r with y
    · rw [r] at f; refine ⟨(of_decide_eq_true y).2.elim (fun a => ?_) fun a => (Bool.and_eq_true_iff.1 a).2, f⟩
      have := (of_decide_eq_true (of_decide_eq_true a).2.1).2.2; rw [isClass] at this; cases this
    obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
    unfold Says.Further.takes at b; rw [isClass] at b; rw [e] at f; exact ⟨(of_decide_eq_true b).2.1, f.1⟩
  obtain ⟨h, ⟨⟨_, m, F⟩, -⟩, -⟩ := s
  rw [Says.Menu.suits, isClass] at h
  have one : pair setup.schedules setup.layout = [(Says.Menu.whole setup.schedules setup.layout dial).player] := by rw [pair, pairAt, Bridge.Setup.members, isClass]; rfl
  obtain rfl : _ = (Says.Menu.whole setup.schedules setup.layout dial).player.branch := by simpa [one] using List.mem_of_getElem? m
  have few : depth.picks.2 ≤ 24 := by obtain ⟨_ | _ | _ | _ | _ | _ | _⟩ := depth <;> first | exact Nat.succ_le_succ (min_le_right ..) | cases long
  have k (u : depth.broad) := (of_decide_eq_true h).2.2.2.1.2 few (.inr u)
  have most := (Cards.aloof_of _ _ isClass (List.append_eq_nil_iff.1 setup.listed.2.2.1).1).2.2
  refine ⟨Says.Menu.full long h tests F, ?_, fun u => by have := k u; unfold Menu.shortest; rcases depth.reach.is with p | p <;> omega,
    fun u => (positionsOfAClass setup isClass (decide_eq_true (by have := k u; omega)) weights).2.2 u⟩
  rw [Says.rows, isClass]; exact most.trans (by unfold Menu.Depth.rows; split; exacts [le_rfl, by rcases depth.reach.is with p | p <;> omega])
end KL.Final
