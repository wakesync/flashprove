-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlockTest
import Proofs.Family.Multiples

/-! Lines through two members of a class that differ in a switch. -/

noncomputable section
open scoped Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Multiples
open KL KL.Bridge KL.Ends KL.Final Statements Proofs.Front Proofs.Closed Proofs.Extra.Commits
theorem switch_bit [Menu.Depth] {fs w key} (h : (Menu.common fs).Passes [] w) (m : key ∈ Menu.switches fs 0) : w 0 key [0] ≠ 2 := by
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  have z (a m e he) := (h.of_all (.head _) e he).zero a m
  simp only [Menu.both, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range] at z
  have : W.weights 0 key [0] = 0 ∨ W.weights 0 key [0] = 1 := Menu.bit_of (small ..) (by simpa [Menu.bitRule, Spec.World.weights] using z.1.1.2.1.2 0 (by omega) key m _ ok_zero)
  omega
/-- Listed shapes have the switch on and off, and it is an entry of the matrix. -/
def Switches (P : Menu.Depth) (D : Llama.Dial) (laid : List Entry) (key : String) : Prop := key ∈ @Menu.switches (@Menu.families P D) 0 ∧
  (∀ b : Bool, ∃ s ∈ Menu.Shape.chosen P none, s.isOn 0 key = b) ∧ (laid.find? (·.n = ⟨.weight, 0, key⟩)).any linear
theorem switched (c : Closed) (made : Laid c) {P D key} : let L := (c.V.contents 0).layout; L.lineup = .menu P D ∧ L.word = [] → Switches P D (L.laid.getD 0 []) key → Leaves (c.V.format false) := by
  intro L ⟨is, nil⟩ ⟨m, two, straight⟩
  letI := intake fun _ => c
  obtain ⟨x, pin, texts, own, e, r, tie⟩ := Tie.tie_at (passes (fun _ => c) 0) (Closed.is (fun _ => c) 0) 0
  let F := c.V.rooms.setup 0; let laid := L.laid.getD 0 []
  have zero (w : List ℕ → ZMod HashCore.F128.p128) : L.branch w = 0 := by simp [Layout.branch, nil, sumT]
  obtain ⟨y, -⟩ := pair_blank _ _ made.2.1.2 0 Lineup.length_members.1
  have some (b : Bool) : ∃ w : F.Weights, tensors .weight laid w.1 0 key [0] = b.toNat := by
    obtain ⟨s, u, on⟩ := two b; obtain ⟨z, ⟨has, -⟩, -⟩ := Cards.filledAt _ _ is made.2.1.1 F.listed.2.2.1 y s u
    have := has.2 0 (Nat.zero_le _) key m; rw [Cards.read, Layout.at, on] at this; erw [zero] at this
    exact ⟨Proof.loose F z.1 (unfixed_ofRead r _), this.trans (by cases b <;> rfl)⟩
  obtain ⟨w, one⟩ := some true; obtain ⟨w', none⟩ := some false
  have small w (k : F.meaning.Format w) : tensors .weight laid w 0 key [0] ≠ 2 := by
    obtain ⟨⟨⟨_, u, k⟩, -⟩, -⟩ : Whole L.toLayout ((pair F.schedules L).map (·.branch)) w := by
      unfold PublicFiles.meaning at k; split at k; exacts [k, k.1]
    rw [Layout.at, zero] at k; rw [zero, pair, Bridge.pairAt, Setup.members, is] at u; cases u
    exact switch_bit (Menu.format_is (D := D) ▸ k.1.1 :).1 m
  refine ⟨c.V.weightsOf w, c.V.weightsOf w', 2, fun s e => small (arrayOf s.1) ((congrFun (congrArg (·.1) (c.V.conditions_at 0)) _).mp s.2) ?_⟩
  have := (congrArg arrayOf e).symm.trans (line ..)
  erw [c.V.arrayOf_weightsOf w, c.V.arrayOf_weightsOf w'] at this
  let a : ZMod HashCore.F128.p128 := 2
  replace this : arrayOf s.1 = a • w.1 + (1 - a) • w'.1 := this
  refine (congrArg (Bridge.tensors (p := HashCore.F128.p128) .weight laid · 0 key [0]) this).trans ?_
  obtain ⟨u, f, k⟩ := (Option.any_eq_true ..).1 straight
  have alone {p} σ : Bridge.read (p := p) laid σ ⟨.weight, 0, key⟩ [0] = Bridge.read [u] σ ⟨.weight, 0, key⟩ [0] := by
    rw [Bridge.read, Bridge.read, f, List.find?_cons_of_pos (List.find?_some f)]
  rw [Bridge.tensors, alone, read_line (List.forall_mem_singleton.2 k), ← alone, ← alone, ← ZMod.coe_valMinAbs (Bridge.read _ (fun _ => w.1) ..), ← ZMod.coe_valMinAbs (Bridge.read _ (fun _ => w'.1) ..)]
  exact (congrArg₂ (fun n n' : ℤ => (a * n + (1 - a) * n').valMinAbs) one none).trans (by decide +kernel)
theorem blocked {t : Dsl.Spec} {P D} (h : (t.families.map (·.scheme)).Nodup ∧ t.decoding.lists 20) (w : t.walk = .ok (.menu P D)) (s : P.spec = "") : testModelBlocks t :=
  decide_eq_true ⟨h.1, h.2, by rw [w]; exact decide_eq_true s⟩
end Proofs.Multiples
