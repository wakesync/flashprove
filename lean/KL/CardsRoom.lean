-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsRoom.lean: the test that a class's layout has room for all tensors in its format that are 0 where their masks are shut and, without budgets, have their neurons in the fewest parts. -/
import KL.CardsMenu
import KL.LotsFind
import KL.LotsMenu
import KL.LotsBudget
import KL.MenuUses
import KL.MemberLaid
namespace KL.Cards
open _root_.KL.Even Spec Ends Klv Bridge
/-- Matrices and words with their gates. -/
def gated [Menu.Depth] : List (Nm × List Spec.Ix × Gates) := Menu.uses ++ Menu.words.map fun (i, s, k, l) => (⟨.weight, i, k⟩, (Menu.Extent.laid (l.map .all)).1, [(⟨.weight, i, "mask/" ++ s⟩, [.num 0])])
def roomAt [P : Menu.Depth] (D : Llama.Dial) (m : ℕ) (shape : List ℕ) (own : List Entry) (zeros : List (List Aff)) (once : Rules) : List String :=
  let fs := Menu.families D; let A := (Menu.laws fs).more once; let H := Lots.plan m shape own once A; let free := Std.HashSet.ofList ((Menu.ungated D).map fun q => (q.1, q.2.1))
  need ((Menu.ok fs ∧ Menu.aloof D) ∧ (Menu.narrowing D).any (·.all (·.ok))) (fun _ => "line-up") ++ need (Shapes.lie (Menu.shapes D) (proper own)) (fun _ => let h := Std.HashMap.ofList (own.map fun x => (x.n, x)); s!"tensors without a place: {((Menu.shapes D).filter fun q => !Shapes.lie [q] h[(⟨.weight, q.1, q.2.1⟩ : Nm)]?.toList).take 20}") ++
  (Lots.faults H m shape own zeros once gated (fun n => free.contains (n.layer, n.key)) A) ++ (Menu.Afford.faults fs P.budgets once ((Menu.narrowing D).getD []) H.demands)
variable (T : Papers) (laid : Bridge.Setup)
/-- **What a text owes for the members of a class.** -/
def Roomed (P : Menu.Depth) (D : Llama.Dial) : Prop := (Shapes.Lie (Menu.shapes D) (proper (laid.laid.getD 0 [])) ∧ laid.word = [] ∧ Menu.aloof D) ∧ ∀ (_ : Formed T laid) (y : (pairOf T laid).Secrets) w, (∀ i k l, 2 * |w i k l| < prime) → ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).Format w → Menu.Sparse D w →
  (P.budgets = [] → Menu.Afford.Lean (Menu.families D) w) → ∃ x : (pairOf T laid).Secrets, x.2 = y.2 ∧ Agree (proper (laid.laid.getD 0 [])) (read T laid x) w
def roomFaults : List String := match laid.lineup, (pair T laid)[0]? with
  | .menu P D, some S => T.part.door.spares (Roomed T laid P D) <| let own := laid.laid.getD 0 []; let once := S.branch.once; let data := S.branch.onceData
    need ((withinAxes (proper own) once (setsOf T laid) ∧ laid.word = []) ∧ (data.map (·.1)).Nodup ∧ ∀ q ∈ data, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) (fun _ => "the format's reach") ++
    roomAt D T.pair.modulus T.pair.shape own ((laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) once
  | _, _ => []
def memberFaults : List String := if laid.lineup matches .menu .. then roomFaults T laid else pairOnto T laid
/-- **The layout has room for all tensors in the format** that are 0 where their masks are shut and, without budgets, have their neurons in the fewest parts (KL/CardsRoomOk). -/
def holdsAll : Bool := let l := memberFaults T laid; dbgTrace s!"room for all members: {l.length} faults {l.take 9}" fun _ => l.isEmpty
end KL.Cards
