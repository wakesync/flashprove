-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer in bf16 (KL.Bf16.layerRules). -/
import Dyadic.Block
import Dyadic.Attention
import Dyadic.Firm
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
variable [M : Bfloat] (i : ℕ)
attribute [local instance] reached
local notation "Z" => M.frame
def layerNames : List Nm := attentionNames i ++ blockNames i
theorem ranked_layer {n} : Ranked n (layerNames i) (3 * i + 4) := by
  refine (ranked (n := n) (i := i) (tagsOf (@layerNames sizeless 0)) 4).perm (.of_eq ?_)
  simp only [layerNames, attentionNames, attentionSites, blockNames, routeNames, gatedNames, named, tagsOf, List.map_append]; rfl
variable [Setting] [Booked] [S : Short] [T : Spanned]
/-- The rules of layer i behind its first norm. -/
def Layered (x : Both) : Prop := let z := streamEx Z batch i; (∀ R ∈ (layerParts Z batch i).tail, R.Hold x.W) ∧
  (x.honest → Firms (attentionSites i z ++ blockSites i (mixes Z batch i).value z) x.W)
variable {i} {Y : Starts} {Q : Seating.V} {x : Both}
theorem parts_iff {W} : (∀ R ∈ layerParts Z batch i, R.Hold W) ↔
    (normRules Z batch i "norm1" "numbers1" (streamEx Z batch i)).Hold W ∧ ∀ R ∈ (layerParts Z batch i).tail, R.Hold W :=
        List.forall_mem_cons
theorem tail_iff {W} : let z := streamEx Z batch i; (∀ R ∈ (layerParts Z batch i).tail, R.Hold W) ↔
    (∀ R ∈ (attentionRules Z batch i z).tail ++ ((attentionPlates Z batch i z).take 3).map (·.loose), R.Hold W) ∧
    ∀ R ∈ (middles Z batch i).rules (middleSum i (mixes Z batch i).value z) :: secondRules Z batch i, R.Hold W := by
  intro z; rw [List.forall_mem_cons]
  refine (List.forall_mem_append (l₁ := [_, _, _, _, _, _]) (l₂ := _ :: secondRules Z batch i)).trans
    (and_congr_right' (List.forall_mem_cons.trans (and_congr_left' ?_)))
  exact both_all.trans (List.forall_mem_cons.trans (and_iff_left (List.forall_mem_singleton.2 fun _ _ => ⟨⟨nofun, nofun, nofun⟩,
      nofun, nofun, nofun⟩)))
theorem Layered.of (h : ∀ R ∈ layerParts Z batch i, R.Hold x.W) (f : ∀ q ∈ layerSites Z batch i, Firmly x.W q.1 q.2) : Layered i
    x := by
  obtain ⟨a, b⟩ := tail_iff.1 (parts_iff.1 h).2
  rw [List.forall_mem_cons, second_iff (m := (mixes Z batch i).value) (z := streamEx Z batch i)] at b
  simp only [attentionRules, attentionPlates, single, double, both_all, List.tail, List.take, List.map, List.cons_append,
      List.nil_append,
    List.forall_mem_cons] at a
  refine ⟨(parts_iff.1 h).2, fun _ q m => f (q.1, q.2.1) ?_ _ ?_⟩ <;> revert q <;> refine List.forall_mem_append.2 ⟨?_, ?_⟩
  · simp [attentionSites, layerSites]
  · simp [blockSites, layerSites]
  · simp only [attentionSites, List.forall_mem_cons]; exact ⟨a.2.2.2.2.1.2.1, a.2.2.2.1.1, a.2.2.2.2.1.1, a.2.2.2.2.2.1.1, a.2.1,
      nofun⟩
  · exact List.forall_mem_cons.2 ⟨b.1, b.2.2.2⟩
/-- **What a layering does.** -/
def Layers (Y : Starts) (f : String → Normed.V → Closing.V → XV (Tensor.V × Grid.V)) : Prop := ∀ i n before, Weighed i →
  Yields (fun x => (Based (longData Z batch) x.W ∧ Public Y x.W ∧ Picked i x.W) ∧ n.Is i "norm1" "gain1" (streamEx Z batch i) x)
    (f s!"layer{i}" n before) (fun _ => True) (layerNames i) (Layered i) fun y x => Equals x streamDict y.1 ((streamEx Z batch (i
        + 1)).val x.W)
theorem Declares.plainLayer (P : Placing Y Q) : Declares (plainLayer.V Q) fun f l => l = [] ∧ Layers Y f := by
  refine (Declares.lift ((Does.tiles P).mono fun _ _ q => ⟨q, by simp [q.1]⟩)).bind fun C _ q => .pure ⟨by simp [q.1], fun i n _
      b => ?_⟩
  have p : (streamEx Z batch i).point = 133 := by cases i <;> rfl
  refine .mono (.bind (.attention P p fun y m => b.at y ?_) (fun x h => ⟨h.1, q.2 x h.1.2.1, h.2⟩) fun o _ =>
    .last (.bind (.layer b ⟨le_rfl, by omega⟩) (fun x h => ⟨h.1.1.1, h.1.2.stream, h.2⟩) fun _ _ => .pure trivial fun _ h => h.2))
    (by simp [layerNames]) fun x _ => ?_
  · revert y; unfold Bfloat.layerGroups wordGroups; cases Frame.bound Z <;> simp [attentionGroups, matrixGroups]
  · simp only [Attends, Blocked, Layered, tail_iff, Firms, List.forall_mem_append (l₁ := attentionSites ..), imp_and]; tauto
end Readable.Direct.Dy
