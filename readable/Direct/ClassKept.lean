-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The data and own arrays of a class's batch. -/
import Direct.ClassFormed
import Direct.ClassData
import Direct.ClassInside
import Direct.BatchDoorText
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Ends KL.Spec Direct Roll
section
variable {U : Papers} {L : Setup} {S Y D own} {P : Menu.Depth} (one : Single L S Y) (is : L.lineup = .menu P D) (cold : U.terms.heats = 0)
include one is
theorem Roll.Single.menu : S = @Menu.lined P D oneSlot ∧ Y.toHonest = @Menu.linedHonest P D := by
  have a := one.models; have b := one.honests; rw [Setup.models, is] at a; rw [is] at b; exact ⟨(List.head_eq_of_cons_eq a).symm, congrArg (·.toHonest) (List.head_eq_of_cons_eq b).symm⟩
include cold
theorem class_flat_kept (z : sized U L (unshared U L)) (cut : Cut (S.at (unshared U L) U.terms.toManner) own) : let J := flatJob U L S Y
    (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms own (J.b.rules ++ J.H.promised) := by
  have z := z.2.1 _ (by rw [one.pair]; exact .head _); let _ := P; obtain ⟨Y, _, _⟩ := Y; obtain ⟨rfl, rfl⟩ := one.menu is; have o : Ends.Model.ok _ := z.2.2
  exact ⟨fun _ => coherent_class (.of_ok o) o.1.2.2.2.2.1 default, z.1 ▸ class_inside ⟨o.1.1, o.1.2.2.1, o.1.2.2.2.1⟩ cold cut⟩
theorem class_packed_kept (z : sized U L (packedBatch U)) (cut : Cut (S.at (packedBatch U) U.terms.toManner) own) : let J := packedJob U S Y
    (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms own (J.b.rules ++ J.H.promised) := by
  have z := z.2.1 _ (by rw [one.pair]; exact .head _); let _ := P; obtain ⟨Y, _, _⟩ := Y; obtain ⟨rfl, rfl⟩ := one.menu is; have o : Ends.Model.shares _ := z.2.2
  have few : (packedBatch U).spans ≤ 2 ^ 15 := by have : (packedBatch U).broad := o.2.1; unfold Batch.broad at this; omega
  exact ⟨fun _ => coherent_class (.of_shares o) few _, z.1 ▸ class_inside ⟨o.2.1.1, o.2.1.2.2.1, o.2.1.2.2.2.1⟩ cold cut⟩
end
theorem cut_own [M : Outline] [Q : Seating] {S : Ends.Model} (t : M.terms = S.toTerms) (n : (if S.packed then S.spans else 1) * (S.cards * S.slots) = requests)
    (r : S.rows = volume Q.rows) (l : S.lines = volume Model.embeddingLines) : Cut S ((ownArrays.map (·.2)).map fun o => (o.leaf.id, tops o.leaf.shape)) := by
  have : (ownArrays.map (·.2)).map (fun o => (o.leaf.id, tops o.leaf.shape)) = Roll.numbered S.toTerms (ownShape S) := by
    refine List.ext_getElem (by simp [ownArrays, Roll.numbered, t]) fun i _ _ => ?_
    simp only [ownArrays, Roll.numbered, List.getElem_map, List.getElem_mapIdx, t, Own.leaf, ownShape, n, r, l]
    split <;> simp_all [tops]
  exact this ▸ cut_numbered fun _ _ => rfl
theorem head_own [M : Outline] [Q : Seating] : (ownArrays.map Prod.snd).head!.shape.prod = requests := by
  unfold ownArrays Terms.keys; split <;> simp
theorem Menu.Class.cut {C : Menu.Class} {S : Ends.Model} (t : C.terms = S.toTerms) (cards : C.cards = 8)
    (n : (if S.packed then S.spans else 1) * (S.cards * S.slots) = C.own.head!.shape.prod)
    (r : S.rows = 32 * if C.chunks > 0 then 8 * (C.chunks * C.spans / 8) else C.spans) (l : S.lines = 2 ^ 18) :
    Cut S (C.own.map fun o => (o.leaf.id, tops o.leaf.shape)) := by
  have lines : 2 ^ 18 = volume (Model.cutLines (2 ^ 18) 8 11) := by decide +kernel
  refine @cut_own (_) (_) _ t (n.trans (@head_own ..)) (r.trans ?_) (l.trans (lines.trans (by rw [← cards]; rfl)))
  show _ = volume C.rows; unfold rows ends; dsimp only; by_cases c : C.chunks > 0 <;> [(repeat rw [if_pos c]); (repeat rw [if_neg c])]
  · show _ = C.cards * (C.chunks * C.spans / C.cards * (32 * 1)); rw [cards]; omega
  · show _ = C.spans * (32 * 1); omega
/-- **The sixth part of ClassConstant.** -/
theorem Inputs.ClassKeyed.kept {x : Inputs} {C lines passes K N L S Y} (k : x.ClassKeyed C lines passes K N L) (one : Single L S Y) (cold : K.terms.heats = 0) :
    let B := K.listing.blinded; let J := B.job N L S Y; let U := (B.variant N L J (pairMeaning (B.slim N).unfed L) none).files.schedules.unfed
    (bif B.shared then packedSizes U L else flatSizes U L) = [] → (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside B.terms U.part.own (J.b.rules ++ J.H.promised) := by
  intro B J U sizes
  obtain ⟨o, s, t, -⟩ := class_owns k.menu k.key
  let V := (B.slim N).unfed
  have is := k.layout.1.trans k.kind.2.1
  have cut {Z} (z : sized V L Z) (n : (if Z.packed then Z.spans else 1) * (Z.cards * Z.slots) = K.slots) : Cut (S.at Z V.terms.toManner) U.part.own := by
    have e : _ = K.terms := (z.2.1 _ (by rw [one.pair]; exact .head _)).1
    have r : 32 * Z.spans = x.terms.rows := congrArg (·.rows) (e.trans (t.trans (x.menu_terms k.menu).1))
    rw [show U.part.own = _ from (congrArg (List.map _) o.1).trans List.map_map]
    refine Menu.Class.cut (t.symm.trans e.symm) (x.menu_terms k.menu).2 (n.trans s) (congrArg (32 * ·) (?_ : Z.spans = _)) ?_
    · have m := k.menu; have u := z.1; rw [k.layout.1] at u; unfold Inputs.menu at m
      split at m <;> cases m <;> rename_i l <;> rw [l] at u
      · exact (show Z.spans = x.terms.rows / 32 by omega)
      · obtain ⟨a, -, -, b, -⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.1 u).1).2.1
        have : 2 ≤ Z.spans / 256 := by have : Z.spans / 256 = 2 ∨ Z.spans / 256 = 4 ∨ Z.spans / 256 = 8 ∨ Z.spans / 256 = 16 := a; omega
        dsimp only; split <;> omega
    · cases (one.menu is).1
      have : @Menu.Depth.blocks (C.depth lines) = 64 := by
        have := k.sizes.2.1; unfold Menu.Depth.blocks Menu.Class.depth; cases C.chunks <;> simp only [if_true, Nat.succ_ne_zero, if_false] <;> omega
      exact (congrArg (8 * · * 16 * 32) this :)
  generalize U.part.own = own at cut; unfold J Key.job; generalize B.shared = z at sizes; cases z
  · obtain ⟨-, -, a, -, z⟩ := of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 sizes).1)
    exact class_flat_kept one is cold z (cut z ((one_mul _).trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero a))))
  · obtain ⟨-, -, a, -, -, z, -⟩ := of_decide_eq_true (Even.need_nil.1 (show packedSizes U L = [] from sizes))
    refine class_packed_kept one is cold z (cut z ?_)
    show V.spans * (8 * (V.slots / V.spans / 8)) = V.slots
    rw [Nat.div_div_eq_div_mul, ← mul_assoc]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero a)
end Readable
