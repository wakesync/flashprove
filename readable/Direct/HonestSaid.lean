-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Names and choices can be fixed ahead, and then the messages are a function. -/
import Direct.HonestPathStep
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
def Tree.Firm : Tree → Prop
  | any _ => False
  | send _ _ _ _ next | commit _ _ _ _ next | query _ _ _ _ _ _ _ next => ∀ i y, (next i y).Firm
  | strings _ _ next | reveal _ _ _ next | given _ next | pick _ _ next => ∀ y, (next y).Firm
  | note _ next | vouch _ next | foretell _ _ next | ghost _ next | own _ next | toss next | check _ next => next.Firm
  | _ => True
theorem Tree.fix_firm (t : Tree) : ∀ g, (t.fix g).Firm := by
  induction t <;> intro g <;> simp only [fix, Firm, *, implies_true]
theorem Tree.Passes.of_fix {t : Tree} : ∀ {g}, (t.fix g).Passes → t.Passes := by
  induction t <;> intro g p
  case any ih => exact ⟨_, ih _ p⟩
  case strings ih | reveal ih | given ih | pick ih => exact p.imp fun _ => ih _
  case check ih => exact p.imp_right ih
  case accept | fail | send | commit | query => exact p
  all_goals rename_i ih; exact ih p
variable [Setting] {A : Aim} {last c : Script} {result : List ℕ} {ω : World} {t : Tree}
theorem Tree.Honest.fix : ∀ {L} (g), t.Honest A L → (t.fix g).Honest A L := by
  induction t <;> intro L g p
  case accept | fail => exact p
  case any ih => exact ih _ _ (p _)
  case strings ih | pick ih => exact fun y => ih _ _ (p y)
  case given ih => exact fun y u => ih _ _ (p y u)
  case note ih | foretell ih => exact fun y => ih _ (p y)
  case check ih | own ih | vouch ih => exact p.imp_right (ih _)
  case toss ih | ghost ih => exact ih _ p
  case commit ih => exact fun u => (p u).imp_right fun k i n f => ih _ _ _ (k i n f)
  case reveal ih => exact fun u => (p u).imp_right (.imp fun _ => .imp_right (.imp (fun k x y a b d => k x y a b.of_fix d.of_fix) fun k y => ih _ _ (k y)))
  case query ih =>
    refine fun u => (p u).imp_right fun k i n => ?_
    have := k i n; split_ifs at this ⊢
    exacts [this.imp_right (ih _ _ _), let ⟨w, a, b, d, e, f⟩ := this; ⟨w, a, b, d, e, fun y => ih _ _ _ (f y)⟩]
  case send cover _ ih =>
    refine fun u => (p u).imp_right fun k i n => ?_
    have := k i n; cases cover
    exacts [let ⟨a, b, d, e, f⟩ := this; ⟨a, b, d, e, fun y => ih _ _ _ (f y)⟩, let ⟨a, b, d, e⟩ := this; ⟨a, b, d, ih _ _ _ e⟩,
      this.imp_right fun f y => ih _ _ _ (f y), let ⟨w, a, b, d, e, f⟩ := this; ⟨w, a, b, d, e, fun y => ih _ _ _ (f y)⟩,
      let ⟨w, a, b, d, e, f⟩ := this; ⟨w, a, b, d, e, fun u y => ih _ _ _ (f u y)⟩]
def Naming.by (g : Values → Naming) : Naming | .inl y :: l => g y l | _ => []
theorem Plays.fix (h : Plays last result c ω t) : ∃ g, Plays last result c ω (t.fix g) := by
  induction h
  case accept h => exact ⟨fun _ => [], .accept h⟩
  case any x _ ih => obtain ⟨g, ih⟩ := ih; exact ⟨fun | [] => x | _ :: l => g l, ih⟩
  case strings ih => choose g ih using ih; exact ⟨fun | .inr y :: l => g y l | _ => [], .strings ‹_› ‹_› ‹_› ‹_› ‹_› ih⟩
  case index ih => choose g ih using ih; exact ⟨.by fun y => .by (g y), .index ‹_› ‹_› ‹_› ‹_› ‹_› ih⟩
  case send ih => choose g ih using ih; exact ⟨.by g, .send ‹_› ‹_› ih⟩
  case commit ih => choose g ih using ih; exact ⟨.by g, .commit ‹_› ih⟩
  case query ih => choose g ih using ih; exact ⟨.by g, .query ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ih⟩
  case reveal ih => choose g ih using ih; exact ⟨.by g, .reveal ‹_› ‹_› ih⟩
  case pick ih => choose g ih using ih; exact ⟨.by g, .pick ‹_› ‹_› ‹_› ih⟩
  case listed ih => choose g ih using ih; exact ⟨.by g, .listed ‹_› ih⟩
  case drawn ih => choose g ih using ih; exact ⟨.by g, .drawn ‹_› ih⟩
  case handOver ih => choose g ih using ih; exact ⟨.by g, .handOver ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ih⟩
  case know ih => obtain ⟨g, ih⟩ := ih; exact ⟨.by fun _ => g, .know ‹_› ih⟩
  case tag ih => exact ih.imp fun _ => .tag _
  case tie ih => exact ih.imp fun _ => .tie ‹_›
  case mark ih => exact ih.imp fun _ => .mark ‹_›
  case note ih => exact ih.imp fun _ => .note
  case vouch ih => exact ih.imp fun _ => .vouch ‹_›
  case foretell ih => exact ih.imp fun _ => .foretell ‹_›
  case hint ih => exact ih.imp fun _ => .hint
  case own ih => exact ih.imp fun _ => .own ‹_› ‹_›
  case draw ih => exact ih.imp fun _ => .draw ‹_›
  case made ih => exact ih.imp fun _ => .made ‹_› ‹_› ‹_› ‹_›
  case define ih => exact ih.imp fun _ => .define ‹_› ‹_›
  case ghost ih => exact ih.imp fun _ => .ghost ‹_› ‹_› ‹_›
  case check ih => exact ih.imp fun _ => .check ‹_› ‹_›
  case feed ih => exact ih.imp fun _ => .feed ‹_›
  case list ih => exact ih.imp fun _ => .list ‹_›
theorem SaysOn.says {x h id v now run k m W} (apart : last.nums.Nodup) (s : SaysOn last x h id v t now run k m W) (firm : t.Firm) :
    id ∈ last.nums.drop k ∧ ∃ keys, v ∈ t.says x (last.inputs x) h id keys (last.nums.drop k) now run m W := by
  have cons {k i} (e : last.nums[k]? = some i) : last.nums.drop k = i :: last.nums.drop (k + 1) := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact List.drop_eq_getElem_cons lt
  have ne {k i} (e : last.nums[k]? = some i) (m : id ∈ last.nums.drop (k + 1)) : i ≠ id := fun u =>
    (List.nodup_cons.1 (cons e ▸ apart.sublist (List.drop_sublist k _))).1 (u ▸ m)
  induction s
  case message cover _ _ _ _ _ _ e n u => rw [cons e]; cases cover <;> simp_all [Tree.says]
  case answers e n u => rw [cons e]; simp [Tree.says, n, u]
  case late keys e u => rw [cons e]; exact ⟨.head _, keys, by simp [Tree.says, u]⟩
  case word e u => rw [cons e]; simp [Tree.says, u]
  case send e _ ih | commit e _ ih => rw [cons e]; have := ih (firm ..); exact ⟨.tail _ this.1, this.2.imp fun _ => (if_pos (ne e this.1)).trans⟩
  case query e _ ih => rw [cons e]; exact (ih (firm ..)).imp_left (.tail _)
  case any => cases firm
  case given fact _ _ _ _ _ _ y a b _ ih =>
    have : (if fact (last.inputs x) then last.inputs x else Classical.epsilon fact) = y := by
      split; exacts [b.elim (· _ ‹_›) .symm, b.elim (· _ (Classical.epsilon_spec ⟨y, a⟩)) fun e => absurd (e ▸ a) ‹_›]
    simp only [Tree.says, this]; exact ih (firm _)
  case strings ih | pick ih => simp only [Tree.says]; exact ih (firm _)
  all_goals rename_i ih; simp only [Tree.says]; exact ih firm
end Readable.Direct
