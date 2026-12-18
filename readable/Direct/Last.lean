-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Last. -/
import Direct.Opening
import Direct.ReduceAll
import Direct.Conclude
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {α β : Type} {m : StateT Oracles.V V α} {f : α → StateT Oracles.V V β}
local notation "c" => cardCount
/-- It takes nothing and leaves nothing. -/
def Neutral (m : StateT Oracles.V V α) : Prop := ∀ μ o s, Spec m μ o s 0 0 fun _ _ o' _ => o'.ending = o.ending
theorem Neutral.of {facts : _ → _ → _ → _} (h : ∀ {μ o s}, Spec m μ o s 0 0 (facts μ o s))
    (g : ∀ {μ o s b μ' o' s'}, facts μ o s b μ' o' s' → o'.ending = o.ending) : Neutral m :=
  fun _ _ _ r fine => wp_mono (h r fine) fun _ _ ⟨μ', a, b, d, e⟩ => ⟨μ', a, b, g d, e⟩
theorem Neutral.still (h : ∀ o s, wp m (o, s) fun _ p => p = (o, s)) : Neutral m :=
  fun μ o s _ fine => wp_mono (h o s) fun _ _ e => e ▸ ⟨μ, later_refl, fine, rfl, fun a => ⟨a, trivial⟩⟩
theorem Neutral.pure {a : α} : Neutral (pure a) := .still fun _ _ => wp_pure rfl
theorem Neutral.get : Neutral StateT.get := .still fun _ _ => wp_get rfl
theorem Neutral.lift {a : α} : Neutral (StateT.lift (Pure.pure a)) := .still fun _ _ => wp_lift (wp_pure rfl)
theorem Neutral.bind (h : Neutral m) (g : ∀ a, Neutral (f a)) : Neutral (m >>= f) := fun μ o s r fine =>
  wp_then (h μ o s r fine) fun a _ ⟨μ', l, fine', e, back⟩ => wp_mono (g a μ' _ _ r fine') fun _ _ ⟨μ'', l', fine'', e', back'⟩ =>
    ⟨μ'', later_trans l l', fine'', e'.trans e, fun k => back (back' k).1⟩
theorem Neutral.ite {p} [Decidable p] {m'} (h : Neutral m) (g : Neutral m') : Neutral (if p then m else m') := by split <;> assumption
theorem Neutral.forIn {l : List α} {f : α → PUnit → StateT Oracles.V V (ForInStep PUnit)} (h : ∀ a, Neutral (f a ⟨⟩)) : Neutral (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact .pure
  | cons a l ih => rw [List.forIn_cons]; exact (h a).bind fun r => by cases r; exacts [.pure, ih]
theorem Neutral.state : Neutral (Sheet.state.V sheet) := .still fun _ _ => wp_sheet rfl
theorem Neutral.newSheet {name grain masked} : Neutral (newSheet.V name grain masked) := .of spec_newSheet (·.2.1.2.2.1)
theorem Neutral.addPool {n} : Neutral (Sheet.addPool.V sheet n) := .of spec_addPool (·.2.2.1)
theorem Neutral.commit : Neutral (Sheet.commit.V sheet) := .of spec_commit (·.1.2.2.1)
theorem Neutral.commitLast : Neutral (Sheet.commitLast.V sheet) := .of spec_commitLast (·.1.2.2.1)
theorem Neutral.reducePlain {wordsOnly} : Neutral (reducePlain.V sheet wordsOnly) := .of spec_reducePlain (·.1)
theorem Neutral.addFolds : Neutral (addFolds.V sheet) := .of spec_addFolds (·.2)
theorem Neutral.openFolded : Neutral openFolded.V := .of spec_openFolded (·.2)
theorem Neutral.endOpening {masks last} : Neutral (endOpening.V sheet masks last) := by
  unfold endOpening.V; extract_lets opened folded committed
  have a r : Neutral (folded r) := .bind .newSheet fun _ => .bind .addFolds fun _ => .bind .state fun _ =>
    .ite (.bind .commit fun _ => .openFolded) .openFolded
  have b r : Neutral (committed r) := .ite (.bind .commitLast a) (.bind .state fun _ => .ite (.bind .commit a) (a ()))
  exact .ite (.bind .addPool b) (b ())
theorem Neutral.flush {wordsOnly masks last} : Neutral (flush.V wordsOnly masks last) :=
  .bind .newSheet fun _ => .bind .reducePlain fun _ => .bind .endOpening fun _ => .pure
theorem spec_endOpening {masks last} : Spec (endOpening.V sheet masks last) μ o s 0 0 fun _ _ o' _ => o'.ending = o.ending := Neutral.endOpening μ o s
theorem spec_flush {wordsOnly masks last} : Spec (flush.V wordsOnly masks last) μ o s 0 0 fun _ _ o' _ => o'.ending = o.ending := Neutral.flush μ o s
/-- Whatever the labels of tiles are, the state stays in order. -/
theorem wild_flush {wordsOnly masks last} (fine : Oracles.V.Fine μ { o with closing := [] } s) (fits : ∀ k ∈ o.closing, Tiles.Fits (Kept.tiles.V k)) :
    wp (flush.V wordsOnly masks last) (o, s) fun _ p => ∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 := by
  have : wp (newSheet.V "values" 1 0) (o, s) fun _ p => p.1.closing = o.closing ∧ o.Later μ s μ p.1 p.2 ∧ Oracles.V.Fine μ { p.1 with closing := [] } p.2 := by
    intro g k a
    refine spec_newSheet (name := "values") (grain := 1) (masked := 0) 0 fine g (fun x p => k x ({ p.1 with closing := o.closing }, p.2)) ?_
    rintro _ _ ⟨_, l, f, ⟨rfl, -⟩, -⟩; exact a _ _ ⟨rfl, { l with }, { f with claims := ⟨nofun, f.claims.2⟩ }⟩
  refine wp_then this ?_; rintro _ p ⟨e, l, f⟩
  refine wp_bind (wp_then (Sumcheck.wp_firstStep (beside := []) (masked := none) 0 0 0 (by simp) 0 f (by rwa [e])) ?_)
  rintro _ _ ⟨_, l', f', -⟩
  exact wp_lift (wp_require fun _ => wp_bind (spec_endOpening.use 0 f' fun _ _ _ _ l'' f'' _ _ => wp_pure ⟨_, later_trans l (later_trans l' l''), f''⟩))
/-- It ends with the claim shown. -/
def Ends (m : StateT Oracles.V V α) : Prop := ∀ μ o s, o.Fine μ s → wp m (o, s) fun _ _ => o.Holds μ s 0
theorem Neutral.ends (h : Neutral m) (g : ∀ a, Ends (f a)) : Ends (m >>= f) := fun μ o s fine =>
  wp_then (h μ o s 0 fine) fun a _ ⟨μ', _, fine', _, back⟩ => wp_mono (g a μ' _ _ fine') fun _ _ k =>
    add_zero (0 : F) ▸ (back ((add_zero (0 : F)).symm ▸ k)).1
/-- **The end**: the claim holds, and all rows of the stacks are right. -/
theorem wp_openAll (fine : o.Fine μ s) : wp openAll.V (o, s) fun _ _ =>
    o.Holds μ s 0 ∧ ∀ z ∈ o.stack, ∀ row < z.oracle.rows, z.Right μ o.tie row := by
  unfold openAll.V; extract_lets _ rest
  have a r last : Ends (rest r last) := (Neutral.forIn fun _ => .bind .get fun _ => .bind .lift fun _ =>
      .ite .pure (.bind (.bind .flush fun _ => .pure) fun _ => .pure)).ends fun _ => Neutral.newSheet.ends fun _ => Neutral.newSheet.ends fun _ =>
    Neutral.reducePlain.ends fun _ => Neutral.commitLast.ends fun _ => Neutral.addFolds.ends fun _ => Neutral.commitLast.ends fun _ =>
    Neutral.openFolded.ends fun _ _ _ _ fine => wp_bind (wp_get (wp_bind (wp_lift (wp_require (wp_conclude fine)))))
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_require fun going => wp_bind (wp_modifyGet (wp_mono (Neutral.get.ends (fun _ => ?_) μ _ s
    { fine with stack := ⟨fun z m => ⟨(fine.stack.1 z m).1, fun _ => rfl⟩, fine.stack.2⟩ }) fun _ _ ⟨h, owes⟩ => ⟨⟨h, { owes with }⟩, fun z m => ?_⟩))))))
  · split
    exacts [Neutral.newSheet.ends fun _ => Neutral.addPool.ends fun _ => Neutral.commitLast.ends fun _ => a () _, Neutral.flush.ends fun _ => a () _]
  · exact (owes.stack z m).2.2 (by have := (fine.stack.1 z m).2; revert this going; cases z.tested <;> cases o.ending <;> simp)
end Readable.Direct
