-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover on the page Last. -/
import Direct.HonestConclude
import Direct.HonestOpening
import Direct.HonestReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet} {α β : Type} {m : StateT Oracles.V V α} {f : α → StateT Oracles.V V β}
variable (A) in
/-- It takes nothing and leaves nothing. -/
def Smooth (m : StateT Oracles.V V α) : Prop := ∀ o s L, Serves A m o s L 0 0 fun _ o' _ _ => o'.ending = o.ending
namespace Smooth
theorem of {facts : _ → _ → _ → _} (h : ∀ {o s L}, Serves A m o s L 0 0 (facts o s L))
    (g : ∀ {o s L b o' s' L'}, facts o s L b o' s' L' → o'.ending = o.ending) : Smooth A m := letI := A.judge;
  fun _ _ _ sure => hp_mono (h sure) fun _ _ _ q => ⟨q.1, q.2.1, q.2.2.1, g q.2.2.2.1, q.2.2.2.2⟩
theorem still (h : ∀ o s L, hp A m (o, s) L fun _ p L' => p = (o, s) ∧ L' = L) : Smooth A m := letI := A.judge; fun o s L sure =>
  hp_mono (h o s L) (by rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨sure, after_refl.1, after_refl.2.1, rfl, fun _ _ _ _ _ _ => id⟩)
theorem pure {a : α} : Smooth A (pure a) := letI := A.judge; still fun _ _ _ => hp_pure ⟨rfl, rfl⟩
theorem get : Smooth A StateT.get := letI := A.judge; still fun _ _ _ => hp_get ⟨rfl, rfl⟩
theorem lift {a : α} : Smooth A (StateT.lift (Pure.pure a)) := letI := A.judge; still fun _ _ _ => hp_lift (hp_pure ⟨rfl, rfl⟩)
theorem bind (h : Smooth A m) (g : ∀ a, Smooth A (f a)) : Smooth A (m >>= f) := letI := A.judge; fun o s L sure =>
  hp_then (h o s L sure) fun a _ _ ⟨sure', l, u, e, k⟩ => hp_mono (g a _ _ _ sure') <| by
    rintro _ _ _ ⟨sure'', l', u', e', k'⟩
    exact ⟨sure'', after_trans l l', frame_trans l l' u u', e'.trans e, fun h D μ x v r y =>
      k' h D μ x v r (k h D μ (l'.allows h D μ x).1 (l'.le.good h ⟨x.path, v⟩).2 r y)⟩
theorem ite {p} [Decidable p] {m'} (h : Smooth A m) (g : Smooth A m') : Smooth A (if p then m else m') := by split <;> assumption
theorem forIn {l : List α} {f : α → PUnit → StateT Oracles.V V (ForInStep PUnit)} (h : ∀ a, Smooth A (f a ⟨⟩)) : Smooth A (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact pure
  | cons a l ih => rw [List.forIn_cons]; exact (h a).bind fun r => by cases r; exacts [pure, ih]
theorem state : Smooth A (Sheet.state.V sheet) := letI := A.judge; still fun _ _ _ => hp_wp (wp_sheet ⟨rfl, rfl⟩)
theorem newSheet {name grain masked} : Smooth A (newSheet.V name grain masked) := of serves_newSheet fun ⟨_, _, _, _, e, _⟩ => by rw [e]
theorem addPool {n} : Smooth A (Sheet.addPool.V sheet n) := of serves_addPool fun e => by rw [e.1]
theorem commit : Smooth A (Sheet.commit.V sheet) := of serves_commit (·.quiet.2.2.1)
theorem commitLast : Smooth A (Sheet.commitLast.V sheet) := of serves_commitLast (·.quiet.2.2.1)
theorem reducePlain {wordsOnly} : Smooth A (reducePlain.V sheet wordsOnly) := of serves_reducePlain (·.1)
theorem addFolds : Smooth A (addFolds.V sheet) := of serves_addFolds (·.1)
theorem openFolded : Smooth A openFolded.V := of serves_openFolded (·.1)
theorem endOpening {masks last} : Smooth A (endOpening.V sheet masks last) := by
  unfold endOpening.V; extract_lets opened folded committed
  have a r : Smooth A (folded r) := bind newSheet fun _ => bind addFolds fun _ => bind state fun _ => ite (bind commit fun _ => openFolded) openFolded
  have b r : Smooth A (committed r) := ite (bind commitLast a) (bind state fun _ => ite (bind commit a) (a ()))
  exact ite (bind addPool b) (b ())
theorem flush {wordsOnly masks last} : Smooth A (flush.V wordsOnly masks last) :=
  bind newSheet fun _ => bind reducePlain fun _ => bind endOpening fun _ => pure
end Smooth
theorem serves_endOpening {masks last} : Serves A (endOpening.V sheet masks last) o s L 0 0 fun _ o' _ _ => o'.ending = o.ending := Smooth.endOpening o s L
theorem serves_flush {wordsOnly masks last} : Serves A (flush.V wordsOnly masks last) o s L 0 0 fun _ o' _ _ => o'.ending = o.ending := Smooth.flush o s L
variable (A) in
def ClosesLast (m : StateT Oracles.V V α) : Prop := ∀ o s L, o.Sure s L → Paid o s L 0 → hp A m (o, s) L fun _ _ => L.Ending
theorem Smooth.closes (h : Smooth A m) (g : ∀ a, ClosesLast A (f a)) : ClosesLast A (m >>= f) := letI := A.judge; fun o s L sure paid =>
  hp_then (h o s L sure) fun a _ _ ⟨sure', l, _, _, k⟩ => hp_mono (g a _ _ _ sure' (paid.step l fun h D μ x v y => by
    simpa using k h D μ x v 0 (by simpa using y))) fun _ _ _ e => ⟨l.le.trans e.le, e.closed, e.own.trans l.own⟩
/-- **The end.** -/
theorem hp_openAll (sure : o.Sure s L) (holds : ∀ h, L.good h → ∃ μ : Meanings, ∀ (D : Decoding) μ', L.Allows h D μ' → (∀ k, Odd k → μ' k = μ k) → o.Holds μ' s 0) :
    hp A openAll.V (o, s) L fun _ _ L' => L ≤ L' ∧ L'.Closed ∧ L'.own = L.own := by
  let _ := A.judge
  unfold openAll.V; extract_lets _ rest
  have a r last : ClosesLast A (rest r last) := (Smooth.forIn fun _ => .bind .get fun _ => .bind .lift fun _ =>
      .ite .pure (.bind (.bind .flush fun _ => .pure) fun _ => .pure)).closes fun _ => Smooth.newSheet.closes fun _ => Smooth.newSheet.closes fun _ =>
    Smooth.reducePlain.closes fun _ => Smooth.commitLast.closes fun _ => Smooth.addFolds.closes fun _ => Smooth.commitLast.closes fun _ =>
    Smooth.openFolded.closes fun _ _ _ _ sure paid => hp_bind (hp_get (hp_bind (hp_lift (hp_wp (wp_require (hp_conclude sure paid))))))
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_wp (wp_require fun _ => hp_bind (hp_modifyGet (hp_mono (Smooth.get.closes (fun _ => ?_) _ s L
    { sure with fine := fun h D μ x => let ⟨fine, ready⟩ := sure.fine h D μ x
        ⟨{ fine with stack := ⟨fun z m => ⟨(fine.stack.1 z m).1, fun _ => rfl⟩, fine.stack.2⟩ }, { ready with }⟩ }
    fun h g => (holds h g).imp fun _ k D μ x y => (k D μ x y).imp_right fun u => { u with }) fun _ _ _ e => ⟨e.1, e.2, e.3⟩)))))))
  split
  exacts [Smooth.newSheet.closes fun _ => Smooth.addPool.closes fun _ => Smooth.commitLast.closes fun _ => a () _, Smooth.flush.closes fun _ => a () _]
end Readable.Direct
