-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A change of one stack, and room that is filled at once, for the honest prover. -/
import Direct.HonestSheet
import Direct.StackFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
variable (o s L o' s' L') in
/-- Honest steps that add δ to what is claimed. -/
structure Took (δ : [Decoding] → Hid → Meanings → F) : Prop where
  (sure : o'.Sure s' L') (after : o.After s L o' s' L') (frame : o.Frame L o' s' L')
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s (r + δ h μ) → o'.Holds μ s' r
variable {δ δ' : [Decoding] → Hid → Meanings → F}
theorem Took.refl (h : o.Sure s L) : Took o o s s L L fun _ _ => 0 := ⟨h, after_refl.1, after_refl.2.1, fun _ _ _ _ _ _ g => by simpa using g⟩
theorem Took.trans (a : Took o o' s s' L L' @δ) (b : Took o' o'' s' s'' L' L'' @δ') : Took o o'' s s'' L L'' fun h μ => δ h μ + δ' h μ :=
  ⟨b.sure, after_trans a.after b.after, frame_trans a.after b.after a.frame b.frame, fun h D μ u v r g => b.holds h D μ u v r
    (a.holds h D μ (b.after.allows h D μ u).1 (b.after.le.good h ⟨u.path, v⟩).2 _ (by convert g using 1; ring))⟩
theorem Took.congr (a : Took o o' s s' L L' @δ) (e : ∀ h (D : Decoding) μ, L'.Allows h D μ → o.Owes μ s → δ' h μ = δ h μ) : Took o o' s s' L L' @δ' :=
  { a with holds := fun h D μ u v r g => a.holds h D μ u v r (e h D μ u g.2 ▸ g) }
theorem Took.gains {d} (h : o.Sure s L) (g : Gains s s' d) : Took o o s s' L L fun _ μ => d μ :=
  ⟨(sure_gains h g).1, (sure_gains h g).2.1, (sure_gains h g).2.2.1, fun x D μ u _ _ => (holds_gains (h.fine x D μ u).1 g).2⟩
theorem Took.of (h : o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L' ∧ o.Light s L o s L') : Took o o s s L L' fun _ _ => 0 :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ _ _ _ _ g => by simpa using g⟩
theorem Serves.took {β} {m : StateT Oracles.V V β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts} (h : Serves A m o s L @taken @left facts)
    (sure : o.Sure s L) : hp A m (o, s) L fun b p L' => Took o p.1 s p.2 L L' (fun h μ => taken h μ - left b h μ) ∧ facts b p.1 p.2 L' :=
  letI := A.judge; hp_mono (h sure) fun b p L' q => ⟨⟨q.1, q.2.1, q.2.2.1, fun h D μ u v r g => by
    simpa using q.2.2.2.2 h D μ u v (r - left b h μ) (by convert g using 1; ring)⟩, q.2.2.2.1⟩
theorem serves_took {β} {m : StateT Oracles.V V β} {taken : [Decoding] → _} {facts : β → _ → _ → _ → Prop} (h : o.Sure s L → hp A m (o, s) L fun b p L' =>
    Took o p.1 s p.2 L L' @taken ∧ facts b p.1 p.2 L') : Serves A m o s L @taken 0 facts :=
  fun sure => letI := A.judge; hp_mono (h sure) fun _ _ _ q => ⟨q.1.1, q.1.2, q.1.3, q.2, fun h D μ u v r g => by simpa using q.1.4 h D μ u v r g⟩
/-- What Ready says of a stack. -/
def _root_.Readable.Stack.V.Ready [Decoding] (z : Stack.V) (μ : Meanings) : Prop :=
  (∀ q ∈ z.promised, ∀ card < c, ∀ row < q.1.rows, q.2.1.at μ 1 [card, row] = z.rowValue (q.1.first + c * row + card)) ∧
    ∀ q ∈ z.laid, z.oracle.Folds z.blocks 2 (q.1.at μ)
theorem Took.put (inside : i < o.stack.size) (h : o.Sure s L)
    (same : (z.oracle, z.width, z.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs))
    (tested : (o.stack[i]!.tested → o.ending) → z.tested → o.ending)
    (named : ∀ q, (q ∈ o.stack[i]!.promised → q.2.1.key < 2 * s.count) → q ∈ z.promised → q.2.1.key < 2 * s.count)
    (good : ∀ x (D : Decoding) μ, L.Allows x D μ → o.stack[i]!.Fine μ o.tie s → o.stack[i]!.Ready μ →
      z.Fine μ o.tie s ∧ z.Ready μ ∧ (o.stack[i]!.Owes μ o.tie → z.Owes μ o.tie)) :
    Took o (o.put i z) s s L L fun _ _ => z.worth - o.stack[i]!.worth := by
  have := decoded; have mem := stack_mem inside
  have fine x (D : Decoding) μ u := good x D μ u ((h.fine x D μ u).1.stack.1 _ mem).1 ((h.fine x D μ u).2.stack _ mem)
  have e : z.oracle = o.stack[i]!.oracle := congrArg (·.1) same
  have old y (m : y ∈ (o.put i z).stack) : ∃ y' ∈ o.stack, y'.oracle = y.oracle :=
    (put_all (p := fun y => ∃ y' ∈ o.stack, y'.oracle = y.oracle) inside).2 ⟨⟨_, stack_mem inside, e.symm⟩, fun _ a _ => ⟨_, stack_mem a, rfl⟩⟩ y m
  refine ⟨{ h with fine := fun x D μ u => let f := (h.fine x D μ u).1; ⟨put_fine inside f (fine x D μ u).1 (tested (f.stack.1 _ mem).2) fun q => named q (f.named.2 _ mem q), ?_⟩
                   opening := ⟨h.opening.1, fun y m => let ⟨y', a, b⟩ := old y m; b ▸ h.opening.2 y' a⟩ },
    { after_refl.1 with allows := fun x D μ u => ⟨u, put_later inside same⟩ }, after_refl.2.1,
    fun x D μ u _ r g => (put_holds inside same).2 ⟨by linear_combination g.1, (fine x D μ u).2.2 (g.2.stack _ mem), ((owes_at inside).1 g.2).2⟩⟩
  have r := (h.fine x D μ u).2
  exact { r with   answered := ⟨r.answered.1, r.answered.2.1, r.answered.2.2.1, fun y m => let ⟨y', a, b⟩ := old y m; b ▸ r.answered.2.2.2 y' a⟩
                   stack := (put_all inside).2 ⟨(fine x D μ u).2.1, fun _ a _ => r.stack _ (stack_mem a)⟩ }
theorem Ledger.Knows.value {x : Oracle.V} {u h} {D : Decoding} {μ} (k : L.Knows x u) (a : L.Allows h D μ) : x.value = L.mind.rows x.word.id h := a.rows x (by
  unfold Ledger.Knows at k; split at k; exacts [.inr ‹_›, let ⟨_, m, _⟩ := k; .inl (Option.isSome_of_mem m)])
/-- Room is made and filled at once with a function of an oracle's rows. -/
theorem hp_addFill {shape Q} {x : Oracle.V} (sure : o.Sure s L) (known : L.Known x) (f : Values → Values)
    (g : ∀ y sheets, let L' := L.think fun m => m.fill y fun h => f (m.rows x.word.id h); let o' := { o with sheets }
      Took o o' s s L L' (fun _ _ => 0) → y.Picks ∧ Even y.key ∧ y.key < 2 * s.count → y.key = key o sheet ∧ key o' sheet = key o sheet → y.shape = c :: shape →
      (∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ l, InBox l (c :: shape) → y.at μ 1 l = f x.value l) → Q y (o', s) L) : hp A (Sheet.add.V sheet shape) (o, s) L Q := by
  let _ := A.judge
  refine hp_mono (serves_add sure) ?_
  rintro y ⟨o', s⟩ L ⟨sure', after, frame, ⟨rfl, rfl, picks, even, named, -, hs, w, m, first, le, -, e, rfl, area, blank, -⟩, holds⟩
  have k : y.key = w.all.key := e ▸ rfl
  obtain ⟨a, b, has, d⟩ := sure_fill (v := fun h => f (L.mind.rows x.word.id h)) (y := { w with size := first + shape.prod }) sure'
    (i := sheet.number) (by simp [Array.getElem?_modify, Option.mem_def.1 m]) k area le_rfl blank fun l _ => (known.2.2.map (f · l)).but
  refine g y _ ⟨a, after_trans after b, fun j u n u' n' => (frame j u n u' n').imp_left fun g p lo hi q r => d _ _ _ ?_ (g p lo hi q r),
    fun h D μ u v r g => by simpa using holds h D μ (b.allows h D μ u).1 v r g⟩ ⟨picks, even, named⟩ ⟨by simp [k, key, getElem!_def, show _ = _ from m],
    by simp [key, getElem!_def, Array.getElem?_modify, show _ = _ from m]⟩ hs fun h D μ u l n => (has h D μ u l (hs ▸ n)).trans (by rw [known.2.1.value (b.allows h D μ u).1])
  obtain ⟨D, μ, fine⟩ := sure.shape
  exact or_iff_not_imp_left.2 fun same => .inl (by 
    cases key_apart fine n m (.head _) (((not_not.1 same).trans k).symm ▸ .head _); cases n.symm.trans m; omega)
end Readable.Direct
