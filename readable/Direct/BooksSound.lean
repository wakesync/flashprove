-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The books, for soundness. -/
import Direct.BooksOpen
noncomputable section
namespace Readable.IndexEnd
open KL hiding State Mind
open Finset Direct Sumcheck
variable [Setting] {β : Type} (μ₀ : Meanings) (o₀ : Oracles.V) (s₀ : State) {k : Kept.V} {z : Stack.V} {rows : Values}
def Alike (o o' : Oracles.V) : Prop := o'.stack = o.stack ∧ o'.ending = o.ending
/-- Debts are counted at the meanings μ₀ of the start. -/
def Sound (x : Meanings → F) (m : OV β) (Q : β → (Meanings → F) → Prop) : Prop :=
  ∀ μ (o : Oracles.V) s r, Keeps μ₀ s₀ μ s → o.stack = o₀.stack → o.Fine μ s → wp m (o, s) fun b p => ∃ μ' y, o.Later μ s μ' p.1 p.2 ∧
    p.1.Fine μ' p.2 ∧ Alike o p.1 ∧ Q b y ∧ (p.1.Holds μ' p.2 (r + y μ₀) → o.Holds μ s (r + x μ₀))
variable {μ₀ o₀ s₀}
theorem Sound.gains {x d : Meanings → F} {m : V Unit} (h : ∀ μ s, Keeps μ₀ s₀ μ s → s.Fine → wp m s fun _ s' => ∃ δ, Gains s s' δ ∧ δ μ = d μ₀) :
    Sound μ₀ o₀ s₀ (fun μ => x μ + d μ) (lift m) fun _ y => y = x := fun μ _ s _ a _ f => wp_lift (wp_mono (h μ s a f.state.1) fun _ _ ⟨_, g, e⟩ =>
  ⟨μ, x, (fine_gains f g).2, (fine_gains f g).1, ⟨rfl, rfl⟩, rfl, fun u => by simpa only [← e, add_assoc] using (holds_gains f g).1 u⟩)
theorem Sound.move {x : Meanings → F} {bare l g} {ops : Meanings → List (List Values)} (used : List.Forall₂ (Used · ·.length) l (ops μ₀)) :
    Sound μ₀ o₀ s₀ (fun μ => x μ + (l.zipWith worth (ops μ)).sum) (lift (V.ghost g) >>= fun _ => move.V l none bare 1)
      fun o y => Moved l o ∧ y = fun μ => x μ + (o.left.zipWith rest (ops μ)).sum := fun _ _ _ r _ _ f =>
  wp_bind (wp_lift (wp_ghost ((spec_move _).use (r + x μ₀) f fun _ μ' _ _ a b ⟨still, len, done⟩ back =>
    ⟨μ', _, a, b, ⟨still.2.2.2.1, still.1.2.2.1⟩, ⟨(moved_of used len done).1, rfl⟩, fun u => by
      simpa only [value_eq used, add_assoc] using (back (by simpa only [(moved_of used len done).2, add_assoc] using u)).1⟩)))
theorem Sound.openly {x l g src Q} (h : Sound μ₀ o₀ s₀ x (lift (V.ghost g) >>= fun _ => move.V l none true 1) Q) :
    Sound μ₀ o₀ s₀ x (lift (V.ghost g) >>= fun _ => moveOpenly.V l (pure src)) Q := fun μ o s r a b f => by
  rw [moveOpenly_eq, ← bind_assoc]
  exact wp_then (h μ o s r a b f) fun _ _ q => wp_ite (fun _ => wp_bind (wp_lift (wp_require fun _ => wp_bind (wp_lift (wp_vouch (wp_pure q)))))) fun _ => wp_pure q
variable (μ₀ s₀) in
/-- rows are those of the stack if these are good. -/
def sound (h : Indexed o₀ k z) (good : (∀ row < z.oracle.rows, z.oracle.Good row) → rows = z.oracle.value) :
    Books (fun x => x.Linear ∧ s₀.Fixed x.key) k (k.tensor (2 ^ 27 / cardCount) rows) where
  Owes := Sound μ₀ o₀ s₀
  pure q μ _ _ _ _ _ f := wp_pure ⟨μ, _, later_refl, f, ⟨rfl, rfl⟩, q, id⟩
  bind a b _ _ _ r u v f := wp_then (a _ _ _ r u v f) fun _ _ ⟨_, _, l, f, e, q, back⟩ =>
    wp_mono (b _ _ q _ _ _ r (u.trans l.keeps) (e.1.trans v) f) fun _ _ ⟨μ', y, l', f', e', q', back'⟩ =>
      ⟨μ', y, later_trans l l', f', ⟨e'.1.trans e.1, e'.2.trans e.2⟩, q', back ∘ back'⟩
  fail _ _ _ _ _ _ _ := wp_lift wp_fail
  close x μ _ _ r _ _ f := (Exact.spec μ (exact_close h.plain)).use (r + x μ₀) f fun _ μ' _ _ a b ⟨_, _, e⟩ back =>
    ⟨μ', x, a, b, e ▸ ⟨rfl, rfl⟩, rfl, fun u => by simpa using (back (by simpa using u)).1⟩
  shown _ _ := .gains fun _ _ _ f => wp_mono (wp_addKnown f) fun _ _ g => ⟨_, g, rfl⟩
  claim _ _ w a b := .gains fun _ _ u f => wp_mono (wp_claim f (b.comp a.1)) fun _ _ g => ⟨_, g.1, congrArg w (u.at a.2 1)⟩
  rows x _ _ _ _ _ a b e e' pos _ μ o _ r _ v f := (Exact.spec μ (exact_rows { h with at' := v ▸ h.at' } a b e e' pos)).use (r + x μ₀) f
    fun _ μ' _ _ a b ⟨_, _, e⟩ back => ⟨μ', x, a, b, by rw [e]; exact ⟨rfl, rfl⟩, rfl, fun u => by
      have := (back (by simpa using u)).1
      rwa [← good fun row lt => ((this.2.stack z (Array.mem_of_getElem? (v ▸ h.at'))).2.2 h.shut row lt).1, add_assoc] at this⟩
  move _ _ _ _ _ _ _ used μ o s r u v f := wp_mono (Sound.move (used _) μ o s r u v f) fun _ _ ⟨μ', y, a, b, d, e, g⟩ =>
    ⟨μ', y, a, b, d, ⟨e.1.1, e.1.2, e.2⟩, g⟩
  onIndex _ _ _ _ used _ := .openly (.move (ops := fun _ => _) used)
  openly _ _ _ _ used _ := .openly (.move (ops := fun _ => _) used)
/-- The use of the books. -/
theorem Books.spec {d} {m : OV Unit} (h : Indexed o₀ k z) (good : (∀ row < z.oracle.rows, z.oracle.Good row) → rows = z.oracle.value)
    (g : ∀ B : Books (fun x => x.Linear ∧ s₀.Fixed x.key) k (k.tensor (2 ^ 27 / cardCount) rows), B.Owes d m fun _ y => y = 0) :
    Spec m μ₀ o₀ s₀ (d μ₀) 0 fun _ _ o _ => Alike o₀ o := fun r f => wp_mono (g (sound μ₀ s₀ h good) _ _ _ r .refl rfl f)
  fun _ _ ⟨μ, _, a, b, e, u, back⟩ => ⟨μ, a, b, e, fun v => ⟨back (u ▸ v), trivial⟩⟩
theorem exists_rows {kept} (h : z.Indexes kept) : ∃ a rows, IndexHolds z.oracle.code.length z.width kept a ∧ a.Agrees rows ∧
    ((∀ row < z.oracle.rows, z.oracle.Good row) → rows = z.oracle.value) := let ⟨_, _, a, holds, agrees⟩ := h
  (em _).elim (fun u => ⟨a, _, holds, agrees u, fun _ => rfl⟩) fun u => ⟨a, _, holds, fun _ _ => rfl, (absurd · u)⟩
/-- What the layer knows of a kept oracle that was looked up. -/
theorem wp_keepInIndex [Judge] {x : IndexState.V} {y o s Q} (h : ∀ first, (first, y) ∈ x.kept → let z := o.stack[2]!
    !z.tested → Q (Indexed.layout.V y first cardCount z.oracle.code.length z.width) (x, o, s)) :
    wp (keepInIndex.V y) ((x, o, s) : IndexState.V × Oracles.V × State) Q := by
  unfold keepInIndex.V; wp_step
  refine wp_elim (fun _ => by wp_step) fun q e => ?_
  wp_steps
  obtain rfl : q.2 = y := by simpa using List.find?_some e
  exact h _ (List.mem_of_find?_eq_some e) ‹_›
theorem indexed [Decoding] {x : IndexState.V} {o} (h : x.Laid o) (shut : !o.stack[2]!.tested) (y first) : let z := o.stack[2]!
    Indexed o (Indexed.layout.V y first cardCount z.oracle.code.length z.width) z ∧ z.Indexes x.kept := by
  obtain ⟨-, z, m, a, b, -⟩ := h
  obtain rfl : o.stack[2]! = z := by rw [getElem!_def, Option.mem_def.1 m]
  exact ⟨⟨by cases y <;> rfl, by cases y <;> exact m, shut, a.2.1, a.1, b⟩, a⟩
end Readable.IndexEnd
