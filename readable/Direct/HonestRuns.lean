-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps that take and leave nothing, and the lists of openings. -/
import Direct.HonestStep
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' L'' : Ledger} {sheet : Sheet} {x : Opening.V} {p q : Oracles.V × State}
local notation "c" => cardCount
local notation "folds" => Setting.parameters.folds

variable (o s L p L') in
/-- Steps that take nothing and leave nothing. -/
structure Runs : Prop where
  (sure : p.1.Sure p.2 L') (after : o.After s L p.1 p.2 L') (frame : o.Frame L p.1 p.2 L') (ending : p.1.ending = o.ending)
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s r → p.1.Holds μ p.2 r
theorem valid_of (le : L ≤ L') {h D μ} (a : L'.Allows h D μ) (v : L'.valid h) : L.valid h := (le.good h ⟨a.path, v⟩).2
theorem Runs.refl (h : o.Sure s L) : Runs o s L L (o, s) := ⟨h, after_refl.1, after_refl.2.1, rfl, fun _ _ _ _ _ _ => id⟩
/-- The next step may use the first claim. -/
theorem Runs.next (h : Runs o s L L' p) (sure : q.1.Sure q.2 L'') (after : p.1.After p.2 L' q.1 q.2 L'') (frame : p.1.Frame L' q.1 q.2 L'')
    (ending : q.1.ending = p.1.ending) (holds : ∀ h (D : Decoding) μ, L''.Allows h D μ → L''.valid h → ∀ r, o.Holds μ s r → p.1.Holds μ p.2 r → q.1.Holds μ q.2 r) :
    Runs o s L L'' q := ⟨sure, after_trans h.after after, frame_trans h.after after h.frame frame, ending.trans h.ending, fun g D μ a v r u =>
  holds g D μ a v r u (h.holds g D μ (after.allows g D μ a).1 (valid_of after.le a v) r u)⟩
theorem Runs.trans (h : Runs o s L L' p) (g : Runs p.1 p.2 L' L'' q) : Runs o s L L'' q :=
  h.next g.sure g.after g.frame g.ending fun x D μ a v r _ => g.holds x D μ a v r
theorem Runs.step {β} {m : StateT Oracles.V V β} {facts : β → Oracles.V → State → Ledger → Prop} (h : Runs o s L L' p) (g : Serves A m p.1 p.2 L' 0 0 facts)
    (ending : ∀ b o' s' L', facts b o' s' L' → o'.ending = p.1.ending) : hp A m p L' fun b q L'' => Runs o s L L'' q ∧ facts b q.1 q.2 L'' :=
  by let _ := A.judge; refine hp_mono (g h.sure) ?_; rintro _ _ _ ⟨a, b, d, e, f⟩; exact ⟨h.trans ⟨a, b, d, ending _ _ _ _ e, fun x D μ u v r w => by simpa using f x D μ u v r (by simpa using w)⟩, e⟩
theorem Runs.serves {β} {m : StateT Oracles.V V β} {facts : β → Oracles.V → State → Ledger → Prop}
    (h : o.Sure s L → hp A m (o, s) L fun b q L' => Runs o s L L' q ∧ facts b q.1 q.2 L') : Serves A m o s L 0 0 facts :=
  fun sure => by let _ := A.judge; refine hp_mono (h sure) ?_; rintro _ _ _ ⟨a, b⟩; exact ⟨a.sure, a.after, a.frame, b, fun x D μ u v r w => by simpa using a.holds x D μ u v r (by simpa using w)⟩
theorem Runs.gains {s' δ} (h : Runs o s L L' p) (g : Gains p.2 s' δ)
    (zero : ∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ r, o.Holds μ s r → δ μ = 0) : Runs o s L L' (p.1, s') :=
  have ⟨a, b, d, _⟩ := sure_gains h.sure g
  h.next a b d rfl fun x D μ u _ r v w => ⟨by rw [g.worth, zero x D μ u r v, add_zero]; exact w.1, (owes_gains (h.sure.fine x D μ u).1 g).2 w.2⟩
/-- What is known of every opening. -/
def _root_.Readable.Opening.V.Sure (x : Opening.V) (L : Ledger) : Prop := L.Known x.oracle ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → x.Fine ∧ x.oracle.Answered ∧
  ∀ a ∈ x.rest, ∀ z < x.oracle.code.points, ∀ row < x.oracle.rows,
    a.at μ 1 [z, row] = evalF (x.oracle.value [·, row]) x.oracle.code.padStart (x.oracle.points [z])
def _root_.Readable.Opening.V.Laid (x : Opening.V) (L : Ledger) : Prop := (x.folded.Linear ∧ Even x.folded.key) ∧ ∀ h (D : Decoding) μ, L.Allows h D μ →
  x.oracle.Folds x.blocks folds (x.folded.at μ) ∧ ∀ y ∈ x.columns, x.oracle.Shown y
theorem _root_.Readable.Opening.V.Sure.grown (h : x.Sure L) (g : L.Grown L') : x.Sure L' := ⟨g.keeps h.1, fun _ _ _ a => h.2 _ _ _ (g.allows a)⟩
theorem _root_.Readable.Opening.V.Laid.grown (h : x.Laid L) (g : L.Grown L') : x.Laid L' := ⟨h.1, fun _ _ _ a => h.2 _ _ _ (g.allows a)⟩
variable (s L) in
structure ListsRuns (promised valued folded : List Opening.V) : Prop where
  promised : ∀ x ∈ promised, x.Sure L ∧ (x.columns.isNone ∧ x.values.key < 2 * s.count) ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → x.Valued μ
  valued : ∀ x ∈ valued, x.Sure L ∧ s.Fixed x.values.key ∧ x.columns.isNone
  folded : ∀ x ∈ folded, x.Sure L ∧ s.Fixed x.values.key ∧ x.Laid L
theorem _root_.Readable.Oracles.V.Sure.lists (h : o.Sure s L) : ListsRuns s L o.promised o.valued o.folded := by
  obtain ⟨D, μ, f⟩ := h.shape
  have all : ∀ x ∈ o.promised ++ o.valued ++ o.folded, x.Sure L := fun x m => ⟨h.opening.1 _ (List.mem_append_right _ (List.mem_map_of_mem m)),
    fun g D μ a => let ⟨u, v⟩ := h.fine g D μ a; ⟨u.openings.1 x m, v.answered.2.2.1 x m, v.values.2 x m⟩⟩
  obtain ⟨-, a, b, d⟩ := f.openings
  simp only [List.forall_mem_append] at all a b
  exact ⟨fun x m => ⟨all.1.1 x m, ⟨a.1 x m, f.named.1 x m⟩, fun g D μ u => (h.fine g D μ u).2.values.1 x m⟩, fun x m => ⟨all.1.2 x m, b.1 x m, a.2 x m⟩,
    fun x m => ⟨all.2 x m, b.2 x m, (d x m).folded, fun g D μ u => (h.fine g D μ u).2.folded x m⟩⟩
theorem sure_lists {promised valued folded} (h : o.Sure s L) (l : ListsRuns s L promised valued folded) : let o' := { o with promised, valued, folded }
    o'.Sure s L ∧ o.After s L o' s L ∧ o.Frame L o' s L := by
  have all : ∀ x ∈ promised ++ valued ++ folded, x.Sure L := by
    simp only [List.forall_mem_append]; exact ⟨⟨(l.1 · · |>.1), (l.2 · · |>.1)⟩, (l.3 · · |>.1)⟩
  have ⟨a, b, _⟩ := after_refl (o := o) (s := s) (L := L)
  refine ⟨{ h with fine := fun g D μ u => ?_, opening := ⟨?_, h.opening.2⟩ }, { a with allows := fun g D μ u => ⟨u, { (a.allows g D μ u).2 with }⟩ }, b⟩
  · obtain ⟨f, r⟩ := h.fine g D μ u
    exact ⟨{ f with
      openings := ⟨fun x m => ((all x m).2 g D μ u).1, List.forall_mem_append.2 ⟨(l.1 · · |>.2.1.1), (l.2 · · |>.2.2)⟩,
        List.forall_mem_append.2 ⟨(l.2 · · |>.2.1), (l.3 · · |>.2.1)⟩, fun x m => ⟨(l.3 x m).2.2.1, (absurd · u.plain), (absurd · u.plain)⟩⟩
      opened := (absurd · u.plain), named := ⟨(l.1 · · |>.2.1.2), f.named.2⟩ }, { r with
      answered := ⟨r.answered.1, r.answered.2.1, fun x m => ((all x m).2 g D μ u).2.1, r.answered.2.2.2⟩
      values := ⟨fun x m => (l.1 x m).2.2 g D μ u, fun x m => ((all x m).2 g D μ u).2.2⟩
      folded := fun x m => (l.3 x m).2.2.2 g D μ u }⟩
  · exact List.forall_mem_append.2 ⟨fun x m => h.opening.1 x (List.mem_append_left _ m), List.forall_mem_map.2 (all · · |>.1)⟩
theorem Runs.lists {valued folded} (h : Runs o s L L' p) (l : ListsRuns p.2 L' p.1.promised valued folded) (owes : ∀ [Decoding] μ,
    (∀ x ∈ o.valued ++ o.folded, x.Valued μ) → (∀ x ∈ p.1.valued ++ p.1.folded, x.Valued μ) → ∀ x ∈ valued ++ folded, x.Valued μ) :
    Runs o s L L' ({ p.1 with valued, folded }, p.2) := have ⟨a, b, d⟩ := sure_lists h.sure l
  h.next a b d rfl fun _ _ μ _ _ _ u v => ⟨v.1, owes μ u.2.1 v.2.1, v.2.2, v.2.3⟩

theorem Ledger.Allows.value {h D μ z u} (a : L.Allows h D μ) (k : L.Knows z u) : D.value z = L.mind.rows z.word.id h := a.rows z <| by
  unfold Ledger.Knows at k; split at k; exacts [.inr ‹_›, let ⟨_, m, _⟩ := k; .inl (Option.isSome_of_mem m)]
open Sumcheck in
/-- The values are laid into their room. -/
theorem hp_valued {onCard b onRows lo hi} (sure : o.Sure s L) (known : L.Known x.oracle) (room : Room o x lo hi) (blank : L.mind.Blank x.values.key lo hi)
    (started : ∀ h (D : Decoding) μ, L.Allows h D μ → Started x s ∧ x.oracle.Answered) (weighs : Weighs (x.oracle.code.length / c) b) :
    hp A (Opening.valued.V x onCard b onRows) (o, s) L fun _ p L' => p.2 = s ∧ p.1.Sure s L' ∧ o.After s L p.1 s L' ∧
      FrameBut o p.1 s L L' x.values.key lo hi ∧ Quiet o p.1 ∧ (∀ q ∈ onRows, q.1 ≤ x.oracle.rows) ∧ ∀ [Decoding] μ r,
        o.Holds μ s (r + Opening.V.worth { x with onCard, b, onRows }) → p.1.Holds μ s r := by
  let _ := A.judge
  obtain ⟨⟨i, y, m, key, le⟩, mid, a₁, a₂, area, shape, rest⟩ := room
  obtain ⟨D₀, st⟩ : ∃ D : Decoding, Started x s := let ⟨_, p⟩ := sure.some; ⟨_, (started _ _ _ (L.allows p)).1⟩
  refine hp_bind (hp_lift (hp_wp (wp_require fun rows => hp_bind (hp_lift (hp_ghost (hp_modifyGet ?_))))))
  replace rows : ∀ q ∈ onRows, q.1 ≤ x.oracle.rows := by simpa using rows
  obtain ⟨s₁, b₁, h₁, k₁⟩ := sure_fill (v := fun h l => b fun j => L.mind.rows x.oracle.word.id h [x.oracle.code.randomness + c * j + l[0]!, l[1]!]) sure m key.symm
    area (a₂.trans le) (fun _ _ u v => blank _ _ u (by omega)) fun l _ => (known.2.2.map fun v => b fun j => v [x.oracle.code.randomness + c * j + l[0]!, l[1]!]).but
  have f₁ := (frameBut_fill (o := o) (s := s) k₁).wider le_rfl a₂
  set L₁ := L.think (Mind.fill · x.values _)
  suffices ∀ L', o.Sure s L' → o.After s L₁ o s L' → FrameBut o o s L L' x.values.key lo hi → (∀ a ∈ x.rest, L'.Has a fun h l =>
      evalF (L.mind.rows x.oracle.word.id h [·, l[1]!]) x.oracle.code.padStart (x.oracle.points [l[0]!])) → let o' := { o with promised := o.promised ++ [{ x with onCard, b, onRows }] }
      o'.Sure s L' ∧ o.After s L o' s L' ∧ FrameBut o o' s L L' x.values.key lo hi by
    refine ⟨rfl, and_assoc.1 (and_assoc.1 ⟨and_assoc.2 ?_, by simp [Quiet], rows, fun μ r u => ⟨?_, { u.2 with }⟩⟩)⟩; swap
    · rw [← u.1]; simp only [Oracles.V.worth, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; ring
    obtain e | ⟨a, e⟩ := x.rest.eq_none_or_eq_some
    · rw [show L.think _ = L₁ by simp only [Ledger.think, Mind.rowValues, e]; rfl]; exact this _ s₁ after_refl.1 f₁ (by simp [e])
    · have same := (st.values.2.2.1 a e).2
      obtain ⟨s₂, b₂, h₂, k₂⟩ := sure_fill s₁ m (same.trans key.symm) (rest a e).1 le (k₁ _ _ _ (.inr (.inr le_rfl)) fun _ _ u v => same ▸ blank _ _ (by omega) v)
        fun l _ => ((known.2.2.map fun v => evalF (v [·, l[1]!]) x.oracle.code.padStart (x.oracle.points [l[0]!])).mono b₁.le).but
      generalize hL : L₁.think _ = L₂ at s₂ b₂ h₂
      rw [show L.think _ = L₂ by simp only [← hL, Ledger.think, Mind.rowValues, e]; rfl]; subst hL
      exact this _ s₂ b₂ (f₁.trans (same ▸ (frameBut_fill k₂).wider a₁ le_rfl) b₁.sheets fun _ => id) (by rw [e]; rintro _ ⟨⟩; exact h₂)
  intro L' s₂ b₂ f h₂
  have b₃ := after_trans b₁ b₂; have g := b₃.grown s₂; have l := s₂.lists
  refine (sure_lists s₂ ⟨List.forall_mem_append.2 ⟨l.1, List.forall_mem_singleton.2 (show _ ∧ _ ∧ ∀ h (D : Decoding) μ, _ → Opening.V.Valued μ { x with onCard, b, onRows } from
    ⟨⟨g.keeps known, fun h D μ a => ?_⟩, st.fresh, fun h D μ a row lt => sub_eq_zero.2 (sum_congr rfl fun card k => ?_)⟩)⟩, l.2, l.3⟩).imp_right
    fun v => ⟨after_trans b₃ v.1, f⟩
  · obtain ⟨d, e⟩ := started h D μ (g.allows a)
    refine ⟨⟨d.oracle, d.values, weighs, rows⟩, e, fun z k j hj row lt => ?_⟩
    rw [h₂ z k h D μ a _ (by simp [(rest z k).2, hj, lt])]; simp only [← (g.allows a).value known.2.1]; rfl
  · rw [h₁.after b₂ h D μ a _ (by simpa [shape, lt] using k)]; simp only [← (g.allows a).value known.2.1]; rfl
end Readable.Direct
