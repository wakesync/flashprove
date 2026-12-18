-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The form of an honest step of an opening. -/
import Direct.HonestKit
import Direct.FirstStep
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [-instance] Readable.Direct.decoded
variable [Setting] (A : Aim) {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger}

variable (o s L o' s' L') in
/-- After, but for the queue. -/
structure Advances : Prop where
  le : L ≤ L'
  allows : ∀ h (D : Decoding) μ, L'.Allows h D μ → L.Allows h D μ ∧ o.Later μ s μ o' s'
  registers : ∀ name ∉ ["next", "operand", "secret", "written", "rows", "queue"], L'.mind.get name = L.mind.get name
  own : L'.own = L.own
  wrote : ∀ key l, L.mind.written key l → L'.mind.written key l ∧ ∀ h, L'.mind.secret key h l = L.mind.secret key h l
  rows : ∀ id, (L.words id).isSome ∨ id = indexWord → L'.mind.rows id = L.mind.rows id
  (count : s.count ≤ s'.count) (fixed : ∀ k, s.Fixed k → s'.Fixed k)
  sheets : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ o'.sheets[i]?, y'.all = y.all ∧ y.size ≤ y'.size
  new : ∀ i : ℕ, ∀ y' ∈ o'.sheets[i]?, o.sheets[i]? = none → 2 * s.count ≤ y'.all.key
  pending : s.pending ⊆ s'.pending
variable (o L o' s' L') in
/-- Frame, but for the room from lo to hi under this key. -/
def FrameBut (key lo hi : ℕ) : Prop := ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∀ y' ∈ o'.sheets[i]?,
  (¬s'.Fixed y.all.key → ∀ a b, y.all.key ≠ key ∨ b ≤ lo ∨ hi ≤ a → b ≤ y.size → L.mind.Blank y.all.key a b → L'.mind.Blank y.all.key a b) ∧
  y'.held + o.bounds i = y.held + o'.bounds i ∧
  (o.bounds i < y.held → ∀ b j, L'.barred (maskCell b y.all.key j) → L.barred (maskCell b y.all.key j))
abbrev StepV := List Summand.V × (List Reduced.V → StateT Oracles.V V Unit)
variable (o s L) in
/-- After any move the step takes on what is owed for the operands Y, but for back. It fills the room from lo to hi. -/
def Continues (step : StepV) (Y : ℕ → ℕ → Hid → Values) (key lo hi : ℕ) (back : List Reduced.V → Hid → F) : Prop :=
  ∀ o' s' L', Advances o o' s s' L L' → o'.Sure s' L' → L'.mind.Blank key lo hi → ∀ r left, Moved step.1 r left →
    hp A (step.2 left) (o', s') L' fun _ p L'' => p.1.Sure p.2 L'' ∧ o'.After s' L' p.1 p.2 L'' ∧ s'.pending ⊆ p.2.pending ∧
      FrameBut o' p.1 p.2 L' L'' key lo hi ∧ Quiet o' p.1 ∧ ∀ h (D : Decoding) μ, L''.Allows h D μ → L''.valid h → ∀ r,
        o'.Holds μ s' (r + owedAll step.1 (Y · · h) left) → p.1.Holds μ p.2 (r + back left h)
variable (o s L) in
/-- An action that makes a step, and pushes its operands. -/
def Begins (m : StateT Oracles.V V StepV) (key lo hi : ℕ) (taken : [Decoding] → Hid → Meanings → F) (back : List Reduced.V → Hid → F)
    (facts : StepV → Oracles.V → Prop) : Prop := o.Sure s L → hp A m (o, s) L fun step p L' => ∃ L₁ Y, L' = L₁.think (·.push Y) ∧
  p.1.Sure p.2 L₁ ∧ o.After s L p.1 p.2 L₁ ∧ s.pending ⊆ p.2.pending ∧ o.Frame L p.1 p.2 L₁ ∧ facts step p.1 ∧ (∀ n i, L₁.Settled (Y n i)) ∧
  Continues A p.1 p.2 L₁ step Y key lo hi back ∧ ∀ h (D : Decoding) μ, L₁.Allows h D μ → L₁.valid h → ∀ r,
    o.Holds μ s (r + taken h μ) → p.1.Holds μ p.2 (r + valueAll step.1 (Y · · h))
variable (o s L) in
/-- The same, where the step hands net back to the caller, who learns handed. -/
def YieldsStep (m : StateT Oracles.V V StepV) (key lo hi : ℕ) (taken : [Decoding] → Meanings → F) (net : List Reduced.V → Hid → Meanings → F)
    (handed : List Reduced.V → Prop) (facts : Oracles.V → Prop) : Prop := o.Sure s L → hp A m (o, s) L fun step p L' => ∃ L₁ Y back, ∃ extra : Hid → F,
  L' = L₁.think (·.push Y) ∧ p.1.Sure p.2 L₁ ∧ o.After s L p.1 p.2 L₁ ∧ s.pending ⊆ p.2.pending ∧ o.Frame L p.1 p.2 L₁ ∧ facts p.1 ∧
  (∀ n i, L₁.Settled (Y n i)) ∧ Continues A p.1 p.2 L₁ step Y key lo hi back ∧ (∀ k left, Moved step.1 k left → handed left) ∧
  ∀ h (D : Decoding) μ, L₁.Allows h D μ → (∀ k left, Moved step.1 k left → back left h - extra h = net left h μ) ∧ (L₁.valid h → ∀ r,
    o.Holds μ s (r + taken μ) → p.1.Holds μ p.2 (r + (valueAll step.1 (Y · · h) - extra h)))
variable (o) in
/-- The opening's values and rest have the room from lo to hi. -/
def Room (x : Opening.V) (lo hi : ℕ) : Prop := (∃ i : ℕ, ∃ y ∈ o.sheets[i]?, y.all.key = x.values.key ∧ hi ≤ y.size) ∧ ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧
  x.values.Area lo mid ∧ x.values.shape = [cardCount, x.oracle.rows] ∧ ∀ a ∈ x.rest, a.Area mid hi ∧ a.shape = [x.oracle.code.points, x.oracle.rows]
theorem _root_.Readable.Oracles.V.After.onward (h : o.After s L o' s' L') (g : s.pending ⊆ s'.pending) : Advances o o' s s' L L' :=
  { h with registers := fun n m => h.registers n fun a => m (by revert a; simp +contextual [or_imp]), pending := g }
theorem Advances.after (h : Advances o o' s s' L L') (g : L'.mind.get "queue" = L.mind.get "queue") : o.After s L o' s' L' :=
  { h with registers := fun n m => (em (n = "queue")).elim (· ▸ g) fun e => h.registers n (by simp_all) }
theorem Advances.grown (a : Advances o o' s s' L L') (h : o'.Sure s' L') : L.Grown L' := ⟨a.le, h.calm, h.some, a.wrote, a.rows, h.rows, h.blank⟩
theorem Advances.requeue {q q'} (h : Advances o o' s s' L L') : Advances o o' s s' (L.think (·.queue q)) (L'.think (·.queue q')) :=
  { h with le := ⟨fun a b x => have := h.le.same a b { x with }; { this with }, h.le.2, h.le.3, h.le.4, h.le.5⟩
           allows := fun a D μ x => (h.allows a D μ { x with }).imp_left fun y => { y with }
           registers := fun n m => have ne : n ≠ "queue" := by rintro rfl; simp at m
             (Function.update_of_ne ne ..).trans ((h.registers n m).trans (Function.update_of_ne ne ..).symm) }
theorem queue_self : L.think (·.queue L.mind.queued) = L := by
  rw [Ledger.think, Mind.queue, show Nat.unpaired _ = L.mind.get "queue" from funext fun _ => by simp [Mind.queued, Nat.unpaired], Function.update_eq_self]
theorem queue_twice {q q'} : (L.think (·.queue q)).think (·.queue q') = L.think (·.queue q') := by simp [Ledger.think, Mind.queue]
theorem Advances.trans (h : Advances o o' s s' L L') (g : Advances o' o'' s' s'' L' L'') : Advances o o'' s s'' L L'' := by
  have e {a b : Ledger} : (a.think (·.queue 0)).mind.get "queue" = (b.think (·.queue 0)).mind.get "queue" := by simp [Ledger.think, Mind.queue]
  simpa only [queue_twice, queue_self] using ((after_trans (h.requeue.after e) (g.requeue.after e)).onward (List.Subset.trans h.pending g.pending)).requeue
    (q := L.mind.queued) (q' := L''.mind.queued)
theorem onward_queue {q} : Advances o o s s L (L.think (·.queue q)) := by
  simpa only [queue_self] using ((after_refl (L := L)).1.onward fun _ => id).requeue (q := L.mind.queued) (q' := q)
theorem _root_.Readable.Oracles.V.Frame.but {key lo hi} (h : o.Frame L o' s' L') : FrameBut o o' s' L L' key lo hi :=
  fun i y m y' m' => (h i y m y' m').imp_left fun g p a b _ => g p a b
theorem FrameBut.trans {key lo hi} (f : FrameBut o o' s' L L' key lo hi) (g : FrameBut o' o'' s'' L' L'' key lo hi)
    (a : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ o'.sheets[i]?, y'.all = y.all ∧ y.size ≤ y'.size) (b : ∀ k, s'.Fixed k → s''.Fixed k) :
    FrameBut o o'' s'' L L'' key lo hi := fun i y m y'' m'' => by
  obtain ⟨y', m', e, le⟩ := a i y m
  obtain ⟨f1, f2, f3⟩ := f i y m y' m'; obtain ⟨g1, g2, g3⟩ := g i y' m' y'' m''
  rw [e] at g1 g3
  exact ⟨fun p u v w k z => g1 p u v w (k.trans le) (f1 (mt (b _) p) u v w k z), by omega, fun u b j z => f3 u b j (g3 (by omega) b j z)⟩
theorem FrameBut.wider {key lo hi lo' hi'} (f : FrameBut o o' s' L L' key lo hi) (a : lo' ≤ lo) (b : hi ≤ hi') : FrameBut o o' s' L L' key lo' hi' :=
  fun i y m y' m' => (f i y m y' m').imp_left fun g p u v w => g p u v (by omega)
/-- The room lies behind what was there. -/
theorem FrameBut.frame {key lo hi} (f : FrameBut o o' s' L L' key lo hi) (a : ∀ y ∈ o.sheets, y.all.key = key → y.size ≤ lo) : o.Frame L o' s' L' :=
  fun i y m y' m' => (f i y m y' m').imp_left fun g p u v w => g p u v
    ((em _).symm.imp_right fun e => .inl (w.trans (a y (Array.mem_of_getElem? m) e))) w
theorem frameBut_fill {x : SecretV} {v lo hi} (h : ∀ k a b, k ≠ x.key ∨ b ≤ lo ∨ hi ≤ a → L.mind.Blank k a b → (L.think (·.fill x v)).mind.Blank k a b) :
    FrameBut o o s L (L.think (·.fill x v)) x.key lo hi := fun i y m _ m' => by
  cases m.symm.trans m'; exact ⟨fun _ a b w _ => h _ a b w, rfl, fun _ _ _ => id⟩
theorem Room.later {x lo hi} (h : Room o x lo hi) (a : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ o'.sheets[i]?, y'.all = y.all ∧ y.size ≤ y'.size) : Room o' x lo hi :=
  ⟨let ⟨i, y, m, e, le⟩ := h.1; let ⟨y', m', e', le'⟩ := a i y m; ⟨i, y', m', e' ▸ e, le.trans le'⟩, h.2⟩
end Readable.Direct
