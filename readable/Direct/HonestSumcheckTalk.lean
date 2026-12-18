-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Messages in a row, whose masks are settled only at the end. -/
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] {A : Aim} {s : State} {L₀ L : Ledger} {C : Cell → Prop}

/-- All registers but those of the next message. -/
def Mind.quiet (m : Mind) : Mind := { m with get := update m.get "next" 0 }
theorem Mind.quiet_set (m : Mind) (n v) : (m.set "next" n v).quiet = m.quiet := by simp [quiet, set]
theorem Mind.keeps_of {m m' : Mind} (e : m'.quiet = m.quiet) {name} (ne : name ≠ "next") : m'.get name = m.get name := by
  simpa [quiet, update_of_ne ne] using congrArg (·.get name) e
theorem Mind.meanings_of {m m' : Mind} (e : m'.quiet = m.quiet) : m'.meanings = m.meanings := by
  unfold meanings secret; rw [keeps_of e (by decide)]
/-- Only messages were sent, under these cells. -/
structure Ledger.Talk (L₀ L : Ledger) (C : Cell → Prop) : Prop where
  (le : L₀ ≤ L) (going : ¬L.ended) (mind : L.mind.quiet = L₀.mind.quiet)
  (barred : ∀ c, L.barred c → L₀.barred c ∨ C c) (masks : ∀ c, L.masks c → L₀.masks c ∨ C c)
  rest : L.words = L₀.words ∧ L.sealed = L₀.sealed ∧ L.own = L₀.own
theorem Ledger.Talk.refl (h : ¬L.ended) : L.Talk L C := ⟨le_rfl, h, rfl, fun _ => .inl, fun _ => .inl, rfl, rfl, rfl⟩
theorem Ledger.Talk.mono {C'} (a : L₀.Talk L C) (h : ∀ c, C c → C' c) : L₀.Talk L C' :=
  { a with barred c m := (a.barred c m).imp_right (h c), masks c m := (a.masks c m).imp_right (h c) }
theorem Ledger.Talk.think (a : L₀.Talk L C) {f} (h : (f L.mind).quiet = L.mind.quiet) : L₀.Talk (L.think f) C :=
  { a with le := a.le.trans (Ledger.le_think f), mind := h.trans a.mind }
/-- All of C is given up. -/
structure Ledger.Talked (L₀ L : Ledger) (C : Cell → Prop) : Prop extends L₀.Spent L C where
  (bars : ∀ c, C c → L.barred c) (mind : L.mind.quiet = L₀.mind.quiet)
  rest : L.words = L₀.words ∧ L.sealed = L₀.sealed ∧ L.own = L₀.own
theorem Ledger.Talked.keeps (a : L₀.Talked L C) : L₀.mind.Keeps L.mind := fun _ ne _ => Mind.keeps_of a.mind ne
theorem Ledger.Talk.talked {C'} (a : L₀.Talk L C) (calm : L₀.Calm) (sub : ∀ c, C c → C' c) (h : ∀ c, C c → (L.bar C').Settled (·.tape c)) :
    L₀.Talked (L.bar C') C' := have le := a.le.trans (Ledger.le_bar C')
  ⟨⟨le, ⟨a.going, fun c m => (a.masks c m).elim (fun m => (calm.masks c m).mono le) (h c), fun i w m => (calm.loads i w (a.rest.1 ▸ m)).mono le fun _ => id, calm.late.mono le a.rest.2.2⟩,
    fun c m => m.elim (fun m => (a.barred c m).imp_right (sub c)) .inr⟩, fun _ => .inr, a.mind, a.rest⟩
theorem hp_bar_last {β} {m : V β} {Q} (h : hp A m s L fun b s' L' => ∃ C, Q b s' (L'.bar C)) : hp A m s L Q :=
  fun k a => h k fun _ _ L' ⟨_, q⟩ => (Tree.Honest.unbar (a _ _ _ q) (B := L'.barred) fun _ => Or.inl :)
theorem hp_bare' {shape Q} (going : ¬L.ended) {x : Values} (known : ∀ h, L.path h → ∀ l, In l (tops shape) → L.mind.next h l = x l)
    (h : ∀ y : LeafV, y.shape = shape → y.entry = clip (tops shape) x → Q y (s.at none s.opened) L) : hp A (V.send shape false .bare) s L Q := fun _ a =>
  honest_ite fun _ _ => ⟨going, fun _ _ => ⟨nofun, _, fun h p => clip_congr (known h p), a _ _ _ (h _ rfl rfl)⟩⟩

/-- A cell for each entry of each message. -/
structure Ledger.Lined (L : Ledger) (narrow : Bool) (valid : ℕ → List ℕ → Prop) (cell : ℕ → List ℕ → Cell) : Prop where
  apart : ∀ b l b' l', valid b l → valid b' l' → cell b l = cell b' l' → b = b' ∧ l = l'
  free : ∀ b l, valid b l → ¬L.barred (cell b l) ∧ (cell b l).ok ∧ ∃ key i, cell b l = maskCell narrow key i
/-- The cells of the messages before number n. -/
def usedBy (valid : ℕ → List ℕ → Prop) (cell : ℕ → List ℕ → Cell) (n : ℕ) (c : Cell) : Prop := ∃ b < n, ∃ l, valid b l ∧ cell b l = c
theorem hp_talk {narrow valid cell b shape} (lined : L₀.Lined narrow valid cell) (a : L₀.Talk L (usedBy valid cell b)) (all : ∀ l, In l (tops shape) → valid b l)
    (two : narrow → shape.tail = [2]) (short : ∀ h, Narrow narrow (clip (tops shape) (L.mind.next h))) :
    hp A (V.send shape narrow .masked) s L fun y s' L' => y.shape = shape ∧ s' = s.at none s.opened ∧ L₀.Talk L' (usedBy valid cell (b + 1)) ∧
      L ≤ L' ∧ L'.mind = L.mind ∧ ∀ h, L'.path h → y.entry = clip (tops shape) (L.mind.next h) :=
  have free : L.Free narrow shape (cell b) := ⟨fun l m l' m' e => (lined.apart _ _ _ _ (all l m) (all l' m') e).2, fun l m => (lined.free b l (all l m)).imp_left
    fun n x => (a.barred _ x).elim n fun ⟨_, lt, _, v, e⟩ => lt.ne (lined.apart _ _ _ _ v (all l m) e).1⟩
  have more {c} {P : Prop} : (P ∨ usedBy valid cell b c) ∨ (∃ l, In l (tops shape) ∧ cell b l = c) → P ∨ usedBy valid cell (b + 1) c :=
    (·.elim (.imp_right fun ⟨_, lt, x⟩ => ⟨_, Nat.lt_succ_of_lt lt, x⟩) fun ⟨l, m, e⟩ => .inr ⟨b, b.lt_succ_self, l, all l m, e⟩)
  hp_masked a.going two short free fun _ _ e => have le := (Ledger.le_mask free).trans (Ledger.le_said ..)
    ⟨e, rfl, ⟨a.le.trans le, a.going, a.mind, fun c m => more (m.imp_left (a.barred c)), fun c m => more ((Ledger.masks_mask m).imp_left (a.masks c)), a.rest⟩,
      le, rfl, fun _ p => p.2.symm⟩
end Readable.Direct
