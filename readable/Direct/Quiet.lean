-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins that send, draw, check and claim nothing. -/
import Direct.Tree
noncomputable section
namespace Readable.Direct

/-- Names, choices, public arrays and failures lead to trees among P. -/
inductive Hushed (P : Tree → Prop) : Tree → Prop
  | leaf {t} : P t → Hushed P t
  | fail : Hushed P .fail
  | any {next} : (∀ x, Hushed P (next x)) → Hushed P (.any next)
  | given {fact next} : (∀ x, fact x → Hushed P (next x)) → Hushed P (.given fact next)
theorem Hushed.bind {P Q t} (h : Hushed P t) (g : ∀ t, P t → Hushed Q t) : Hushed Q t := by
  induction h with
  | leaf p => exact g _ p
  | fail => exact .fail
  | any _ ih => exact .any ih
  | given _ ih => exact .given ih
theorem Hushed.loss [Setting] {P t goal x} (h : Hushed P t) (g : ∀ t, P t → t.loss goal ≤ x) : t.loss goal ≤ x := by
  induction h with
  | leaf p => exact g _ p
  | fail => exact zero_le
  | any _ ih => exact iSup_le ih
  | given _ ih => exact iSup₂_le ih
variable {α β : Type} {m : V α} {n : ℕ} {Q Q' : α → ℕ → Prop}
/-- From the count n on, m only takes numbers, and its result and the new count meet Q. -/
def Gives (m : V α) (n : ℕ) (Q : α → ℕ → Prop) : Prop := ∀ s k, s.count = n →
  Hushed (fun t => ∃ a n', n ≤ n' ∧ Q a n' ∧ t = k a { s with count := n' }) (m k s)
namespace Gives
theorem pure {a} (h : Q a n) : Gives (pure a) n Q := fun s _ e => .leaf ⟨a, n, le_rfl, h, by subst e; rfl⟩
theorem bind {f : α → V β} {R} (h : Gives m n Q) (g : ∀ a n', n ≤ n' → Q a n' → Gives (f a) n' R) : Gives (m >>= f) n R :=
  fun s k e => (h s _ e).bind fun _ ⟨a, n', le, q, t⟩ => t ▸ (g a n' le q _ k rfl).bind fun _ ⟨b, n'', le', r, t⟩ =>
    .leaf ⟨b, n'', le.trans le', r, t⟩
theorem mono (h : Gives m n Q) (g : ∀ a n', n ≤ n' → Q a n' → Q' a n') : Gives m n Q' :=
  fun s k e => (h s k e).bind fun _ ⟨a, n', le, q, t⟩ => .leaf ⟨a, n', le, g a n' le q, t⟩
theorem fail : Gives V.fail n Q := fun _ _ _ => .fail
theorem require {b : Prop} : Gives (V.require b) n fun _ _ => b := fun s k e => by
  unfold V.require; split
  · exact .leaf ⟨(), n, le_rfl, ‹_›, by subst e; rfl⟩
  · exact .fail
theorem choice : Gives V.choice n fun _ _ => True := fun s k e => .any fun x => .leaf ⟨x, n, le_rfl, trivial, by subst e; rfl⟩
theorem fresh : Gives V.fresh n fun i n' => n ≤ i ∧ i < n' := fun s k e => .any fun l => by
  split
  · exact .leaf ⟨_, _, by omega, ⟨by omega, Nat.lt_succ_self _⟩, rfl⟩
  · exact .fail
end Gives
/-- The same where the counts don't matter. -/
def Makes (m : V α) (Q : α → Prop) : Prop := ∀ n, Gives m n fun a _ => Q a
namespace Makes
variable {Q Q' : α → Prop}
theorem pure {a} (h : Q a) : Makes (pure a) Q := fun _ => .pure h
theorem bind {f : α → V β} {R} (h : Makes m Q) (g : ∀ a, Q a → Makes (f a) R) : Makes (m >>= f) R :=
  fun n => (h n).bind fun a n' _ q => g a q n'
theorem mono (h : Makes m Q) (g : ∀ a, Q a → Q' a) : Makes m Q' := fun n => (h n).mono fun a _ _ => g a
theorem fail : Makes V.fail Q := fun _ => .fail
theorem require {b : Prop} : Makes (V.require b) fun _ => b := fun _ => .require
theorem given [Setting] {shape u} : Makes (V.given shape u) fun y => y.shape = shape ∧ y.entry = listed shape u :=
  fun n s k e => .given fun x h => .leaf ⟨{ shape, entry := x }, n, le_rfl, ⟨rfl, h⟩, by subst e; rfl⟩
end Makes
end Readable.Direct
