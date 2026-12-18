-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The codes of both commitments at a key of the text. -/
import Consts.Fitting
import Direct.Counted
open KL Readable Model
namespace Consts
/-- Symbols, columns, the copy's factor and the most rows. -/
def codes : List (ℕ × ℕ × ℕ × ℕ) := [(268435456, 8388608, 1, 8), (4294967296, 268435456, 1, 4096), (4294967296, 956301312, 4, 5760), (4294967296, 1342177280, 4, 3104)]
theorem codes_ok : ∀ q ∈ codes, let c n := codeOf n (q.2.1 + 2 ^ 20) (padStartOf (2 ^ 20)); ((c q.1).johnson ∧ (c (q.2.2.1 * q.1)).johnson ∧ 0 < q.2.1) ∧
    errSample q.2.2.2 (c q.1) ≤ 1 / 2 ^ 140 ∧ errOutside prime q.2.2.2 (c (q.2.2.1 * q.1)) ≤ 1 / 2 ^ 162 := by kern
def Coded (f : Frame) : Prop := f.randomness = 2 ^ 20 ∧ 0 < f.cards * f.rows.sum ∧ ∃ q ∈ codes, (f.n, f.length, f.longer) = (q.1, q.2.1, q.2.2.1) ∧ f.cards * f.rows.sum ≤ q.2.2.2
instance (f) : Decidable (Coded f) := by unfold Coded; infer_instance
theorem Coded.sized {f} (h : Coded f) (a b) : let C : Committed := ⟨f.cards * f.rows.sum, 0, f.length, f.randomness, padStartOf f.randomness, f.n, f.copy.n, a, b⟩; C.Sized ∧ C.Rare := by
  obtain ⟨_, _, _, _, _, _⟩ := f; obtain ⟨⟨⟩, p, ⟨_, _, _, _⟩, m, ⟨⟩, le⟩ := h; obtain ⟨⟨c, d, e⟩, u, v⟩ := codes_ok _ m
  exact ⟨⟨c, d, e, p, Nat.sub_le ..⟩, le_trans (mul_le_mul_left (Nat.cast_le.2 le) _) u, le_trans (mul_le_mul_left (mul_le_mul_right (Nat.cast_le.2 le) _) _) v⟩
variable {x : Inputs} {passes K X} (h : key x passes = .ok K) (e : x.texts = .ok X)
include h e
theorem sized_of (m : Coded X.modelFrame) (g : Coded X.guardFrame) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := by
  simp only [Readable.key, e, bind, Except.bind] at h; repeat (split at h; · cases h)
  cases h; exact Bool.forall_bool.2 ⟨m.sized .., g.sized ..⟩
variable (n : x.symbols = 4294967296) (test : x.terms.test = {})
include n test
theorem sized_ten {S} (U : x.lineup = .ten S ∨ ∃ l P k, x.lineup = .every ⟨S, l⟩ P k) (c : let _ : Readable.Model := { tenAt S x.rowLength with symbols := 4294967296 }; Coded modelFrame ∧ Coded guardFrame) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := by
  have := sized_of h e; obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; cases n; cases test
  obtain ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ := U <;> cases e <;> exact this c.1 c.2
variable (v : x.terms.vocabulary = 262144)
include v
theorem sized_float {Z b d k} (U : x.lineup = .exact Z b d k ∨ ∃ P, x.lineup = .far Z b d k P) (c : let _ : Bfloat := { floatAt Z x.rowLength with symbols := 4294967296 }; Coded Bfloat.stackFrame ∧ Coded guardFrame) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := by
  have := sized_of h e; obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; cases n; cases test; cases v
  obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩ := U <;> cases e <;> exact this c.1 c.2
theorem sized_hybrid {Z S b d k} (U : x.lineup = .hybrid Z S b d k)
    (c : let _ : Mixed := { floatAt Z x.rowLength with symbols := 4294967296, sizes := S }; Coded (Bfloat.stackFrame Mixed.oracles) ∧ Coded guardFrame) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := by
  have := sized_of h e; rw [Inputs.texts, U] at e; obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; cases n; cases test; cases v; cases e; exact this c.1 c.2
omit h e n test v
/-- The safeguard's frame beside a class. -/
theorem class_guard (C : Menu.Class) (c : C.cards = 8 ∧ C.host.layers = 48 ∧ C.terms.test = {}) : let _ := C.outline Menu.allChannels; Coded guardFrame := by
  have k (O : Outline) (a : O.cards = 8) (b : O.layers = 48) (t : O.terms.test = {}) (u : O.channels = Menu.allChannels) (w : O.embeddingLines = cutLines (2 ^ 18) 8 11) : Coded guardFrame := by
    obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := O; cases a; cases b; cases t; cases u; cases w
    exact (by kern : Coded (@guardFrame ⟨stock 0, 8, 0, 0, 48, Menu.allChannels, cutLines (2 ^ 18) 8 11, [], []⟩))
  exact k _ c.1 c.2.1 c.2.2 rfl (congrArg (cutLines _ · 11) c.1)
end Consts
