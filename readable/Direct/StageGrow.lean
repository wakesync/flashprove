-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function gets further tables. -/
import Direct.HonestStages
import Direct.CopiesClean
namespace Readable.Direct
variable [Setting] {γ : Ghost} {w : All} {x : Stage.V} {N : Set ℕ} {a : Spot'} {g : Aside}
abbrev Ghost.grow (γ : Ghost) (N : Set ℕ) : Ghost := { γ with base := γ.base ∪ N }
abbrev Aside.grow (g : Aside) (N : Set ℕ) : Aside := { g with base := g.base ∪ N }
theorem Lacks.union {B i} (h : B ∌ i) (n : i ∉ N) : (B ∪ N) ∌ i := (·.elim h n)
theorem Housed.any [Unclassed] {a b l B n B' n'} (h : Housed a b l B n) : Housed a b l B' n' := by
  obtain ⟨rfl, rfl, rfl⟩ := h.none Unclassed.out; exact .nil
theorem Ghost.Fine.grow [Unclassed] (h : γ.Fine w) (n : N ≼ w.2.s.count) : (γ.grow N).Fine w := { h with
  plain := h.plain.any
  base i m := m.elim (h.base i) (n i)
  onU := by have := h.onU; revert this; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }] }
theorem Between.grow (h : Between γ w) (n : (∀ Y ∈ w.1.syndromes, Y.id ∉ N) ∧ ∀ y ∈ w.1.copies, y.whole.id ∉ N) : Between (γ.grow N) w := { h with
  syndromes Y m := let ⟨a, b, c, d⟩ := h.syndromes Y m; ⟨a, b, c.union (n.1 Y m), d⟩
  rows i y m := (h.rows i y m).imp_left .inl
  copies y m := let ⟨a, b, c, d, e⟩ := h.copies y m; ⟨a, b, c, d.union (n.2 y m), e⟩ }
/-- All numbers from k on are new. -/
theorem Between.old (h : Between γ w) (n : ∀ i ∈ N, w.2.s.count ≤ i) : (∀ Y ∈ w.1.syndromes, Y.id ∉ N) ∧ ∀ y ∈ w.1.copies, y.whole.id ∉ N :=
  ⟨fun Y m u => (h.syndromes Y m).2.2.2.1.not_ge (n _ u), fun y m u => (h.copies y m).2.2.2.2.1.not_ge (n _ u)⟩
theorem opens_grow : x.Opens γ ⊆ x.Opens (γ.grow N) := fun _ => .imp_left .inl
theorem Spot'.Steady.grow [Unclassed] (h : a.Steady g) (n : N ≼ a.s.count) : a.Steady (g.grow N) := { h with
  plain := h.plain.imp_left (·.any)
  base i m := m.elim (h.base i) (n i)
  onU := by have := h.onU; revert this; cases a.w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }] }
theorem Spot'.Idle.grow (h : a.Idle g) (n : (∀ Y ∈ a.w.1.syndromes, Y.id ∉ N) ∧ ∀ y ∈ a.w.1.copies, y.whole.id ∉ N) : a.Idle (g.grow N) := { h with
  syndromes Y m := (h.syndromes Y m).imp_right (.imp_left (·.union (n.1 Y m)))
  rows i y m := (h.rows i y m).imp_left .inl
  copies y m := { h.copies y m with rider := (h.copies y m).rider.union (n.2 y m) } }
/-- A copy is a function of its sources. -/
theorem Spot'.Copied.congr {y h h'} (k : a.Copied g y) (cards : 0 < cardCount) (p : a.L.path h) (p' : a.L.path h')
    (e : ∀ d ∈ y.queried, a.θ h d.table.toTable.id = a.θ h' d.table.toTable.id) : a.θ h y.whole.id = a.θ h' y.whole.id := by
  have O := k.last ▸ k.of; obtain ⟨n, -, cut, rows, -⟩ := O.pieces; obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := O.pos
  have u := (k.right.2.2 h p).1; have v := (k.right.2.2 h' p').1
  have R := (Nat.mul_pos b₃ b₄).trans_le (le_roundUp b₅ : _ ≤ Table.rows.V y.whole)
  rw [show y.pieces.slab.shape cardCount = [cardCount - 1, y.whole.J1 - 1, y.whole.A - 1, Table.rows.V y.whole - 1, 31] by
    rw [← rows]; generalize hr : Table.rows.V y.pieces = R; simp only [Slab.shape, Table.V.slab, hr]; rw [cut], show y.pieces.id = y.whole.id by rw [cut]] at u v
  rw [← u, ← v]; refine KL.clip_congr fun l m => ?_
  rcases m with _ | @⟨c, _, _, _, u0, _ | @⟨j, _, _, _, u1, _ | @⟨i, _, _, _, u2, _ | @⟨r, _, _, _, u3, _ | @⟨l, _, _, _, u4, _ | _⟩⟩⟩⟩⟩
  simpa only [Slab.entry, Table.V.slab, mul_zero, zero_add] using O.every (j1 := j) (a := i) (P := fun j i => y.whole.slab.entry (a.θ h) c j i 0 r l =
    y.whole.slab.entry (a.θ h') c j i 0 r l) (fun d m _ x _ y _ z => by
      have is h := k.is h d m _ x _ y _ z c (show c < cardCount by omega) r (show r < Table.rows.V _ from u3.trans_lt (Nat.sub_lt R one_pos)) l (by omega)
      dsimp only at is ⊢; rw [is, is]; simp only [Copy.V.source', Slab.entry, show a.θ h d.table.slab.id = a.θ h' d.table.slab.id from e d m]) (by omega) (by omega)
variable (n : x.Y.id ∉ N)
include n
theorem Within.grow (h : Within x γ w) : Within x (γ.grow N) w := { h with
  Y := let ⟨a, b, c, d, e⟩ := h.Y; ⟨a, b, c, d.union n, e⟩ }
theorem Begun.grow (h : Begun x γ w) : Begun x (γ.grow N) w := { h with toWithin := h.toWithin.grow n }
theorem Spot'.Within.grow (h : a.Within g x) : a.Within (g.grow N) x := { h with Y := let ⟨a, b, c, d⟩ := h.Y; ⟨a, b, c.union n, d⟩ }
theorem Spot'.Begun.grow (h : a.Begun g x) : a.Begun (g.grow N) x := { h with toWithin := h.toWithin.grow n }
end Readable.Direct
