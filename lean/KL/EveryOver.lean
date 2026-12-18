-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryOver.lean: sums over the pieces at a row. -/
import KL.EveryPair
namespace KL.Every
open Finset Function Spec Ints
open Nemotron hiding cell
open Llama (pA cA)
variable {Z : Site} {W : World} {e : Env} {a s t : ℕ} {pieces : List Piece} {q : Piece} {K : ℕ} {x : Ex}
/-- The place of the row in entry u of the piece. -/
def Site.enter (Z : Site) (q : Piece) (e : Env) (u : ℕ) : Env := update (update e q.entry u) Z.row (e Z.B.span % Z.spans)
namespace Site
theorem place (ok : Z.ok) (he : Here Z.B a s t e) : e pos < 32 ∧ 32 * e Z.B.span + e pos = t ∧ e Z.B.span / Z.spans = t / (32 * Z.spans) ∧ t / (32 * Z.spans) < Z.chunks ∧ e Z.B.span < Z.B.spans := by
  obtain ⟨-, -, -, p, -, d, l, -⟩ := ok
  have : _ ≤ Z.B.spans - 1 := he.ok Z.B.span; have : _ ≤ 31 := he.ok pos; have r : 32 * _ + _ = t := he.row
  have u : e Z.B.span / Z.spans = t / (32 * Z.spans) := by rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  exact ⟨by omega, r, u, u ▸ Nat.div_lt_div_of_lt_of_dvd d (by omega), by omega⟩
theorem enter_here (ok : Z.ok) (he : Here Z.B a s t e) {u} (hu : u < q.count) : Here Z.B a s t (Z.enter q e u) :=
  (he.update _ (by simp; omega)).update _ (by have := Nat.mod_lt (e Z.B.span) ok.2.2.2.1; simp; omega)
theorem enter_row (ok : Z.ok) (he : Here Z.B a s t e) {u} (hc : (q.chunks u).1 = t / (32 * Z.spans)) : Device.rowAt Z q (Z.enter q e u) = t := by
  have p := place ok he; simp [Device.rowAt, enter, hc, ← p.2.2.1, Nat.div_add_mod, p.2.1]
variable (C : Z.Cover K pieces) (hW : Based (Z.data pieces) W) (he : Here Z.B a s t e)
include C hW he
theorem val_toRows (m : q ∈ pieces) {u} (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) : (Device.toRows Z q x).val W (Z.enter q e u) = x.val W (Z.enter q e u) := by
  have p := place C.ok he
  rw [Device.toRows, (reads C hW m).toRows C m (enter_here C.ok he hu).ok, show Z.spans * _ + _ = Z.enter q e u Z.B.span by simp [enter, hc, ← p.2.2.1, Nat.div_add_mod], update_eq_self]
theorem val_fromRows (m : q ∈ pieces) : (Device.fromRows Z q x).val W e = ∑ u ∈ range q.count, if (q.chunks u).1 = t / (32 * Z.spans) then x.val W (Z.enter q e u) else 0 := by
  rw [Device.fromRows, (reads C hW m).fromRows C m he.ok, (place C.ok he).2.2.1]; rfl
/-- The row's entries are the segments that it reads. -/
theorem val_over {f : ℕ → Piece → Ex} {F : ℕ → ℤ} (h : ∀ p ∈ pieces.zipIdx, ∀ u < p.1.count, (p.1.chunks u).1 = t / (32 * Z.spans) → (f p.2 p.1).val W (Z.enter p.1 e u) = F (p.1.chunks u).2) :
    (Device.gathered Z pieces f).val W e = if Z.skip ≤ t / (32 * Z.spans) ∧ t / (32 * Z.spans) < Z.stop then ∑ j ∈ range (t / (32 * Z.spans) % K + 1), F (K * (t / (32 * Z.spans) / K) + j) else 0 := by
  rw [← C.sum _ (place C.ok he).2.2.2.1 F, Device.gathered, Ex.val_total, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 pieces, List.map_map]
  exact congrArg _ (List.map_congr_left fun p m => (val_fromRows C hW he (List.fst_mem_of_mem_zipIdx m)).trans (sum_congr rfl fun u y => if_ctx_congr Iff.rfl (h p m u (mem_range.1 y)) fun _ => rfl))
end Site
namespace Device
variable {D : Device}
theorem data_rest (hW : Based (D.data Z pieces) W) : Based (Z.data pieces) W := hW.mono fun _ => List.mem_append_left _
theorem data_lead (hW : Based (D.data Z pieces) W) (h : Z.skip ≠ 0) : Based (Z.lead.data [.lead]) W := hW.mono fun _ m => List.mem_append_right _ (by simpa [leading, h] using m)
/-- A row lies in the first piece or in others. -/
theorem Covers.seen (C : D.Covers Z pieces) (he : Here Z.B a s t e) : Z.skip ≤ t / (32 * Z.spans) ∧ t / (32 * Z.spans) < Z.stop ↔ ¬t < 32 * Z.spans * Z.skip := by
  have := C.cover.ok.2.2.2.1
  rw [Site.stop, C.skip.1, Nat.le_div_iff_mul_le (by omega), not_lt, mul_comm Z.skip]; exact and_iff_left (Site.place C.cover.ok he).2.2.2.1
theorem val_plus (C : D.Covers Z pieces) (hW : Based (D.data Z pieces) W) (he : Here Z.B a s t e) {k f} : (D.plus Z pieces x k f).val W e =
    x.val W e + if t < 32 * Z.spans * Z.skip then 2 ^ k * (f D.plain Z.lead pieces.length .lead).val W (Z.lead.enter .lead e 0) else 0 := by
  unfold plus; split; · simp [*]
  rename_i h; have := (C.lead h).ok.2.2.2.1
  rw [Ex.val_add, Ex.val_mul, Site.val_fromRows (C.lead h) (data_lead hW h) he (.head _)]
  simp only [Piece.lead, sum_range_one, Piece.chunks, if_true, add_zero, val_pow2, eq_comm (a := 0), Nat.div_eq_zero_iff, show ¬32 * Z.lead.spans = 0 by omega, false_or, mul_ite, mul_zero, mul_assoc]; rfl
end Device
end KL.Every
