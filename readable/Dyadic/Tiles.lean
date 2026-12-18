-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public arrays of attention in bf16. -/
import Dyadic.Norm
import Dyadic.Seating
import Direct.AttentionTiles
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (Axis.tile Axis.keyspan Axis.key)
variable [M : Bfloat]
@[reducible] def reached : Reach := batch.reach
attribute [local instance] reached
/-- The public tensors are those of a small world with the layout Y. -/
def Public (Y : Starts) (W : Spec.World) : Prop :=
  ∃ V, Spec.Based (Bf16.bodyData batch) V ∧ Lays batch Y V ∧ ∀ n : Nm, n.kind = .data → W n = V n
variable [S : Short] [T : Spanned] {Y : Starts} {W : Spec.World} {e : Env}
theorem tiled_batch : batch.tiled := T.broad.tiled
theorem tile_get {j} (h : j ≤ (Axis.tile batch).top) : (Model.triangle M.spans)[j]? = some (tileRow j, tileColumn j) :=
  triangle_get (B := batch) tiled_batch T.longest h
instance : Stands Axis.key [Model.key] 5 := ⟨rfl, rfl⟩
instance : Stands (Axis.tile batch) [tile] 19 := ⟨rfl, (mul_one _).trans (tile_size tiled_batch T.longest)⟩
instance : Stands (Axis.keyspan batch) [keySpan] 4 := ⟨rfl, (mul_one _).trans (key_count tiled_batch).symm⟩
abbrev tileDict : Dict := [(batch.card, [card]), (batch.slot, [slot]), (Axis.tile batch, [tile]), (Spec.pos, [Model.pos]),
    (Axis.key, [Model.key])]
/-- A coordinate of a token's head. -/
abbrev channelDict (v : Var) (A : Axes) : Dict := (v, A) :: (Bf16.pair, pairs) :: (Bf16.side, [side]) :: tokDict
theorem Public.byPosition (h : Public Y W) (o : Ok e) {f : Var → Spec.Ex} {g : ℕ → ℤ}
    (k : ∀ v, v = batch.span ∨ v = batch.own → ∀ j, (f v).val W (update e v j) = g j) :
    (Spec.byPosition batch batch.own f).val W e = g (e batch.span - batch.first Y (e batch.card) (e batch.slot) (e batch.span))
      := by
  obtain ⟨V, -, l, s⟩ := h
  unfold Spec.byPosition; split_ifs with p; swap
  · rw [← update_eq_self batch.span e, k _ (.inl rfl)]; simp [Batch.first, show ¬M.packed from p]
  have : e batch.span ≤ M.spans - 1 := o _
  rw [Ex.val_sum, Finset.sum_congr rfl fun j m => by
    rw [Ex.val_mul, k _ (.inr rfl), Ex.val_congr (W := V) _ _ fun n u => s n (by simp [Batch.reads] at u; simp [u]),
      (Batch.val_reads T.broad p l.based (o.update (Nat.lt_succ_iff.1 (Finset.mem_range.1 m))) rfl (by simp [T.longest])).2]]
  simp [T.longest, Batch.span, Batch.card, Batch.slot, Batch.own, update_of_ne] at this ⊢; omega
variable [Setting] [Booked] {x : Both} {y : Atom.V} {a b : Tensor.V}
structure Bfloat.Tiles.V.Is (C : Tiles.V) (x : Both) : Prop where
  spans : Dy.Is x [(Axis.tile batch, [tile]), (batch.span, [span]), (Axis.keyspan batch, [keySpan])] C.spans ((Spec.triangle
    batch).val x.W)
  row : Dy.Is x [(Axis.tile batch, [tile]), (batch.span, [span])] C.row ((inRow batch).val x.W)
  unseen : Dy.Is x tileDict C.unseen ((later batch).val x.W)
  rotation : C.rotation.axes = [trig, side, other] ∧ Dy.Is x [(Bf16.trig, [trig]), (Bf16.side, [side]), (Bf16.other,
    [other])] C.rotation
    ((datum "rotation" [Bf16.trig, Bf16.side, Bf16.other]).val x.W)
theorem Does.laterKeys : Does (laterKeys.V tile M.spans) fun a l => l = [] ∧ ∀ θ, Has a θ fun η =>
    let q := (Model.triangle M.spans).getD (η tile) 0; if q.1 = q.2 ∧ η Model.pos < η Model.key then 1 else 0 := by
  unfold laterKeys.V
  refine .made (makes_numbers Names.bare (by simp [tile, axis]) (List.forall_mem_map.2 fun _ _ =>
    by dsimp only; split <;> simp)) fun a h => .made (makes_marking Names.bare) fun b h' =>
    .pure ⟨rfl, fun θ => ⟨((h.2 θ).mul (h'.2 θ)).1, fun η r => ?_⟩⟩
  have t : η tile < (Model.triangle M.spans).length := r tile ((half_mono S.spans).trans_eq (length_triangle _).symm)
  have k : η Model.key < 32 := r _ (by decide)
  rw [((h.2 θ).mul (h'.2 θ)).2 η r]
  simp [index, t, show Model.key.size = 32 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k, ite_and]
  split_ifs <;> rfl
section
variable (d : Spec.Based (tileData batch) x.W)
include d
theorem is_both (h : Shows y ([tile] ++ [span, keySpan]) fun η => if index [span, keySpan] η =
      ((Model.triangle M.spans).map fun q => q.1 * M.spans + q.2).getD (index [tile] η) 0 then 1 else 0) :
    Is x [(Axis.tile batch, [tile]), (batch.span, [span]), (Axis.keyspan batch, [keySpan])] y ((Spec.triangle batch).val x.W) :=
      .shows h fun η e m => by
  have t := tile_from tiled_batch (m.ok _)
  have k : e (Axis.keyspan batch) < M.spans := (Nat.lt_succ_of_le (m.ok _)).trans_eq (key_count tiled_batch)
  simp only [val_triangle d m.ok tiled_batch, index, m.one (Axis.tile batch) tile, m.one batch.span span,
    m.one (Axis.keyspan batch) keySpan, List.getD,
    List.getElem?_map, volume_cons, volume_nil, one_mul, add_zero, tile_get (m.ok _), Option.map, Option.getD, mul_one,
      show keySpan.size = M.spans from rfl]
  push_cast; congr 1; refine propext ⟨fun u => ?_, fun u => by rw [u.1, u.2, mul_comm]⟩
  have p := S.spans; have a := congrArg (· / M.spans) u; have b := congrArg (· % M.spans) u
  simp only [mul_comm _ M.spans, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, k, t.2.2.2.2] at a b
  exact ⟨a, b⟩
theorem is_ofRow (h : Shows y ([tile] ++ [span]) fun η => if index [span] η = ((Model.triangle M.spans).map (·.1)).getD (index
    [tile] η) 0 then 1 else 0) :
    Is x [(Axis.tile batch, [tile]), (batch.span, [span])] y ((inRow batch).val x.W) := .shows h fun η e m => by
  simp [val_inRow d m.ok, m.one (Axis.tile batch) tile, m.one batch.span span, tile_get (m.ok _), -Nemotron.Axis.tile_top]
theorem is_unseen {ψ} (l : Lays batch Y x.W) (h : Has a x.θ fun η => let q := (Model.triangle M.spans).getD (η tile) 0
      if q.1 = q.2 ∧ η Model.pos < η Model.key then 1 else 0)
    (s : Shows y [tile, span, keySpan] ψ) (s' : Is x [(Axis.tile batch, [tile]), (batch.span, [span]), (Axis.keyspan batch,
      [keySpan])] y ((Spec.triangle batch).val x.W))
    (f : Has b x.θ (sumOn [span, keySpan] fun η => ψ η * if η keySpan < firstSpan Y η then 1 else 0)) :
    Is x tileDict (a + b) ((later batch).val x.W) := ⟨(h.add f).1, fun η e m => by
  have t := tile_from tiled_batch (m.ok (Axis.tile batch))
  have := Batch.first_le (B := batch) (L := Y) (a := e batch.card) (s := e batch.slot) (j := tileRow (e (Axis.tile batch)))
  have u := Match.sumOn (E := [(batch.span, [span]), (Axis.keyspan batch, [keySpan])]) (f := fun η =>
    ψ η * if η keySpan < firstSpan Y η then 1 else 0)
    (g := fun e => if e batch.span = tileRow (e (Axis.tile batch)) ∧ e (Axis.keyspan batch) = tileColumn (e (Axis.tile batch))
      then
      if e (Axis.keyspan batch) < batch.first Y (e batch.card) (e batch.slot) (e batch.span) then 1 else 0 else 0) (Dict.valid
        _) (fun η e m => by
      rw [← (s.2 x.θ).2 η m.range, s'.2 η e (m.mono (by amid)), val_triangle d m.ok tiled_batch, firstSpan, m.one batch.span span,
        m.one (Axis.keyspan batch) keySpan, m.one batch.card card, m.one batch.slot slot]; split_ifs <;> simp) m
  rw [(h.add f).2 η m.range, val_hidden tiled_batch l m.ok d]
  simp only [m.one (Axis.tile batch) tile, m.one Spec.pos Model.pos, m.one Axis.key Model.key, List.getD, tile_get (m.ok _),
    Option.getD]
  refine (congrArg _ u).trans ?_
  have p := S.spans
  rw [Int.cast_ite]
  simp [summed, Batch.span, Batch.card, Batch.slot, ite_and, Nat.sub_add_cancel p, show tileRow (e (Axis.tile batch)) < M.spans
    from t.1,
    show tileColumn (e (Axis.tile batch)) < M.spans from t.2.2.2.2] at this ⊢
  split_ifs <;> first | omega | simp⟩
end
theorem Does.tiles {Q} (P : Placing Y Q) : Does (tiles.V Q) fun C l => l = [] ∧ ∀ x, Public Y x.W → C.Is x := by
  unfold tiles.V
  refine .assoc <| .made (makes_mapOf Names.bare (by simp [tile, axis])) fun y h => .pure_bind <|
    .made (makes_mapOf Names.bare (by simp [tile, axis])) fun _ g =>
    Does.laterKeys.bind fun _ _ ⟨e, k⟩ => .made (P.foreign h fun _ => by unfold Bit; split <;> simp) fun _ f =>
    .made (makes_numbers Names.bare (by simp) (by decide)) fun _ r =>
    .pure ⟨by simp [e], fun x ⟨V, d, l, s⟩ => ?_⟩
  have t : Spec.Based (tileData batch) (Both.mk x.θ V false ⊤).W := d.mono (List.subset_append_left ..)
  have c {D a} {z : Spec.Ex} (h : Is ⟨x.θ, V, false, ⊤⟩ D a (z.val V)) (u : ∀ n ∈ z.names, n.kind = .data) : Is x D a (z.val x.W) :=
    Is.congr (x := x) h fun _ e _ => (z.val_congr e fun n m => s n (u n m)).symm
  refine ⟨c (is_both t h) (by simp [Spec.triangle]), c (is_ofRow t g) (by simp [inRow, datum]),
    c (is_unseen t l (k _) h (is_both t h) (f _)) ?_, r.1, c (.shows r fun η e m => ?_) (by simp [datum])⟩
  · unfold later; split <;> simp [foreign, datum, Spec.triangle, Batch.reads]
  · rw [d.datum m.ok (List.mem_append_right _ (.head _))]
    simp only [index, m.one Bf16.trig trig, m.one Bf16.side side, m.one Bf16.other other, volume_nil, volume_cons, one_mul,
      add_assoc]; rfl
end Readable.Direct.Dy
