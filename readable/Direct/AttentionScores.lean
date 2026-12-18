-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public arrays on positions and tiles, rotated sums and the table of scores. -/
import Direct.AttentionParts
import Direct.Seating
import Direct.Fit
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec KL.Ten Model Function
open Nemotron (tok each earlier row Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA atStart pastStart)
variable [Setting] [Booked] [M : Model] {x : Both} {D : Dict} {η : Place} {e : Env} {Y : Starts} {a b : Tensor.V} {y : Atom.V} {i : ℕ}
instance : Name Model.key "key" := ⟨rfl, rfl, rfl⟩
instance : Name other "other" := ⟨rfl, rfl, rfl⟩
instance : Stands Axis.key [Model.key] 5 := ⟨rfl, rfl⟩
instance : Stands oA [other] 99 := ⟨rfl, rfl⟩
theorem pos_ne : Model.pos ≠ span := fun k => Names.disjoint [Model.pos] [span] (by decide +kernel) _ (.head _) (by simp [k])
theorem Match.one (m : Match D η e) (v a) (h : (v, [a]) ∈ D := by simp) : η a = e v := by simpa using (m.get h).symm
theorem map_newName_off {A B C : Axes} (h : ∀ a ∈ C, a ∉ A) : C.map (newName A B) = C := by
  refine (List.map_congr_left fun a m => ?_).trans (List.map_id _)
  rw [newName, List.lookup_eq_none_iff.2 fun q u => by simpa using fun k : a = q.1 => h a m (k ▸ (List.of_mem_zip u).1)]; rfl
section
variable {B : Batch} {C : Common.V} {cos sin : Spec.Ex}
/-- The arrays of a rotation. -/
structure Turns (C : Common.V) (D : Dict) (cos sin : Spec.Ex) (x : Both) : Prop where
  (cos : Is x ((cA, coordinate) :: D) C.cos (cos.val x.W)) (sin : Is x ((cA, coordinate) :: D) C.sin (sin.val x.W))
  swap : Is x [(oA, [other]), (pA, [pair])] C.swap fun e => [0, -1, 1, 0].getD (2 * e pA + e oA) 0
theorem Turns.mono {E} (h : Turns C D cos sin x) (s : D ⊆ E) : Turns C E cos sin x :=
  ⟨h.cos.mono (List.cons_subset_cons _ s), h.sin.mono (List.cons_subset_cons _ s), h.swap⟩
theorem makes_swapping : Makes swapping.V fun y => ∀ x, Is x [(oA, [other]), (pA, [pair])] y fun e => [0, -1, 1, 0].getD (2 * e pA + e oA) 0 :=
  (makes_numbers Names.bare (by simp)).mono fun _ h x => .shows h fun η e m => by
    simp only [index, m.one oA other, m.one pA pair, volume_nil, one_mul]; rfl
def spun (B : Batch) (cos sin : Spec.Ex) (i : ℕ) (key : String) (H : List Var) : Spec.Ex := let y p := Ints.held i key (tok B H ++ [p, .on [cA]])
  cos * y (.on [pA]) + sin * (Ints.is pA 1 * y (.num 0) - Ints.is pA 0 * y (.num 1))
theorem Turns.rotated {key H g} (c : Turns C D cos sin x) (h : Named x (cellName i key) (g ++ [[pair], coordinate]) a) (s : Spells D (tok B H) g)
    (V : Dict.Valid ((oA, [other]) :: (pA, [pair]) :: (cA, coordinate) :: D)) (n : ∀ v ∈ H, v.name ≠ 99) :
    Is x ((pA, [pair]) :: (cA, coordinate) :: D) (Common.rotated.V C a) ((spun B cos sin i key H).val x.W) := by
  have sp v : Spells ((v, [pair]) :: (cA, coordinate) :: D) (tok B H ++ [.on [v], .on [cA]]) (g ++ [[pair], coordinate]) :=
    (s.mono (by inside)).append (.one (by simp) (.one (by simp) .nil))
  have far := (List.nodup_cons.1 V.tail.nodup).1
  have r := (h.is (sp oA)).rename (A := [pair]) (B := [other]) (E := (oA, [other]) :: (pA, [pair]) :: (cA, coordinate) :: D) Names.bare Names.bare (by simp; rfl)
    (List.forall_mem_cons.2 ⟨by simp [newName], fun q m => by
      rw [map_newName_off fun a k z => far (List.mem_flatMap.2 ⟨q, m, (List.mem_singleton.1 z : a = pair) ▸ k⟩)]; exact .tail _ (.tail _ m)⟩)
  have w := List.subset_cons_self (pA, [pair]) ((cA, coordinate) :: D)
  refine (((c.cos.mono w).mul (h.is (sp pA))).add ((c.sin.mono w).mul (((c.swap.mono (by inside)).mul r).sum oA V))).congr fun η e m => ?_
  have k j : H.map (update e oA j) = H.map e := List.map_congr_left fun v z => Nemotron.update_other (n v z)
  have : e pA = 0 ∨ e pA = 1 := by have : e pA ≤ 1 := m.ok _; omega
  rcases this with z | z <;> simp [spun, Finset.sum_range_succ, z, k, row, Batch.card, Batch.slot, Batch.span, Spec.pos]
theorem is_headSums {stream : Stream.V} {key vs g gs} (f : Named x (cellName (i - 1) "stream/features") (gs ++ [Model.features M.settings.code]) stream.features)
    (u : Spells D B.token gs) (s : Spells D (each vs) g) :
    let K := M.settings.code; Named x ⟨.weight, i, key⟩ (g ++ [(Model.features K).take 1, (Model.features K).drop 1]) a →
    Dict.Valid ((K.axis, (Model.features K).take 1) :: (K.column, (Model.features K).drop 1) :: D) →
    Is x D (headSums.V stream a) ((sumsOf M.settings B i key vs).val x.W) := fun w V => by
  rw [← List.take_append_drop 1 (Model.features _)] at f
  refine (Is.sums [_, _] ((f.is ((u.mono fun _ k => .tail _ (.tail _ k)).append (.two (.head _) (.tail _ (.head _)) .nil))).mul
    (w.is ((s.mono fun _ k => .tail _ (.tail _ k)).append (.one (.head _) (.one (.tail _ (.head _)) .nil))))) V (.of_eq (by
      rw [Dict.axes]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_append_drop]))).congr fun η e m => ?_
  simp [sumsOf, Ten.onFeatures, featured, summed, each, World.weights]
theorem Does.laterKeys {name n} (p : 0 < n) : let tile := axis name (Model.triangle n).length
    Does (laterKeys.V tile n) fun a l => l = [] ∧ ∀ θ, Has a θ fun η => let q := (Model.triangle n).getD (η tile) 0
      if q.1 = q.2 ∧ η Model.pos < η Model.key then 1 else 0 := by
  intro tile
  unfold laterKeys.V
  refine .made (makes_numbers Names.bare (by simp [tile, axis])) fun a h => .made (makes_marking Names.bare) fun b h' =>
    .pure ⟨rfl, fun θ => ⟨((h.2 θ).mul (h'.2 θ)).1, fun η r => ?_⟩⟩
  have t : η tile < (Model.triangle n).length := r tile ((half_mono p).trans_eq (length_triangle n).symm)
  have k : η Model.key < 32 := r _ (by decide)
  rw [((h.2 θ).mul (h'.2 θ)).2 η r]
  simp [index, t, show Model.key.size = 32 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k, ite_and]
  split_ifs <;> rfl
def HeadsBookedOn (hs : Axes) (name : String) (i : ℕ) : Prop := let K := [hs, [pair], coordinate]
  let X := [(Model.features M.settings.code).take 1, (Model.features M.settings.code).drop 1]
  ∀ q ∈ [("q", [Model.query] :: K ++ X), ("k", K ++ X), ("v", K ++ X), ("first_k", K), ("first_v", K)],
    Booked.has s!"{name}/{q.1}" ⟨.weight, i, q.1⟩ q.2
theorem Does.headWeights {name hs} (h : HeadsBookedOn hs name i) : let K := [hs, [pair], coordinate]
    let X := [(Model.features M.settings.code).take 1, (Model.features M.settings.code).drop 1]
    Does (headWeights.V name) fun w l => Clamps l [] ∧ ∃ a b c d e : Atom.V, w = [a, b, c, d, e] ∧ Tells (fun _ => True) l [] (fun _ => True) [] fun x =>
      Named x ⟨.weight, i, "q"⟩ ([Model.query] :: K ++ X) a ∧ Named x ⟨.weight, i, "k"⟩ (K ++ X) b ∧ Named x ⟨.weight, i, "v"⟩ (K ++ X) c ∧
        Named x ⟨.weight, i, "first_k"⟩ K d ∧ Named x ⟨.weight, i, "first_v"⟩ K e := by
  simp only [HeadsBookedOn, List.forall_mem_cons] at h
  refine (Does.mapM fun _ _ => .weight).mono ?_
  rintro _ _ ⟨_, rfl, rfl, _ | ⟨⟨a, a'⟩, _ | ⟨⟨b, b'⟩, _ | ⟨⟨c, c'⟩, _ | ⟨⟨d, d'⟩, _ | ⟨⟨e, e'⟩, ⟨⟩⟩⟩⟩⟩⟩⟩
  simp only [List.flatMap_cons, List.flatMap_nil, a, b, c, d, e]
  exact ⟨rfl, _, _, _, _, _, rfl, .weight a'.2.1 (a'.1 ▸ h.1) (.weight b'.2.1 (b'.1 ▸ h.2.1) (.weight c'.2.1 (c'.1 ▸ h.2.2.1)
    (.weight d'.2.1 (d'.1 ▸ h.2.2.2.1) (.weight e'.2.1 (e'.1 ▸ h.2.2.2.2.1) (.nil fun x k => ⟨k.1.1.1.1.2, k.1.1.1.2, k.1.1.2, k.1.2, k.2⟩)))))⟩
end
variable [S : Suits]
abbrev keyDict (B : Batch) [Seats B] := keyOn heads (Seats.dict B)
abbrev queryDict (B : Batch) [Seats B] := queryOn heads (Seats.dict B)
abbrev headDict (B : Batch) [Seats B] := headOn heads (Seats.dict B)
abbrev keyGroups (B : Batch) [Seats B] := Seats.groups B ++ [heads, [pair], coordinate]
theorem headSeats : HeadSeats batch (Seats.dict batch) (Seats.groups batch) heads :=
  ⟨Dict.valid _, Seats.spells, Seats.axes.append_right _, by simp [allHeads, S.turned], Seats.bare_with batch _⟩
@[reducible] def reached : Reach := batch.reach
attribute [local instance] reached
theorem tiled_batch : batch.tiled := S.broad.tiled
theorem tile_get {j} (h : j ≤ (Axis.tile batch).top) : (Model.triangle M.spans)[j]? = some (tileRow j, tileColumn j) :=
  triangle_get (B := batch) tiled_batch S.longest h
abbrev tileAxis := axis "tile" (Model.triangle M.spans).length
abbrev keySpan := axis "keyspan" M.spans
instance : Stands (Axis.tile batch) [tileAxis] 19 := ⟨rfl, (mul_one _).trans (tile_size tiled_batch S.longest)⟩
instance : Stands (Axis.keyspan batch) [keySpan] 4 := ⟨rfl, (mul_one _).trans (key_count tiled_batch).symm⟩
theorem seats_eq : Seats.dict batch = [(batch.slot, [slot]), (batch.card, [card]), (batch.span, [span]), (Spec.pos, [Model.pos])] := rfl
abbrev tileDict : Dict := [(batch.card, [card]), (batch.slot, [slot]), (Axis.tile batch, [tileAxis]), (Spec.pos, [Model.pos]),
  (gA, [Model.query]), (hA, heads), (Axis.key, [Model.key])]
abbrev tileGroups : List Axes := [[card], [slot], [tileAxis], [Model.pos], [Model.query], heads, [Model.key]]
theorem spells_tile : Spells tileDict (tiled batch [gA, hA]) tileGroups := by
  repeat first | exact .nil | refine .one (by simp) ?_
theorem index_seat (m : Match (Seats.dict batch) η e) : index position (seat Y η) = row batch e - batch.start Y (e batch.card) (e batch.slot) (row batch e) ∧
    index position (seat Y η) < 32 * M.spans := by
  have p : e Spec.pos ≤ 31 := m.ok _
  have q : e batch.span ≤ M.spans - 1 := m.ok _
  have := Batch.first_le (B := batch) (L := Y) (a := e batch.card) (s := e batch.slot) (j := e batch.span); have := S.spans
  rw [seats_eq] at m
  simp only [position_eq, index, seat, firstSpan, show slotBatch = batch from rfl, update_self, update_of_ne pos_ne, m.one batch.slot slot, m.one batch.card card,
    m.one batch.span span, m.one Spec.pos Model.pos, row, Batch.start, volume_cons, volume_nil,
    show (32 * e batch.span + e Spec.pos) / 32 = e batch.span by omega, show Model.pos.size = 32 from rfl]
  omega
theorem is_start (h : Has a x.θ ((fun η => if decide (index position η = 0) then 1 else 0) ∘ seat Y)) (l : Lays batch Y x.W) :
    Is x (Seats.dict batch) a ((atStart batch).val x.W) := ⟨h.1, fun η e m => by
  rw [h.2 η m.range, atStart, val_byPosition S.broad l m.ok (.inr rfl) (g := fun r => if r = 0 then 1 else 0), ← (index_seat m).1]
  · simp
  · rintro v (rfl | rfl) k <;> simp [Batch.span, Batch.listed, Spec.pos]⟩
theorem is_past (h : Has a x.θ ((fun η => if decide (index position η ≠ 0) then 1 else 0) ∘ seat Y)) (l : Lays batch Y x.W) :
    Is x (Seats.dict batch) a ((pastStart batch).val x.W) := ⟨h.1, fun η e m => by
  rw [h.2 η m.range, pastStart, val_byPosition S.broad l m.ok (.inr rfl) (g := fun r => 1 - if r = 0 then 1 else 0), ← (index_seat m).1]
  · by_cases k : index position (seat Y η) = 0 <;> simp [k]
  · rintro v (rfl | rfl) k <;> simp [Batch.span, Batch.listed, Spec.pos]⟩
theorem positions_eq : positions = 32 * M.spans := by rw [positions, position_eq]; exact mul_comm M.spans 32
theorem is_angle {key Z} {v : Array ℤ} (h : Has a x.θ ((fun η => ((v.take (64 * positions)).toList.getD (index (position ++ coordinate) η) 0 : ℤ)) ∘ seat Y))
    (l : Lays batch Y x.W) (d : Spec.Based Z x.W) (k : Ten.listed 0 key [32 * batch.longest - 1, 63] v ∈ Z) :
    Is x ((cA, coordinate) :: Seats.dict batch) a ((angle batch key).val x.W) := ⟨h.1, fun η e m => by
  obtain ⟨p, q⟩ := index_seat (Y := Y) (m.mono (List.subset_cons_self ..)); have c : e cA ≤ 63 := m.ok _
  have u : index coordinate (seat Y η) = e cA := (index_congr fun a n => update_of_ne
    (fun k => Names.disjoint coordinate [span] (by decide +kernel) a n (by simp [k])) ..).trans (m.get (.head _)).symm
  rw [h.2 η m.range, angle, val_byPosition S.broad l m.ok (.inl rfl) (g := fun r => x.W ⟨.data, 0, key⟩ [r, e cA]), ← p]
  · have := d.data _ k [index position (seat Y η), e cA] (.cons (by rw [S.longest]; omega) (.cons c .nil))
    simp only [Ten.listed] at this
    simp only [comp, this, index_append, u, Stands.size (v := cA), positions_eq]
    simp [KL.flat, KL.volume, mul_comm, List.getElem?_take, show 64 * index position (seat Y η) + e cA < 64 * (32 * M.spans) by omega]
  · rintro v (rfl | rfl) k <;> simp [Ten.given, Batch.span, Batch.own, cA, Spec.pos, Spec.Ix.val_on]⟩
/-- The public arrays on positions. -/
structure Angles (C : Common.V) (x : Both) : Prop where
  (first : Is x (Seats.dict batch) C.first ((atStart batch).val x.W)) (notFirst : Is x (Seats.dict batch) C.notFirst ((pastStart batch).val x.W))
  turns : Turns C (Seats.dict batch) (angle batch "cos") (angle batch "sin") x
theorem is_asKey {key} (h : Named x (cellName i key) (keyGroups batch) a) :
    Is x [(batch.card, [card]), (batch.slot, [slot]), (Axis.keyspan batch, [keySpan]), (Axis.key, [Model.key]), (hA, heads), (pA, [pair]), (cA, coordinate)]
      (Tensor.rename.V a position [keySpan, Model.key]) ((Ints.held i key (earlier batch [hA, pA, cA])).val x.W) := by
  have s : Spells [(batch.card, [card]), (batch.slot, [slot]), (Axis.keyspan batch, [span]), (Axis.key, [Model.pos]), (hA, heads), (pA, [pair]),
      (cA, coordinate)] (earlier batch [hA, pA, cA]) ([card] :: [slot] :: ([span] ++ [Model.pos]) :: [heads, [pair], coordinate]) :=
    .one (by simp) (.one (by simp) (.two (by simp) (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil)))))
  have k {C : Axes} (s : C ⊆ card :: slot :: pair :: (heads ++ coordinate)) : C.map (newName position [keySpan, Model.key]) = C :=
    map_newName_off fun a m => Names.disjoint _ position (by decide +kernel) a (s m)
  refine (h.is (by simp only [keyGroups, Seats.groups, position_eq]; exact s)).rename Names.bare Names.bare (by simp [position_eq]; exact ⟨rfl, rfl⟩) ?_
  simp only [List.forall_mem_cons]
  rw [k (C := [card]) (by simp), k (C := [slot]) (by simp), k (C := heads) (by inside), k (C := [pair]) (by simp), k (C := coordinate) (by inside)]
  simp [newName, position_eq, List.lookup_cons, beq_false_of_ne pos_ne]
section
variable (d : Spec.Based (tileData batch) x.W)
include d
theorem is_both (h : Shows y ([tileAxis] ++ [span, keySpan]) fun η => if index [span, keySpan] η =
      ((Model.triangle M.spans).map fun q => q.1 * M.spans + q.2).getD (index [tileAxis] η) 0 then 1 else 0) :
    Is x [(Axis.tile batch, [tileAxis]), (batch.span, [span]), (Axis.keyspan batch, [keySpan])] y ((Spec.triangle batch).val x.W) := .shows h fun η e m => by
  have t := tile_from tiled_batch (m.ok _); have k : e (Axis.keyspan batch) < M.spans := (Nat.lt_succ_of_le (m.ok _)).trans_eq (key_count tiled_batch)
  simp only [val_triangle d m.ok tiled_batch, index, m.one (Axis.tile batch) tileAxis, m.one batch.span span, m.one (Axis.keyspan batch) keySpan, List.getD,
    List.getElem?_map, volume_cons, volume_nil, one_mul, add_zero, tile_get (m.ok _), Option.map, Option.getD, mul_one, show keySpan.size = M.spans from rfl]
  push_cast; congr 1; refine propext ⟨fun u => ?_, fun u => by rw [u.1, u.2, mul_comm]⟩
  have p := S.spans; have a := congrArg (· / M.spans) u; have b := congrArg (· % M.spans) u
  simp only [mul_comm _ M.spans, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, k, t.2.2.2.2] at a b
  exact ⟨a, b⟩
theorem is_ofRow (h : Shows y ([tileAxis] ++ [span]) fun η => if index [span] η = ((Model.triangle M.spans).map (·.1)).getD (index [tileAxis] η) 0 then 1 else 0) :
    Is x [(Axis.tile batch, [tileAxis]), (batch.span, [span])] y ((inRow batch).val x.W) := .shows h fun η e m => by
  simp [val_inRow d m.ok, m.one (Axis.tile batch) tileAxis, m.one batch.span span, tile_get (m.ok _), -Nemotron.Axis.tile_top]
theorem is_unseen {ψ} (l : Lays batch Y x.W) (h : Has a x.θ fun η => let q := (Model.triangle M.spans).getD (η tileAxis) 0
      if q.1 = q.2 ∧ η Model.pos < η Model.key then 1 else 0)
    (s : Shows y [tileAxis, span, keySpan] ψ) (s' : Is x [(Axis.tile batch, [tileAxis]), (batch.span, [span]), (Axis.keyspan batch, [keySpan])] y ((Spec.triangle batch).val x.W))
    (f : Has b x.θ (sumOn [span, keySpan] fun η => ψ η * if η keySpan < firstSpan Y η then 1 else 0)) :
    Is x tileDict (a + b) ((later batch).val x.W) := ⟨(h.add f).1, fun η e m => by
  have t := tile_from tiled_batch (m.ok (Axis.tile batch)); have := Batch.first_le (B := batch) (L := Y) (a := e batch.card) (s := e batch.slot) (j := tileRow (e (Axis.tile batch)))
  have u := Match.sumOn (E := [(batch.span, [span]), (Axis.keyspan batch, [keySpan])]) (f := fun η => ψ η * if η keySpan < firstSpan Y η then 1 else 0)
    (g := fun e => if e batch.span = tileRow (e (Axis.tile batch)) ∧ e (Axis.keyspan batch) = tileColumn (e (Axis.tile batch)) then
      if e (Axis.keyspan batch) < batch.first Y (e batch.card) (e batch.slot) (e batch.span) then 1 else 0 else 0) (Dict.valid _) (fun η e m => by
      rw [← (s.2 x.θ).2 η m.range, s'.2 η e (m.mono (by inside)), val_triangle d m.ok tiled_batch, firstSpan, show slotBatch = batch from rfl, m.one batch.span span,
        m.one (Axis.keyspan batch) keySpan, m.one batch.card card, m.one batch.slot slot]; split_ifs <;> simp) m
  rw [(h.add f).2 η m.range, val_hidden tiled_batch l m.ok d]
  simp only [m.one (Axis.tile batch) tileAxis, m.one Spec.pos Model.pos, m.one Axis.key Model.key, List.getD, tile_get (m.ok _), Option.getD]
  refine (congrArg _ u).trans ?_
  have p := S.spans
  rw [Int.cast_ite]
  simp [summed, Batch.span, Batch.card, Batch.slot, ite_and, Nat.sub_add_cancel p, show tileRow (e (Axis.tile batch)) < M.spans from t.1,
    show tileColumn (e (Axis.tile batch)) < M.spans from t.2.2.2.2] at this ⊢
  split_ifs <;> first | omega | (simp; done) | (simp only [add_zero, zero_add]; exact (if_pos (by omega)).symm) | (simp only [add_zero]; exact (if_neg (by omega)).symm)⟩
end
end Readable.Direct
