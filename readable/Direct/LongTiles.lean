-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public arrays of long requests are those of KL.Every. -/
import Direct.LongMath
import Direct.Twins.Long
import Direct.Tells
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec Model Long Function Finset
open Nemotron (Axis.keyspan Axis.key)
open Llama (pA cA atStart pastStart)
open Every (corner)
variable [Setting] [Booked] [M : Model] (P : Every.Plan)
/-- The tiles of piece q, with the axes of its entry, its tile and its row. -/
structure Tiling (Z : Every.Site) (q : Every.Piece) (x : Tiles.V) (entry tile row : Axes) : Prop where
  (lined : x.on = entry ++ row) (tiles : x.tile = entry ++ tile) (own : x.triangle.isSome = q.own)
  (entryNames : Names entry ["chunks", "pairs"]) (rowNames : Names row ["first_span", "span_of_chunk"])
  tileNames : Names tile ["first_near", "near", "key_span_of_chunk", "span_of_chunk"]
  (entrySize : Stands q.entry entry 81) (rowSize : Stands Z.row row 91) (tileSize : Stands (Z.tile q.own) tile 19)
  rows : ∀ y, Is y [(q.entry, entry), (Z.row, row), (Z.B.span, piece :: cardSpans)] x.rows fun e =>
    if e Z.B.span = Z.spans * (q.chunks (e q.entry)).1 + e Z.row then 1 else 0
  column : ∀ y, Is y [(q.entry, entry), (Z.tile q.own, tile), (Axis.keyspan Z.B, keySpans)] x.column fun e =>
    if e (Axis.keyspan Z.B) = Z.spans * (q.chunks (e q.entry)).2 + (Z.spot q.own (e (Z.tile q.own))).2 then 1 else 0
  later : ∀ p ∈ x.triangle, ∀ y, Is y [(Z.tile true, tile), (Spec.pos, [Model.pos]), (Axis.key, [Model.key])] p.2 fun e =>
    if (Every.corner (e (Z.tile true))).1 = (Every.corner (e (Z.tile true))).2 ∧ e Spec.pos < e Axis.key then 1 else 0
  spread : ∀ {y D a g}, Dict.Valid ((Z.row, row) :: D) → Dict.Valid ((Z.tile q.own, tile) :: D) → Is y ((Z.row, row) :: D) a g →
    Is y ((Z.tile q.own, tile) :: D) (Tiles.spread.V x a) fun e => g (update e Z.row (Z.spot q.own (e (Z.tile q.own))).1)
  gathered : ∀ {y D a g},
      let E := (Axis.key, [Model.key]) :: D; Dict.Valid ((Z.row, row) :: E) → Dict.Valid ((Z.tile q.own, tile) :: E) →
    Is y ((Z.tile q.own, tile) :: E) a g → Is y ((Z.row, row) :: D) (Tiles.gathered.V x a) fun e =>
        ∑ u ∈ range ((Z.tile q.own).top + 1),
      ∑ j ∈ range 32, if (Z.spot q.own u).1 = e Z.row then g (update (update e (Z.tile q.own) u) Axis.key j) else 0
def Tiled (Z : Every.Site) (q : Every.Piece) (x : Tiles.V) : Prop := ∃ entry tile row, Tiling Z q x entry tile row
section
variable {Z : Every.Site} {y : Both} {D : Dict} {a : Tensor.V} {g : Env → ℤ} {t r c : Axis} {η : Place} {e : Env} {n : ℕ} {m k :
    Atom.V}
theorem Match.single (h : Match D η e) {v a} (u : (v, [a]) ∈ D) : η a = e v := by simpa using (h.get u).symm
theorem Dict.Valid.both {u v} (h : Dict.Valid ((u, [r]) :: D)) (h' : Dict.Valid ((v, [t]) :: D)) (p : u.name ≠ v.name) (q :
    r ≠ t) :
    Dict.Valid ((u, [r]) :: (v, [t]) :: D) :=
  ⟨List.nodup_cons.2 ⟨List.not_mem_cons_of_ne_of_not_mem (mt (congrArg _) p) (List.nodup_cons.1 h.vars).1, h'.vars⟩,
    List.nodup_cons.2 ⟨List.not_mem_cons_of_ne_of_not_mem q (List.nodup_cons.1 h.nodup).1, h'.nodup⟩,
    List.forall_mem_cons.2 ⟨h.bare _ (.head _), h'.bare⟩, List.forall_mem_cons.2 ⟨h.size _ (.head _), h'.size⟩⟩
theorem Dict.Valid.swap {p q} (h : Dict.Valid (p :: q :: D)) : Dict.Valid (q :: p :: D) := have u := List.Perm.swap q p D
  ⟨(u.map _).nodup_iff.1 h.vars, (u.flatMap_right _).nodup_iff.1 h.nodup, fun a m => h.bare a ((u.flatMap_right _).mem_iff.2 m),
    fun x m => h.size x (u.mem_iff.2 m)⟩
theorem triangle_getD {α} (f : ℕ × ℕ → α) {j d} (h : j < (Model.triangle n).length) :
    ((Model.triangle n).map f).getD j d = f (corner j) := by
  rw [length_triangle] at h; simp [triangle_eq, h]
theorem stands_tile (h : Z.spans = n) (p : 0 < n) {s} : Stands (Z.tile true) [axis s (Model.triangle n).length] 19 := ⟨rfl, by
  have := half_mono (show 1 ≤ n from p); simp [length_triangle, axis, h]; omega⟩
/-- From tiles to their rows or columns. -/
theorem makes_corner (f : ℕ × ℕ → ℕ) (b : Bare ([t] ++ [r])) : Makes (mapOf.V [t] [r] ((Model.triangle n).map f)) fun m =>
    t ≠ r ∧ ∀ y u v, Is y [(u, [t]), (v, [r])] m fun e => if e v = f (corner (e u)) then 1 else 0 :=
  (makes_mapOf' b).mono fun _ ⟨s, l, _⟩ => ⟨by simpa using s.proper.1, fun _ _ _ => .shows s fun η e h => by
    have := h.range t (s.proper.2.2 t (.head _))
    rw [index_one, index_one, triangle_getD f (by simp at l; omega), h.single (.head _), h.single (.tail _ (.head _))]; simp⟩
theorem Does.later (b : Bare [t]) : Does (laterKeys.V t n) fun a l => l = [] ∧ ∀ y u, Is y [(u, [t]), (Spec.pos, [Model.pos]),
    (Axis.key, [Model.key])] a
    fun e => if (corner (e u)).1 = (corner (e u)).2 ∧ e Spec.pos < e Axis.key then 1 else 0 := by
  unfold laterKeys.V
  refine .made (makes_numbers' b) fun _ ⟨s, l⟩ => .made (makes_marking (by simp [Bare, Model.pos, Model.key, axis])) fun _ s' =>
    .pure ⟨rfl, fun _ _ => .of ((s.2 _).mul (s'.2 _)) fun η e h => ?_⟩
  have := h.range t (s.proper.2.2 t (.head _)); have k : e Axis.key < 32 := Nat.lt_succ_of_le (h.ok _)
  rw [index_one, triangle_getD _ (by simp at l; omega), index, index_one, h.single (.head _), h.single (.tail _ (.head _)),
    h.single (.tail _ (.tail _ (.head _)))]
  simp [show Model.key.size = 32 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k, ite_and]
  split_ifs <;> rfl
section
variable (ok : Z.ok) (h : t ≠ r ∧ ∀ y u v, Is y [(u, [t]), (v, [r])] m fun e => if e v = (corner (e u)).1 then 1 else 0)
include ok h
theorem own_spread (V : Dict.Valid ((Z.row, [r]) :: D)) (U : Dict.Valid ((Z.tile true, [t]) :: D)) (s : Is y ((Z.row, [r]) :: D)
    a g) :
    Is y ((Z.tile true, [t]) :: D) (Tensor.summed.V (m * a) [r]) fun e => g (update e Z.row (Z.spot true (e (Z.tile true))).1)
        := by
  refine ((((h.2 y (Z.tile true)
      Z.row).mono (by simp)).mul (s.mono (by simp))).sum _ (V.both U (by simp) h.1.symm)).congr fun η e u => ?_
  have : (corner (e (Z.tile true))).1 < Z.row.top + 1 := ok.sizes.2.2.1 ▸ (Every.Site.spot_le (own := true) ok (u.ok _)).1
  simp [this, Every.Site.spot, -Every.Site.row_top]
theorem own_gathered (V : Dict.Valid ((Z.row, [r]) :: (Axis.key, [Model.key]) :: D)) (U : Dict.Valid ((Z.tile true, [t]) ::
    (Axis.key, [Model.key]) :: D))
    (s : Is y ((Z.tile true, [t]) :: (Axis.key, [Model.key]) :: D) a g) : Is y ((Z.row, [r]) :: D) (Tensor.summed.V (m * a)
        ([t] ++ [Model.key]))
      fun e => ∑ u ∈ range ((Z.tile true).top + 1), ∑ j ∈ range 32,
        if (Z.spot true u).1 = e Z.row then g (update (update e (Z.tile true) u) Axis.key j) else 0 := by
  have W := U.both V (by simp) h.1
  refine (Is.sums [(Z.tile true, [t]), (Axis.key, [Model.key])] (((h.2 y (Z.tile true) Z.row).mono (by simp)).mul
    (s.mono (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_cons_self ..)))))
    ((W.sub (.cons₂ _ (.cons₂ _ (.cons _ (.refl _))))).both V.swap (by simp)
      fun z => (List.nodup_cons.1 U.nodup).1 (z ▸ .head _)) .rfl).congr
    fun η e u => ?_
  simp [summed, Every.Site.spot, eq_comm]
end
theorem square_spread (V : Dict.Valid ((Z.row, [r]) :: D)) (s : Is y ((Z.row, [r]) :: D) a g) (h : r.size = Z.spans) :
    Is y ((Z.tile false, [c, r]) :: D) a fun e => g (update e Z.row (Z.spot false (e (Z.tile false))).1)
        := s.pull _ fun η e u => by
  have := u.range r (V.proper.2.2 r (.head _))
  simpa [Every.Site.spot, u.get (.head _), index, h,
      Nat.mod_eq_of_lt (h ▸ this)] using (u.mono (List.subset_cons_self ..)).cons V u.range fun _ _ => rfl
theorem square_gathered (V : Dict.Valid ((Z.row, [r]) :: (Axis.key, [Model.key]) :: D)) (U : Dict.Valid ((Z.tile false, [c, r])
    :: (Axis.key, [Model.key]) :: D))
    (s : Is y ((Z.tile false, [c, r]) :: (Axis.key, [Model.key]) :: D) a g) (h : r.size = Z.spans) :
    Is y ((Z.row, [r]) :: D) (Tensor.summed.V a ([c] ++ [Model.key])) fun e => ∑ u ∈ range ((Z.tile false).top + 1),
        ∑ j ∈ range 32,
      if (Z.spot false u).1 = e Z.row then g (update (update e (Z.tile false) u) Axis.key j) else 0 := by
  have n := U.nodup
  simp only [Dict.axes, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at n
  refine .of (s.has.summed (by simp [n]) fun a m => U.bare a (by simp [Dict.axes] at m ⊢; tauto)) fun η e u => ?_
  have lt := u.range r (V.proper.2.2 r (.head _))
  rw [← U.size _ (.head _), volume_cons, volume_cons, volume_nil, mul_one, sum_digits, ← u.single (.head _), Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have p := (((u.mono (List.subset_cons_self ..)).cons V.tail (u.range.update (mem_range.1 hj)) fun a z =>
      update_of_ne (by simpa using z) ..).cons U
    ((u.range.update (mem_range.1 hi)).update (mem_range.1 hj)) fun a z =>
        by rw [update_comm n.1.2.1, update_of_ne (by simp at z; exact z.1)])
  rw [sum_eq_single_of_mem _ (mem_range.2 lt) fun b z w =>
      if_neg (by simpa [Every.Site.spot, ← h, Nat.mod_eq_of_lt (mem_range.1 z)] using w),
    if_pos (by simp [Every.Site.spot, ← h, Nat.mod_eq_of_lt lt]),
    update_comm (a := Z.tile false) (by simp [Every.Site.tile, Axis.key])]
  simpa [sumOn, index, n, Ne.symm n.1.1] using s.2 _ _ p
theorem Does.lookup {α β} [BEq α] [LawfulBEq α] [Inhabited β] {f : α → RV β} {Q : α → β → Prop} (h : ∀ y, Does (f y) fun z l =>
    l = [] ∧ Q y z)
    {ys : List α} : Does (ys.mapM fun y => f y >>= fun z => Pure.pure (y, z)) fun zs l => l = [] ∧ ∀ y ∈ ys,
        Q y (zs.lookup y).get! := by
  induction ys with
  | nil => exact .pure ⟨rfl, nofun⟩
  | cons x ys ih =>
    rw [List.mapM_cons]
    refine .assoc ((h x).bind fun _ _ a => .pure_bind (ih.bind fun _ _ b => .pure ⟨by simp [a.1, b.1], fun y m => ?_⟩))
    rw [List.lookup_cons]; split <;> rename_i u
    exacts [eq_of_beq u ▸ a.2, b.2 y (by simpa [beq_eq_false_iff_ne.1 u] using m)]
/-- The span of an entry's segment at the place that x lists. -/
theorem Does.placed {s A B} {segments along : List ℕ} (b : Bare (c :: t :: (A ++ B))) : let p := axis s 1
    Does (StateT.lift (mapOf.V [c, p] A segments) >>= fun m => StateT.lift (mapOf.V [t] (p :: B) along) >>= fun k =>
      Pure.pure (Tensor.summed.V (m * k) [p])) fun a l => l = [] ∧ (segments.length = c.size ∧ 0 < c.size) ∧ ∀ θ, Has a θ fun η =>
        if index (A ++ B) η = Readable.volume B * segments.getD (η c) 0 + along.getD (η t) 0 then 1 else 0 := by
  intro p; have q : p.copy = 0 ∧ p.masks = [] := ⟨rfl, rfl⟩
  simp only [Bare, List.forall_mem_cons, List.forall_mem_append] at b
  refine .made (makes_mapOf' (by simp only [Bare, List.forall_mem_cons, List.cons_append]; tauto)) fun m ⟨s, l, _⟩ =>
    .made (makes_mapOf' (by simp only [Bare, List.forall_mem_cons, List.cons_append, List.nil_append]; tauto))
    fun k ⟨s', l', w⟩ =>
    .pure ⟨rfl, ⟨by simpa [p, axis] using l, s.proper.2.2 c (.head _)⟩, fun θ =>
      (((s.2 θ).mul (s'.2 θ)).summed (by simp) (List.forall_mem_singleton.2 q)).congr fun η r => ?_⟩
  have z : η p = 0 := Nat.lt_one_iff.1 (r p Nat.one_pos)
  have o : p.size = 1 := rfl
  have v : 0 < Readable.volume B := List.prod_pos (List.forall_mem_map.2 fun a m => s'.proper.2.2 a (by simp [m]))
  have x := index_lt r v
  have u : along.getD (η t) 0 < Readable.volume B := by
    rw [List.getD_eq_getElem _ _ (by simpa [l'] using r t (s'.proper.2.2 t (.head _)))]; simpa [o] using w _ (List.getElem_mem _)
  simp only [sumOn, o, range_one, sum_singleton, show update η p 0 = η from z ▸ update_eq_self .., index, index_append, z,
      volume_cons, volume_nil,
    mul_one, one_mul, mul_zero, add_zero, zero_add, ite_zero_mul_ite_zero]
  congr 1; refine propext ⟨fun k => by rw [k.1, k.2], fun k => ?_⟩
  have a := congrArg (· / Readable.volume B) k; have b := congrArg (· % Readable.volume B) k
  simp only [Nat.mul_add_div v, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, x, u, add_zero] at a b
  exact ⟨a, b⟩
end
structure Shares (C : Shared.V) : Prop where
  arrays : ∀ x, Based (Every.data M.settings P wholeBatch) x.W → let D := longDict piece
    (Is x D C.toCommon.first ((atStart wholeBatch).val x.W) ∧ Is x D C.toCommon.notFirst ((pastStart wholeBatch).val x.W)) ∧
    (Is x ((cA, coordinate) :: D) C.toCommon.cos ((Every.angle P wholeBatch "cos").val x.W) ∧
      Is x ((cA, coordinate) :: D) C.toCommon.sin ((Every.angle P wholeBatch "sin").val x.W)) ∧
    Is x [(⟨1, 99⟩, [other]), (pA, [pair])] C.toCommon.swap (fun e => [0, -1, 1, 0].getD (2 * e pA + e ⟨1, 99⟩) 0) ∧
    Is x D C.warmth ((Ten.given 0 "warmth" [.on [wholeBatch.span, Spec.pos]]).val x.W)
  opening : ∀ i, Segmented P i → Tiled (Every.siteAt M.settings wholeBatch i).lead .lead C.opening
  tiles : ∀ i, Segmented P i → ∀ y ∈ listedCuts P i,
    Tiled (Every.siteAt M.settings wholeBatch i) (cutPiece (Every.run M.settings P i) y.2) (C.tiles.lookup y.2).get!
variable [S : ByHeads P]
include S
theorem Does.firstTiles : Does (firstTiles.V longer) fun x l => l = [] ∧ ∀ Z : Every.Site, Z.ok → Z.B = wholeBatch →
    Z.spans = longer.chunk / 32 → Tiled Z .lead x := by
  have := names_keySpans P; have := stands_keySpans P
  unfold firstTiles.V; rw [S.spanAxes]
  refine .made (makes_corner (·.2) Names.bare) fun _ h1 => .made (makes_mapOf' Names.bare) fun _ h2 =>
      .made (makes_mapOf' Names.bare) fun _ h3 =>
    .made (makes_corner (·.1) Names.bare) fun _ h4 => (Does.later Names.bare).bind fun _ _ h5 =>
        .pure ⟨by simp [h5.1], fun Z ok B n => ?_⟩
  have p := ok.sizes.2.2; have t := stands_tile n (n ▸ ok.2.2.2.1) (s := "first_near"); rw [n] at p
  have z {e} (o : Ok e) : e Every.Piece.lead.entry = 0 := Nat.le_zero.1 (o _)
  refine ⟨[], _, _, rfl, rfl, rfl, .wider, .wider, .wider, ⟨rfl, rfl⟩, ⟨rfl, (mul_one _).trans p.1.symm⟩, t, fun y =>
      .shows h3.1 fun η e m => ?_,
    fun y => ?_, by rintro _ ⟨⟩ y; exact h5.2 y _, own_spread ok h4, own_gathered ok h4⟩
  · have : e Z.row < longer.chunk / 32 := p.1 ▸ Nat.lt_succ_of_le (m.ok _)
    rw [← m.get (.tail _ (.tail _ (.head _))), ← m.get (.tail _ (.head _)), z m.ok]
    simp [this, Every.Piece.chunks, Every.Piece.lead]
  · have : Stands Z.column [axis "first_key_span" (longer.chunk / 32)] 92 := ⟨rfl, (mul_one _).trans p.2.1.symm⟩
    rw [B]
    refine (((((h1.2 y (Z.tile true)
        Z.column).mono (by simp)).mul (.shows h2.1 (g := fun e => if e (Axis.keyspan wholeBatch) = e Z.column then 1 else 0)
      fun η e m => ?_)).sum Z.column (Dict.valid [_, (Z.tile true, _), (Axis.keyspan wholeBatch,
          keySpans)])).mono (List.subset_cons_self ..)).congr fun η e m => ?_
    · have : e Z.column < longer.chunk / 32 := p.2.1 ▸ Nat.lt_succ_of_le (m.ok _)
      rw [← m.get (.tail _ (.tail _ (.head _))), ← m.get (.head _)]; simp [this]
    · have : (corner (e (Z.tile true))).2 < longer.chunk / 32 := n ▸ (Every.Site.spot_le (own := true) ok (m.ok _)).2.2.1
      rw [z m.ok, p.2.1]; simp [this, Every.Piece.chunks, Every.Piece.lead, Every.Site.spot]; omega
theorem Does.tiles {run first last} : Does (tiles.V longer run first last) fun x l => l = [] ∧ ∀ (Z : Every.Site) K, Z.ok →
    Z.B = wholeBatch →
    Z.spans = longer.keys / 32 → (run ≠ 0 → K = run) → Tiled Z (cutPiece K (run, first, last)) x := by
  have := names_keySpans P
  unfold tiles.V; rw [S.spanAxes]
  extract_lets n row column tile segments listed placed
  have N : Names [listed] ["chunks", "pairs"] := by
    refine ⟨List.singleton_sublist.2 ?_, Names.bare⟩
    simp only [listed, axis, toString, String.append_assoc]; split
    exacts [stem_append "chunks" _ ▸ .head _, by simp only [String.append_assoc]; exact stem_append "pairs" _ ▸ .tail _ (.head _)]
  have v : Readable.volume ((piece :: cardSpans).drop 2) = n ∧ Readable.volume (keySpans.drop 2) = n := by
    obtain ⟨_, _, _, -, a, -, -, b⟩ := long_sizes P
    rw [keySpans_eq P]; refine and_self_iff.2 (show longer.keys / 128 * 4 = longer.keys / 32 by omega)
  have bare {x A l k} [Name x l] [Names A k] : Bare (listed :: x :: (A.take 2 ++ A.drop 2)) := by
    rw [List.take_append_drop]; exact List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, Names.bare⟩
  refine (Does.placed bare).bind fun rows _ ⟨e1, ⟨l, p⟩, h1⟩ => ?_
  rw [List.length_map] at l; rw [List.take_append_drop, v.1] at h1
  have seg K (k : run ≠ 0 → K = run) {u} (lt : u < last - first) (f : ℕ × ℕ → ℕ) :
      (segments.map f).getD u 0 = f ((cutPiece K (run, first, last)).chunks u) := by
    by_cases z : run = 0
    · simp [segments, z, lt, cutPiece, Every.Piece.chunks]
    · replace l : segments.length = last - first := l
      simp only [segments, if_neg z] at l ⊢; rw [pairsIn_eq _ (Nat.pos_of_ne_zero z)] at l ⊢
      simp at l; simp [cutPiece, Every.Piece.chunks, z, k z, lt,
          show first + u < positions / longer.keys / run * Every.pairs run by omega]
  have entry K : Stands (cutPiece K (run, first, last)).entry [listed] 81 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel p).symm⟩
  have line (Z : Every.Site) K (ok : Z.ok) (s : Z.spans = n) (k : run ≠ 0 → K = run) : let q := cutPiece K (run, first, last)
      Stands Z.row [row] 91 ∧ ∀ y, Is y [(q.entry, [listed]), (Z.row, [row]), (Z.B.span, piece :: cardSpans)] rows fun e =>
        if e Z.B.span = Z.spans * (q.chunks (e q.entry)).1 + e Z.row then 1 else 0 :=
    ⟨⟨rfl, (mul_one _).trans (ok.sizes.2.2.1.trans s).symm⟩, fun y => .of (h1 _) fun η e m => by
      have : η row < n := m.range row (ok.2.2.2.1.trans_eq s)
      rw [seg K k (m.range _ p), ← m.get (.tail _ (.tail _ (.head _))), ← m.single (.head _), ← m.single (.tail _ (.head _)), s]
      simp [this]⟩
  refine .ite (fun z => (Does.placed bare).bind fun _ _ ⟨e2, _, h2⟩ => .pure ⟨by simp [e1, e2], fun Z K ok B s k => ?_⟩) fun z =>
    (Does.placed bare).bind fun _ _ ⟨e2, _, h2⟩ => .made (makes_corner (·.1) Names.bare) fun _ h4 =>
        (Does.later Names.bare).bind fun _ _ h5 =>
      .pure ⟨by simp [e1, e2, h5.1], fun Z K ok B s k => ?_⟩
  all_goals rw [List.take_append_drop, v.2] at h2; have q : 0 < n := ok.2.2.2.1.trans_eq s
  · obtain ⟨run, rfl⟩ := Nat.exists_eq_add_one.2 z
    refine ⟨_, [column, row], _, rfl, rfl, rfl, N, .wider, .wider, entry K, (line Z K ok s k).1, ⟨rfl, ?_⟩, (line Z K ok s k).2,
      fun y => .of (h2 _) fun η e m => ?_, nofun, fun V _ h => square_spread V h s.symm, fun V U h =>
          square_gathered V U h s.symm⟩
    · show n * (n * 1) = Z.spans * Z.spans - 1 + 1; rw [s, mul_one, Nat.sub_add_cancel (Nat.mul_pos q q)]
    · have a : η row < n := m.range row q
      have b : η column < n := m.range column q
      rw [seg K k (m.range _ p), ← m.get (.tail _ (.tail _ (.head _))), ← m.single (.head _), m.get (.tail _ (.head _))]
      simp [b, cutPiece, Every.Site.spot, index, show Z.spans = n from s, show row.size = n from rfl, Nat.mul_add_div q,
          Nat.div_eq_of_lt a]
  · obtain rfl : run = 0 := by omega
    have t := stands_tile s q (s := "near")
    refine ⟨_, [tile], _, rfl, rfl, rfl, N, .wider, .wider, entry K, (line Z K ok s k).1, t, (line Z K ok s k).2,
      fun y => .of (h2 _) fun η e m => ?_, by rintro _ ⟨⟩ y; exact h5.2 y _, own_spread ok h4, own_gathered ok h4⟩
    rw [seg K k (m.range _ p), triangle_getD _ (m.range tile (Nat.pos_of_mul_pos_right ((Nat.succ_pos _).trans_eq t.size.symm))),
      ← m.get (.tail _ (.tail _ (.head _))), ← m.single (.head _), ← m.single (.tail _ (.head _)), show Z.spans = n from s]
    simp [cutPiece, Every.Site.spot]
theorem long_row {η e} (m : Match (longDict piece) η e) :
    Ints.Here wholeBatch (e wholeBatch.card) (e wholeBatch.slot) (index position η) e ∧ index position η < positions :=
  ⟨⟨m.ok, rfl, rfl, by
    rw [long_position P, index_append, ← m.get (.tail _ (.tail _ (.head _))),
      ← m.get (.tail _ (.tail _ (.tail _ (.head _))))]; rfl⟩,
    index_lt m.range (by have := S.eight.spans; have := long_positions P; unfold positions at this; omega)⟩
theorem long_bare : Bare position := by rw [long_position P]; exact Names.bare
theorem makes_turns (v : Array ℤ) : let A := if longer.chunk ∣ 32 * M.spans then position.tail else position
    Makes (numbers.V (A ++ coordinate) ((List.range (64 * Readable.volume A)).map fun i => v[i % (64 * longer.chunk)]!)) fun a =>
      ∀ θ, Has a θ fun η => v.getD (64 * (index position η % longer.chunk) + index coordinate η) 0 := by
  intro A; have c : Readable.volume coordinate = 64 := Stands.size (v := cA)
  have b : Bare A := fun a m => long_bare P a (by unfold A at m; split at m; exacts [List.mem_of_mem_tail m, m])
  refine (makes_numbers' (List.forall_mem_append.2 ⟨b, Names.bare⟩)).mono fun a ⟨s, _⟩ θ => (s.2 θ).congr fun η r => ?_
  have lt := index_lt r s.proper.volume_pos; have x := index_lt r (A := coordinate) (by omega)
  have : index A η % longer.chunk = index position η % longer.chunk := by
    unfold A; split; swap; · rfl
    rw [long_position P, List.cons_append, index, volume_append, S.whole]
    obtain ⟨k, u⟩ := ‹_ ∣ 32 * _›
    rw [show M.spans * Readable.volume [Model.pos] = _ from (mul_comm _ 32).trans u, mul_assoc, Nat.mul_add_mod]; rfl
  rw [volume_append, c, mul_comm] at lt
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, index_append, c, ← this, Nat.mod_mul,
    Nat.mul_add_mod, Nat.mul_add_div (by decide), Nat.mod_eq_of_lt (c ▸ x), Nat.div_eq_of_lt (c ▸ x), add_comm,
    Array.getElem!_eq_getD]; rfl
theorem Does.shared : Does (shared.V longer P) fun C l => l = [] ∧ Shares P C := by
  have b := long_bare P
  unfold shared.V
  refine .made (makes_marking b) fun _ h0 => .made (makes_marking b) fun _ h1 => .made (makes_turns P _) fun _ h2 =>
      .made (makes_turns P _) fun _ h3 =>
    .made (makes_numbers' (by simp [Bare, pair, other, axis])) fun _ h4 => .made (makes_numbers' b) fun _ h5 =>
    (Does.firstTiles P).bind fun _ _ ⟨e, h6⟩ =>
    (Does.lookup fun _ => .tiles P).bind fun _ _ ⟨e', F⟩ =>
      .pure ⟨by simp [e, e'], fun x d => ?_, fun i h => ?_, fun i h y m => F _ ?_ _ _ S.site rfl rfl (listed_run h y m)⟩
  · have k {η e} m := Every.val_public S.ok d (long_row P (η := η) (e := e) m).1
    refine ⟨⟨.shows h0 fun η e m => by simp [(k m).2.2.1], .shows h1 fun η e m => by rw [(k m).2.2.2]; split_ifs <;> simp_all⟩,
      ⟨.of (h2 _) fun η e m => by rw [(k (m.mono (List.subset_cons_self ..))).1.1, m.get (.head _)],
        .of (h3 _) fun η e m => by rw [(k (m.mono (List.subset_cons_self ..))).1.2, m.get (.head _)]⟩,
      .shows h4.1 fun η e m => by rw [index, index_one, m.single (.head _), m.single (.tail _ (.head _))]; rfl,
      .shows h5.1 fun η e m => by rw [(k m).2.1]; simp [(long_row P m).2, Ten.Longer.warm, Array.getElem!_eq_getD]⟩
  · obtain ⟨n, k, c, p, u, v, -⟩ := long_sizes P
    have s : (Every.siteAt M.settings wholeBatch i).skip = k := by rw [h.skip, u, v, Nat.mul_div_cancel_left _ (by omega)]
    refine h6 _ ((of_decide_eq_true h.cutting.1).2.2.2.2.1 (by omega)) rfl ?_
    show longer.keys / 32 * _ = _; rw [s, u, v, mul_assoc]; simp
  · have z : P.layers.size = layers := (of_decide_eq_true S.ok).1.2.2.2.2.2.2
    have lt : i - 1 < M.settings.layers.size := Nat.sub_one_lt_of_le h.1.1 h.1.2
    exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(M.settings.block i, P.at i),
        Array.mem_toList_iff.2 (Array.mem_of_getElem? (i := i - 1)
      (by simp [Array.getElem?_zip_eq_some, Ten.Settings.block, Every.Plan.at, lt, lt.trans_eq z.symm])), List.mem_map_of_mem m⟩)
theorem makes_coarser {i} (h : Segmented P i) : let G := longer
    let run := if (M.settings.block i).rotary then G.chunk / G.keys else positions / G.keys
    Makes (numbers.V position ((List.range positions).map fun t => if t < G.chunk ∨ t % (run * G.keys)
        < G.keys then 2 ^ (G.join i).finer else 1))
      fun a => ∀ x, Based (Every.data M.settings P wholeBatch) x.W → Is x (longDict piece) a
        (((Every.device M.settings P i).factor (Every.siteAt M.settings wholeBatch i)).val x.W) := by
  intro G run
  refine (makes_numbers' (long_bare P)).mono fun a ⟨s, _⟩ x d => .shows s fun η e m => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 h.1.1
  have C := Every.cover S.ok h.1.2; have j : (Every.device M.settings P (i + 1)).join = some (G.join (i + 1)) := if_neg h.2.1
  obtain ⟨q, u, -⟩ := C.cover.onto _ C.more _ le_rfl (Nat.mul_div_le ..) ⟨le_rfl, C.more⟩
  replace u := List.fst_mem_of_mem_zipIdx u
  have R := (Every.Site.reads C.cover (Every.Device.data_rest (Every.site_data S.ok h.1.2 d)) u).coarser _
    ((of_decide_eq_true h.cutting.2).2 _ j).1.2.1 e m.ok rfl
  obtain ⟨H, lt⟩ := long_row P m; obtain ⟨n, k, c, p, a, b, -⟩ := long_sizes P; have r := run_eq h
  rw [(C.cover.entry _ u).2.1.1] at R
  rw [Every.Device.factor, j, Option.elim, R, h.skip, show (Every.device M.settings P (i + 1)).run = run from r.1,
    show e (Every.siteAt M.settings wholeBatch (i + 1)).B.span = _ from (Every.here_row S.site H).1,
    show (Every.siteAt M.settings wholeBatch (i + 1)).spans = n by show longer.keys / 32 = n; omega,
    List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, Nat.div_div_eq_div_mul, b, a,
    Nat.mul_div_cancel_left _ (by omega), ← Nat.mod_mul_left_div_self]
  simp only [Nat.div_lt_iff_lt_mul (show 0 < 32 * n by omega), Nat.div_eq_zero_iff, mul_comm k, show 32 * n ≠ 0 by omega,
    false_or]
end Readable.Direct
