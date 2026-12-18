-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The marks of clamps are those of KL.Ten.mark. -/
import Direct.Since
import Direct.SafeguardLay
import Direct.NormParts
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List Function
theorem diff_front {X Y T : Axes} (n : (X ++ Y).Nodup) (a : X ⊆ T) (b : ∀ v ∈ Y, v ∉ T) : (X ++ Y).diff T = Y := by
  rw [n.sdiff_eq_filter, filter_append, filter_eq_nil_iff.2 fun v m => by simpa using a m, filter_eq_self.2 (by
    simpa using b), nil_append]
theorem diff_rest {A T K O G R : Axes} (a : A.Nodup) (o : O.Nodup) (k : K ⊆ T) (h : ∀ v ∈ O, v ∉ T) (s : (G ++ R).Perm O)
    (m : ∀ v, v ∈ A ↔ (v ∈ G ∨ v ∈ K ++ O) ∧ v ∉ G) : (A.diff T).Perm R ∧ ∀ v ∈ A, v ∉ A.diff T → v ∈ K := by
  have u := s.nodup_iff.2 o
  refine ⟨(perm_ext_iff_of_nodup (a.sublist (diff_sublist ..)) u.of_append_right).2 fun v => ?_, fun v => ?_⟩ <;>
    have := @k v <;> have := h v <;> simp only [a.mem_sdiff_iff, m, mem_append, ← s.mem_iff, nodup_append] at * <;> grind
variable [Setting] [Booked] [M : Model] {B : Batch} [Seats B] {t : Grid.V}
omit [Setting] [Booked] M in
theorem Dict.Valid.of_perm {D E : Dict} (V : D.Valid) (p : D.Perm E) : E.Valid := ⟨(p.map _).nodup_iff.1 V.vars,
  (p.flatMap_right _).nodup_iff.1 V.nodup, fun a x => V.bare a ((p.flatMap_right _).mem_iff.2 x), fun x y =>
    V.size x (p.mem_iff.2 y)⟩
/-- For a table whose chunk and slots lie on O. -/
theorem Does.squares (O rest : Pairs) (p : Var × Axis) {D : Dict} {planes} (G : t.Good) (laid : t.j1 = [] ∧
    t.j2 ++ t.slots = O.map (·.2) ∧ t.lanes = [p.2])
    (near : t.card :: t.along ⊆ piece :: tokens) (far : ∀ v ∈ (O ++ [p]).map (·.2), v ∉ piece :: tokens) (V :
      Dict.Valid (Pairs.dict (O ++ [p]) ++ D))
    (split : (O.digits (planes.length + 1) ++ rest).Perm (O ++ [p])) (good : (added.V planes).Good)
    (axes : ∀ v, v ∈ (added.V planes).axes ↔ v ∈ Grid.axes.V t) : let K := (O.digits (planes.length + 1)).map (·.1)
    Does (halvings.V t planes) fun y l => l = [] ∧ ∃ a : Tensor.V, a.axes ⊆ t.card :: t.along ∧ y = (if piece ∈ t.along then
      Tensor.summed.V (Tensor.rename.V a [card, piece] [cardAxis "from", card]) [cardAxis "from"] else a) ∧
      ∀ x g, Is x (Pairs.dict (O ++ [p]) ++ D) (added.V planes) g → Is x D a
        (summed (rest.map (·.1)) fun e => summed K (fun e => (planes.length + 1 : ℕ) ^ (radix K).val e * g e) e ^ 2) := by
  obtain ⟨j1, o, lanes⟩ := laid; intro K; set G' := O.digits (planes.length + 1)
  have all : Grid.axes.V t = t.card :: t.along ++ (O ++ [p]).map (·.2) := by simp [Grid.axes.V, Grid.place.V, j1, lanes, ← o]
  have nd := all ▸ G.axes.1
  have place : (Grid.place.V t ++ t.slots).diff (piece :: tokens) = O.map (·.2) := by
    have : Grid.place.V t ++ t.slots = t.along ++ O.map (·.2) := by simp [Grid.place.V, j1, ← o]
    rw [this]; exact diff_front (nd.of_cons.sublist (((sublist_append_left ..).map _).append_left _)) (fun _ m =>
      near (.tail _ m))
      fun v m => far v (map_append ▸ mem_append_left _ m)
  have pd : (G'.dict ++ (rest.dict ++ D)).Perm (Pairs.dict (O ++ [p]) ++ D) := by
    rw [← append_assoc]; exact .append_right _ (by simpa [Pairs.dict] using split.map fun q => (q.1, [q.2]))
  have V' : Dict.Valid (G'.dict ++ (rest.dict ++ D)) := V.of_perm pd.symm
  have bare : Bare (G'.map (·.2)) := fun a m => V'.bare a (by
    simp only [Dict.axes, flatMap_append]; exact mem_append_left _ (Pairs.axes_dict ▸ m :))
  unfold Model.halvings.V; simp only [place, Pairs.digits_axes]
  refine .made (makes_numbers bare (by simp [G'])) fun powers hp => ?_
  have gu := (((hp.2 0).mul (.self good)).summed (((split.map Prod.snd).nodup_iff.2 nd.of_append_right).sublist
    ((sublist_append_left ..).map _)) bare).1
  rw [gu.sized]
  refine .assoc (.made (fun n => (gives_stored gu.axes.2.1).mono fun _ _ _ q => And.intro q.1.1 q.2.2) fun a ⟨ax, ha⟩ =>
    .pure_bind (.pure ?_))
  have np : piece ∈ Grid.place.V t ↔ piece ∈ t.along := by
    simpa [Grid.place.V, j1] using fun m => (far piece (map_append ▸ mem_append_left _
      (o ▸ mem_append_left _ m)) mem_cons_self).elim
  obtain ⟨left, inner⟩ := diff_rest (ha 0 _ (.self gu)).1.axes.1 nd.of_append_right near far ((Perm.of_eq map_append.symm).trans
    (split.map _)) fun v => by
    rw [show (a : Tensor.V).axes = _ from ax, mem_summed bare, mem_mul, axes, all, show (powers : Tensor.V).axes = _ from hp.1]
  rw [← Pairs.axes_dict] at left; have V₁ := V'.sub (sublist_append_right ..)
  refine ⟨rfl, _, fun v m => ?_, if_congr np rfl rfl, fun x g c => ?_⟩
  · rw [mem_summed fun a m => V₁.bare a (by simp only [Dict.axes, flatMap_append]; exact mem_append_left _ (left.subset m)),
      mem_mul, or_self] at m
    exact inner v m.1 m.2
  · have w : Is x (G'.dict ++ (rest.dict ++ D)) powers fun e => (planes.length + 1 : ℕ) ^ (radix K).val e :=
      .shows hp fun η e m => by
      obtain ⟨i, j⟩ := m.radix (subset_append_left ..); rw [Pairs.vars_dict, Pairs.axes_dict] at i j
      have lt := radix_lt m.ok (G'.map (·.1)); rw [← i, ← j]; simp [lt]; rfl
    have y := ((w.mul (c.mono pd.symm.subset)).sums _ V' (.of_eq Pairs.axes_dict.symm)).of_has ha
    simpa only [Pairs.vars_dict, sq] using (y.mul y).sums _ V₁ left
omit [Setting] [Booked] M in
theorem val_full {T : Tally} {c W e} (o : Ok e) : (T.full c).val W e =
    summed T.others (fun e => summed T.digits (fun e => T.base ^ (radix T.digits).val e * c.val W e) e ^ 2) e := by
  have same {vs f g e} (o : Ok e) (h : ∀ e, Ok e → f e = g e) : summed vs f e = summed vs g e := by
    induction vs generalizing e with
    | nil => exact h e o
    | cons v vs ih => exact Finset.sum_congr rfl fun j m => ih (o.update (Nat.le_of_lt_succ (Finset.mem_range.1 m)))
  rw [Tally.full, val_sums]; refine same o fun e o => ?_
  rw [Ex.val_mul, ← sq, val_sums, same o fun e o => ?_]
  rw [Ex.val_mul, Ex.val_upTo, Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 (radix_lt o _)) fun j _ n => by
    simp [n.symm]]; simp
theorem Does.halvings (flat : M.turned = false) (Z : Pairs) (p : Var × Axis) (T : Tally) {planes count n gs} (sized :
    Pairs.Sized (Z ++ [p]))
    (V : Dict.Valid (Pairs.dict (Z ++ [p]) ++ Seats.dict B)) (far : (piece :: tokens ++ (Z ++ [p]).map (·.2)).Nodup)
    (s : Spells (Pairs.dict (Z ++ [p]) ++ Seats.dict B) T.ixs gs) (vars : T.groups.flatten = (Z ++ [p]).map (·.1))
    (order : T.order = laidOrder (Z.map (·.1)) t.table.width M.rows) (one : T.base ≠ 1)
    (h : Clamped t ((Z ++ [p]).map (·.2)) T.base count [(t.table.id, planes)]) :
    Does (halvings.V t planes) fun y l => (l = [] ∧ y.axes ⊆ tokens) ∧ ∀ x, Spread x n (Seats.groups B ++ gs) t →
      Is x (Seats.dict B) y ((T.mark (count ⟨n, B.token ++ T.ixs⟩)).val x.W) := by
  obtain ⟨G, ⟨fields, w, card, j1, along, cut, lanes⟩, marks⟩ := h
  rw [if_neg one] at marks; obtain ⟨_, e, base, axes, is⟩ := marks; cases e
  have sz : Z.Sized := fun q m => sized q (by simp [m])
  have o := Pairs.order_axes (by simp [flat]) sz (far.of_append_right.sublist ((sublist_append_left ..).map _)) (fields := fields)
  simp only [map_append, map_cons, map_nil, dropLast_concat, getLast!_eq_getLast?_getD, getLast?_concat,
    Option.getD_some] at cut lanes
  simp only [← cut, w] at o
  set O := Z.order t.table.width M.rows; have po : (O ++ [p]).Perm (Z ++ [p]) := Pairs.order_perm.append_right _
  set G' := O.digits T.base
  have tok : t.card :: t.along = tokens := by rw [card, along]; rfl
  have sub : G'.Subperm (Z ++ [p]) := ((Pairs.digits_sub.subperm.trans (reverse_perm _).subperm).trans
    (sublist_append_left ..).subperm).trans po.subperm
  let rest : Pairs := (Z ++ [p]).filter (·.1 ∉ G'.map (·.1))
  have nv : ((Z ++ [p]).map (·.1)).Nodup := by have := V.vars; rw [map_append, Pairs.vars_dict] at this; exact this.of_append_left
  have split : (G' ++ rest).Perm (Z ++ [p]) := by
    refine .trans (.append_right _ ?_) (by simpa only [rest, decide_not] using filter_append_perm (·.1 ∈ G'.map (·.1)) (Z ++ [p]))
    obtain ⟨U, a, b⟩ := sub
    refine (perm_ext_iff_of_nodup (a.nodup_iff.1 (nv.of_map.sublist b)) (nv.of_map.filter _)).2 fun q => ?_
    rw [mem_filter, decide_eq_true_eq, mem_map]
    exact ⟨fun m => ⟨b.subset (a.symm.subset m), q, m, rfl⟩, fun ⟨m, r, c, d⟩ =>
      inj_on_of_nodup_map nv (b.subset (a.symm.subset c)) m d ▸ c⟩
  have digits : T.digits = G'.map (·.1) := Pairs.digits_vars (fun q m =>
    sz q (Pairs.order_perm.subset m)) (order.trans Pairs.order_vars)
  have others : T.others = rest.map (·.1) := by rw [Tally.others, vars, digits, filter_map]; rfl
  have pd : (Pairs.dict (Z ++ [p]) ++ Seats.dict B).Perm (Pairs.dict (O ++ [p]) ++ _) := (po.symm.map _).append_right _
  obtain ⟨_, _, s₀⟩ := sits_zero G
  refine (Does.squares O rest p G ⟨j1, o, lanes⟩ (tok ▸ subset_cons_self ..) (fun v m k =>
    (nodup_append.1 far).2.2 v k v ((po.map _).subset m) rfl)
    (V.of_perm pd) (base ▸ split.trans po.symm) (is _ _ _ s₀).1 axes).mono fun y l ⟨e, a, ax, u, ha⟩ => ?_
  rw [u, if_neg fun m => (nodup_cons.1 far.of_append_left).1 (tok ▸ mem_cons_of_mem _ m)]
  refine ⟨⟨e, tok ▸ ax⟩, fun x sp => (ha x _ ((is x _ _ (sp.sits G ((Seats.spells.mono
    (subset_append_right ..)).append s))).mono pd.subset)).congr
    fun _ e m => ?_⟩
  rw [Tally.mark, if_neg one, val_full m.ok, base, digits, others]
theorem Spells.pairs {D ixs gs} (Z : Pairs) (s : Z.dict ⊆ D) (h : Spells D ixs gs) :
    Spells D (.on (Z.map (·.1)) :: ixs) (Z.map (·.2) :: gs) :=
  .run Z.dict s Pairs.vars_dict.symm Pairs.axes_dict.symm h
theorem Pairs.valid {Z : Pairs} {A vs l} (h : Z.Sized) (a : Z.map (·.2) = A) (v : Z.map (·.1.name) = vs) [Names A l]
    (n : (vs ++ [1, 0, 2, 3]).Nodup ∧ ((l ++ ("slot" :: "card" :: spanNames ++ ["pos"])).map stem).Nodup := by decide +kernel) :
    Dict.Valid (Z.dict ++ Seats.dict B) :=
  have : Listed Z.dict vs l := ⟨by simp [dict, ← v, comp_def], by rwa [axes_dict, a], forall_mem_map.2 fun q m =>
    (mul_one _).trans (h q m)⟩
  Dict.valid _ n
omit [Setting] [Booked] [Seats B] in
theorem markOf_eq [Timed] {i k} : let T := Every.tally M.settings Timed.order (i, k)
    markOf B (i, k) = T.mark (siteCount i k ⟨⟨.cell, i, siteKey k⟩, B.token ++ T.ixs⟩) := by
  simp only [markOf, Every.markOn, siteCount, siteKey]; split_ifs <;> rfl
variable [Timed] {l : Log} {i k : ℕ} {c : Noted}
theorem Site.of (h : Site B l i k t c) (g : ∀ planes, counts (i, k) → Site B l i k t [(t.table.id, planes)] →
    Halves B (Seats.groups B ++ siteGroups k) i k t planes) : CountsAt B l i k t c := ⟨_, h.1, by
  have := h.clamped.marks; split at this
  · rwa [if_pos ‹_›]
  · obtain ⟨planes, rfl, -⟩ := this; rw [if_neg ‹_›]; exact ⟨_, rfl, g _ (decide_eq_true ‹_›) h⟩⟩
theorem Site.keys [S : Short] (few : dims.heads ∣ 8) (o : Timed.order (i, 1) = (Ten.site M.settings i 1).order) (h :
    Site B l i 1 t c) :
    CountsAt B l i 1 t c := h.of fun planes one h => by
  have := Seats.spans B
  have : Names tokens _ := (inferInstance : Names (card :: slot :: (Outline.spanAxes ++ [Model.pos])) _)
  have c := h.clamped; have w := h.width; rw [Halves, markOf_eq]; replace one := of_decide_eq_true one
  obtain ⟨a₀, a₁, a₂, u⟩ : ∃ a b c, heads = [a, b, c] := ⟨_, _, _, S.heads⟩
  obtain ⟨c₀, c₁, v⟩ : ∃ a b, coordinate = [a, b] := ⟨_, _, rfl⟩
  have z := entries_sized; have : Names keyAxes _ := (inferInstance : Names (heads ++ pair :: coordinate) _)
  have ax : keyAxes = [a₀, a₁, a₂, pair, c₀, c₁] := by rw [keyAxes, u, v]; rfl
  rw [ax] at z this; rw [siteGroups, if_pos rfl, u, v] at c ⊢
  refine Does.halvings S.turned (Ten.entries.zip [a₀, a₁, a₂, pair, c₀]) (Ten.lane, c₁) _ z (Pairs.valid z (A :=
    [a₀, a₁, a₂, pair, c₀, c₁]) rfl
    (vs := [126, 127, 128, 13, 129, 125]) rfl) (Names.nodup (piece :: tokens ++ [a₀, a₁, a₂, pair, c₀, c₁])) ?_ rfl ?_ one c
  · refine .pairs ((Ten.entries.take 3).zip [a₀, a₁, a₂]) ?_ (.pairs [(Llama.pA, pair)] ?_ (.pairs [(⟨1, 129⟩, c₀), (Ten.lane,
      c₁)] ?_ .nil)) <;>
      simp [Pairs.dict, Ten.entries, Ten.thirds]
  · have : KL.volume (KL.tops Ten.entries) = dims.heads * 4 := by
      rw [← Ten.thirds_volume (k := 126) (n := dims.heads) Ten.Dims.sizes.2.2.1.1]; simp [Ten.entries, KL.volume, KL.tops]
    have z : (range 3).findIdx (fun i => 32 % KL.volume (KL.tops (Ten.entries.drop i)) = 0) = 0 := by
      simp [range_succ, findIdx_cons, this, Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_right few 4)]
    simp only [o, S.rows, Ten.site, Ten.onEntries, z, w, siteWidth, one_ne_zero, if_false, if_true, drop_zero, take_zero,
      reverse_nil, append_nil]; rfl
theorem Site.channels (flat : M.turned = false) (o : Timed.order (i, k) = laidOrder Ten.channels (siteWidth i k) M.rows) (h :
    Site B l i k t c)
    (k1 : k ≠ 1 := by decide) : CountsAt B l i k t c := h.of fun planes one h => by
  have := Seats.spans B
  have : Names tokens _ := (inferInstance : Names (card :: slot :: (Outline.spanAxes ++ [Model.pos])) _)
  have c := h.clamped; have w := h.width; rw [Halves, markOf_eq]; replace one := of_decide_eq_true one
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, u⟩ : ∃ a b c d e f, Model.channels = [a, b, c, d, e, f] := ⟨_, _, _, _, _, _, rfl⟩
  have z := channels_sized; have : Names Model.channels _ := inferInstance
  obtain ⟨b, s⟩ : ∃ b, Ten.site M.settings i k = Ten.onChannels t.table.width b := by
    simp only [Ten.site, w, siteWidth, k1, if_false]; split <;> exact ⟨_, rfl⟩
  simp only [Every.tally, o, ← w]
  rw [siteGroups, if_neg k1, s, u] at c ⊢; rw [u] at z this; rw [s] at one
  exact Does.halvings flat (Ten.channels.zip [a₀, a₁, a₂, a₃, a₄]) (Ten.lane, a₅) _ z (Pairs.valid z (A :=
    [a₀, a₁, a₂, a₃, a₄, a₅]) rfl
    (vs := [120, 121, 122, 123, 124, 125]) rfl) (Names.nodup (piece :: tokens ++ [a₀, a₁, a₂, a₃, a₄, a₅]))
    (.pairs (_ ++ [_]) (subset_append_left ..) .nil) rfl rfl one c
end Readable.Direct
