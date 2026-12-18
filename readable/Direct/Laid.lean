-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the layout reads of the weights, and that the committed matrix holds any tensors. -/
import Direct.Cell
import KL.BridgeKlvOnto
namespace Readable
open KL Bridge Function Model
variable {p : ℕ} [Big p]

theorem find_spot {spots : List Spot} {cards rows run} {E rest : List Entry} (h : apart spots cards rows) (perm : E.Perm (spots.map (·.entry cards run))) {x} (m : x ∈ spots) :
    (E ++ rest).find? (·.n = x.name) = some (x.entry cards run) := by
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun y : Entry => y.n = x.name).2 ⟨_, perm.mem_iff.2 (List.mem_map_of_mem m), decide_eq_true rfl⟩)
  obtain ⟨y, k, rfl⟩ := List.mem_map.1 (perm.mem_iff.1 (List.mem_of_find?_eq_some f))
  have : y = x := by_contra fun ne => @List.Pairwise.forall _ (·.name ≠ ·.name) _ ⟨fun _ _ => Ne.symm⟩ ((of_decide_eq_true h).2.imp And.left) _ k _ m ne (of_decide_eq_true (List.find?_some f :))
  rw [List.find?_append, f, this]; rfl
theorem entry_axes {x : Spot} {cards run} (h : x.fits cards run) : KL.tops (x.entry cards run).axes = tops x.sizes := by
  rw [← (of_decide_eq_true h).1.2]; exact List.ext_getElem (by simp [KL.tops, tops, Entry.axes, Spot.entry]) (by simp [KL.tops, tops, Entry.axes, Spot.entry])
/-- Bridge.onto_ok's conclusion, without word and zeros. -/
def HoldsAny (p : ℕ) [Big p] (shape : List ℕ) (laid : List Entry) : Prop := ∀ T : Spec.Tensors, (∀ i k l, 2 * |T i k l| < Spec.prime) →
  ∃ w : List ℕ → ZMod p, clip shape w = w ∧ Agree laid (tensors .weight laid w) T
theorem holdsAny (pr : (p : ℤ) = Spec.prime) {spots : List Spot} {cards rows run a b} {E rest : List Entry} (f : ∀ x ∈ spots, x.fits cards run) (g : apart spots cards rows)
    (perm : E.Perm (spots.map (·.entry cards run))) (guard : ∀ x ∈ rest, x.n.kind = .guard) (room : (∀ x ∈ spots, cards * x.limb.prod * run ≤ a + 1) ∧ rows ≤ b + 1) : HoldsAny p [a, b] (E ++ rest) := fun T small => by
  classical
  obtain ⟨w, c, h⟩ := spots_onto f g room fun x n =>
    if k : ∃ l, In l (tops x.sizes) ∧ KL.flat (tops x.sizes) l = n then (T x.name.layer x.name.key k.choose : ZMod p) else 0
  refine ⟨w, c, fun x u l hl => ?_⟩
  obtain ⟨u, kind⟩ := List.mem_filter.1 u
  obtain ⟨q, m, rfl⟩ := List.mem_map.1 (perm.mem_iff.1 ((List.mem_append.1 u).resolve_right fun m => by simp [guard x m] at kind))
  rw [entry_axes (f q m)] at hl
  have k : ∃ l', In l' (tops q.sizes) ∧ KL.flat (tops q.sizes) l' = KL.flat (tops q.sizes) l := ⟨l, hl, rfl⟩
  rw [tensors, ← (of_decide_eq_true kind).1]; erw [Spot.read (f q m) (find_spot g perm m)]
  rw [if_pos hl, h _ m _ (KL.flat_lt hl), dif_pos k, KL.flat_inj k.choose_spec.1 hl k.choose_spec.2]
  exact least_cast (pr ▸ small ..)
theorem guardLaid_kind [Outline] : ∀ x ∈ guardLaid, x.n.kind = .guard := by simp [guardLaid, guardSpots, rawSpots, rawSpot, spot, Spot.entry]
theorem mem_lookup {α} {l : List (String × α)} {k v} (h : l.lookup k = some v) : (k, v) ∈ l := let ⟨_, _, a, _⟩ := List.lookup_eq_some_iff.1 h; a ▸ List.mem_append_right _ (.head _)
section
variable (names : List (String × Spec.Nm × List ℕ)) (filed : List (String × List Shape)) (layout : List Kept) (limb : List ℕ) (cards run rows : ℕ) (E : List Entry)
/-- E has the entries of these tensors. -/
structure Laying : Prop where
  kinds : ∀ q ∈ names, q.2.1.kind = .weight ∧ q.2.1.key ≠ "unused" ∧ q.2.1.key ≠ "tidy"
  perm : E.Perm (((spotsOf names filed layout limb).map (·.2)).map (·.entry cards run))
structure Fitting : Prop where
  (fits : ∀ q ∈ spotsOf names filed layout limb, q.2.fits cards run) (apart : apart ((spotsOf names filed layout limb).map (·.2)) cards rows)
  (nodup : (names.map (·.1)).Nodup) (all : (names.map (·.1)).Perm ((outline filed).flatten.map (·.1)))
variable {names filed layout limb cards run rows E}
theorem spotsOf_named {q} (m : q ∈ spotsOf names filed layout limb) : (q.1, q.2.name, q.2.sizes) ∈ names ∧ q.2.limb = limb := by
  simp only [spotsOf, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at m
  obtain ⟨_, -, _, -, _, a, rfl⟩ := m; exact ⟨mem_lookup a, rfl⟩
theorem Fitting.found (fit : Fitting names filed layout limb cards run rows) {oracles} (alike : outline oracles = outline filed) {q} (m : q ∈ names) :
    names.lookup q.1 = some q.2 ∧ ∃ o ∈ oracles, ∃ x ∈ o.2, x.name = q.1 := by
  obtain ⟨v, f⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨q, m, beq_self_eq_true _⟩)
  refine ⟨by rw [f, List.inj_on_of_nodup_map fit.nodup m (mem_lookup f) rfl], ?_⟩
  obtain ⟨_, u, e⟩ := List.mem_map.1 ((alike ▸ fit.all :).mem_iff.1 (List.mem_map_of_mem m)); obtain ⟨_, u, v⟩ := List.mem_flatten.1 u
  obtain ⟨o, u', rfl⟩ := List.mem_map.1 u; obtain ⟨x, v', rfl⟩ := List.mem_map.1 v; exact ⟨o, u', x, v', e⟩
namespace Laying
variable (h : Laying names filed layout limb cards run E)
include h
theorem mem {x} (m : x ∈ E) : ∃ q ∈ spotsOf names filed layout limb, q.2.entry cards run = x := by
  have := h.perm.mem_iff.1 m; rwa [List.map_map, List.mem_map] at this
theorem named {x} (m : x ∈ E) : x.n.kind = .weight ∧ x.n.key ≠ "unused" ∧ x.n.key ≠ "tidy" := by obtain ⟨q, k, rfl⟩ := h.mem m; exact h.kinds _ (spotsOf_named k).1
variable [Outline]
theorem only_guard : Layout.only ⟨[], [E ++ guardLaid]⟩ .guard = [guardLaid] := by
  simp only [Layout.only, List.map, List.filter_append]
  rw [List.filter_eq_nil_iff.2 fun x m => by simp [(h.named m).1], List.filter_eq_self.2 fun x m => decide_eq_true (guardLaid_kind x m), List.nil_append]
theorem tidy_nil : neat (E ++ guardLaid) = [] := List.filterMap_eq_nil_iff.2 fun x m => if_neg fun c => (List.mem_append.1 m).elim
  (fun m => (h.named m).2.2 c.2.1) fun m => by simp [guardLaid_kind x m] at c
theorem empty_nil (d) : Layout.empty ⟨[], [E ++ guardLaid]⟩ d = [] := List.filterMap_eq_nil_iff.2 fun x m => by
  split; swap; · rfl
  cases d; swap; · cases m
  obtain ⟨m, c⟩ := List.mem_filter.1 m
  rcases List.mem_append.1 m with m | m
  · exact absurd ‹_› (h.named m).2.1
  · simp [guardLaid_kind x m] at c
theorem whole_iff (b : Spec.Branch) (w : List ℕ → ZMod p) : Whole ⟨[], [E ++ guardLaid]⟩ [b] w ↔ b.Format (tensors .weight (E ++ guardLaid) w) := by
  simp only [Whole, Bridge.Format, Branched, Layout.at, h.empty_nil]; simp [Bridge.Tidy, Layout.branch, Layout.tidy, h.tidy_nil]
theorem tensors_zero (kind) : tensors kind (E ++ guardLaid) (0 : List ℕ → ZMod p) = 0 := funext₃ fun i key l => by
  simp only [tensors, Bridge.read]; cases f : List.find? _ (E ++ guardLaid); · simp
  obtain ⟨x, c, r, rfl⟩ : ∃ (x : Spot) (c r : ℕ), x.entry c r = ‹Entry› := (List.mem_append.1 (List.mem_of_find?_eq_some f)).elim
    (fun m => let ⟨_, _, e⟩ := h.mem m; ⟨_, _, _, e⟩) fun m => let ⟨_, _, e⟩ := List.mem_map.1 m; ⟨_, _, _, e⟩
  have : prodF (fun _ => (0 : List ℕ → ZMod p)) 0 (x.term c r).fs = fun _ => 0 := by funext e; unfold Spot.term; dsimp only; split <;> simp [prodF, Head.val]
  simp [Spot.entry, sumT, Term.val, this, sumOver_zero]
variable (fit : Fitting names filed layout limb cards run rows)
include fit
theorem spot_reads {q} (m : q ∈ spotsOf names filed layout limb) (w : List ℕ → ZMod p) (l) : tensors .weight (E ++ guardLaid) w q.2.name.layer q.2.name.key l =
    if In l (tops q.2.sizes) then (w (q.2.cell cards run (KL.flat (tops q.2.sizes) l))).valMinAbs else 0 := by
  have := Spot.read (fit.fits q m) (find_spot (rest := guardLaid) fit.apart h.perm (List.mem_map_of_mem m)) w l
  rw [tensors, ← (h.kinds _ (spotsOf_named m).1).1, this]; split <;> simp
/-- **What the function reads** of tensor j of oracle i, for any cut of the axes with the same rows and columns. -/
theorem read {oracles} (alike : outline oracles = outline filed) {i j : ℕ} {o x k} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : layout[i]? = some k) :
    ∃ name indices, names.lookup x.name = some (name, indices) ∧ KL.volume (tops indices) = volume x.rows * volume x.columns * limb.prod ∧
      volume x.rows = cards * k.tensors[j]!.rows ∧ ∀ (w : List ℕ → ZMod p) l, tensors .weight (E ++ guardLaid) w name.layer name.key l =
        if In l (tops indices) then (w (k.limb cards run j (volume x.columns) limb.prod (KL.flat (tops indices) l))).valMinAbs else 0 := by
  have u := congrArg (·[i]?) alike; simp only [outline, List.getElem?_map, ho, Option.map_some] at u
  obtain ⟨o', ho', u⟩ := Option.map_eq_some_iff.1 u.symm
  replace u := congrArg (·[j]?) u; simp only [List.getElem?_map, hx, Option.map_some] at u
  obtain ⟨x', hx', u⟩ := Option.map_eq_some_iff.1 u; simp only [Prod.mk.injEq] at u
  obtain ⟨q, m, e⟩ := List.mem_map.1 (fit.all.mem_iff.2 (show x.name ∈ _ from alike ▸ List.mem_map.2 ⟨_, List.mem_flatten.2
    ⟨_, List.mem_map_of_mem (List.mem_of_getElem? ho), List.mem_map_of_mem (List.mem_of_getElem? hx)⟩, rfl⟩))
  have f := e ▸ (fit.found rfl m).1
  have s : (x'.name, { spot q.2.1 x' q.2.2 k j with limb }) ∈ spotsOf names filed layout limb := List.mem_flatMap.2 ⟨(o', k), List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨ho', hk⟩),
    List.mem_filterMap.2 ⟨(x', j), List.mem_zipIdx_iff_getElem?.2 hx', by simp only [u.1, f]; rfl⟩⟩
  have g := fit.fits _ s; have r := (of_decide_eq_true g).2.2.1.1
  exact ⟨_, _, f, by rw [← u.2.1, ← u.2.2]; exact (Spot.size g).trans (congrArg (· * _ * _) r.symm), u.2.1 ▸ r, u.2.2 ▸ h.spot_reads fit s⟩
variable (pr : (p : ℤ) = Spec.prime) {a b : ℕ} (room : cards * limb.prod * run ≤ a + 1 ∧ rows ≤ b + 1)
include pr room
theorem onto : HoldsAny p [a, b] (E ++ guardLaid) :=
  holdsAny pr (List.forall_mem_map.2 fit.fits) fit.apart h.perm guardLaid_kind ⟨List.forall_mem_map.2 fun _ m => (spotsOf_named m).2 ▸ room.1, room.2⟩
omit [Outline] in
theorem onto_one {x} (u : x ∈ E) : HoldsAny p [a, b] [x] := by
  obtain ⟨q, m, rfl⟩ := h.mem u
  exact holdsAny (spots := [q.2]) (rest := []) pr (List.forall_mem_singleton.2 (fit.fits q m)) (by simpa [Readable.apart] using List.all_eq_true.1 (of_decide_eq_true fit.apart).1 _ (List.mem_map_of_mem m))
    (.refl _) nofun ⟨List.forall_mem_singleton.2 ((spotsOf_named m).2 ▸ room.1), room.2⟩
end Laying
end

/-! ## The model in integers -/
variable [M : Model]
theorem names_kind : ∀ q ∈ weightNames, q.2.1.kind = .weight ∧ q.2.1.key ≠ "unused" ∧ q.2.1.key ≠ "tidy" := by
  refine List.forall_mem_cons.2 ⟨by simp, List.forall_mem_cons.2 ⟨by simp, List.forall_mem_flatMap.2 fun i _ => List.forall_mem_map.2 ?_⟩⟩
  simp only [Ten.ranges, Ten.Block.halves, Ten.Half.ranges, Ten.ranged]
  cases (M.settings.block (i + 1)).router <;> simp <;> split <;> simp
theorem spot_named {q} (m : q ∈ modelSpots) : (q.1, q.2.name, q.2.sizes) ∈ weightNames := (spotsOf_named m).1
theorem model_laying : Laying weightNames filedOracles modelLayout [] M.cards (M.rowLength / M.cards) modelLaid :=
  ⟨names_kind, by rw [List.map_map]; exact (List.perm_insertionSort ..).map _⟩
theorem laid_perm : modelLaid.Perm ((modelSpots.map (·.2)).map (·.entry M.cards (M.rowLength / M.cards))) := model_laying.perm
theorem laid_mem {x} (m : x ∈ modelLaid) : ∃ q ∈ modelSpots, q.2.entry M.cards (M.rowLength / M.cards) = x := model_laying.mem m
theorem only_guard : laidOut.only .guard = [guardLaid] := model_laying.only_guard
theorem branch_zero (w : List ℕ → ZMod p) : laidOut.branch w = 0 := by simp [Layout.branch, laidOut]
theorem tidy_nil : laidOut.tidy = [] := model_laying.tidy_nil
theorem empty_nil (d) : laidOut.empty d = [] := model_laying.empty_nil d
/-- The weights' tensors, as the function reads them. -/
abbrev weightsIn (w : List ℕ → ZMod p) : Spec.Tensors := tensors .weight (modelLaid ++ guardLaid) w
/-- The goal of the model's commit proof is the format of these. -/
theorem whole_iff (b : Spec.Branch) (w : List ℕ → ZMod p) : Whole laidOut [b] w ↔ b.Format (weightsIn w) := model_laying.whole_iff b w
theorem tensors_zero (kind) : tensors kind (modelLaid ++ guardLaid) (0 : List ℕ → ZMod p) = 0 := model_laying.tensors_zero kind
/-- In the place of Bridge.blank_ok, for a blank of zeros. -/
theorem zero_lies (shape) {blank : Ends.Blank} (h : ∀ q ∈ blank, q.2.2 = 0) : let laid := modelLaid ++ guardLaid; ∃ w : List ℕ → ZMod p, (clip shape w = w ∧ Bridge.Tidy (neat laid) w) ∧
    ∃ W, Ends.Lies blank W ∧ W.weights = tensors .weight laid w ∧ W.guard = tensors .guard laid w :=
  ⟨0, ⟨funext fun _ => ite_self _, by rw [model_laying.tidy_nil]; nofun⟩, 0,
    ⟨by simp [Spec.prime], fun q m => ⟨fun _ _ => by rw [h q m]; exact dvd_zero _, fun _ _ => rfl⟩⟩, (tensors_zero _).symm, (tensors_zero _).symm⟩
variable (fit : modelFits)
include fit
theorem model_fitting : Fitting weightNames filedOracles modelLayout [] M.cards (M.rowLength / M.cards) (M.cards * modelFrame.rows.sum) :=
  let ⟨⟨a, b⟩, ⟨e, _⟩, c, d⟩ := of_decide_eq_true fit; ⟨List.all_eq_true.1 a, b, c, e ▸ d⟩
theorem name_found {q} (m : q ∈ weightNames) : weightNames.lookup q.1 = some q.2 ∧ ∃ o ∈ modelOracles, ∃ x ∈ o.2, x.name = q.1 :=
  (model_fitting fit).found (of_decide_eq_true fit).2.1.1 m
theorem weights_read {oracles} (alike : outline oracles = outline modelOracles) {i j : ℕ} {o x k} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : modelLayout[i]? = some k) :
    ∃ name indices, weightNames.lookup x.name = some (name, indices) ∧ KL.volume (tops indices) = volume x.rows * volume x.columns ∧
      (volume x.rows = M.cards * k.tensors[j]!.rows ∧ 0 < volume x.rows * volume x.columns) ∧ ∀ (w : List ℕ → ZMod p) l, weightsIn w name.layer name.key l =
        if In l (tops indices) then (w (k.entry M.cards (M.rowLength / M.cards) j (volume x.columns) (KL.flat (tops indices) l))).valMinAbs else 0 := by
  obtain ⟨_, _, a, b, c, d⟩ := model_laying.read (p := p) (model_fitting fit) (alike.trans (of_decide_eq_true fit).2.1.1) ho hx hk
  rw [List.prod_nil, mul_one] at b; exact ⟨_, _, a, b, ⟨c, b ▸ volume_pos _⟩, Kept.limb_one .. ▸ d⟩
variable (pr : (p : ℤ) = Spec.prime) {a b} (room : M.rowLength ≤ a + 1 ∧ M.cards * modelFrame.rows.sum ≤ b + 1)
include pr room
theorem weights_onto : HoldsAny p [a, b] (modelLaid ++ guardLaid) :=
  model_laying.onto (model_fitting fit) pr ⟨by simpa using (Nat.mul_div_le ..).trans room.1, room.2⟩
theorem weight_onto {x} (u : x ∈ modelLaid) : HoldsAny p [a, b] [x] :=
  model_laying.onto_one (model_fitting fit) pr ⟨by simpa using (Nat.mul_div_le ..).trans room.1, room.2⟩ u
end Readable
