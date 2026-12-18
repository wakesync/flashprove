-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- State space blocks by groups: sums cross to the card of their group, and results go back. -/
import Direct.MenuSuperMix
import Direct.MenuFarGeo
import KL.ReachSuperBody
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function
open KL.Menu (Depth)
open scoped Classical
open KL.Super.Hybrid (d group head after mixing mixer kindAt switch number added least)
open KL.Super.Mamba (last)
open KL.Super.Axis (byte)
open KL.Reach (Deal room)
open KL.Reach.MambaRules (keyUp yonder mine)
open Nemotron (tok each cell)
open Readable.Menu.Far (upper)
open Mamba (sideD stateD upD farKeys farBounds geoFar keyUpper upper_size)
local notation "up" => KL.Reach.MambaRules.up
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [S : Classy room] [Menu.Reach] [Deal] {layer : String} {i : ℕ} [Y : LayerNo layer i]
  {H : Known} {K : Masks} {Z : Zone} {x : Both} {w : String → Tensor.V} {old into : Menu.Stream.V} {r : KL.Super.Hybrid.Source} {y : Atom.V} {m : Menu.View} {n : Nm} {a b : Tensor.V}
  {kind key : String} {p : Prop} {D : Dict} {e : Env}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
abbrev groupMask : Nm := ⟨.weight, 0, "mask/group*"⟩
abbrev farMasks' (i : ℕ) (kind : String) : Masks := (under i kind KL.Super.Hybrid.Far.storedKeys).also [(up, groupMask), (keyUp, groupMask)]
/-- All cards that tokens come from are live. -/
abbrev farZone (layer : String) (p : Prop) : Zone := (zoneAt layer p).without ["upper", "keyupper"]
abbrev otherCard : Axis := axis "other_card" M.cards
abbrev groupAxis : Axis := axis "group" 8
abbrev farHeads : Axes := @mixerHeads farBounds
abbrev oD : Var × Axes := (yonder, [otherCard])
omit Y
instance : Stands yonder [otherCard] 213 := ⟨rfl, by simp [axis, deal_sizes]⟩
instance : Stands up [card] 210 := ⟨rfl, by simp [far_axes]⟩
instance : Stands yonder [upper] 213 := ⟨rfl, by simp [upper_size]⟩
instance : Stands up [otherCard] 210 := ⟨rfl, by simp [axis, deal_sizes]⟩
instance : (farZone layer p).Marks channels := .without (by rw [S.channels]; simp [channelTail, boundedOf, axis])
instance : (farZone layer p).Marks [boundedOf "group" 8] := .without (by simp [boundedOf, axis])
instance : (farZone layer p).Marks [boundedOf "member0" 8] := .without (by simp [boundedOf, axis])
theorem off_upper (D : Dict) {vs l} [h : Listed D vs l] (no : stem "upper" ∉ l.map stem ∧ stem "keyupper" ∉ l.map stem := by decide +kernel) :
    (farZone layer p).Inside (zoneAt layer p) D := Zone.without_inside fun u m k => by
  have := h.names.sub.subset (List.mem_map_of_mem m); simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with k | k <;> rw [k] at this; exacts [no.1 this, no.2 this]
theorem Weighs.far (G : Dict) {vs l} [Listed G vs l] (W : Weighs (zoneAt layer p) x n (G.map (·.2)) a)
    (no : stem "upper" ∉ l.map stem ∧ stem "keyupper" ∉ l.map stem := by decide +kernel) : Zoned (farZone layer p) x G a ((Spec.Ex.leaf n (each G.vars)).val x.W) :=
  (W.on G _ (spells_each G rfl fun _ => id) (List.flatMap_def ▸ fun _ => id)).inside (off_upper G no)
theorem var_ne {u v : Var} (h : (u.name == v.name) = false := by rfl) : u ≠ v := fun e => by simp [e] at h
theorem val_off {z : Spec.Ex} {W v j} (h : v ∉ z.free) : z.val W (update e v j) = z.val W e := Ex.val_free _ fun u m => update_of_ne (by rintro rfl; exact h m) ..
variable (far : Depth.far) (u : p → Up layer "super" "state_space")
include Y far u
theorem group_lit (h : p) {j} (lt : j < 8) : Lit "group" j := O.groups far i Y.lt (Y.name ▸ u h) j lt
theorem group_along (h : p) {η} (r : InRange η) : (farZone layer p).Along [groupAxis] η :=
  List.forall_mem_singleton.2 ((Zone.Marks.lit (Z := farZone layer p) (name := "group") (n := 8) (mask := "group") h (r groupAxis (by decide))).2 (group_lit far u h (r groupAxis (by decide))))
theorem group_one (h : PlainWording x) (k : p) (o : Ok e) {v : Var} (top : v.top = 7) : (Spec.Ex.leaf groupMask [.on [v]]).val x.W e = 1 := by
  have : Stands v [groupAxis] v.name := ⟨rfl, by rw [top]; rfl⟩
  obtain ⟨η, m⟩ := (Dict.valid [(v, [groupAxis])] ⟨by simp, by decide +kernel⟩).place o
  exact (h.gate_group (Z := farZone layer p) (name := "group") k η e m).trans (if_pos (group_along far u k m.range))
theorem zn_far (ok : Deal.ok) : @Mamba.Zn _ _ farBounds (farZone layer p) :=
  have g : (@Hybrid.Bounds.group farBounds) = boundedOf "upper" 8 "group" := by unfold farBounds Far.byGroups upper; dsimp only; rw [deal_sizes.1]; rfl
  @Mamba.Zn.mk _ _ farBounds _ inferInstance (g ▸ ⟨(marks_bounded (layer := layer) (p := p)).sized, fun h => List.forall_mem_singleton.2 fun j lt =>
      iff_of_true (Zone.without_free (.head _) _) (List.forall_mem_singleton.2 (group_lit far u h (lt (by decide : 0 < 8))))⟩)
    (inferInstanceAs (Zone.Marks _ [boundedOf "member0" 8])) <| by
      rw [(Mamba.text_far ok).1, (Mamba.text_far ok).2]
      exact List.forall_mem_cons.2 ⟨Zone.without_free (.head _), (List.forall_mem_append (l₁ := [slot, span, Model.pos])).2 ⟨KindZone.all [slot, span, Model.pos],
        List.forall_mem_cons.2 ⟨Zone.without_free (.tail _ (.head _)), KindZone.all [Mamba.keySeat, keySpan, Model.key]⟩⟩⟩
omit far u in
theorem fit_home [KindZone Z] [Z.Marks channels] [Z.Marks [boundedOf "group" 8]] [Z.Marks [boundedOf "member0" 8]] (h : PlainWording x)
    (k : kind ∈ ["state_space", "narrow", "wide"]) (e : Z.up = Up layer "super" kind) :
    Fit' (farMasks' i kind) Z x (gD :: mD :: Mamba.cD :: sideD :: stateD :: tapD :: bD :: oD :: (farKeys.tail ++ rowDict room)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl <;>
    exact ((((((((((((Fit'.tokens (fun q _ => e ▸ switch_is h _ (by decide) q) (of_decide_eq_true (by computes))).cons h.gate_wide.masked).plain
      _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).cons h.gate_member.masked).cons h.gate_group.masked
abbrev farDict : Dict := upD :: (keyUp, [keyUpper]) :: gD :: mD :: Mamba.cD :: sideD :: stateD :: tapD :: bD :: oD :: (farKeys.tail ++ rowDict room)
omit u in
theorem fit_far (h : PlainWording x) (k : kind ∈ ["state_space", "narrow", "wide"]) (u : Up layer "super" kind → Up layer "super" "state_space") :
    Fit' (farMasks' i kind) (farZone layer (Up layer "super" kind)) x farDict := by
  have g {v : Var} {c : Axis} (top : v.top = 7) (s : c.name ∈ ["upper", "keyupper"]) : Gate (farZone layer (Up layer "super" kind)) v [c] ((Spec.Ex.leaf groupMask [.on [v]]).val x.W) :=
    fun q η e m => (group_one far u h q m.ok top).trans (if_pos (show Zone.Along _ [c] η from List.forall_mem_singleton.2 (Zone.without_free s _))).symm
  have f := fit_home (Z := farZone layer (Up layer "super" kind)) h k rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl <;> exact (f.cons (g rfl (.tail _ (.head _))).masked).cons (g rfl (.head _)).masked
/-- 1 where the indices on two axes are the same. -/
def Ties (a : Tensor.V) (b c : Axis) : Prop := ∀ x D u v, (u, [b]) ∈ D → (v, [c]) ∈ D → Is x D a fun e => if e u = e v then 1 else 0
/-- The card's group of a weight. -/
theorem own_far {tie} (t : Ties tie card groupAxis) (F : Dict) {vs l} [Listed (gD :: F) vs l] (W : Weighs (zoneAt layer p) x ⟨.weight, ι, key⟩ ((gD :: F).map (·.2)) a)
    (f : Fit' K (farZone layer p) x farDict) (s : F ++ Seats.dict room ⊆ D) (V : Dict.Valid (gD :: D))
    (no : stem "upper" ∉ l.map stem ∧ stem "keyupper" ∉ l.map stem := by decide +kernel) : let y := Tensor.summed.V (tie * a) [groupAxis]
    Zoned (farZone layer p) x D (Tensor.named.V y "own" (Tensor.sized.V y false) false) ((K.sums (mine ι key F.vars)).val x.W) := by
  have z := (t x (gD :: D) room.card group (.tail _ (s (List.mem_append_right _ (by simp [Seats.dict])))) (.head _)).on.mul
    ((W.far (gD :: F) no).mono (List.cons_subset_cons _ (List.Subset.trans (List.subset_append_left ..) s)))
  exact (Zoned.sumsK (A := [groupAxis]) [gD] (z := .tie (var room.card) (var group) * KL.Super.matrix ι key (group :: F.vars)) (z.congr fun _ _ _ _ => by simp [KL.Super.matrix, Nemotron.weights, Dict.vars])
    V .rfl ⟨z.fair, fun η r k => (k.2 (group_along far u k.1 r)).elim⟩ (f.mono (by simp))).named
abbrev offCard : Dict := [onSlot, (room.span, [span]), (Spec.pos, [Model.pos])]
def crossed (j : ℕ) (r : KL.Super.Hybrid.Source) (key : String) (fs : List Var) : Spec.Ex :=
  KL.Reach.MambaRules.owned (KL.Super.timesCoded j (.leaf (r.name "features") ([.on [up], .on [room.slot], .on [room.span, Spec.pos]] ++ each [byte 3, d])) key (each (group :: fs)) d)
/-- The sums on the stream, on the card of their group. -/
theorem across_far {tie their} [Inner (zoneAt layer p) m] (t : Ties tie card groupAxis) (t' : Ties their upper otherCard) (F : Dict) {vs l} [Listed F vs l] (h : PlainWording x)
    (W : Weighs (zoneAt layer p) x ⟨.weight, ι, key⟩ ((gD :: F ++ [bD, dD]).map (·.2)) a) (f : Fit' K (zoneAt layer p) x [bD, dD]) (g : (K.find group).map (·.2) = some groupMask)
    (L : Local (zoneAt layer p) m x (wideDict room) (three :: channels) y ((r.features room).val x.W))
    (V : Dict.Valid ([bD, dD] ++ (gD :: F ++ (up, [card]) :: offCard)) := by exact Dict.valid _)
    (V' : Dict.Valid ([gD, (up, [otherCard])] ++ ((yonder, [upper]) :: F ++ Seats.dict room)) := by exact Dict.valid _)
    (no : stem "upper" ∉ ("group" :: l ++ ["card", "slot", "span", "pos"]).map stem ∧ stem "keyupper" ∉ ("group" :: l ++ ["card", "slot", "span", "pos"]).map stem := by decide +kernel) :
    Zoned (farZone layer p) x (upD :: F ++ Seats.dict room) (Tensor.summed.V (tie * their * Tensor.rename.V (times.V y a) [card] [otherCard]) [groupAxis, otherCard])
      ((K.sums (crossed ι r key F.vars)).val x.W) := by
  let q : Spec.Ex := .leaf (r.name "features") ([.on [up], .on [room.slot], .on [room.span, Spec.pos]] ++ each [byte 3, d])
  let z := (q * .leaf ⟨.weight, ι, key⟩ (each (Dict.vars (gD :: F ++ [bD, dD])))).sums (Dict.vars [bD, dD])
  have c {v : Var} (h : (v.name == 0) = false := by rfl) (e : Env) (j) : update e room.card j v = e v := update_of_ne (var_ne h) ..
  have c := fun e j => And.intro (c (v := byte 3) rfl e j) (And.intro (c (v := d) rfl e j) (And.intro (c (v := room.slot) rfl e j) (And.intro (c (v := room.span) rfl e j) (c (v := Spec.pos) rfl e j))))
  have l1 : Zoned (zoneAt layer p) x ([bD, dD] ++ (up, [card]) :: offCard) y ((K.sums q).val x.W) :=
    (L.on.pull (fun e => update e room.card (e up)) (fun η e k => ⟨k.range, k.ok.update (k.ok up), by
      have := k.same; simp [Seats.dict] at this ⊢; simp [this, c]; rfl⟩) (by simp [Dict.axes, Seats.dict])).congr fun _ _ _ _ => by simp [q, KL.Super.Hybrid.Source.features, tok, Batch.token, each, c]
  have ax := L.axes (B := room) [bD, dD] (by simp [Dict.axes]; rfl)
  have l2 : Zoned (farZone layer p) x ([(up, [card])] ++ (gD :: F ++ offCard)) (times.V y a) ((K.sums z).val x.W) :=
    ((W.onto [bD, dD] (gD :: F) _ _ l1 ⟨ax.1, List.Subset.trans ax.2 (by simp [Dict.axes, Seats.dict])⟩ rfl (by simp +contextual [List.subset_def, or_imp]) V f).inside
      (off_upper _ no)).mono (E := [(up, [card])] ++ (gD :: F ++ offCard)) (by in_dict)
  have l3 := l2.renameTo (A := [card]) (B := [otherCard]) (G' := [(up, [otherCard])]) (by simp [far_axes, axis, deal_sizes])
    (fun c j k => by
      cases List.mem_singleton.1 k; rw [axes_append] at j
      exact (List.mem_append.1 j).elim ((V.sub (List.sublist_append_right ..)).sides.1 _ (.head _)) (Names.disjoint [card] [slot, span, Model.pos] (by decide +kernel) _ (.head _))) (by simp [newName])
  let E : Dict := [gD, (up, [otherCard])] ++ ((yonder, [upper]) :: F ++ Seats.dict room)
  have l4 := (((t x E room.card group (by simp [E, Seats.dict]) (.head _)).on.mul (t' x E yonder up (by simp [E]) (by simp [E])).on).mul (l3.mono (E := E) (by simp only [E, Seats.dict]; in_dict)))
  have all (k : p) η (r : InRange η) : (farZone layer p).Along (Dict.axes [gD, (up, [otherCard])]) η :=
    List.forall_mem_cons.2 ⟨group_along far u k r _ (.head _), fun c j => KindZone.all [otherCard] (by decide +kernel) c j _⟩
  have l5 := Zoned.sums (A := [groupAxis, otherCard]) (γ := fun _ => 1) _ l4 V' .rfl ⟨l4.fair, fun η r k => (k.2 (all k.1 η r)).elim⟩ fun k η e j => (if_pos (all k η j.range)).symm
  have fresh : yonder ∉ F.vars := fun j => by have := (V'.sub (List.sublist_append_right ..)).vars; simp [Dict.vars] at this j; tauto
  refine (l5.pull (fun e => update e yonder (e up)) (fun η e k => ⟨k.range, k.ok.update (k.ok up), List.forall_mem_cons.2 ⟨by simpa using k.same _ (.head _), fun c j => ?_⟩⟩)
    (by simp [Dict.axes])).congr fun η e k j => ?_
  · rw [update_of_ne]; exact k.same c (.tail _ j)
    rintro e; exact List.Nodup.notMem (V'.sub (List.sublist_append_right ..)).vars (e ▸ List.mem_map_of_mem (f := Prod.fst) j :)
  have away : yonder ∉ (K.sums z).free := fun j => by
    have := Masks.free_sums _ j; free_simp [z, q, Dict.vars, List.map_append, List.map_cons, List.map_nil] at this fresh; simp [fresh, var_ne (u := yonder) (v := up), var_ne (u := yonder) (v := room.slot), var_ne (u := yonder) (v := room.span), var_ne (u := yonder) (v := Spec.pos),
      var_ne (u := yonder) (v := byte 3), var_ne (u := yonder) (v := d), var_ne (u := yonder) (v := group)] at this
  refine Finset.sum_congr rfl fun j hj => ?_
  have o := k.ok.update (v := group) (Nat.le_of_lt_succ (Finset.mem_range.1 hj)); have lt : e up < 8 := Nat.lt_succ_of_le (k.ok up)
  rw [Masks.val_masked, show K.masked group 1 = .leaf groupMask [.on [group]] * 1 by unfold Masks.masked; revert g; cases K.find group <;> simp +contextual,
    Ex.val_mul, group_one far u h ‹_ ∧ _›.1 o rfl]
  have s : update (update (update e yonder (e up)) group j) up (e up) = update (update e group j) yonder (e up) := by
    rw [update_comm var_ne _ _ e, update_eq_self_iff.2 (by rw [update_of_ne var_ne, update_of_ne var_ne])]
  simp [Spec.summed, Dict.vars, lt, s, val_off away, update_of_ne (var_ne (u := room.card) (v := yonder)), update_of_ne (var_ne (u := room.card) (v := up)),
    update_of_ne (var_ne (u := yonder) (v := up)), update_of_ne (var_ne (u := yonder) (v := group)), update_of_ne (var_ne (u := room.card) (v := group))]
  simp [z, q, KL.Super.timesCoded, KL.Super.times, Nemotron.weights, each, Dict.vars]
omit far u Y in
theorem summed_out {vs} (g f : Env → ℤ) (u : ∀ v ∈ vs, ∀ e i, g (update e v i) = g e) (e) : Spec.summed vs (fun e => g e * f e) e = g e * Spec.summed vs f e := by
  induction vs generalizing e with
  | nil => rfl
  | cons v vs ih => simp only [Spec.summed, ih fun w m => u w (.tail _ m), u v (.head _), Finset.mul_sum]
omit far u Y in
theorem tapped_far (ok : Deal.ok) [@Mamba.Zn _ _ farBounds Z] (F : Dict) {vs l} [Listed F vs l] {copy back} (f : Fit' K Z x farDict) (no : K.find Nemotron.Axis.tap = none)
    (T : Zoned Z x (tapD :: upD :: F ++ Seats.dict room) b ((K.sums (mine ι (key ++ "_taps") (F.vars ++ [Nemotron.Axis.tap]))).val x.W))
    (A : Zoned Z x (upD :: F ++ Seats.dict room) a ((Spec.Ex.leaf (Nemotron.cell ι copy) (tok room (up :: F.vars))).val x.W)) (R : Mamba.RecentFar (· = x) back)
    (V : Dict.Valid (farKeys ++ (tapD :: upD :: F ++ Seats.dict room)) := by exact Dict.valid _)
    (h : (∀ n ∈ vs, n ∉ [1, 2, 3, 210]) ∧ ((l ++ ["upper", "slot", "span", "pos"]).map stem).Nodup := by decide +kernel) :
    Zoned Z x (upD :: F ++ Seats.dict room) (Tensor.summed.V (b * Tensor.summed.V (back.recent * @earlier.V _ _ farBounds a) (@keys _ farBounds)) [tap])
      ((K.sums (Mamba.tappedFar ι key copy F.vars)).val x.W) := by
  let _ := farBounds; let _ := Mamba.far ι; let G := geoFar ι ok
  have e := Zoned.earlier (E := F) A (Mamba.still F h)
  have z := (((R x rfl).on.mono (E := farKeys ++ (tapD :: upD :: F ++ Seats.dict room)) (by in_dict)).mul (e.mono (E := farKeys ++ (tapD :: upD :: F ++ Seats.dict room)) (by show farKeys ++ (upD :: F ++ Seats.dict room) ⊆ _; in_dict))).sums' (A := keys) farKeys V
    (by rw [bare_eq Names.bare]; exact .of_eq G.axes.symm) Mamba.keys_free
  refine ((T.mul z).sums' (A := [tap]) [tapD] (V.sub (List.sublist_append_right ..)) .rfl (KindZone.all [tap])).congr fun η e k j => Finset.sum_congr rfl fun c hc => ?_
  have o := k.ok.update (v := Nemotron.Axis.tap) (Nat.le_of_lt_succ (Finset.mem_range.1 hc))
  rw [Masks.masked_none no]
  refine .trans ?_ (Mamba.val_sumsK (E := farKeys) (f.mono (by simp)) (V.sub (List.sublist_append_left ..)) Mamba.keys_free j.1 o).symm
  refine (summed_out _ _ (fun v j e i => val_off fun q => ?_) _).symm.trans (congrFun (congrArg _ (funext fun e => ?_)) _)
  · have := (Mamba.closedFar ι).w _ _ (Masks.free_sums _ q)
    refine V.sides.2 v ?_ j; revert this; frees [Mamba.tv, Free.token, Dict.vars, Seats.dict, List.map_cons, List.map_append, List.map_nil]
  · have := G.earlier F.vars e fun v j => h.1 _ ((Listed.vars (D := F)).subset (let ⟨q, i, e⟩ := List.mem_map.1 j; e ▸ List.mem_map_of_mem i))
    simp only [Ex.val_leaf, Masks.sums_mul, Ex.val_mul, Masks.sums_leaf]; rw [show vals e (Reach.MambaRules.earlier F.vars) = _ from this]; exact mul_left_comm ..
omit far u Y in
/-- The result, on the card that the token comes from. -/
theorem back_far {its own} [Inner (farZone layer p) m] [(farZone layer p).Marks farHeads] (t : Ties its groupAxis otherCard) (t' : Ties own card upper)
    (f : Fit' K (farZone layer p) x farDict) (h : NamedOn x n (Seats.groups room ++ [upD, mD, Mamba.cD].map (·.2)) (m.tokens ++ (farHeads ++ headChannels)) y) :
    Zoned (farZone layer p) x ([gD, mD, Mamba.cD] ++ Seats.dict room) (Tensor.summed.V (its * own * Tensor.rename.V y [card] [otherCard]) [otherCard, upper])
      ((K.sums (.sums [yonder, up] (.tie (var group) (var yonder) * .tie (var room.card) (var up) *
        .leaf n ([.on [yonder], .on [room.slot], .on [room.span, Spec.pos]] ++ each [up, head, Nemotron.Axis.channel])))).val x.W) := by
  have sp : Spells ([(yonder, [card])] ++ (upD :: mD :: Mamba.cD :: offCard)) ([.on [yonder], .on [room.slot], .on [room.span, Spec.pos]] ++ each [up, head, Nemotron.Axis.channel])
      (Seats.groups room ++ [upD, mD, Mamba.cD].map (·.2)) :=
    .append (g := [[card], [slot], position]) (S.position ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [Model.pos]) (by simp) (by simp) .nil)))
      (spells_each [upD, mD, Mamba.cD] rfl (by in_dict))
  have a := (h.on (Z := farZone layer p) sp (lights_tokens fun v j => .inl (List.mem_append_right [card] (List.mem_append_left (Dict.axes offCard) j :)))).renameTo
    (A := [card]) (B := [otherCard]) (G' := [oD]) (by simp [far_axes, axis, deal_sizes]) (have := Listed.names (D := upD :: mD :: Mamba.cD :: offCard); Names.disjoint _ [card]) (by simp [newName])
  let E : Dict := [oD, upD] ++ ([gD, mD, Mamba.cD] ++ Seats.dict room)
  have b := ((t x E group yonder (.tail _ (.tail _ (.head _))) (.head _)).on.mul (t' x E room.card up (by simp [E, Seats.dict]) (by simp [E])).on).mul
    (a.mono (E := E) (by simp only [E, Seats.dict]; in_dict))
  exact Zoned.sumsK (A := [otherCard, upper]) [oD, upD] (b.congr fun _ _ _ _ => by simp) (Dict.valid _) .rfl
    (.free b.fair (List.forall_mem_cons.2 ⟨KindZone.all [otherCard] (by decide +kernel) _ (.head _), List.forall_mem_singleton.2 (Zone.without_free (.head _))⟩)) (f.mono (by simp))
omit far u Y in
theorem copied {A z R post l names tabs} (E : Dict) [Kinded Z m] [Z.Marks A] (P : Plainly' K) (st : Stores y (m.tokens ++ A) a) (o : K.stored n ∧ z.free ⊆ Spec.varsOf (tok room E.vars))
    (s : ∀ x, H x → Fit' K Z x (E ++ Seats.dict room) ∧ Eqs Z x (E ++ Seats.dict room) a ((K.sums z).val x.W))
    (h : Tells (fun x => H x ∧ NamedOn x n (Seats.groups room ++ E.map (·.2)) (m.tokens ++ A) y) l names R tabs post)
    (q : (Readable.bare A).Perm E.axes := by exact .rfl) (V : (E ++ Seats.dict room).Valid := by exact Dict.valid _) :
    Tells H (.kept y n (Seats.groups room ++ E.map (·.2)) :: l) (n :: names) (fun x => x.Zero (K.rule (.leaf n (tok room E.vars) - z)) ∧ R x) tabs post :=
  .keptK V z (spells_with E rfl fun _ => id) st (st.laid Z (by rwa [← List.flatMap_def])) (spans_kind E q .rfl)
    ⟨o.1, .tok (fun q j k => P.lacks q j (by simp at k ⊢; omega)) E fun _ => .rfl, o.2⟩ s h
omit far u Y in
theorem makes_copy {A m'} [Inner Z m] [Inner Z m'] [Z.Marks A] (E : Dict) (no : ∀ v ∈ A, v.name ≠ "slot") (q : Readable.bare A ⊆ E.axes := by exact fun _ => id) :
    Makes (Menu.View.own.V m y) fun u => ∀ x, NamedOn x n (Seats.groups room ++ E.map (·.2)) (m'.tokens ++ A) y →
      Zoned Z x (E ++ Seats.dict room) u ((Spec.Ex.leaf n (tok room E.vars)).val x.W) := (makes_own' (Z := Z)).mono fun _ k _ h =>
  (h.eqs (spells_with E rfl fun _ => id)).stores (k _ _ h.bounded h.fair (.inr ⟨m', rfl, (Inner.big (Z := Z)).1⟩) no)
    (lights_tokens fun _ j => .inl (axes_append ▸ List.mem_append_left _ (q j)))
omit far u Y in
theorem lacks_far {names} (h : ∀ n ∈ [210, 211, 6, 8, 9, 17, 16, 23, 22, 24, 25, 37], n ∉ names := by decide) : (farMasks' i kind).Lacks names := fun q j =>
  h _ ((List.mem_append.1 j).elim (fun j => .tail _ (.tail _ (named j))) fun j => by simp at j; rcases j with rfl | rfl <;> simp)
omit far u Y in
theorem kit_far : Mamba.Kit (farMasks' i kind) :=
  ⟨lacks_far, rfl, fun _ k m => decide_eq_true ((by decide +kernel : ∀ k ∈ Mamba.keptKeys, k ∈ KL.Super.Hybrid.Far.storedKeys) k m),
    fun _ k m c => (by decide +kernel : ∀ k ∈ Mamba.tableKeys, k ∉ KL.Super.Hybrid.Far.storedKeys) k m (of_decide_eq_true c)⟩
def ownOf (tie : Tensor.V) (w : String → Tensor.V) (key : String) : Tensor.V :=
  if ["x_taps", "x_bias", "bc_taps", "bc_bias", "z_scale", "step_scale", "step_bias", "rate", "skip", "floor"].contains key then
    let y := Tensor.summed.V (tie * w key) [groupAxis]; Tensor.named.V y "own" (Tensor.sized.V y false) false else w key
theorem ownOf_far {tie} (t : Ties tie card groupAxis) (F : Dict) {vs l} [Listed (gD :: F) vs l] (u' : p → Up layer "super" "state_space")
    (W : Weighs (zone layer "state_space") x ⟨.weight, ι, key⟩ ((gD :: F).map (·.2)) (w key)) (f : Fit' K (farZone layer p) x farDict) (D : Dict)
    (s : F ++ Seats.dict room ⊆ D := by in_dict) (V : Dict.Valid (gD :: D) := by exact Dict.valid _)
    (no : stem "upper" ∉ l.map stem ∧ stem "keyupper" ∉ l.map stem := by decide +kernel)
    (k : ["x_taps", "x_bias", "bc_taps", "bc_bias", "z_scale", "step_scale", "step_bias", "rate", "skip", "floor"].contains key := by computes) :
    Zoned (farZone layer p) x D (ownOf tie w key) ((K.sums (mine ι key F.vars)).val x.W) := by
  rw [ownOf, if_pos k]; exact own_far far u t F (W.inside u') f s V no
theorem weighted_far (ok : Deal.ok) {tie} (t : Ties tie card groupAxis) (W : Weights layer i w x) (f : Fit' K (farZone layer p) x farDict) :
    @Mamba.Weighted _ _ farBounds _ (Mamba.far ι) S K (farZone layer p) (ownOf tie w) x := by
  refine @Mamba.Weighted.mk _ _ farBounds _ (Mamba.far ι) S _ _ _ _ ?_ ?_ (ownOf_far far u t [sideD, stateD] u (W.nth 5) f (upD :: [sideD, stateD] ++ Seats.dict room)) <;>
    simp only [List.forall_mem_cons]
  exacts [⟨ownOf_far far u t [mD] u (W.nth 9) f (upD :: [mD] ++ Seats.dict room), ownOf_far far u t [mD] u (W.nth 10) f (upD :: [mD] ++ Seats.dict room),
      ownOf_far far u t [mD] u (W.nth 11) f (upD :: [mD] ++ Seats.dict room), ownOf_far far u t [mD] u (W.nth 12) f (upD :: [mD] ++ Seats.dict room),
      ownOf_far far u t [mD] u (W.nth 13) f (upD :: [mD] ++ Seats.dict room), nofun⟩,
    ⟨ownOf_far far u t [mD, Mamba.cD] u (W.nth 2) f (upD :: [mD, Mamba.cD] ++ Seats.dict room), ownOf_far far u t [mD, Mamba.cD] u (W.nth 7) f (upD :: [mD, Mamba.cD] ++ Seats.dict room), nofun⟩]
omit u
def crossNames (i : ℕ) : List Nm := let own wide := Mamba.ownNames (kindAt (i + 1) wide) ++ Nemotron.cell (kindAt (i + 1) wide) "mamba/back" :: cutNames (mixing (i + 1) wide)
  ["mamba/x_across", "mamba/z_across", "mamba/bc_across", "mamba/steps/summed"].map (Nemotron.cell (256 + (i + 1))) ++ (Mamba.sharedNames (256 + (i + 1)) ++ own false ++ own true)
omit far in
theorem far_owned : Owned "mamba/" KL.Super.Hybrid.Far.keys (i + 1) (crossNames i) := by
  have := Y.lt; have := KL.Menu.layers_le
  have f : Function.Injective fun q : ℕ × String => Nemotron.cell (q.1 + (i + 1)) q.2 := fun _ _ e => Prod.ext (Nat.add_right_cancel (congrArg (·.layer) e)) (congrArg (·.key) e)
  have : ∃ l : List (ℕ × String), crossNames i = l.map (fun q => Nemotron.cell (q.1 + (i + 1)) q.2) ∧ l.Nodup ∧
      ∀ q ∈ l, q.1 % 128 = 0 ∧ q.2 ∈ KL.Super.Hybrid.Far.keys ∧ "mamba/".toList <+: q.2.toList :=
    ⟨(@crossNames ⟨.plain⟩ 0).map fun n => (n.layer - 1, n.key), rfl, by decide +kernel⟩
  obtain ⟨l, e, u, v⟩ := this
  exact e ▸ ⟨u.map f, List.forall_mem_map.2 fun q j => ⟨⟨rfl, by have := (v q j).1; show (_ + _) % _ = _; omega, (v q j).2.1⟩, (v q j).2.2⟩⟩
omit far in
/-- The result goes back, and the cut follows. -/
theorem closes_far (wide) {its own tie o} [(farZone layer (Up layer "super" (breed wide))).Marks farHeads] (t : Ties its groupAxis otherCard) (t' : Ties own card upper)
    (c : Coded into.table (kindOf layer "state_space").tokens) :
    let Z := farZone layer (Up layer "super" (breed wide)); let m := kindOf layer (breed wide); let s := mixing (i + 1) wide; let κ := kindAt (i + 1) wide; let K := farMasks' i (breed wide)
    (∀ x, H x → (PlainWording x ∧ Weights layer i w x ∧ Fit' K Z x farDict) ∧ Target room into s.code s.out x ∧ Entered room Z m o (after room i) x ∧
      NamedOn x (Nemotron.cell κ "mamba/gate/normed") (Seats.groups room ++ [upD, mD, Mamba.cD].map (·.2)) (m.tokens ++ (farHeads ++ headChannels)) y) →
    Ends room into H (StateT.lift (stored.V "back" (Tensor.summed.V (its * own * Tensor.rename.V y [card] [otherCard]) [otherCard, upper]) (m.tokens ++ mixerHeads ++ headChannels)) >>=
        fun u => ended.V m (ownOf tie w) (last wide) (mixer wide) o (times.V u (ownOf tie w (last wide))) into) (Nemotron.cell κ "mamba/back" :: cutNames s)
      (fun x => x.Zero (K.rule (Reach.MambaRules.backRule κ)) ∧ Dimmed K x (s.rules room (KL.Super.Hybrid.added room ι (last wide) (after room i) (Reach.MambaRules.update ι κ wide)) (least (mixer wide) ι (last wide))))
      [K.tab (s.rest room)] (K.switch * s.step room) (K.switch * s.marker room) := by
  intro Z m s κ K h
  have : Z.Marks mixerHeads := have := KindZone.marks (Z := Z) [axis "member1" 2]; inferInstanceAs (Z.Marks [boundedOf "group" 8, boundedOf "member0" 8, _])
  have e key (k : key ∈ [last wide, last wide ++ "_keep", last wide ++ "_least"]) : ownOf tie w key = w key := if_neg (by revert key; cases wide <;> decide +kernel)
  have P : Plainly' K := @Mamba.Kit.plainly _ _ _ kit_far
  rw [List.append_assoc]
  refine (Does.storedOn (Nemotron.cell κ "mamba/back") (Seats.groups room ++ [gD, mD, Mamba.cD].map (·.2)) (Inner.fitted Z)).bind ?_
  rintro u _ ⟨rfl, st⟩
  rw [show ended.V m (ownOf tie w) (last wide) (mixer wide) o (times.V u (ownOf tie w (last wide))) into = ended.V m w (last wide) (mixer wide) o (times.V u (w (last wide))) into by
    unfold ended.V; rw [e _ (.head _), e _ (.tail _ (.head _)), e _ (.tail _ (.tail _ (.head _)))]]
  refine Does.mono (closes (H := fun x => H x ∧ _) wide P ⟨decide_eq_true (by decide +kernel : "mamba/add/" ++ "sums" ∈ KL.Super.Hybrid.Far.storedKeys), fun j u c =>
    (by decide +kernel : ∀ j ∈ ["rest", "root", "factor"], "mamba/add/" ++ j ∉ KL.Super.Hybrid.Far.storedKeys) j u (of_decide_eq_true c)⟩ c fun x ⟨a, q⟩ => ?_)
    fun _ _ ⟨⟨a, b⟩, k⟩ => ⟨⟨List.forall_mem_cons.2 ⟨trivial, a⟩, b⟩, copied [gD, mD, Mamba.cD] P st ⟨rfl, of_decide_eq_true (by computes)⟩
      (fun x a => ⟨(h x a).1.2.2.mono (by in_dict), (back_far t t' (h x a).1.2.2 (h x a).2.2.2).1⟩) k⟩
  obtain ⟨⟨p, W, -⟩, g, ⟨v, f, z⟩, -⟩ := h x a
  exact ⟨⟨p, W, (fit_home p (by cases wide <;> decide) rfl).mono (by in_dict)⟩, g, ⟨⟨v.on.inside Zone.inside_without, v.bounded, v.off⟩,
    ⟨f.on.inside Zone.inside_without, f.bounded, f.off⟩, z.1.inside Zone.inside_without, z.2⟩, q⟩
omit Y in
open KL.Reach.MambaRules in
/-- **State space blocks** by groups. -/
theorem makes_farMixer (ok : Deal.ok) (base : ∀ x, H x → PlainWording x ∧ Based data x.W) : Makes Far.mixer.V fun mix => ∀ layer i [LayerNo layer i],
    ∃ nm, Owned "mamba/" KL.Super.Hybrid.Far.keys (i + 1) nm ∧ Mixes room mix H layer i nm (SuperCut.upon (i + 1))
      [⟨"state_space", tabs (256 + (i + 1)), .all (hashed (256 + (i + 1)) (after room i)), promised (256 + (i + 1))⟩, KL.Super.Hybrid.Far.mixerPart i false, KL.Super.Hybrid.Far.mixerPart i true] := by
  unfold Far.mixer.V
  refine (Mamba.makes_behindFar ok fun x k => (base x k).2).bind fun back ⟨b, recent⟩ => (Mamba.makes_identity (b := groupAxis) Names.bare).bind fun tie ⟨_, _, t1⟩ =>
    (Mamba.makes_identity (a := groupAxis) Names.bare).bind fun its ⟨_, _, t2⟩ => (Mamba.makes_identity Names.bare).bind fun their ⟨_, _, t3⟩ =>
    (Mamba.makes_equal Names.bare).bind fun own ⟨_, _, t4⟩ => .pure fun layer i _ => ⟨_, far_owned (layer := layer), fun w old into c => ?_⟩
  let _ := farBounds; let Sc := Mamba.far (256 + (i + 1)); let _ := geoFar (256 + (i + 1)) ok; have := Mamba.closedFar (256 + (i + 1))
  have {kind} := kit_far (i := i) (kind := kind)
  have z0 := zn_far (layer := layer) far id ok; have z1 wide := zn_far (layer := layer) far (breed_in (wide := wide)) ok
  generalize e : (fun x => H x ∧ _) = H'
  have k x := (congrFun e x).mpr
  let Z := farZone layer (Up layer "super" "state_space"); let K := farMasks' i "state_space"; let m := kindOf layer "state_space"
  have P : Plainly' K := Mamba.Kit.plainly
  have fit x (a : H' x) : Fit' K Z x farDict := fit_far far (base x (k x a).1).1 (.head _) id
  have home x (a : H' x) : Fit' K (zone layer "state_space") x [bD, dD] := (fit_home (base x (k x a).1).1 (.head _) rfl).mono (by in_dict)
  let g (F : Dict) := Seats.groups room ++ (upD :: F).map (·.2)
  refine (Does.storedOn (Nemotron.cell (256 + (i + 1)) "mamba/x_across") (g [mD, Mamba.cD]) (Inner.fitted Z)).bind ?_; rintro ux _ ⟨rfl, sx⟩
  refine (Does.storedOn (Nemotron.cell (256 + (i + 1)) "mamba/z_across") (g [mD, Mamba.cD]) (Inner.fitted Z)).bind ?_; rintro uz _ ⟨rfl, sz⟩
  refine (Does.storedOn (Nemotron.cell (256 + (i + 1)) "mamba/bc_across") (g [sideD, stateD]) (Inner.fitted Z)).bind ?_; rintro ub _ ⟨rfl, sb⟩
  refine .made (makes_copy (Z := Z) (m' := m) (A := Hybrid.Bounds.group :: side :: states) (n := Nemotron.cell (256 + (i + 1)) "mamba/bc_across") [upD, sideD, stateD] (of_decide_eq_true (by computes))) fun vb hb => ?_
  refine (Does.storedOn (Nemotron.cell (256 + (i + 1)) "mamba/steps/summed") (g [mD]) (Inner.fitted Z)).bind ?_; rintro us _ ⟨rfl, ss⟩
  let H2 : Known := fun x => (((H' x ∧ NamedOn x (Nemotron.cell (256 + (i + 1)) "mamba/x_across") (g [mD, Mamba.cD]) (m.tokens ++ (farHeads ++ headChannels)) ux) ∧
    NamedOn x (Nemotron.cell (256 + (i + 1)) "mamba/z_across") (g [mD, Mamba.cD]) (m.tokens ++ (farHeads ++ headChannels)) uz) ∧
    NamedOn x (Nemotron.cell (256 + (i + 1)) "mamba/bc_across") (g [sideD, stateD]) (m.tokens ++ (Hybrid.Bounds.group :: side :: states)) ub) ∧
    NamedOn x (Nemotron.cell (256 + (i + 1)) "mamba/steps/summed") (g [mD]) (m.tokens ++ farHeads) us
  have sub : farKeys ++ (upD :: mD :: Seats.dict room) ⊆ farDict := by simp only [farDict, farKeys, List.tail_cons]; in_dict
  have recent' x (a : H2 x) : Mamba.RecentFar (· = x) back := by rintro _ rfl; exact recent _ (k _ a.1.1.1.1).1
  let T wide : Mamba.Breed := let s := mixing (i + 1) wide; let K := farMasks' i (breed wide); let κ := kindAt (i + 1) wide
    ⟨K, farZone layer (Up layer "super" (breed wide)), kindOf layer (breed wide), κ, Nemotron.cell κ "mamba/back" :: cutNames s, fun x => x.Zero (K.rule (backRule κ)) ∧
      Dimmed K x (s.rules room (KL.Super.Hybrid.added room (256 + (i + 1)) (last wide) (after room i) (Reach.MambaRules.update (256 + (i + 1)) κ wide)) (least (mixer wide) (256 + (i + 1)) (last wide))),
      [K.tab (s.rest room)], K.switch * s.step room, K.switch * s.marker room⟩
  let tapped key (a : Atom.V) := Tensor.summed.V (ownOf tie w (key ++ "_taps") * Tensor.summed.V (back.recent * Hybrid.earlier.V a) Hybrid.keys) [tap]
  let U : Sums.V := ⟨fun k => Menu.View.own.V k ux >>= fun a => pure (tapped "x" a), fun k => Menu.View.own.V k uz >>= fun a => pure a, tapped "bc" vb, us, fun k o =>
    stored.V "back" (Tensor.summed.V (its * own * Tensor.rename.V o [card] [otherCard]) [otherCard, upper]) (k.tokens ++ @mixerHeads superBounds ++ headChannels)⟩
  have handed wide : Mamba.Handed Z H2 (ownOf tie w) U old into (after room i) (256 + (i + 1)) (number "group_epsilon") wide (T wide) := by
    have := z1 wide; have u := breed_in (layer := layer) (wide := wide)
    have : Inner (T wide).Z m := inferInstanceAs (Inner ((zone layer (breed wide)).without _) _)
    have fit x (a : H2 x) : Fit' (T wide).K (T wide).Z x farDict := fit_far far (base x (k x a.1.1.1.1).1).1 (by cases wide <;> decide) u
    refine ⟨fun _ h => ⟨u h, fun _ _ _ _ => id⟩, fun x a => ⟨(fit x a).mono sub, weighted_far far u ok t1 (k x a.1.1.1.1).2.1 (fit x a), ?_,
      fun _ => Mamba.windows_far ok (base x (k x a.1.1.1.1).1).2 lacks_far⟩,
      (makes_copy (Z := (T wide).Z) (m' := m) (A := farHeads ++ headChannels) (n := Nemotron.cell (256 + (i + 1)) "mamba/x_across") [upD, mD, Mamba.cD] (of_decide_eq_true (by computes))).bind fun y l => .pure fun x a => tapped_far (key := "x") (copy := "mamba/x_across") ok [mD, Mamba.cD] (fit x a) Mamba.Kit.lacks.find
        (ownOf_far far u t1 [mD, Mamba.cD, tapD] u ((k x a.1.1.1.1).2.1.nth 1) (fit x a) (tapD :: upD :: [mD, Mamba.cD] ++ Seats.dict room)) (l x a.1.1.1.2) (recent' x a),
      (makes_copy (Z := (T wide).Z) (m' := m) (A := farHeads ++ headChannels) [upD, mD, Mamba.cD] (of_decide_eq_true (by computes))).bind fun y l => .pure fun x a => l x a.1.1.2,
      ⟨rfl, (makes_short (by decide)).mono fun _ v x a => (v.2 x _ 0 _).2 ((base x (k x a.1.1.1.1).1).1.number (key := "super/group_epsilon") (by simp [modelNumbers]))⟩,
      fun o s y U but u => closes_far wide t2 t4 (but.1.1 ▸ c) fun x a => have ⟨p, q, z⟩ := u x a; have t := (k x p.1.1.1.1).2.2.2
        ⟨⟨(base x (k x p.1.1.1.1).1).1, (k x p.1.1.1.1).2.1, fit x p⟩, ⟨but.1.1 ▸ t.code, but.1.2.1 ▸ t.value⟩, z, q⟩⟩
    have ⟨s, p, q, r⟩ := (k x a.1.1.1.1).2.2.1.reads (Y := zone layer (breed wide)) fun _ => zoneAt_inside u
    exact ⟨s, p.inside (off_upper _), q.inside (off_upper _), r.1.inside (off_upper _), r.2⟩
  have o := b (256 + (i + 1)) K
  have shared : Mamba.Shared K Z H2 (ownOf tie w) U (256 + (i + 1)) back m :=
    ⟨⟨fun x a => o.last x (k x a.1.1.1.1).1, fun x a => o.opening x (k x a.1.1.1.1).1, o.number.mono fun _ p x a => p x (k x a.1.1.1.1).1⟩, fun x a =>
      have f := fit x a.1.1.1.1; have W := (k x a.1.1.1.1).2.1
      ⟨f.mono sub, weighted_far far id ok t1 W f, tapped_far (key := "bc") (copy := "mamba/bc_across") ok [sideD, stateD] f Mamba.Kit.lacks.find (ownOf_far far id t1 [sideD, stateD, tapD] id (W.nth 4) f (tapD :: upD :: [sideD, stateD] ++ Seats.dict room)) (hb x a.1.2) (recent' x a),
        a.2.on (spells_with [upD, mD] rfl fun _ => id) (lights_tokens fun _ j => .inl (List.mem_append_left (Seats.dict room).axes j :))⟩,
      Mamba.marking_far ok fun x a => (base x (k x a.1.1.1.1).1).2⟩
  have main := Mamba.stateSpace shared (handed false) (handed true)
  rw [show (T false).k = kindOf layer "narrow" from rfl, show (T true).k = kindOf layer "wide" from rfl] at main
  rw [show (T false).step + (T true).step = KL.Super.Hybrid.ofMiddle (i + 1) (·.step room) by computes,
    show (T false).cap + (T true).cap = KL.Super.Hybrid.ofMiddle (i + 1) (·.marker room) by computes] at main
  have part x (a : H' x) (F : Dict) (s : upD :: F ⊆ farDict := by in_dict) : Fit' K Z x (upD :: F ++ Seats.dict room) :=
    (fit x a).mono (List.append_subset.2 ⟨s, by in_dict⟩)
  refine Does.mono main fun s' l ⟨⟨calm, but⟩, told⟩ => ⟨⟨by simpa [Event.Inside] using calm, but⟩, ?_⟩
  refine (copied (z := crossed (256 + (i + 1)) (after room i) "x" [head, Nemotron.Axis.channel]) [upD, mD, Mamba.cD] P sx ⟨rfl, of_decide_eq_true (by computes)⟩ (fun x a => ⟨part x a _,
      (across_far (key := "x") far id t1 t3 [mD, Mamba.cD] (base x (k x a).1).1 ((k x a).2.1.nth 0) (home x a) rfl (k x a).2.2.1.features).1⟩) <|
    copied (z := crossed (256 + (i + 1)) (after room i) "z" [head, Nemotron.Axis.channel]) [upD, mD, Mamba.cD] P sz ⟨rfl, of_decide_eq_true (by computes)⟩ (fun x ⟨a, _⟩ => ⟨part x a _,
      (across_far (key := "z") far id t1 t3 [mD, Mamba.cD] (base x (k x a).1).1 ((k x a).2.1.nth 6) (home x a) rfl (k x a).2.2.1.features).1⟩) <|
    copied (z := crossed (256 + (i + 1)) (after room i) "bc" [Nemotron.Axis.side, Nemotron.Axis.state]) [upD, sideD, stateD] P sb ⟨rfl, of_decide_eq_true (by computes)⟩ (fun x ⟨⟨a, _⟩, _⟩ => ⟨part x a _,
      (across_far (key := "bc") far id t1 t3 [sideD, stateD] (base x (k x a).1).1 ((k x a).2.1.nth 3) (home x a) rfl (k x a).2.2.1.features).1⟩) <|
    copied (z := crossed (256 + (i + 1)) (after room i) "step" [head]) [upD, mD] P ss ⟨rfl, of_decide_eq_true (by computes)⟩ (fun x ⟨⟨⟨a, _⟩, _⟩, _⟩ => ⟨part x a _,
      (across_far (key := "step") far id t1 t3 [mD] (base x (k x a).1).1 ((k x a).2.1.nth 8) (home x a) rfl (k x a).2.2.1.features).1⟩) told).mono (fun _ => id) .rfl (fun x _ => ?_) ?_
  · have up' : SuperCut.upon (i + 1) "state_space" = K ∧ SuperCut.upon (i + 1) "narrow" = farMasks' i "narrow" ∧ SuperCut.upon (i + 1) "wide" = farMasks' i "wide" := ⟨rfl, rfl, rfl⟩
    simp only [known, List.forall_mem_cons]
    simp only [← Mamba.far_hashed, (Mamba.far_promised _ 0 false).1, Mamba.Breed.told, Mamba.Told, T, Sc, Mamba.sharedRules, Mamba.ownRules, Mamba.far_tabs, Mamba.far_own, Mamba.far_norm,
      Mamba.far_square, Mamba.far_promised, KL.Super.Hybrid.Far.mixerPart, ownOthers, crossing, across, crossed, KL.Super.stored, Dict.vars, List.map_nil, KL.Super.Hybrid.Part.rules, KL.Super.Hybrid.Site.rules, KL.Super.Hybrid.ending, masked_all,
      masked_iff (R := { zero := _ }), List.forall_mem_cons, List.forall_mem_append, List.map_cons, x.hold_iff, promised, ownPromised, breed, up', List.not_mem_nil, false_imp_iff,
      implies_true, and_true, true_and, if_true, Bool.false_eq_true, if_false, imp_and]
    refine ⟨fun q => ?_, fun q => ?_⟩ <;> casesm* _ ∧ _ <;> (repeat' with_reducible apply And.intro) <;> with_reducible assumption
  · have up' : SuperCut.upon (i + 1) "state_space" = K ∧ SuperCut.upon (i + 1) "narrow" = farMasks' i "narrow" ∧ SuperCut.upon (i + 1) "wide" = farMasks' i "wide" := ⟨rfl, rfl, rfl⟩
    simp +contextual [tabsOf, Mamba.Breed.all, T, Sc, Mamba.far_tabs, Mamba.far_own, KL.Super.Hybrid.Far.mixerPart, breed, up', List.subset_def, or_imp, -List.mem_map]
end Readable.Direct.Super
