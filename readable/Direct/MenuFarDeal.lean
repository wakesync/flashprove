-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pieces of earlier chunks and the words of segments (KL.Reach.Deal, topsSeen). -/
import Direct.MenuKinds
import Direct.ZoneGadgets
import Direct.Twins.MenuFarDeal
import KL.ReachOwn
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open Finset hiding card fold
open KL.Reach (Deal room otherSlot asking asked fetched atTop topsWidth)
open Nemotron (Axis.key Axis.keyspan each)
open Readable.Menu.Far (farFold segmentFields)
variable [Setting] [M : Outline] [S : Classy room] [Deal] {Z : Zone} {x : Both} {D E : Dict} {a : Tensor.V} {z : Spec.Ex} {l : ℕ} {A : Axes} {n : Nm}
  {y : Atom.V} {K : Masks} {η : Place} {e : Env}
include S
theorem deal_sizes : M.cards = 8 ∧ M.slots = 2 ∧ M.spans = 256 := ⟨S.cards.2, S.slots.1.symm, S.spans.1.symm⟩
theorem far_axes : card.size = 8 ∧ slot.size = 2 ∧ span.size = 256 ∧ farFold.size = 64 ∧ keySpan.size = 256 ∧ row.size = 256 ∧ positions = 8192 := by
  obtain ⟨a, b, c⟩ := deal_sizes
  refine ⟨a, b, c, by rw [farFold, c]; rfl, c, c, ?_⟩
  rw [positions, S.position]; simp [span, spanAxis, axis, Model.pos, c]
abbrev holder : Axis := axis "holder" M.cards
abbrev heldAt : Axis := axis "held" 2
instance : Name farFold "far_fold" := ⟨rfl, rfl, rfl⟩
instance : Names Far.seat ["card", "slot"] := by unfold Far.seat; infer_instance
instance : Stands Reach.fold [farFold] 202 := ⟨rfl, by simp [far_axes]⟩
instance : Stands Reach.other [holder] 200 := ⟨rfl, by simp [axis, deal_sizes]⟩
instance : Stands Reach.other [card] 200 := ⟨rfl, by simp [far_axes]⟩
instance : Stands otherSlot [heldAt] 201 := ⟨rfl, rfl⟩
instance : Stands otherSlot [slot] 201 := ⟨rfl, by simp [far_axes]⟩
instance : Stands room.span [row] 2 := ⟨rfl, by simp [far_axes]⟩
instance : Stands (Axis.keyspan room) [span] 4 := ⟨rfl, by simp [far_axes]⟩
instance : Stands Axis.key [Model.pos] 5 := ⟨rfl, rfl⟩
instance [KindZone Z] : Z.Marks [farFold] := KindZone.marks _
omit S in
theorem Match.axis (m : Match D η e) (v a) (h : (v, [a]) ∈ D := by simp) : η a = e v := by simpa using (m.get h).symm
omit S in
theorem Makes.each {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (by simp)).bind fun _ p => (ih fun b m => h b (by simp [m])).bind fun _ q => .pure (.cons p q)
omit S in
theorem makes_farMarks (b : Bare A) {p} : Makes (marking.V A p) fun y => (y.reads = [] ∧ y.axes = A) ∧ ∀ x D g,
    (∀ η e, Match D η e → g e = if p (index A η) then 1 else 0) → Is x D y g := (showsOn_marking b.sized).mono fun y h =>
  ⟨⟨h.1.2, (h.shows b).1⟩, fun _ _ _ s => .shows (h.shows b) fun η e m => by rw [s η e m, bare_eq b]; split <;> simp⟩
omit S in
theorem makes_farMap {B} (b : Bare (A ++ B)) {values} : Makes (mapOf.V A B values) fun y => (y.reads = [] ∧ y.axes = A ++ B) ∧ ∀ x D g,
    (∀ η e, Match D η e → g e = if index B η = values.getD (index A η) 0 then 1 else 0) → Is x D y g := (showsOn_mapOf b.sized).mono fun y h => by
  have k := Bare.eq_def _ ▸ b; rw [List.forall_mem_append] at k
  exact ⟨⟨h.1.1.2, (h.1.shows b).1⟩, fun _ _ _ s => .shows (h.1.shows b) fun η e m => by rw [s η e m, bare_eq k.1, bare_eq k.2]; split <;> simp⟩
omit S in
theorem newName_far {B C : Axes} (h : ∀ a ∈ C, a ∉ A) : C.map (newName A B) = C :=
  (List.map_congr_left fun a m => (newName_cases A B a).resolve_right fun k => h a m (List.of_mem_zip k).1).trans (List.map_id _)
omit S in
/-- New names for axes without bounds, which D doesn't have. -/
theorem Zoned.renameTo [KindZone Z] {G G' B f k k'} [Names A k] [Names B k'] (h : Zoned Z x (G ++ D) a f) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size)
    (off : ∀ u ∈ D.axes, u ∉ A) (e : G.map (fun q => (q.1, q.2.map (newName A B))) = G') (free : ∀ s ∈ limited, stem s ∉ k.map stem := by decide +kernel) :
    Zoned Z x (G' ++ D) (Tensor.rename.V a A B) f := by
  have p : Readable.bare A = A := bare_eq Names.bare; have q : Readable.bare B = B := bare_eq Names.bare
  refine h.rename (p.symm ▸ Names.bare) (q.symm ▸ Names.bare) s (fun y m => ?_) fun y m i _ => KindZone.all A free _ (List.of_mem_zip (p ▸ m)).1 i
  rw [p, q]; obtain m | m := List.mem_append.1 m
  exacts [List.mem_append_left _ (e ▸ List.mem_map_of_mem m), List.mem_append_right _ (by rwa [newName_far fun u k => off u (List.mem_flatMap.2 ⟨y, m, k⟩)])]
omit S in
theorem Zoned.sumFree [KindZone Z] (G : Dict) {f k} [Names A k] (h : Zoned Z x (G ++ D) a f) (V : (G ++ D).Valid) (p : A.Perm G.axes := by rfl)
    (free : ∀ s ∈ limited, stem s ∉ k.map stem := by decide +kernel) : Zoned Z x D (Tensor.summed.V a A) (Spec.summed G.vars f) :=
  h.sums' G V (by rwa [bare_eq Names.bare]) fun u m => KindZone.all A free u (p.symm.subset m)
omit S in
theorem Dict.Valid.sides (V : (D ++ E).Valid) : (∀ u ∈ E.axes, u ∉ D.axes) ∧ ∀ v ∈ E.vars, v ∉ D.vars :=
  ⟨fun u m k => (List.nodup_append.1 (List.flatMap_append ▸ V.nodup)).2.2 u k u m rfl, fun u m k => (List.nodup_append.1 (List.map_append ▸ V.vars)).2.2 u k u m rfl⟩
omit S in
theorem Names.proper (A : Axes) {k} [Names A k] (pos : ∀ u ∈ A, 0 < u.size) (h : (k.map stem).Nodup := by decide +kernel) : Proper (Readable.bare A) :=
  (bare_eq (A := A) Names.bare).symm ▸ ⟨Names.nodup A h, Names.bare, pos⟩
omit S in
theorem vals_fresh {v ixs j} (h : v ∉ Spec.varsOf ixs) : vals (update e v j) ixs = vals e ixs := List.map_congr_left fun
  | .num _, _ => rfl
  | .on vs, m => Aff.congr _ fun u p => update_of_ne (by rintro rfl; exact h (List.mem_flatMap.2 ⟨_, m, by simpa [radix_vars'] using p⟩)) ..
/-- Both sides have the same parts. -/
macro "same_list" : tactic => `(tactic| (constructor <;> intro h <;> casesm* _ ∧ _ <;> (repeat' with_reducible apply And.intro) <;> with_reducible assumption))
/-- One list of variables lies in another. -/
macro "in_dict" : tactic => `(tactic| (intro _ m; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢; clear * - m; tauto))
abbrev onSlot : Var × Axes := (room.slot, [slot])
abbrev onCard : Var × Axes := (room.card, [card])
theorem index_seat' (m : Match D η e) (s : onSlot ∈ D ∧ onCard ∈ D) : index Far.seat η / 2 = e room.card ∧ index Far.seat η % 2 = e room.slot := by
  have : e room.slot ≤ 1 := m.ok _
  simp only [Far.seat, index, volume_cons, volume_nil, far_axes, m.axis _ _ s.1, m.axis _ _ s.2]; omega
/-- A piece's maps. -/
structure FarPieced (l : ℕ) (p : Far.Piece.V) : Prop where
  name : p.name = s!"far{l}"
  asks : ∃ u : Atom.V, (u.reads = [] ∧ ∀ x, Based Deal.data x.W → Is x [onSlot, onCard] u ((asking l).val x.W)) ∧ u.axes = Far.seat ∧
    (∀ a, p.asked a = Tensor.summed.V (↑u * a) [slot]) ∧ ∀ a, p.back a = ↑u * Tensor.summed.V a [slot]
  keys : ∃ u : Tensor.V, (∀ x, Is x [onSlot, onCard, (Reach.other, [holder]), (otherSlot, [heldAt]), (Reach.fold, [farFold]), (Axis.keyspan room, [span])] u fun e =>
      let j := Deal.keys l (e room.card); if (e Reach.other = Deal.cardOf (Deal.request (e room.card)) j ∧ e otherSlot = Deal.slotOf j) ∧
        e (Axis.keyspan room) = 128 * (l % 2) + (64 * e room.slot + e Reach.fold) then 1 else 0) ∧
    ∀ a, p.keys a = Tensor.summed.V (u * Tensor.rename.V a Far.seat [holder, heldAt]) [holder, heldAt, span]
theorem makes_pieces : Makes Far.pieces.V fun ps => List.Forall₂ FarPieced (List.range Deal.pieces) ps := by
  unfold Far.pieces.V
  refine (Makes.each fun i _ => makes_farMap (A := [slot, farFold]) (B := [span]) Names.bare).bind fun hs h => Makes.each fun l m => ?_
  have half : ∀ x D g, (∀ η e, Match D η e → g e = if index [span] η = (List.range' (2 * farFold.size * (l % 2)) (2 * farFold.size)).getD
      (index [slot, farFold] η) 0 then 1 else 0) → Is x D (hs[l % 2]! : Atom.V) g := by
    obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := h
    obtain e | e := Nat.mod_two_eq_zero_or_one l <;> rw [e]; exacts [a.2, b.2]
  rw [bind_assoc]; refine (makes_farMarks Names.bare).bind fun u p => ?_
  rw [pure_bind]; refine (makes_farMap (A := [card]) (B := [holder]) Names.bare).bind fun v q => (makes_farMarks Names.bare).bind fun w r => .pure
    ⟨rfl, ⟨u, ⟨p.1.1, fun x d => p.2 _ _ _ fun η e k => ?_⟩, p.1.2, fun _ => rfl, fun _ => rfl⟩, _, fun x => ?_, fun _ => rfl⟩
  · have := index_seat' k (by simp); simp [Deal.val_asking d k.ok (List.mem_range.1 m), this, eq_comm]
  refine (((q.2 x _ (fun e => if e Reach.other = Deal.cardOf (Deal.request (e room.card)) (Deal.keys l (e room.card)) then 1 else 0) fun η e k => ?_).mul
    (r.2 x _ (fun e => if e otherSlot = Deal.slotOf (Deal.keys l (e room.card)) then 1 else 0) fun η e k => ?_)).mul
    (half x _ (fun e => if e (Axis.keyspan room) = 128 * (l % 2) + (64 * e room.slot + e Reach.fold) then 1 else 0) fun η e k => ?_)).congr fun _ _ _ => by
      simp only [ite_and]; split_ifs <;> simp
  · have : e room.card ≤ 7 := k.ok _
    simp [k.axis room.card card, k.axis Reach.other holder, deal_sizes, Nat.lt_succ_of_le this]
  · have : e otherSlot ≤ 1 := k.ok _
    simp only [index, volume_cons, volume_nil, k.axis room.card card, k.axis otherSlot heldAt, show heldAt.size = 2 from rfl]
    rw [show _ / 2 = e room.card by omega, show _ % 2 = e otherSlot by omega]; simp [eq_comm]
  · have : e room.slot ≤ 1 := k.ok _; have : e Reach.fold ≤ 63 := k.ok _
    simp only [index, volume_cons, volume_nil, k.axis room.slot slot, k.axis Reach.fold farFold, k.axis (Axis.keyspan room) span, far_axes]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
namespace FarPieced
variable {p : Far.Piece.V} (P : FarPieced l p) [KindZone Z] (d : Based Deal.data x.W)
include P d
theorem asked (h : Zoned Z x (onSlot :: D) a (z.val x.W)) (V : Dict.Valid (onSlot :: D)) (c : onCard ∈ D) : Zoned Z x D (p.asked a) ((asked l z).val x.W) := by
  obtain ⟨u, ⟨-, k⟩, -, e, -⟩ := P.asks
  rw [e]; exact (((k x d).on.mono (by simp [c])).mul h).sumFree [onSlot] V
theorem back (h : Zoned Z x (onSlot :: D) a (z.val x.W)) (V : Dict.Valid (onSlot :: D)) (c : onCard ∈ D) : Zoned Z x (onSlot :: D) (p.back a) ((Reach.given l z).val x.W) := by
  obtain ⟨u, ⟨-, k⟩, -, -, e⟩ := P.asks
  rw [e]; exact ((k x d).on.mono (by simp [c])).mul ((h.sumFree [onSlot] V).mono (by simp))
theorem back_off {q : Prop} (h : Off x a fun _ => q) : Off x (p.back a) fun _ => q := by
  obtain ⟨u, ⟨-, k⟩, -, -, e⟩ := P.asks
  rw [e]; exact .right (k x d).fair (h.summed' (Names.proper _ (by simp [far_axes])))
omit d in
theorem back_axes : (p.back a).axes ≠ [] := by
  obtain ⟨u, -, k, -, e⟩ := P.asks
  exact List.ne_nil_of_mem (a := card) (e a ▸ mem_mul.2 (.inl (by show card ∈ u.axes; simp [k, Far.seat])))
/-- The piece's keys. -/
abbrev keysOn (E : Dict) : Dict := onSlot :: onCard :: (Reach.fold, [farFold]) :: (Axis.key, [Model.key]) :: E
abbrev holders : Dict := [(Reach.other, [holder]), (otherSlot, [heldAt]), (Axis.keyspan room, [span])]
theorem fetch (ok : Deal.ok) (lt : l < Deal.pieces) {T} [Z.Marks (T ++ A)] (h : NamedOn x n (Seats.groups room ++ E.map (·.2)) (T ++ A) y)
    (t : Readable.bare T = tokens) (s : Readable.bare A ⊆ E.axes) (low : ∀ v ∈ E.vars, v.name < 200) (V : (holders ++ keysOn E).Valid) (o : Model.pos ∉ E.axes) :
    Zoned Z x (keysOn E) (p.keys (Tensor.rename.V y [Model.pos] [Model.key])) ((fetched l n E.vars).val x.W) := by
  obtain ⟨u, k, e⟩ := P.keys
  have U := Dict.Valid.sides (D := holders ++ keysOn []) (E := E) V
  have apart : ∀ u ∈ E.axes, u ∉ Far.seat := fun u m k => U.1 u m (by simp [Far.seat, Dict.axes] at k ⊢; tauto)
  have new {v} (m : v ∈ holders.vars) (e : Env) (i) : E.vars.map (update e v i) = E.vars.map e := List.map_congr_left fun u k =>
    update_of_ne (by rintro rfl; exact U.2 u k (List.mem_append_left (Dict.vars (keysOn [])) m)) _ _
  have sp : Spells ([(Axis.key, [Model.pos])] ++ ((Reach.other, [card]) :: (otherSlot, [slot]) :: (Axis.keyspan room, [span]) :: E))
      ([.on [Reach.other], .on [otherSlot], .on [Axis.keyspan room, Axis.key]] ++ each E.vars) (Seats.groups room ++ E.map (·.2)) :=
    .append (g := [[card], [slot], position]) (S.position ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [Model.pos]) (by simp) (by simp) .nil)))
      (spells_each E rfl (by in_dict))
  have a := (h.on (Z := Z) sp (Zone.lights fun v m => .inl ?_)).renameTo (A := [Model.pos]) (B := [Model.key]) (G' := [(Axis.key, [Model.key])])
    (by simp [Model.pos, Model.key, axis]) ?_ (by simp [newName])
  have b := (a.mono (E := [(Reach.other, [card]), (otherSlot, [slot])] ++ ((Axis.keyspan room, [span]) :: (Axis.key, [Model.key]) :: E)) (by in_dict)).renameTo
    (A := Far.seat) (B := [holder, heldAt]) (G' := [(Reach.other, [holder]), (otherSlot, [heldAt])]) (by simp [Far.seat, axis, far_axes, deal_sizes]) ?_ ?_
  rw [e]; refine ((((k x).on.mono (by in_dict)).mul (b.mono (by in_dict))).sumFree _ V).congr fun η e m _ => ?_
  · have := Deal.keys_lt (a := e room.card) ok lt; have := Deal.chunk_lt (a := e room.card) (s := Deal.asks l (e room.card)) ok
    have z := Deal.seated (ρ := Deal.request (e room.card)) (j := Deal.keys l (e room.card)) ok (by omega)
    have z' := z.2.2.2 (Deal.request_lt ok (m.ok room.card)); have : e room.slot ≤ 1 := m.ok _; have : e Reach.fold ≤ 63 := m.ok _
    rw [Deal.val_fetched ok d m.ok lt n low]
    simp only [Dict.vars, List.map_cons, List.map_nil, List.forall_mem_cons] at new
    simp (disch := decide) only [Dict.vars, List.map_cons, List.map_nil, Spec.summed, Ex.val_leaf, vals_append, Nemotron.vals_each, new, vals_cons, vals_nil,
      Ix.val_one, Nemotron.val_two, Nemotron.update_other, update_self]
    simp [ite_and, Nat.lt_succ_of_le z', Nat.lt_succ_of_le z.2.2.1, show 128 * (l % 2) + (64 * e room.slot + e Reach.fold) < 256 by omega]
    congr 4; ring
  · exact List.forall_mem_append.2 ⟨Names.disjoint [span] _, List.forall_mem_append.2 ⟨Names.disjoint [Model.key] _, apart⟩⟩
  · have := Names.nodup [card, slot]; simp at this; simp [Far.seat, newName, List.lookup_cons, beq_false_of_ne (Ne.symm this)]
  · rw [bare_append, t, tokens, S.position] at m; have := @s v; simp [Dict.axes] at m this ⊢; tauto
  · exact List.forall_mem_append.2 ⟨Names.disjoint [card] _, List.forall_mem_append.2 ⟨Names.disjoint [slot] _,
      List.forall_mem_append.2 ⟨Names.disjoint [span] _, fun u m k => o (List.mem_singleton.1 k ▸ m)⟩⟩⟩
end FarPieced
theorem Zoned.down [KindZone Z] {f} (h : Zoned Z x ((room.span, [span]) :: D) a f) (o : span ∉ D.axes) : Zoned Z x ((room.span, [row]) :: D) (Far.down.V a) f :=
  Zoned.renameTo (G := [_]) (G' := [_]) h (by simp [far_axes]) (fun _ m k => o (List.mem_singleton.1 k ▸ m)) (by simp [newName])
abbrev inPiece : Dict := [(Reach.fold, [farFold]), (Axis.key, [Model.key])]
theorem Zoned.up [KindZone Z] (h : Zoned Z x (inPiece ++ (room.span, [row]) :: D) a (z.val x.W)) (V : (inPiece ++ (room.span, [row]) :: D).Valid) :
    Zoned Z x ((room.span, [span]) :: D) (Far.up.V a) ((z.sums [Reach.fold, Axis.key]).val x.W) :=
  Zoned.renameTo (G := [_]) (G' := [_]) (h.sumFree inPiece V) (by simp [far_axes])
    (fun u m k => (List.nodup_append.1 (V.sub (List.sublist_append_right ..)).nodup).2.2 u k u m rfl) (by simp [newName])
theorem Off.up {q : Prop} (h : Off x a fun _ => q) : Off x (Far.up.V a) fun _ => q :=
  (h.summed' (A := [farFold, Model.key]) (Names.proper _ (by simp [far_axes, Model.key, axis]))).rename
    Names.bare Names.bare (by simp [far_axes])

/-! ## The words of a segment -/
omit S
variable {t : Grid.V} {J : Ten.Join} {past : ℕ} {c : Spec.Cell} {seen : Tensor.V} {H R post : Known} {log : Log} {names : List Nm} {tabs : List Tab}
structure FarSegmented (t : Grid.V) (J : Ten.Join) (past : ℕ) : Prop where
  (fair : t.Fair) (width : t.table.width = topsWidth J past) (some : J.weights ≠ [] ∧ 0 < past)
  (hot : Grid.field.V t "hot" = t.run 0 J.weights.length) (dead : Grid.field.V t "dead" = t.run J.weights.length 1)
  (beyond : Grid.field.V t "over" = t.run (J.weights.length + 1) past) (tops : Grid.field.V t "tops" = t.run (J.weights.length + 1 + past) 14)
  more : Grid.field.V t "more" = t.run (J.weights.length + 1 + past + 14) 13
theorem FieldsOn.segmented {more h} (F : FieldsOn t (segmentFields J past ++ more) h) (z : (more.map (·.2)).sum = 0) (some : J.weights ≠ [] ∧ 0 < past) :
    FarSegmented t J past :=
  ⟨F.fair, by simp [F.width, segmentFields, topsWidth, z, add_assoc], some, F.field _, F.field _, F.field _, by rw [add_assoc]; exact F.field _,
    by rw [add_assoc, add_assoc]; exact F.field _⟩
def steps (J : Ten.Join) (past : ℕ) (c : Spec.Cell) : Spec.Ex := let n := J.weights.length; .upTo (n + 1) (fun e => .num e * c.plane e) + c.number (n + 1) past
def joinRules (J : Ten.Join) (past : ℕ) (c : Spec.Cell) (s : Spec.Ex) : List Spec.Ex := let n := J.weights.length
  [atTop J past c * (1 - c.plane 0), c.number (n + 1) past * (1 - c.plane n), Every.Device.oneOf c n - s]
def markRule (J : Ten.Join) (past : ℕ) (c : Spec.Cell) (marks s : Spec.Ex) : Spec.Ex :=
  marks - (Ints.pow2 14 * atTop J past c + s + c.number (J.weights.length + 1 + past + 14) 13)
/-- A cell whose variables with masks are D's. -/
structure Seat (K : Masks) (Z : Zone) (D : Dict) (t : Grid.V) (c : Spec.Cell) : Prop where
  (valid : D.Valid) (spans : Z.Spans D (Grid.sized.V t)) (exact : Exactly K D (varsOf c.ixs)) (lacks : K.Lacks [93]) (fresh : ∀ v ∈ varsOf c.ixs, v.name ≠ 93)
variable [Booked]
theorem Does.lowered (T : FarSegmented t J past) : Does (Far.lowered.V J t seen) fun r l => ((∀ v ∈ l, v.Inside ∧ v.owner ∈ [none, some t.table.id]) ∧ FormOn t r.2) ∧
    (∀ Z x D c, SitsOn Z x D t c → Zoned Z x D r.1 ((steps J past c).val x.W) ∧ Zoned Z x D r.2 ((Reach.weighed J c).val x.W)) ∧
    ∀ K Z D c s H, Seat K Z D t c → s.free ⊆ varsOf c.ixs → (∀ x, H x → Fit' K Z x D ∧ SitsOn Z x D t c ∧ Zoned Z x D seen ((K.sums s).val x.W)) →
      Tells H l [] (fun x => ∀ z ∈ joinRules J past c s, x.Zero (K.rule z)) [] fun _ => True := by
  have w := T.width; have pos := List.length_pos_iff.2 T.some.1; have := T.some.2
  unfold Far.lowered.V topsWidth at *; rw [T.hot, T.dead, T.beyond, T.tops]
  generalize e : J.weights.length = n at *
  have hot : Tensor.bits.V (t.run 0 n) = (List.range n).map (t.run · 1) := by simpa using bits_run (first := 0) (by omega)
  have head : (Tensor.bits.V (t.run 0 n)).head! = t.run 0 1 := by rw [hot, ← Nat.sub_add_cancel pos, List.range_succ_eq_map]; rfl
  have len : (Tensor.bits.V (t.run 0 n)).length = n := by simp [hot]
  simp only [head, len]
  refine .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .one .ruled fun _ _ => .pure ⟨⟨by simp [Event.Inside, Event.owner],
    (formOn_weighed (formOn_bits (by omega))).2 T.some.1 (List.length_pos_iff.1 (by omega))⟩, fun Z x D c s => ⟨?_, ?_⟩, fun K Z D c s H P f h => ?_⟩
  · have := s.weighed (first := 0) (k := n) (cs := (List.range n).map (↑)) (by omega) (by simp)
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [steps, e, weigh_range, sum_range_succ]
  · refine (s.weighed (by omega) e.le).congr fun _ _ _ _ => ?_
    rw [Cell.val_form, show J.weights = (List.range n).map J.weight from List.ext_getElem (by simp [e]) (by simp +contextual [Ten.Join.weight]), weigh_range]
    simp [Reach.weighed, e]
  have p (a k j) (u : a + k ≤ t.table.width) (v : j < t.table.width) := EntersOn.product (t := t) (z := fun c => c.number a k * (1 - c.plane j)) fun Z x D c s =>
    ⟨_, _, Zoned.run s u, (Zoned.ofNat (k := 1)).sub (.ofPlane s v), fun _ => by simp⟩
  have q (a k j) (u : 0 < k) : ∀ z ∈ [c.number a k * (1 - c.plane j)], Entry c z := List.forall_mem_singleton.2 (.mul (by simp) (Touches.number u).left.2.1)
  refine (Tells.entries P.valid (p _ _ _ (by omega) (by omega)) P.spans (q _ _ _ (by omega)) P.exact (fun x k => ⟨(h x k).1, (h x k).2.1⟩)
    (.entries P.valid (p _ _ _ (by omega) (by omega)) P.spans (q _ _ _ this) P.exact (fun x k => ⟨(h x k).1, (h x k).2.1⟩)
    (.ruleK P.valid (Every.Device.oneOf c n - s) ⟨.sub rfl, P.exact.congr fun v => ?_⟩ P.spans (fun x k => ?_) (.nil fun _ _ => trivial)))).mono
    (fun _ => id) .rfl (fun _ _ => by simp [joinRules, atTop, e]) fun _ => id
  · have := P.fresh v; have := @f v; have : v ≠ ⟨n, 93⟩ ∨ v.name = 93 := (em _).symm.imp_right (congrArg Var.name)
    free_simp [Every.Device.oneOf]; tauto
  obtain ⟨a, s, b⟩ := h x k
  have := Zoned.added fun j (m : j ∈ List.range n) => Zoned.ofPlane s (k := j) (by simp at m; omega)
  rw [hot]
  refine ⟨a, .sub_left (.add_right (.run T.fair) this.fair) b.fair, Zoned.congr (by lit) fun _ _ _ _ => ?_⟩
  rw [Masks.sums_sub, Every.Device.oneOf, Masks.sums_sum, Masks.masked_none P.lacks.find, Masks.sums_leaf, ← Every.Device.oneOf, Ex.val_sub,
    Reach.val_oneOf fun j => vals_fresh fun m => P.fresh _ m rfl]
  simp [sum_range_succ, sum_map_range]
theorem Tells.marked {marks} (z s) (T : FarSegmented t J past) (P : Seat K Z D t c) (o : K.head z = none ∧ ∀ v ∈ z.free ++ s.free, K.find v = none ∨ v ∈ varsOf c.ixs)
    (h : ∀ x, H x → Fit' K Z x D ∧ SitsOn Z x D t c ∧ Zoned Z x D marks ((K.sums z).val x.W) ∧ Zoned Z x D seen ((K.sums s).val x.W)) (k : Tells H log names R tabs post) :
    let a := marks - (2 ^ 14 * Grid.field.V t "tops" + Grid.field.V t "more" + seen)
    Tells H (.ruled (Tensor.on.V a (Tensor.sized.V a true)) :: log) names (fun x => x.Zero (K.rule (markRule J past c z s)) ∧ R x) tabs post := by
  have w := T.width; unfold topsWidth at w; rw [T.tops, T.more]
  refine .ruleK P.valid _ ⟨.sub o.1, P.exact.congr' fun v n => ?_⟩ P.spans (fun x m => ?_) k
  · have := o.2 v; free_simp [markRule, atTop] at this ⊢; tauto
  obtain ⟨a, u, b, d⟩ := h x m
  exact ⟨a, .sub_right (.add_left (.add_right (.run T.fair) (by have := T.fair; fair)) d.fair) b.fair,
    Zoned.congr (by lit) fun _ _ _ _ => by simp [markRule, atTop, Ints.pow2]; ring⟩
end Readable.Direct
