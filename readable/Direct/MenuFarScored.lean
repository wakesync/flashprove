-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The segments of the hybrid family's attention: a row's own chunk, and pieces of earlier ones. -/
import Direct.MenuFarSegment
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open KL.Reach (Deal room atTop farLayer fetched gathered)
open Readable.Menu.Hybrid
open Readable.Menu.Far (farFold)
open Nemotron (laid prescribed cell tok each)
open Nemotron.Axis (c keyspan)
open KL.Super (afterNarrow)
open KL.Super.Hybrid (keyHead attended ending middle AttentionRules.heads AttentionRules.weight AttentionRules.scores AttentionRules.words AttentionRules.pairs)
open KL.Super.Hybrid.Far (dropping storedKeys)
open KL.Super.Hybrid.Far.AttentionRules
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [S : Classy room] [Menu.Reach] [Deal] {layer : String} {i : ℕ} [Y : LayerNo layer i]
  {x : Both} {H : Known} {tabs : List Tab} {L : Starts} {C : Menu.Common.V} {q k v : Atom.V} {l : ℕ}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
local notation "κ" => under i "attention" storedKeys
local notation "ζ" => zone layer "attention"
local notation "μ" => kindOf layer "attention"
local instance roomFold : Fold := KL.Menu.fold room
omit Y in
theorem tok_room : Seats.dict room = tokDict room := rfl
macro "amid" : tactic => `(tactic| (intro _ m; simp only [tok_room, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢; clear * - m; tauto))
macro "found" : tactic => `(tactic| first | computes | exact of_decide_eq_true (by computes))
abbrev nearOn : Dict := [onCard, onSlot, tD room, hD, (Spec.pos, [Model.pos]), qD, kD]
abbrev farOn : Dict := [onCard, onSlot, (room.span, [row]), (Reach.fold, [farFold]), hD, (Spec.pos, [Model.pos]), qD, kD]
abbrev keysAt : Dict := [tD room, spanD room, kD]
abbrev restOn : Dict := [onCard, onSlot, hD, (Spec.pos, [Model.pos]), qD]
abbrev askOn : Dict := [onCard, (room.span, [span]), (Spec.pos, [Model.pos]), qD, hD]
section
variable (i l)
def nearSeg : Seg := let n key := cell ι ("attention/" ++ key); let seen := [tileVar room, keyspan room, Nemotron.Axis.key]; let w := Spec.triangle room * AttentionRules.weight room ι
  ⟨n "near/tops", n "near/top", n "near/total", n "near/mix", n "scores/weights", n "scores/table", nearOn, id,
    rowTop ι, .sums [tileVar room, Nemotron.Axis.key] (Spec.inRow room * KL.Super.Hybrid.Far.AttentionRules.marks (AttentionRules.scores room ι)), gap ι, .sums seen w,
    .sums seen (w * .leaf (n "project/v") (Nemotron.earlier room [keyHead, c]))⟩
def farSeg : Seg := let n key := cell (farLayer ι l) ("attention/far/" ++ key); let seen := [Reach.fold, Nemotron.Axis.key]
  ⟨n "tops", n "top", n "total", n "mix", n "scores/weights", n "scores/table", farOn,
    Reach.given l, Reach.asked l (rowTop ι), .sums seen (KL.Super.Hybrid.Far.AttentionRules.marks (farCell ι l)), farGap ι l, .sums seen (farWeight ι l), .sums seen (farWeight ι l * copy ι l "v")⟩
def segs : List Seg := nearSeg i :: (List.range Deal.pieces).map (farSeg i)
def copies : List Spec.Ex := ["k", "v"].map fun k => copy ι l k - fetched l (cell ι ("attention/project/" ++ k)) [keyHead, c]
def farPart : Kind := let m := middle room i
  ⟨"attention", (attended (i + 1)).rest room :: KL.Super.Hybrid.Far.AttentionRules.tabs ι m, .all [others ι,
    ending room (i + 1) (attended (i + 1)) afterNarrow "o" m (KL.Super.Hybrid.AttentionRules.update room ι)], {}⟩
def farNames : List Nm := (["queries", "q", "keys", "k", "v"].map (cell ι <| "attention/project/" ++ ·)) ++
  ((List.range Deal.pieces).flatMap (fun l => ["k", "v"].map (cell (farLayer ι l) <| "attention/far/" ++ ·)) ++ (cell ι "attention/attend/words" :: cell ι "attention/row_top" ::
  ((segs i).flatMap (fun s => [s.tops, s.top]) ++ ((segs i).flatMap (fun s => [s.table, s.weights, s.total, s.mix]) ++ (cell ι "attention/attend/mix" ::
  cell ι "attention/average/table" :: cell ι "attention/average/o" :: cutNames (attended (i + 1)))))))
end
variable (layer i q k v) in
def Projected (x : Both) : Prop := NamedOn x (cell ι "attention/project/q") (queryGroups room) ((μ).tokens ++ (Hybrid.queries ++ entries)) q ∧
  NamedOn x (cell ι "attention/project/k") (keyGroups' room) ((μ).tokens ++ Bounds.keyHead :: entries) k ∧
  NamedOn x (cell ι "attention/project/v") (keyGroups' room) ((μ).tokens ++ Bounds.keyHead :: entries) v
omit Y S in
theorem farPlain {w : Var} {z} (m : w.name ∈ [1, 2, 4, 5, 18, 19, 35, 200, 201, 202, 209] := by simp [Batch.span, Batch.slot]) : (κ).masked w z = z :=
  Masks.masked_none ((lacks : (κ).Lacks _).find m)
theorem Projected.query (h : Projected layer i q k v x) : Zoned ζ x (lineOn [cD]) q ((KL.Super.stored room ι "attention/project/q" AttentionRules.heads).val x.W) :=
  h.1.on (D := [qD, hD, cD] ++ Seats.dict room) (spells_with [qD, hD, cD] rfl fun _ => id) (lights_tokens fun _ m => .inl (axes_mono (E := [qD, hD, cD]) (List.subset_append_left ..) m))
omit Y S in
theorem un_slot {z} : (κ).masked room.slot z = z := farPlain
omit Y S in
theorem un_span {z} : (κ).masked room.span z = z := farPlain
theorem scores_at {name n} {f : Axis} [(ζ).Marks [f]] (D : Dict) (V : D.Valid) (o : ¬(κ).stored n) (fresh : ∀ v ∈ D.vars, v.name ≠ 94) (p : (Readable.bare
    [card, (μ).slot, row, Model.pos, f, boundedOf "key_head" 32, boundedOf "query0" 4, axis "query1" 4, Model.key]).Perm D.axes) :
    Does (Hybrid.scoreTable.V μ name f) fun t l => l = [.table t n (D.map (·.2))] ∧ FieldsOn t (pieceFields KL.Super.Attention.steps ++ [("gates", 17)]) false ∧
      Berth κ ζ D t ⟨n, each D.vars⟩ (D.map (·.2)) :=
  (Does.tableOn n (D.map (·.2)) (Zone.Marks.sized ζ (A := [(μ).slot, row, Model.pos, f, boundedOf "key_head" 32, boundedOf "query0" 4, axis "query1" 4])).1.1
    (by simp [Unmasked, Model.key, axis])).mono fun t _ ⟨e, N, sz, _⟩ => ⟨e, N, Berth.all (A := [card, (μ).slot, row, Model.pos, f, boundedOf "key_head" 32, boundedOf "query0" 4, axis "query1" 4, Model.key]) D N.fair sz ((Kinded.switched (m := μ)).mono (by simp)) V p o ⟨fresh, rfl⟩⟩
/-- The row's own chunk. -/
abbrev nearOf (layer : String) (C : Menu.Common.V) (q k v : Atom.V) : Far.Scored.V :=
  { toPiece := { name := "near", asked := id, back := id, keys := id }, scores := Hybrid.scoreTable.V (kindOf layer "attention") "scores" fold
    gaps top := Tensor.summed.V (C.rows * top) [span] - C.later * Tensor.summed.V (C.rows * top) [span] + (2 ^ 31 + 15 * 2 ^ 17 - (2 ^ 30 - 1)) * C.later -
      Tensor.summed.V (C.tiles * Tensor.summed.V (q * Hybrid.earlier.V k) entries) [span, keySpan]
    marks a := Tensor.summed.V (C.rows * a) [row, fold, Model.key], mixed a b := Tensor.summed.V (C.tiles * a * b) (row :: fold :: Hybrid.keys), values := Hybrid.earlier.V v }
theorem near_suited : Suited layer i storedKeys (nearSeg i) (nearOf layer C q k v) := by
  obtain ⟨-, lf⟩ := later_facts (B := room) (K := κ) lacks
  have tf : (Spec.triangle room).free ⊆ [tileVar room, room.span, keyspan room] := by unfold Spec.triangle; split <;> frees []
  simp only [List.subset_def, List.mem_cons, List.not_mem_nil, or_false] at lf tf
  refine ⟨scores_at (nearSeg i).D (Dict.valid nearOn) (by found) (by found)
    (.cons _ (.cons _ (.cons _ (List.perm_middle (l₁ := [fold, axis "key_head" 32])).symm))), ⟨by found, by found⟩, ⟨?_, fun a => ?_⟩, rfl, .sub rfl, fun a => ?_⟩
  · simp only [List.forall_mem_cons, nearSeg]
    refine ⟨fun _ => id, ?_, fun a => ?_, nofun⟩
    · frees [KL.Super.Hybrid.Far.AttentionRules.marks, atLevel, AttentionRules.scores, AttentionRules.pairs, Spec.inRow, Spec.datum, KL.Super.AttentionRules.atTop, Nemotron.Pieces.pick, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append]
    · have := @tf a; free_simp [AttentionRules.weight, AttentionRules.pairs, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append]; tauto
  · have := @tf a; free_simp [nearSeg, AttentionRules.weight, AttentionRules.pairs, Nemotron.earlier, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append]; tauto
  · have := @lf a; have := @tf a
    free_simp [nearSeg, Seg.scores, gap, top, KL.Super.stored, AttentionRules.heads, Nemotron.earlier, Spec.inRow, Spec.datum, Nemotron.Pieces.value, Nemotron.Pieces.pick,
      Free.token, Dict.vars, List.map, show 0 < KL.Super.Attention.steps.widest by decide]
    grind
theorem near_works (P : Commons room L C) (w : PlainWording x) (t : HasTiles room L x) (h : Projected layer i q k v x) :
    Works layer i storedKeys (rowTop ι) (nearSeg i) (nearOf layer C q k v) x := by
  obtain ⟨ls, -⟩ := later_facts (B := room) (K := κ) lacks
  have ts : (κ).sums (Spec.triangle room) = Spec.triangle room := rfl
  have tc e j : (Spec.triangle room).val x.W (Function.update e c j) = (Spec.triangle room).val x.W e := Ex.val_free _ fun v m => Nemotron.update_other <| by
    have : (Spec.triangle room).free ⊆ [tileVar room, room.span, keyspan room] := by unfold Spec.triangle; split <;> frees []
    have := this m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl | rfl | rfl <;> nofun
  have tiles := (P.tiles.2 x t).on (Z := ζ); have rows := (P.rows.2 x t).on (Z := ζ)
  refine ⟨(fit_attention w).mono (by show nearOn ⊆ _; amid), fun _ => id, fun _ _ _ _ => id, fun a p => ?_, fun a (p : Zoned ζ x nearOn _ _) => ?_, fun a (p : Zoned ζ x nearOn _ _) => ?_⟩
  · have top := Zoned.sums' (A := [span]) (D := nearOn) [(room.span, [span])] ((rows.mono (by amid)).mul (p.mono (by amid))) (Dict.valid _) .rfl (KindZone.all [span])
    have later := ((P.later.2 x t).on (Z := ζ)).mono (E := nearOn) (by amid)
    have qk := Zoned.sums' (A := entries) (D := [(room.span, [span]), spanD room] ++ nearOn) [cD] ((h.query.mono (by amid)).mul ((zoned_earlier h.2.1).mono (by amid)))
      (Dict.valid _) (.of_eq rfl) (KindZone.all entries)
    have := Zoned.sums' (A := [span, keySpan]) (D := nearOn) [(room.span, [span]), spanD room] ((tiles.mono (by amid)).mul qk) (Dict.valid _) .rfl (KindZone.all [span, keySpan])
    refine Zoned.congr (D := nearOn) (by lit) fun _ _ _ _ => ?_
    simp [nearSeg, gap, KL.Super.Hybrid.Far.AttentionRules.top, un_span, farPlain, ls, ts, tc, Spec.summed, Dict.vars, Spec.inRow, Spec.datum, KL.Super.stored, Finset.mul_sum, mul_assoc, AttentionRules.heads]
  · exact (Zoned.sums' (A := [row, fold, Model.key]) (D := lineOn []) [tD room, kD] ((rows.mono (by amid)).mul (p.mono (by amid))) (Dict.valid _) .rfl
      (KindZone.all [row, fold, Model.key])).congr fun _ _ _ _ => by
      simp [nearSeg, farPlain, Spec.summed, Dict.vars, Spec.inRow, Spec.datum, KL.Super.Hybrid.Far.AttentionRules.marks, atLevel, KL.Super.AttentionRules.atTop, Nemotron.Pieces.pick]; rfl
  · have both : Zoned ζ x (keysAt ++ lineOn []) _ _ := (tiles.mono (by amid)).mul (p.mono (by amid))
    exact ⟨(Zoned.sums' (A := row :: fold :: Hybrid.keys) keysAt (both.mul (.ofNat (k := 1))) (Dict.valid _) (.of_eq rfl) (KindZone.all [row, fold, keySpan, Model.key])).congr
      fun _ _ _ _ => by simp [nearSeg, farPlain, ts, Spec.summed, Dict.vars, AttentionRules.weight]; rfl,
      (Zoned.sums' (A := row :: fold :: Hybrid.keys) (D := lineOn [cD]) keysAt ((both.mono (by amid)).mul ((zoned_earlier h.2.2).mono (by amid))) (Dict.valid _) (.of_eq rfl)
        (KindZone.all [row, fold, keySpan, Model.key])).congr fun _ _ _ _ => by simp [nearSeg, farPlain, ts, Spec.summed, Dict.vars, AttentionRules.weight]; rfl⟩
theorem _root_.Readable.Direct.Does.through {α β γ} {m : V α} {g : α → β} {f : β → RV γ} {Q} (h : Does (StateT.lift m >>= fun a => f (g a)) Q) :
    Does (StateT.lift (m >>= fun a => Pure.pure (g a)) >>= f) Q := h
abbrev copyOn : Dict := [onCard, onSlot, (Reach.fold, [farFold]), kD, hD, cD]
/-- A copy of k or v at the piece's keys. -/
theorem Tells.copied {p key y u log names R post} (P : FarPieced l p) (ok : Deal.ok) (lt : l < Deal.pieces) (m : key ∈ ["k", "v"])
    (st : Stores u ([card, (μ).slot, farFold, Model.key] ++ Bounds.keyHead :: entries) (p.keys (Tensor.rename.V (y : Atom.V) [Model.pos] [Model.key])))
    (h : ∀ x, H x → (PlainWording x ∧ Based Deal.data x.W) ∧ NamedOn x (cell ι ("attention/project/" ++ key)) (keyGroups' room) ((μ).tokens ++ Bounds.keyHead :: entries) y)
    (t : Tells (fun x => H x ∧ Zoned ζ x copyOn u ((copy ι l key).val x.W)) log names R tabs post) :
    Tells H (.kept u (cell (farLayer ι l) ("attention/far/" ++ key)) (copyOn.map (·.2)) :: log) (cell (farLayer ι l) ("attention/far/" ++ key) :: names)
      (fun x => x.Zero ((κ).rule (copy ι l key - fetched l (cell ι ("attention/project/" ++ key)) [keyHead, c])) ∧ R x) tabs post := by
  have u : (ζ).Spans copyOn ([card, (μ).slot, farFold, Model.key] ++ Bounds.keyHead :: entries) := Zone.spans_perm ((Kinded.switched (m := μ)).mono (by simp)) (.of_eq rfl)
  have sp : Spells copyOn (each copyOn.vars) _ := spells_each _ rfl fun _ => id
  refine .keptK (Dict.valid _) _ sp st (.all st.1.1.2.1) u ⟨?_, fun _ _ => by free_simp [Dict.vars, List.map], by frees [fetched, Dict.vars, List.map]⟩
    (fun x k => ⟨((fit_attention (h x k).1.1).plain Reach.fold [farFold]).mono (by amid), ?_⟩) (t.mono (fun x k => ⟨k.1, k.2.on sp u.1⟩) .rfl (fun _ _ => .rfl) fun _ => id)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> found
  · rw [show ∀ n, (κ).sums (fetched l n [keyHead, c]) = fetched l n [keyHead, c] by simp [fetched, farPlain]]
    exact ((P.fetch (h x k).1.2 (E := [hD, cD]) ok lt (h x k).2 (Inner.tokens (Z := ζ)) (fun _ => id) (by found) (Dict.valid _) (by found)).mono (by amid)).1
abbrev farOf (layer : String) (p : Far.Piece.V) (q : Atom.V) (a b : Tensor.V) : Far.Scored.V :=
  ⟨p, Hybrid.scoreTable.V (kindOf layer "attention") (toString p.name ++ toString "/scores") farFold,
    fun top => Far.down.V top - Tensor.summed.V (Far.down.V (p.asked q) * a) entries, Far.up.V, fun a b => Far.up.V (a * b), b⟩
theorem far_works {p a b} (P : FarPieced l p) (w : PlainWording x) (d : Based Deal.data x.W) (n : Projected layer i q k v x) (ka : Zoned ζ x copyOn a ((copy ι l "k").val x.W))
    (kb : Zoned ζ x copyOn b ((copy ι l "v").val x.W)) : Works layer i storedKeys (rowTop ι) (farSeg i l) (farOf layer p q a b) x := by
  have up {E a z} (p : Zoned ζ x (inPiece ++ (room.span, [row]) :: (restOn ++ E)) a (Spec.Ex.val x.W z)) (V) : Zoned ζ x (lineOn E) _ _ := (p.up V).mono (by amid)
  refine ⟨((((fit_attention w).plain Reach.fold [farFold]).plain room.span [row]).mono (by show farOn ⊆ _; amid)), fun a p => ?_, fun E m a z p => ?_, fun a p => ?_,
    fun a (p : Zoned ζ x farOn _ _) => ?_, fun a (p : Zoned ζ x farOn _ _) => ⟨?_, ?_⟩⟩
  · exact ((P.asked d (D := askOn) (p.mono (by amid)) (Dict.valid _) (.head _)).mono (by amid)).congr fun _ _ _ _ => by simp [farSeg, Reach.asked, Reach.asking, un_slot, farPlain, rowTop, KL.Super.stored]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl; exacts [(P.back d (D := askOn) (p.mono (by amid)) (Dict.valid _) (.head _)).mono (by amid),
      (P.back d (D := askOn ++ [cD]) (p.mono (by amid)) (Dict.valid _) (.head _)).mono (by amid)]
  · have top := (Zoned.down (D := restOn) (p.mono (by amid)) (by found)).mono (E := farOn) (by amid)
    have ask := Zoned.down (P.asked d (D := (room.span, [span]) :: [onCard, (Spec.pos, [Model.pos]), qD, hD, cD]) (n.query.mono (by amid)) (Dict.valid _) (by simp)) (by found)
    have := Zoned.sums' (A := entries) (D := farOn) [cD] ((ask.mono (by amid)).mul (ka.mono (by amid))) (Dict.valid _) (.of_eq rfl) (KindZone.all entries)
    exact (top.sub this).congr fun _ _ _ _ => by simp [farSeg, farGap, Reach.asked, Reach.asking, KL.Super.Hybrid.Far.AttentionRules.copy, un_slot, farPlain, Spec.summed, Dict.vars, KL.Super.stored]
  · exact (up (E := []) (p.mono (by amid)) (Dict.valid _)).congr fun _ _ _ _ => by
      simp [farSeg, farPlain, KL.Super.Hybrid.Far.AttentionRules.marks, atLevel, KL.Super.AttentionRules.atTop, Nemotron.Pieces.pick]; rfl
  · exact (up (E := []) (z := farWeight ι l) (((p.mul (.ofNat (k := 1))).mono (by amid)).congr fun _ _ _ _ => mul_one _) (Dict.valid _)).congr fun _ _ _ _ => by
      simp [farSeg, farPlain, farWeight]
  · exact (up (E := [cD]) (z := farWeight ι l * copy ι l "v") ((p.mono (by amid)).mul (kb.mono (by amid))) (Dict.valid _)).congr fun _ _ _ _ => by
      simp [farSeg, farPlain, farWeight, KL.Super.Hybrid.Far.AttentionRules.copy]
theorem Does.piece {p} (P : FarPieced l p) (ok : Deal.ok) (lt : l < Deal.pieces) (h : ∀ x, H x → (PlainWording x ∧ Based Deal.data x.W) ∧ Projected layer i q k v x) :
    Does (StateT.lift (Far.Piece.gathered.V p μ k (Bounds.keyHead :: entries)) >>= fun a => StateT.lift (Far.Piece.gathered.V p μ v (Bounds.keyHead :: entries)) >>= fun b =>
      Pure.pure (farOf layer p q a b)) fun y log => ((∀ v ∈ log, v.Inside) ∧ Suited layer i storedKeys (farSeg i l) y) ∧
      Tells (fun x => H x ∧ True) log (["k", "v"].map (cell (farLayer ι l) <| "attention/far/" ++ ·)) (fun x => ∀ z ∈ copies i l, x.Zero ((κ).rule z)) tabs
        (Works layer i storedKeys (rowTop ι) (farSeg i l) y) := by
  have fit := (Zone.Marks.sized ζ (A := [card, (μ).slot, farFold, Model.key] ++ Bounds.keyHead :: entries)).1.1
  unfold Far.Piece.gathered.V
  refine .through (.one (.storedOn _ _ fit) fun a ha => .through (.one (.storedOn _ _ fit) fun b hb => .pure ⟨⟨by simp [Event.Inside], scores_at (farSeg i l).D (Dict.valid farOn) (by found) (by found)
    (.cons _ (.cons _ (.cons _ (List.perm_middle (l₁ := [farFold, axis "key_head" 32])).symm))), ⟨by found, by found⟩, ⟨?_, ?_⟩, rfl, .sub rfl, fun a => ?_⟩,
    Tells.recast (Tells.copied P ok lt (key := "k") (by simp) ha (fun x k => ⟨(h x k.1).1, (h x k.1).2.2.1⟩) (Tells.copied P ok lt (key := "v") (by simp) hb
      (fun x k => ⟨(h x k.1.1).1, (h x k.1.1).2.2.2⟩) (.nil fun x k => far_works P (h x k.1.1.1).1.1 (h x k.1.1.1).1.2 (h x k.1.1.1).2 k.1.2 k.2))) .rfl fun _ _ => by simp [copies]⟩))
  · simp only [List.forall_mem_cons, farSeg]
    refine ⟨?_, ?_, ?_, nofun⟩ <;> frees [Reach.asked, Reach.asking, rowTop, KL.Super.stored, KL.Super.Hybrid.Far.AttentionRules.marks, atLevel, farCell, farWeight, square, KL.Super.AttentionRules.atTop,
      Nemotron.Pieces.pick, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append]
  · frees [farSeg, farWeight, square, KL.Super.Hybrid.Far.AttentionRules.copy, Free.token, Dict.vars, List.map, List.cons_append, List.nil_append]
  · frees [farSeg, Seg.scores, farGap, Reach.asked, Reach.asking, KL.Super.Hybrid.Far.AttentionRules.copy, KL.Super.stored, AttentionRules.heads, Nemotron.Pieces.value, Nemotron.Pieces.pick,
      Free.token, Dict.vars, List.map, show 0 < KL.Super.Attention.steps.widest by decide]
omit Y S in
theorem joined_facts (f : Seg → Spec.Ex) {vs} (s : ∀ y, (κ).sums (f y) = f y) (free : ∀ y, (f y).free ⊆ varsOf (tok room vs)) :
    let z := gathered 1 (f (nearSeg i)) fun l => f (farSeg i l)
    z.free ⊆ varsOf (tok room vs) ∧ ∀ W e, ((κ).sums z).val W e = ((segs i).map fun y => (y.back (f y)).val W e).sum := by
  refine ⟨List.append_subset.2 ⟨free _, fun a m => ?_⟩, fun W e => ?_⟩
  · obtain ⟨_, j, b⟩ := Free.total.1 m; obtain ⟨l, -, rfl⟩ := List.mem_map.1 j
    have := @free (farSeg i l) a; free_simp [Reach.given, Reach.asking, Free.token] at this b ⊢; tauto
  · have this l : (κ).sums (Reach.given l (f (farSeg i l))) = Reach.given l (f (farSeg i l)) := by simp only [Reach.given, Masks.sums_mul, Masks.sums_sum, un_slot, s]; rfl
    simp only [gathered, Masks.sums_add, Masks.sums_mul, Masks.sums_total, List.map_map, Function.comp_def, this, s, segs, List.map_cons, List.sum_cons]
    simp [Function.comp_def]; rfl
omit Y S in
theorem zoned_joined {α} {D} {l : List α} {a : α → Tensor.V} {f : Seg → Spec.Ex} (h : List.Forall₂ (fun s y => Zoned ζ x D (a y) ((s.back (f s)).val x.W)) (segs i) l) :
    Zoned ζ x D (added.V (l.map a)) fun e => ((segs i).map fun y => (y.back (f y)).val x.W e).sum :=
  (Zoned.added' (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 h.flip))).congr fun _ _ _ _ => by simp [Function.comp_def]
end Readable.Direct.Super
