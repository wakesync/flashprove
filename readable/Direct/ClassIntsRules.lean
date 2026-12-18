-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one-time rules of the family ints, in groups. -/
import Direct.ClassGauge
import Direct.ClassWideTold
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said.Ints
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Sized hiding under told group
open KL.Ints (curveZeros three planeAxis pow2)
open KL.Llama (pA cA)
open KL.Reach.Int (heatOnce heatRooms floorRoom)
open Wide (copyRoom)
local notation "𝔽" => Direct.F
attribute [local instance] KL.Sized.rooms
theorem _root_.Readable.Direct.Once.Apart.sub {D i gs gs'} (h : Apart D i gs) (s : gs'.Sublist gs) : Apart D i gs' :=
  ⟨Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun g m => h.each g (s.subset m), decide_eq_true ((of_decide_eq_true (Bool.and_eq_true_iff.1 h.ok).2).sublist (s.flatMap _))⟩,
    List.map_congr_left fun n m => List.map_inj_left.1 h.here n ((s.flatMap _).subset m)⟩
variable {W : KL.Spec.World} [R : KL.Spec.Reach] [Z : KL.Llama.Dial] (j : ℕ)
abbrev P := cut false
abbrev block (g : KL.Spec.Ex) := under false false j g
abbrev experts (g : KL.Spec.Ex) := under false true j g
local macro "either" : tactic => `(tactic| (obtain ⟨_ | _⟩ := R <;> evident))
local macro "shuffle" : tactic => `(tactic| (constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> with_reducible assumption))
def items : List Item := (P.rules (.all ((ranges j).map (·.rules j)))).within
def isWord (q : Item) : Bool := q.1.key.startsWith "words/"
def told : List Rules := (singles j).map (toldAs "" j)
def living : Rules := { zero := [KL.Ints.weight 0 "live/experts" [.on [KL.Ints.anyCard, ofCard]] - expertMask.on] }
def startAsks := gatedAsks P (block 0 1) (switch 0 "family") (bounds 0)
def startGroup : Group := { core := .all (living :: { within := items 0 } :: told 0), asks := startAsks }
def zeros : List (Masks × List (String × KL.Spec.Ex)) := [(block j (awake j), Wide.curving j "" KL.Sized.dense), (experts j (switch j "experts"), Wide.curving j "routed_" KL.Sized.group)]
def gated : List (Masks × KL.Spec.Ex × List Room) := [(block j 1, awake j, bounds j), (experts j 1, awake j, [siluRoom j "routed_" KL.Sized.group]),
  (experts j 1, switch j "experts", halfRooms j "routed_" KL.Sized.group)]
def rooms : List Ask := (gated j).flatMap fun q => gatedAsks P q.1 q.2.1 q.2.2
/-- All that reads words and weights alone. -/
def asks : List Ask := (zeros j).flatMap (fun q => noughts P q.1 q.2) ++ rooms j
def firstAsks : List Ask := firsts.flatMap fun r => (rangeRooms j r).map (P.ask (block j (awake j)) ·)
def copyRooms : List Room := [copyRoom j "q" [gA, hA, cA] 3 0, copyRoom j "k" [hA, cA] 3 0, copyRoom j "silu" [KL.Sized.dense, three, planeAxis] 4 (pow2 24)]
def copyAsks : List Ask := P.ask (experts j 1) (copyRoom j "routed_silu" [KL.Sized.group, three, planeAxis] 4 (pow2 24)) :: (copyRooms j).map (P.ask (block j 1) ·)
def plainGroup : Group := { core := .all ({ within := items j } :: told j ++ (zeros j).map fun q => P.rules (q.1.rules { zero := q.2.map (·.2) }))
                            asks := rooms j ++ (firstAsks j ++ copyAsks j) }
def gauged : List Group := gaugedKeys.map (gaugeOf false j)
def heatGroup : Group := { core := { zero := (heatOnce j).zero.take (if j = 0 then 2 else 1), within := (heatOnce j).within.take (if j = 0 then 2 else 0) }
                           asks := gatedAsks P (block j 1) (awake j) (heatRooms j) }
def floorAsk : Ask := P.ask Once.unmasked (floorRoom j)
def floorGroup : List Group := if j % 4 = 0 then [{ asks := [floorAsk j] }] else []
variable {j}
theorem once_at : (P.rules (onceAt j)).Hold W ↔ (Rules.all ({ within := items j } :: told j)).Hold W ∧ ∀ q ∈ onceKinds j, (P.rules (q.1.rules q.2)).Hold W := by
  have a : ((singles j).map (KL.Sized.told j)).map P.rules = told j := by cases j <;> evident
  have b : P.rules (.all ((ranges j).map (·.rules j))) = { within := items j } := by cases j <;> evident
  rw [onceAt, Cutting.rules_all, List.map_append, List.map_append, a, hold_all, List.forall_mem_append, List.forall_mem_append, ← hold_all (l := List.map _ (List.map _ (ranges j))),
    ← Cutting.rules_all, b, hold_all, List.forall_mem_cons, and_comm (a := ∀ _ ∈ told j, _)]
  simp only [List.forall_mem_map]
theorem start_split : living.Hold W ∧ (P.rules (onceAt 0)).Hold W ↔ startGroup.Hold 0 W := by
  rw [once_at, Group.Hold, startGroup, hold_all (l := _ :: _ :: _), List.forall_mem_cons, ← hold_all, and_assoc]
  exact and_congr_right' (and_congr_right' (List.forall_mem_singleton.trans (switched_iff (by either))))
omit Z
variable (c : KL.Ints.Cells) (i : ℕ)
local notation "𝕫" => KL.Reach.Int.dial c
theorem start_apart : Apart (blockData false) 0 [@startGroup _ 𝕫, heatGroup 0] := ⟨by either, by either⟩
theorem layer_apart : Apart (blockData false) (i + 1) (@plainGroup _ 𝕫 (i + 1) :: gauged (i + 1) ++ heatGroup (i + 1) :: floorGroup (i + 1)) := by
  unfold floorGroup; split <;> exact ⟨by either, by either⟩
theorem layer_split : let _ := 𝕫; (P.rules (onceAt (i + 1))).Hold W ↔ ∀ g ∈ plainGroup (i + 1) :: gauged (i + 1), g.Hold (i + 1) W := by
  intro _
  have a q m := switched_iff (W := W) (j := i + 1) (List.all_eq_true.1
    (show (gated (i + 1)).all fun x => x.2.2.all fun q => P.fits x.1 { q with a := x.2.1 * q.a } by either) q m)
  have f : firsts.all fun r => (rangeRooms (i + 1) r).all (P.fits (block (i + 1) (awake (i + 1))) ·) := by evident
  have b {K} {qs : List Room} := Cutting.rooms_iff (P := P) (K := K) (i := i + 1) (W := W) (qs := qs)
  have e : (P.rules { within := [] }).Hold W := (hold_iff rfl).2 ⟨nofun, nofun⟩
  have z (x y : Item) : (P.rules { within := [x, y] }).Hold W ↔ (P.rules { within := [x] }).Hold W ∧ (P.rules { within := [y] }).Hold W :=
    (hold_all (l := [P.rules { within := [x] }, P.rules { within := [y] }])).trans (by simp)
  have s {K l x y} := Cutting.split_iff (P := P) (K := K) (W := W) (R := { zero := l, within := [x, y] }) rfl
  have u h g : (Wide.curving (i + 1) h g).map (·.2) = curveZeros (i + 1) h g := rfl
  let K := block (i + 1) (switch (i + 1) "block"); let roots := heads.map (·.limbs (i + 1)); let Q := [hA, pA, cA]
  rw [once_at, onceKinds, if_neg i.succ_ne_zero, List.forall_mem_cons (a := plainGroup _), Group.Hold, show gauged (i + 1) =
    [gaugeGroup P K (i + 1) 1 "words/cap" KL.Ints.gaugeFinest (gA :: Q) "q" (roots.take 1) ((headRooms (i + 1)).take 2),
      gaugeGroup P K (i + 1) 1 "words/cap" KL.Ints.gaugeFinest Q "k" roots.tail ((headRooms (i + 1)).drop 2), gaugeGroup P K (i + 1) 1 "words/cap" KL.Ints.gaugeFinest Q "v" [] []] ++
    ["gate", "up"].map (gaugeGroup P K (i + 1) 1 "words/inner_cap" KL.Ints.gaugeFine [KL.Sized.dense, KL.Llama.member] · [] []) ++ ["routed_gate", "routed_up"].map
      (gaugeGroup P (experts (i + 1) (switch (i + 1) "experts")) (i + 1) KL.Sized.live "words/inner_cap" KL.Ints.gaugeFine [expert, KL.Sized.group, KL.Llama.member] · [] []) by evident]
  simp only [plainGroup, rooms, firstAsks, copyAsks, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons (a := P.ask ..), List.map_cons, List.map_nil,
    List.forall_mem_cons (a := gaugeGroup ..)]
  rw [← forall₂_congr a, ← b (by evident), ← Cutting.room_iff (by evident), ← forall₂_congr fun r m => b (List.all_eq_true.1 f r m)]
  iterate 7 rw [gauge_iff (by evident)]
  simp only [gated, zeros, blockOnce, routedOnce, routedBounds, firsts, headRooms, KL.Sized.heads, copyRooms, copyRoom, copy, under, u, K, Q, roots, if_true, Bool.false_eq_true, if_false,
    show awake (i + 1) = switch (i + 1) "block" from rfl, range_rules, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.take, List.drop, List.tail, List.forall_mem_cons, List.forall_mem_append,
    Cutting.masks_all, Cutting.rules_all, hold_all, s, z, e, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  shuffle
omit R in
theorem heat_split : (P.rules (heatOnce j)).Hold W ↔ (heatGroup j).Hold j W := by
  rw [heatOnce, Cutting.rules_all, hold_all, List.map_cons, List.forall_mem_cons, List.map_singleton, List.forall_mem_singleton]
  exact and_congr (iff_of_eq (congrArg (Rules.Hold · W) (by cases j <;> evident))) (switched_iff (by cases j <;> evident))
variable [Depth] in
theorem once_split : let _ := 𝕫; (P.rules once).Hold W ↔ startGroup.Hold 0 W ∧ ∀ i < KL.Menu.layers, ∀ g ∈ plainGroup (i + 1) :: gauged (i + 1), g.Hold (i + 1) W := by
  simp only [once, Cutting.rules_all, hold_all, List.map_cons, List.forall_mem_cons (a := P.rules _), List.forall_mem_map, List.mem_range, layers_iff, ← start_split, layer_split, and_assoc]; rfl

/-! ## Beyond the ranges of words -/
def Layer (W : KL.Spec.World) : Prop := (∀ q ∈ @asks _ 𝕫 i, q.Met W) ∧ (∀ key ∈ kinKeys false, (rangeItem false i key).Holds W) ∧ ∀ g ∈ gauged i, g.Some (blockData false) W
/-- The first keys and values are 0 where they are dead. -/
def Dead (W : KL.Spec.World) : Prop := ∀ key ∈ ["first_k", "first_v"], ∀ e, Ok e → ¬Ajar (P.gates (block i (awake i)) [hA, pA, cA]) W e → W ⟨.weight, i, key⟩ (vals e (each [hA, pA, cA])) = 0
omit R
variable [Setting] [Depth] {R : KL.Spec.Reach} (e : Depth.reach = R) (t : Told W.weights) (s : Small W)
include e t s
theorem start_iff : let _ := 𝕫; startGroup.Met W ↔ ∀ q ∈ startAsks, q.Met W := by
  have k part (m : part ∈ ["cos", "sin"]) := t.model (key := "words/" ++ "" ++ part) (r := .flat s!"model/{"ints"}/{""}{part}" [32 * longest, 64]) (by
    simp only [modelReadings, List.mem_append]; exact .inl (.inr (List.mem_flatMap.2 ⟨_, .head _, List.mem_flatMap.2 ⟨_, m, .head _⟩⟩)))
  obtain ⟨a, b⟩ := k _ (.head _); obtain ⟨x, y⟩ := k _ (.tail _ (.head _))
  have l := (t.model (key := "live/experts") (r := .cycle "mask/expert0" 8 16 4) (by simp [modelReadings])).1
  have m := (t.mask (key := "expert0") (by repeat constructor)).1
  rw [longest, e] at a b x y; clear k e
  refine and_iff_right (hold_all.2 (List.forall_mem_cons.2 ⟨(hold_iff rfl).2 ⟨List.forall_mem_singleton.2 fun e he => ?_, nofun⟩,
    List.forall_mem_cons.2 ⟨(hold_iff rfl).2 ⟨nofun, ?_⟩, (t.start (b := false) s nofun).told (by evident)⟩⟩))
  · have := he KL.Ints.anyCard; have := he ofCard
    spell_out
    simp [KL.Spec.Ex.val, KL.Ints.anyCard, ofCard] at *
    rw [l _ (by omega), m _ (by omega), add_neg_eq_zero]; congr 1; omega
  obtain ⟨_ | _⟩ := R <;> exact List.forall_mem_cons.2 ⟨a.within (b (by decide)) s (by evident) (by decide), List.forall_mem_singleton.2 (x.within (y (by decide)) s (by evident) (by decide))⟩
omit e t s [Setting] [Depth] in
/-- The same, with the numbers written out: shift, limbs, range. -/
theorem copies_at {qs : List Ask} (ns : List (ℤ × ℕ × ℤ × ℤ)) {l : List Item} (n : l.length = ns.length)
    (e : qs.map (fun q => (q.a, q.limbs)) = l.zipWith (fun y k => (.add (.leaf y.1 y.2.1) (.num k.1), k.2.1)) ns) (r : l.map (·.2.2) = ns.map (·.2.2))
    (b : ∀ k ∈ ns, 0 ≤ k.2.2.1 + k.1 ∧ k.2.2.2 + k.1 < 128 ^ k.2.1) (h : ∀ y ∈ l, y.Holds W) : ∀ q ∈ qs, q.Met W := by
  induction qs generalizing ns l with
  | nil => nofun
  | cons q qs ih =>
    obtain _ | ⟨y, l⟩ := l; · cases e
    obtain _ | ⟨k, ns⟩ := ns; · cases e
    obtain ⟨a, e⟩ := List.cons.inj e; obtain ⟨a, c⟩ := Prod.mk.inj a; obtain ⟨r, u⟩ := List.cons.inj r
    refine List.forall_mem_cons.2 ⟨copy_met (range := k.2.2) ?_ (h _ (.head _)), ih _ (Nat.succ.inj n) e u (fun k m => b k (.tail _ m)) fun y m => h y (.tail _ m)⟩
    simp only [copyItem, a, c]; rw [if_pos (b _ (.head _)), ← show y.2.2 = k.2.2 from r]
omit e in
theorem layer_iff (lt : i < KL.Menu.layers) (d : Dead (i + 1) W) :
    (@plainGroup _ 𝕫 (i + 1)).Met W ↔ (∀ q ∈ @asks _ 𝕫 (i + 1), q.Met W) ∧ ∀ key ∈ kinKeys false, (rangeItem false (i + 1) key).Holds W := by
  have w : Wording W intsLayer _ _ := t.wording (b := false) s nofun lt
  have z : (zeros (i + 1)).all fun q => (q.2.map (·.2)).all (Cutting.plain q.1) := by evident
  have a : ∀ q ∈ (items (i + 1)).filter isWord, q.Holds W := w.items (by evident) (by evident)
  have y : ∀ q ∈ copyAsks (i + 1), q.Met W := copies_at [(2 ^ 24, 4, -2 ^ 24, 2 ^ 24 - 1), (0, 3, 0, 65535), (0, 3, 0, 65535), (2 ^ 24, 4, -2 ^ 24, 2 ^ 24 - 1)]
    (l := ["routed_silu", "q", "k", "silu"].map (itemOf (items (i + 1)) <| "words/" ++ ·)) rfl (by evident) (by evident) (by decide) (w.items (by evident) (by evident))
  have u : ∀ R ∈ told (i + 1), R.Hold W := w.told (by evident)
  have f : (∀ q ∈ firstAsks (i + 1), q.Met W) ↔ ∀ key ∈ ["first_k", "first_v"], (rangeItem false (i + 1) key).Holds W := by
    simp only [firstAsks, List.forall_mem_flatMap, firsts, List.forall_mem_cons (a := Range.mk ..), List.forall_mem_cons (α := String)]
    exact and_congr ((range_asks (by evident) s (by evident) (d _ (.head _))).trans (iff_of_eq (by evident)))
      (and_congr ((range_asks (by evident) s (by evident) (d _ (.tail _ (.head _)))).trans (iff_of_eq (by evident))) (by simp))
  have g : (∀ q ∈ (items (i + 1)).filter (!isWord ·), q.Holds W) ∧ (∀ q ∈ firstAsks (i + 1), q.Met W) ↔ ∀ key ∈ kinKeys false, (rangeItem false (i + 1) key).Holds W := by
    rw [f, show List.filter _ _ = ["q", "k", "v", "o", "router", "gate", "up", "down", "routed_gate", "routed_up", "routed_down"].map (rangeItem false (i + 1)) by evident,
      List.forall_mem_map, ← List.forall_mem_append]
    exact forall_congr' fun _ => imp_congr_left (List.Perm.mem_iff (by decide))
  simp only [← g, Group.Met, plainGroup, hold_all, asks, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    forall₂_congr fun q m => noughts_iff (P := P) (W := W) (List.all_eq_true.1 z q m), hold_iff (R := { within := items _ }) rfl, List.forall_mem_filter] at a ⊢
  exact ⟨fun h => ⟨⟨h.1.2.2, h.2.1⟩, fun q m _ => h.1.1.2 q m, h.2.2.1⟩, fun h => ⟨⟨⟨nofun, fun q m => by have := a q m; have := h.2.1 q m; grind⟩, u, h.1.1⟩, h.1.2, h.2.2, y⟩⟩
omit s
variable (v : Based (blockData false) W) (d : ∀ i < KL.Menu.layers, Dead (i + 1) W)
include v d
theorem groups_iff : let _ := 𝕫; (startGroup.Some (blockData false) W ↔ ∀ q ∈ startAsks, q.Met W) ∧
    ∀ i < KL.Menu.layers, (∀ g ∈ plainGroup (i + 1) :: gauged (i + 1), g.Some (blockData false) W) ↔ Layer c (i + 1) W :=
  have k := (coherent_block false).1
  ⟨(Group.some_iff ((start_apart c).each _ (.head _)) rfl v k).trans (start_iff c e t v.small), fun i lt => by
    rw [List.forall_mem_cons, Group.some_iff ((layer_apart c i).each _ (.head _)) rfl v k, layer_iff c i t v.small lt (d i lt), and_assoc]; rfl⟩
theorem rules_iff : let F := KL.Menu.ints ⟨some c⟩
    F.once.Passes F.onceData W.weights ↔ (∀ q ∈ @startAsks _ 𝕫, q.Met W) ∧ ∀ i < KL.Menu.layers, Layer c (i + 1) W := by
  have o : (KL.Menu.ints ⟨some c⟩).once = P.rules (@once _ 𝕫 _) := e ▸ congrFun (parts_ex (K := KL.Menu.intsParts _) (K' := P.head nofun) rfl) _
  have g := groups_iff c e t v d
  intro F; rw [o, show F.onceData = blockData false by evident, passes_layers (fun W => (once_split c).trans (by rw [List.forall_mem_singleton]))
    ((start_apart c).sub (.cons_cons _ (List.nil_sublist _))) (fun i => (layer_apart c i).sub (List.sublist_append_left ..)) (coherent_block false) v, List.forall_mem_singleton, g.1, forall₂_congr g.2]
theorem far_iff (far : R = ⟨true⟩) : let F := @KL.Reach.ints _ c ⟨2⟩
    F.once.Passes F.onceData W.weights ↔ ((∀ q ∈ @startAsks _ 𝕫, q.Met W) ∧ ∀ i < KL.Menu.layers, Layer c (i + 1) W) ∧ (heatGroup 0).Met W ∧
      (∀ g < KL.Menu.layers / 4, (floorAsk (4 * g + 4)).Met W) ∧ ∀ i < KL.Menu.layers, (heatGroup (i + 1)).Met W := by
  subst far
  have o : (@KL.Reach.ints _ c ⟨2⟩).once = P.rules (KL.Reach.Int.once c) := congrFun (parts_ex (K := KL.Reach.intsParts c) (K' := P.head nofun) rfl) _
  have g := groups_iff c e t v d; have k := coherent_block false
  have four {Q : ℕ → Group → Prop} : (∀ i < KL.Menu.layers, ∀ g ∈ floorGroup (i + 1), Q (i + 1) g) ↔ ∀ g < KL.Menu.layers / 4, Q (4 * g + 4) { asks := [floorAsk (4 * g + 4)] } :=
    ⟨fun h g l => h (4 * g + 3) (by omega) _ (by rw [floorGroup, if_pos (by omega)]; exact .head _), fun h i l g m => by
      unfold floorGroup at m; split at m; swap; · cases m
      rw [List.mem_singleton.1 m, show i + 1 = 4 * (i / 4) + 4 by omega]; exact h _ (by omega)⟩
  have none W : Rules.Hold {} W := (hold_iff rfl).2 ⟨nofun, nofun⟩
  let _ : KL.Spec.Reach := ⟨true⟩
  intro F; rw [o, show F.onceData = blockData false by evident, passes_layers (n := KL.Menu.layers) (fun W => ?_) (start_apart c) (layer_apart c) k v]
  · have h j (ok : (heatGroup j).ok (blockData false)) := Group.some_iff ok rfl v k.1
    have f j : Group.Some { asks := [floorAsk j] } (blockData false) W ↔ (floorAsk j).Met W :=
      (Group.some_iff (by evident) rfl v k.1).trans ((and_iff_right (none W)).trans List.forall_mem_singleton)
    rw [List.forall_mem_cons, List.forall_mem_singleton, g.1, ← forall₂_congr g.2, h 0 (by evident)]
    simp only [List.forall_mem_append, List.forall_mem_cons (a := heatGroup _), imp_and, forall_and, four (Q := fun _ g => g.Some (blockData false) W), fun i => h (i + 1) (by evident), f]; shuffle
  have f j : (P.rules ((floorRoom j).rules j)).Hold W ↔ Group.Hold { asks := [floorAsk j] } j W :=
    (unmasked_iff rfl).trans ((Cutting.room_iff (by evident)).trans (by rw [Group.Hold, and_iff_right (none W), List.forall_mem_singleton]; rfl))
  rw [List.forall_mem_cons, List.forall_mem_singleton]
  simp only [KL.Reach.Int.once, Cutting.rules_all, hold_all, List.map_cons, List.map_append, List.forall_mem_cons (a := P.rules _), List.forall_mem_append, List.forall_mem_map, List.mem_range,
    layers_iff, once_split, heat_split, f, List.forall_mem_cons (a := heatGroup _), imp_and, forall_and, four (Q := fun j g => g.Hold j W)]
  shuffle
end Readable.Menu.Said.Ints
