-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the rules of the family wide ask beyond the ranges of words. -/
import Direct.ClassWideRules
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
local notation "𝔽" => Direct.F
variable {W : KL.Spec.World}
def itemOf (l : List Item) (key : String) : Item := (l.find? (·.1.key = key)).getD (⟨.weight, 0, ""⟩, [], 0, 0)
theorem items_keys {l : List Item} {P : Item → Prop} (keys : List String) (h : (l.map (·.1.key) ⊆ keys ∧ keys ⊆ l.map (·.1.key) : Bool)) (e : l.map (itemOf l ·.1.key) = l) :
    (∀ q ∈ l, P q) ↔ ∀ k ∈ keys, P (itemOf l k) := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  conv_lhs => rw [← e, List.forall_mem_map, ← List.forall_mem_map (P := (P <| itemOf l ·))]
  exact ⟨fun h k m => h k (b m), fun h k m => h k (a m)⟩
theorem all_layers {n} {a : List Group} {b : ℕ → List Group} {Q : ℕ → Group → Prop} :
    (∀ j, ∀ g ∈ (j.casesOn a fun i => if i < n then b i else [] : List Group), Q j g) ↔ (∀ g ∈ a, Q 0 g) ∧ ∀ i < n, ∀ g ∈ b i, Q (i + 1) g :=
  ⟨fun h => ⟨h 0, fun i l => by simpa [l] using h (i + 1)⟩, fun h j => by cases j; exacts [h.1, by simpa using fun g l => h.2 _ l g]⟩
theorem passes_layers {R : Rules} {D n a} {b : ℕ → List Group} (split : ∀ W, R.Hold W ↔ (∀ g ∈ a, g.Hold 0 W) ∧ ∀ i < n, ∀ g ∈ b i, g.Hold (i + 1) W) (x : Apart D 0 a)
    (y : ∀ i, Apart D (i + 1) (b i)) (d : Coherent D) (v : Based D W) : R.Passes D W.weights ↔ (∀ g ∈ a, g.Some D W) ∧ ∀ i < n, ∀ g ∈ b i, g.Some D W :=
  (passes_iff (fun W => (split W).trans (all_layers (Q := fun j g => g.Hold j W)).symm) (fun | 0 => x | i + 1 => by dsimp only; split; exacts [y i, .nil]) d.1 v).trans all_layers
namespace Wide
open KL.Broad (Q awake firsts switch normedKinds)
attribute [local instance] KL.Broad.rooms
section
variable [KL.Spec.Reach] (j : ℕ)
def firstItems : List Item := firsts.map fun r => (⟨.weight, j, "wide/" ++ r.key⟩, each Q, r.least, r.most)
def weightItems : List Item := (items j).filter (!isWord ·) ++ firstItems j
def Layer (W : KL.Spec.World) : Prop := (∀ q ∈ asks j, q.Met W) ∧ (∀ q ∈ weightItems j, q.Holds W) ∧ ∀ g ∈ gauged j, g.Some (blockData true) W
end
/-- The same in layer j: what is read off keys is then computed once, in layer 1. -/
def lay (j : ℕ) (n : Nm) : Nm := ⟨n.kind, if n.layer = 0 then 0 else j, n.key⟩
def layItem (j : ℕ) (q : Item) : Item := (lay j q.1, q.2)
def layEx (j : ℕ) : KL.Spec.Ex → KL.Spec.Ex
  | .leaf n ixs => .leaf (lay j n) ixs | .add a b => .add (layEx j a) (layEx j b) | .mul a b => .mul (layEx j a) (layEx j b) | .sum v a => .sum v (layEx j a) | a => a
theorem filter_lay {j p} {l : List Item} (h : ∀ q, p (layItem j q) = p q) : (l.map (layItem j)).filter p = (l.filter p).map (layItem j) := by
  rw [List.filter_map]; exact congrArg (List.map _ <| l.filter ·) (funext h)
theorem laid [Setting] {x place j} (w : Wording W x place j) {l : List Item} (t : l.all (wordItem x))
    (e : l.map (lay j ·.1) = l.map (⟨.weight, j, ·.1.key⟩)) : ∀ q ∈ l.map (layItem j), q.Holds W :=
  w.items (List.all_map.trans t) (by rw [List.map_map, List.map_map]; exact e)
theorem items_at [KL.Spec.Reach] (i : ℕ) : items (i + 1) = (items 1).map (layItem (i + 1)) := by evident
theorem within_at (i : ℕ) : letI : KL.Spec.Reach := ⟨true⟩
    (P.rules (KL.Broad.onceAt (i + 1))).within = (P.rules (KL.Broad.onceAt 1)).within.map (layItem (i + 1)) := by evident
theorem zero_at (i : ℕ) : letI : KL.Spec.Reach := ⟨true⟩
    (P.rules (KL.Broad.onceAt (i + 1))).zero = (P.rules (KL.Broad.onceAt 1)).zero.map (layEx (i + 1)) := by evident
/-- The first keys and values are 0 where they are dead. -/
def Dead (j : ℕ) (W : KL.Spec.World) : Prop := ∀ q ∈ firstItems j, ∀ e, Ok e → ¬Ajar (P.gates (block j (awake j)) Q) W e → W q.1 (vals e q.2.1) = 0
theorem firsts_iff {j} (s : Small W) (d : Dead j W) : (∀ q ∈ firstAsks j, q.Met W) ↔ ∀ q ∈ firstItems j, q.Holds W := by
  simp only [firstAsks, List.forall_mem_flatMap, firstItems, firsts, List.map, List.forall_mem_cons (a := Range.mk ..), List.forall_mem_cons (a := (_, _))]
  exact and_congr (range_asks (by evident) s (by evident) (d _ (.head _))) (and_congr (range_asks (by evident) s (by evident) (d _ (.tail _ (.head _)))) (by simp))
/-- Copies, with the numbers written out: shift, limbs, range. -/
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
variable [Setting] [Depth] {R : KL.Spec.Reach} (e : Depth.reach = R) (t : Told W.weights) (s : Small W)
include e
theorem once_eq : KL.Menu.broad.once = P.rules KL.Broad.once := by
  subst e; exact congrFun (parts_ex (K := KL.Menu.broadParts) (K' := { KL.Menu.broadParts with weights := [], cells _ := none }) rfl) _
include t s
theorem turns_hold : ∀ q ∈ (items 0).take 2, q.Holds W := by
  have k part (m : part ∈ ["cos", "sin"]) := t.model (key := "wide/words/" ++ "" ++ part) (r := .flat s!"model/{"wide"}/{""}{part}" [32 * longest, 2, 2, 64] true) (by
    simp only [modelReadings, List.mem_append]; exact .inl (.inr (List.mem_flatMap.2 ⟨_, .head _, List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩⟩)))
  obtain ⟨a, b⟩ := k _ (.head _); obtain ⟨c, d⟩ := k _ (.tail _ (.head _))
  rw [longest, e] at a b c d; clear k e
  obtain ⟨_ | _⟩ := R <;> exact List.forall_mem_cons.2 ⟨a.within (b (by decide)) s (by evident) (by decide), List.forall_mem_singleton.2 (c.within (d (by decide)) s (by evident) (by decide))⟩
variable (near : Depth.far = false)
include near
theorem start_iff : startGroup.Met W ↔ ∀ q ∈ startAsks, q.Met W := by
  have k {q} (m : q ∈ [("wide/words/roots", .flat "model/wide/root" [2]), ("wide/words/last", .flat "model/wide/last" [16]), ("wide/live/last", Reading.last "model/wide/last")]) :=
    t.model (key := q.1) (r := q.2) (by simp only [modelReadings, near]; exact List.mem_append_right _ (.tail _ (List.mem_append_right _ m)))
  obtain ⟨a, b⟩ := k (.head _); obtain ⟨c, d⟩ := k (.tail _ (.head _)); obtain ⟨l, -⟩ := k (.tail _ (.tail _ (.head _)))
  have x : ∀ q ∈ items 0, q.Holds W := List.take_append_drop 2 (items 0) ▸ List.forall_mem_append.2 ⟨turns_hold e t s,
    List.forall_mem_cons.2 ⟨a.within (b (by decide)) s (by evident) (by decide), List.forall_mem_singleton.2 (c.within (d (by decide)) s (by evident) (by decide))⟩⟩
  have w : Wording W wideStart _ _ := t.start (b := true) s fun _ => near
  have u : ∀ R ∈ told 0, R.Hold W := w.told (by evident)
  rw [startAsks, List.forall_mem_append, ← noughts_iff (by evident), Group.Met, startGroup, hold_all, List.forall_mem_cons, List.forall_mem_cons, unmasked_iff rfl,
    and_iff_left (And.intro ((hold_iff (R := { within := items 0 }) rfl).2 ⟨nofun, x⟩) u)]
  refine and_congr_left' (zeros_cons.trans (and_iff_right ((unmasked_iff rfl).1 ((hold_iff rfl).2 ⟨List.forall_mem_singleton.2 fun e he => ?_, nofun⟩))))
  have := he ⟨15, 180⟩; have := he ⟨15, 181⟩; have := he ⟨31, 23⟩
  spell_out
  simp [KL.Spec.Ex.val, KL.Spec.Ix.val, KL.radix, KL.num, KL.Aff.val, KL.volume, KL.tops] at *
  rw [l _ (by omega), c [_] (by simp; omega), show _ / 32 % 16 = e ⟨15, 181⟩ by omega, show _ / 512 = e ⟨15, 180⟩ by omega]
  simp [digits.V, swapped]; split <;> simp
theorem layer_iff {i} (lt : i < KL.Menu.layers) (d : Dead (i + 1) W) :
    (plainGroup (i + 1)).Met W ↔ (∀ q ∈ asks (i + 1), q.Met W) ∧ ∀ q ∈ weightItems (i + 1), q.Holds W := by
  have w : Wording W wideLayer _ _ := t.wording (b := true) s (fun _ => near) lt
  have k key (m : key ∈ ["bias", "bonus"]) {a b} (f : wordRange s!"{""}/{"wide"}/{key}" = (a, b)) (g : backwards key ≠ ["high"]) (u : -2 ^ 126 ≤ a ∧ b ≤ 2 ^ 126) :
      Item.Holds (⟨.weight, i + 1, "wide/words/" ++ key⟩, each [KL.Broad.expert], a, b) W :=
    have := t.layer lt (key := "wide/words/" ++ key) (r := .dealt s!"{s!"layer{i}"}/{"wide"}/{key}" 32 8) (by
      simp only [layerReadings, near]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)))
    this.1.within' this.2 s (((range_named (by decide)).resolve_right g).trans f) ⟨u, rfl⟩
  have z : (zeros (i + 1)).all fun q => (q.2.map (·.2)).all (Cutting.plain q.1) := by evident
  rw [wideLayer, longest, e] at w; clear e
  let dealt (q : Item) : Bool := q.1.key ∈ ["wide/words/bias", "wide/words/bonus"]
  have a : ∀ q ∈ ((items (i + 1)).filter isWord).filter (!dealt ·), q.Holds W := by
    rw [items_at, filter_lay fun _ => rfl, filter_lay fun _ => rfl]; obtain ⟨_ | _⟩ := R <;> exact laid w (by evident) (by evident)
  have b : ∀ q ∈ ((items (i + 1)).filter isWord).filter dealt, q.Holds W := by
    rw [items_at, filter_lay fun _ => rfl, filter_lay fun _ => rfl, show List.map (layItem _) _ = [("bias", 46), ("bonus", 22)].map fun q => (⟨.weight, i + 1, "wide/words/" ++ q.1⟩, each [KL.Broad.expert], 0, 2 ^ q.2 - 1) by evident]
    exact List.forall_mem_cons.2 ⟨k _ (.head _) (by evident) (by decide) (by decide), List.forall_mem_singleton.2 (k _ (.tail _ (.head _)) (by evident) (by decide) (by decide))⟩
  have c : ∀ q ∈ copyAsks (i + 1), q.Met W := by
    refine copies_at (.replicate 2 (2 ^ 24, 4, -2 ^ 24, 2 ^ 24 - 1) ++ [(3, 16), (4, 22), (3, 19), (3, 16), (4, 22), (3, 19)].map fun k => (0, k.1, 0, 2 ^ k.2 - 1))
      (l := (["routed_silu", "silu", "q", "q_weights", "q_least", "k", "k_weights", "k_least"].map (itemOf (items 1) <| "wide/words/" ++ ·)).map (layItem (i + 1))) rfl (by evident) (by evident) (by decide) ?_
    obtain ⟨_ | _⟩ := R <;> exact laid w (by evident) (by evident)
  have u : ∀ R ∈ told (i + 1), R.Hold W := by obtain ⟨_ | _⟩ := R <;> exact w.told (l := KL.Broad.singles 1) (by evident)
  simp only [Group.Met, plainGroup, hold_all, asks, weightItems, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    firsts_iff s d, forall₂_congr fun q m => noughts_iff (P := P) (W := W) (List.all_eq_true.1 z q m), hold_iff (R := { within := items (i + 1) }) rfl, List.forall_mem_filter] at a b ⊢
  exact ⟨fun h => ⟨⟨h.1.2.2, h.2.1⟩, fun q m _ => h.1.1.2 q m, h.2.2.1⟩, fun h => ⟨⟨⟨nofun, fun q m => by have := a q m; have := b q m; have := h.2.1 q m; grind⟩, u, h.1.1⟩, h.1.2, h.2.2, c⟩⟩
omit s in
theorem rules_iff (v : Based (blockData true) W) (d : ∀ i < KL.Menu.layers, Dead (i + 1) W) :
    KL.Menu.broad.once.Passes KL.Menu.broad.onceData W.weights ↔ (∀ q ∈ startAsks, q.Met W) ∧ ∀ i < KL.Menu.layers, Layer (i + 1) W := by
  have o := once_eq e
  have c := coherent_block true
  rw [o, show KL.Menu.broad.onceData = blockData true by evident, passes_layers (fun W => ?_) start_apart layer_apart c v, List.forall_mem_singleton,
    Group.some_iff (start_apart.each _ (.head _)) rfl v c.1, start_iff e t v.small near]
  · refine and_congr_right' (forall₂_congr fun i lt => ?_)
    rw [List.forall_mem_cons, Group.some_iff ((layer_apart i).each _ (.head _)) rfl v c.1, layer_iff e t v.small near lt (d i lt), and_assoc]; rfl
  simp only [KL.Broad.once, Cutting.rules_all, hold_all, List.forall_mem_map, List.mem_range, layers_iff, start_split, layer_split, List.forall_mem_singleton]

/-! ## Where it isn't served -/
omit e t s near
def offKinds := "block" :: "plain" :: "experts" :: normedKinds
def Off (j : ℕ) (kinds : List String) (w : Tensors) : Prop := ∀ k ∈ kinds, (w j ("mask/wide/" ++ k) [0] : 𝔽) = 0
def unservedGroup [KL.Spec.Reach] (j : ℕ) : Group :=
  { core := { zero := offKinds.map (switch j) ++ normedKinds.map (KL.Broad.inBlock j), within := (items j).filter (!isWord ·) }, asks := firstAsks j }
include t in
theorem unserved_iff (e : Depth.reach = ⟨true⟩) (v : Based [] W) (d : ∀ i < KL.Menu.layers, Dead (i + 1) W) : KL.Reach.unserved.once.Passes [] W.weights ↔
    Off 0 ["family"] W.weights ∧ ∀ i < KL.Menu.layers, (∀ q ∈ @weightItems ⟨true⟩ (i + 1), q.Holds W) ∧ Off (i + 1) offKinds W.weights := by
  let _ : KL.Spec.Reach := ⟨true⟩
  have o := once_eq e
  have c : Coherent [] := ⟨nofun, W, v⟩
  have x : Apart [] 0 [{ core := { zero := [switch 0 "family"], within := (items 0).take 2 } }] := ⟨by evident, rfl⟩
  have y i : Apart [] (i + 1) [unservedGroup (i + 1)] := by rw [unservedGroup, items_at, filter_lay fun _ => rfl]; exact ⟨by evident, by evident⟩
  rw [passes_layers (n := KL.Menu.layers) (fun W => ?_) x y c v]
  · simp only [List.forall_mem_singleton, Group.some_iff (x.each _ (.head _)) rfl v c.1, fun i => Group.some_iff ((y i).each _ (.head _)) rfl v c.1, Group.Met]
    refine and_congr ?_ (forall₂_congr fun i lt => ?_)
    · rw [hold_iff rfl, and_iff_left nofun, and_iff_left (turns_hold e t v.small)]
      exact ⟨fun h => List.forall_mem_singleton.2 (h _ (.head _) _ KL.ok_zero), fun h => List.forall_mem_singleton.2 fun _ _ => h _ (.head _)⟩
    rw [hold_iff rfl, unservedGroup, firsts_iff v.small (d i lt), weightItems, List.forall_mem_append, List.forall_mem_append, and_assoc, and_comm, List.forall_mem_map, List.forall_mem_map]
    refine and_congr_right' ⟨fun h k m => h.1 k m _ KL.ok_zero, fun h => ⟨fun k m _ _ => h k m, fun k m _ _ => ?_⟩⟩
    simp [KL.Broad.inBlock, switch, KL.Ints.weight, show (W _ _ : 𝔽) = 0 from h k (.tail _ (.tail _ (.tail _ m)))]
  have f i : firsts.all fun r => (rangeRooms (i + 1) r).all (P.fits (block (i + 1) (awake (i + 1))) ·) := by evident
  let F i := Rules.all (firsts.map fun r => P.rules ((block (i + 1) (awake (i + 1))).rules (.all ((rangeRooms (i + 1) r).map (·.rules (i + 1))))))
  have g i : (∀ q ∈ firstAsks (i + 1), q.Hold (i + 1) W) ↔ (F i).Hold W := by
    rw [firstAsks, hold_all, List.forall_mem_flatMap, List.forall_mem_map]; exact forall₂_congr fun r m => (Cutting.rooms_iff (List.all_eq_true.1 (f i) r m)).symm
  simp only [List.forall_mem_singleton, Group.Hold, unservedGroup, g]
  have h z w := hold_iff (W := W) (R := { zero := z, within := w }) rfl
  rw [h, hold_iff rfl]; simp only [fun i z => h z (List.filter (!isWord ·) (items i))]
  simp only [KL.Reach.unserved, KL.Reach.alone, KL.Reach.absent, KL.Reach.absentOf, o, KL.Broad.once, Cutting.rules_all, show ∀ l, (Rules.all l).zero = l.flatMap (·.zero) from fun _ => rfl,
    show ∀ l, (Rules.all l).within = l.flatMap (·.within) from fun _ => rfl, List.flatMap_map, List.filter_flatMap,
    List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, layers_iff]
  rw [show List.filter _ (Rules.zero _) = [] by evident, show List.filter _ (Rules.within _) = [] by evident, show List.map _ ["cos", "sin"] = (items 0).take 2 by rw [e]; evident]
  conv_lhs => enter [1, 2, 2, i]; rw [show List.filter _ _ = normedKinds.map (KL.Broad.inBlock (i + 1)) ++ (F i).zero by exact (congrArg _ (zero_at i)).trans (by evident), List.forall_mem_append]
  conv_lhs => enter [2, 2, 2, i]; rw [show List.filter _ _ = (items (i + 1)).filter (!isWord ·) ++ (F i).within by
    refine (congrArg _ (within_at i)).trans ?_
    rw [items_at i, filter_lay fun q => by by_cases h : q.1.layer = 0 <;> simp [layItem, lay, h], filter_lay fun _ => rfl]; evident, List.forall_mem_append]
  conv_lhs => enter [1, 1, 2, i]; rw [show List.map _ _ = offKinds.map (switch (i + 1)) by evident]
  conv_rhs => enter [2, i]; rw [hold_iff (R := F i) rfl]
  exact ⟨fun ⟨⟨⟨a, b⟩, _, c⟩, d, _, e⟩ => ⟨⟨⟨⟨a, nofun⟩, d⟩, nofun⟩, fun i l => ⟨⟨⟨b i l, (c i l).1⟩, (e i l).1⟩, (c i l).2, (e i l).2⟩⟩,
    fun ⟨⟨⟨⟨a, _⟩, d⟩, _⟩, k⟩ => ⟨⟨⟨a, fun i l => (k i l).1.1.1⟩, nofun, fun i l => ⟨(k i l).1.1.2, (k i l).2.1⟩⟩, d, nofun, fun i l => ⟨(k i l).1.2, (k i l).2.2⟩⟩⟩
end Wide
end Readable.Menu.Said
