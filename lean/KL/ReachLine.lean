-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachLine.lean: the families of the class far, as the frame names them, and its debts (functions/menu/classes.py, with_far). -/
import KL.ReachBody
import KL.ReachIntsTotal
import KL.ReachSuperTotal
import KL.BroadParts
namespace KL.Reach
open Spec Menu
open Ints (Cells)
attribute [local instance] Depth.reach
variable [Depth] (c : Cells)
@[irreducible] def firstKeys : List String := broad.onceKeys.filter (·.startsWith "wide/first_")
/-- The family wide has its rows, switches and masks, and is off. -/
@[noinline] def absentOf (b : Family) : Family := { b with
  x := (0, []), features := [], fixed := none, ownHead := none, data _ := [], tabs _ _ := [], rules _ _ := {}, nowEx _ _ := 0, laterEx _ _ := 0, onceData := [], squares := 0, keys := [], onceKeys := firstKeys
  once := let first (n : Nm) := n.key.startsWith "wide/first_"; {
    zero := b.switch 0 "family" :: ((List.range layers).flatMap fun i => ("block" :: "plain" :: "experts" :: Broad.normedKinds).map (b.switch (i + 1))) ++ b.once.zero.filter (·.names.all fun n => first n ∨ n.key.startsWith "mask/wide")
    within := ["cos", "sin"].map (⟨.weight, 0, "wide/words/" ++ ·⟩, Nemotron.each (Llama.position :: broadPairs), -8192, 8191) ++ b.once.within.filter fun q => first q.1 ∨
      q.1.kind = .weight ∧ q.1.layer ≠ 0 ∧ (q.1.key.drop 5).toString ∈ ["q", "k", "v", "o", "second_o", "gate", "up", "down", "second_down", "router", "routed_gate", "routed_up", "routed_down"] }
  promised B i := if i = 0 then { zero := [b.switch 0 "family" * (.sum channel ((stream B 0).plane 0) - Ints.pow2 20)] } else { zero := ["o", "down"].map fun k => b.switch i k - b.switch i k * b.switch i "block" } }
def absent : Family := absentOf broad
omit [Depth] in
@[noinline] def alone (a : Family) : Family := { a with Format := a.once.Passes [] }
def unserved : Family := alone absent
/-- The parts are placed once for all deals. -/
def intsParts : Menu.Parts := (@Int.family c _ ⟨2⟩).placing { Menu.intsParts (Int.dial c) with cells _ := none }
def superParts : Menu.Parts := let K := Menu.superParts; (@Super.Hybrid.Far.family _ ⟨2⟩).placing { K with less := K.less.tail, weights := K.weights.drop 17, cells _ := none }
variable [Deal]
def ints : Family := (Int.family c).inParts (intsParts c) ["mask/routed0"] [(Parts.part, "n0"), (Parts.group, "n0_groups"), (⟨63, 16⟩, "routed0 routed0_groups"), (⟨63, 39⟩, "routed0 routed0_groups")]
def leaner : Family := Super.Hybrid.Far.family.inParts superParts ["mask/s0"] [(⟨8191, 25⟩, "s0 s0_groups s1 s2")]
omit [Deal] in
def pickParts : Menu.Parts := (@leaner _ ⟨2⟩).placing { Menu.pickParts with cells _ := none }
def super : Family := leaner.inParts pickParts [] []
def families : List Family := (if Depth.ints then [ints c] else []) ++ ((if Depth.super then [super] else []) ++ [unserved])
/-- The same, side by side, with the parts placed once. -/
def familiesFast : List Family := let a := Task.spawn fun _ => if Depth.ints then [ints c] else []; let u := Task.spawn fun _ => unserved
  let s := if Depth.super then (let P := Task.spawn fun _ => Menu.pickParts; let K := superParts; let lean (F : Family) := F.inParts K ["mask/s0"] [(⟨8191, 25⟩, "s0 s0_groups s1 s2")]
    let own := Task.spawn fun _ => lean Super.Hybrid.Far.family; [own.get.inParts ((lean (@Super.Hybrid.Far.family _ ⟨2⟩)).placing { P.get with cells _ := none }) [] []]) else []
  a.get ++ (s ++ [u.get])
omit [Depth] [Deal] in
@[csimp] theorem families_fast : @families = @familiesFast := rfl
theorem mem_families {F} : F ∈ families c ↔ Depth.ints ∧ F = ints c ∨ Depth.super ∧ F = super ∨ F = unserved := by simp only [families, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
theorem families_sub : families c ⊆ [ints c, super, unserved] := fun _ m => by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl := (mem_families c).1 m; exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
theorem every {P : Family → Prop} (a : P (ints c)) (b : P super) (d : P unserved) : ∀ F ∈ families c, P F := fun _ m => by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl := (mem_families c).1 m <;> assumption
omit [Depth] [Deal] in
/-- No rule of a batch reads these. -/
def unread : List String := "mask/ints/near" :: ["plain", "q", "k", "chosen*"].map ("mask/wide/" ++ ·)
omit [Deal] in
/-- The body without the facts on masks that only the one-time program has. -/
def thinned (fs : List Family) : Body := { body fs with rules B := .all ({ zero := headRules fs B ++ (both fs).filter (·.names.all (·.key ∉ unread)) } :: (List.range (layers + 1)).map fun i => .all (streamRules fs B i :: fs.map (·.rules B i))) }
def checked : Bool := (Deal.ok ∧ Depth.reach.long ∧ ok (families c)) ∧ (Int.fair c ∧ Int.fits c ∧ Int.cut c ∧ Super.Hybrid.Far.checked) ∧
  (Menu.parted (intsParts c) (Int.family c) room ∧ Menu.parted superParts Super.Hybrid.Far.family room ∧ Menu.parted pickParts leaner room) ∧ apart (families c) ∧ ∀ q ∈ ((body (families c)).data room), q.1.kind = .data
variable {c}
omit [Deal] in
theorem off {w} (f : unserved.Format w) : unserved.on 0 w "family" = 0 := by
  obtain ⟨W, b, rfl, h⟩ := f; exact zero_of_small ((h _ ok_zero).zero _ (.head _)) (by have := b.small ⟨.weight, 0, unserved.key "family"⟩ [0]; change |W _ _| < _; have := abs_nonneg (W ⟨.weight, 0, unserved.key "family"⟩ [0]); omega)
theorem unserved_dealt : Dealt unserved := ⟨fun W b _ h => ⟨W, b, rfl, h⟩, fun _ _ => nofun, fun _ _ _ _ _ _ _ f d => absurd ((off f).symm.trans (d.2 0 (Nat.zero_le _))) (by simp), fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
omit [Deal] in
theorem absent_fills (r : absent.once.reads absent.onceKeys []) {w} (f : unserved.Format w) : Fills (Keyed absent.onceKeys) fun W => Based [] W → W.weights = w → absent.once.Hold W := Rules.Passes.fills f r
omit [Deal] in
theorem kinds_off {W : World} (f : unserved.Format W.weights) {i k e} (hi : i < layers) (m : k ∈ ["o", "down"]) : prime ∣ (broad.switch (i + 1) k).val W e := by
  obtain ⟨V, -, same, h⟩ := f
  have := (h _ ok_zero).zero (broad.switch (i + 1) k) (.tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (by revert k; decide)⟩)))
  have v (U : World) (x) : (broad.switch (i + 1) k).val U x = U.weights (i + 1) (broad.key k) [0] := rfl
  rwa [v, same, ← v W e] at this
theorem unserved_served (r : absent.once.reads absent.onceKeys []) : Served unserved := by
  have no {w d} (f : unserved.Format w) (D : unserved.Deep w d) : False := absurd ((off f).symm.trans (D.2 0 (Nat.zero_le _))) (by simp)
  refine ⟨fun _ _ f => absent_fills r f, fun _ _ _ _ f D => (no f D).elim, fun _ _ _ _ f D => (no f D).elim, fun w _ f z => .none fun W e i hi => ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, fun x _ => ?_⟩, rfl, rfl⟩
  subst e; show Rules.At (if i = 0 then _ else _) W x; rcases i with _ | i
  · exact ⟨List.forall_mem_singleton.2 (by rw [Ex.val_mul, show (broad.switch 0 "family").val W x = 0 from z, zero_mul]; exact dvd_zero _), nofun, nofun⟩
  exact ⟨List.forall_mem_map.2 fun k m => by have := kinds_off (e := x) f hi m; rw [Ex.val_sub, Ex.val_mul]; exact dvd_sub this (this.mul_right _), nofun, nofun⟩
variable (k : checked c)
include k
theorem seated : suits room ∧ Menu.tileData room = @Sized.tiles .far room := by
  have l := (of_decide_eq_true k).1.2.1
  exact ⟨⟨Super.Hybrid.Far.broad, .inr ⟨l, .inr rfl⟩⟩, by unfold Menu.tileData; generalize Depth.reach = R at l ⊢; obtain ⟨_ | _⟩ := R; exacts [absurd l (by decide), Eq.refl _]⟩
theorem body_deals : Deals (body (families c)) := have ⟨⟨a, _, o⟩, f, p, _⟩ := of_decide_eq_true k; have s := seated k
  deals o (every c ((Int.dealt f.1 a f.2.1 s.2).inParts p.1) (((Super.Hybrid.Far.dealt a s.1 f.2.2.2).inParts p.2.1).inParts p.2.2) unserved_dealt)
omit k [Depth] in
theorem deals_with {M : Body} (h : Deals M) {R} (p : ∀ W, Based (M.data room) W → M.Format W.weights → (R room).Hold W → (M.rules room).Hold W) : Deals { M with rules := R } :=
  ⟨h.1, h.2, fun W u ρ n e a b f r => h.3 W u ρ n e a b f (p W b f r)⟩
omit k [Depth] in
theorem serves_with {M : Body} {H} (h : Serves M H) {R} (p : ∀ W, (M.rules room).Hold W → (R room).Hold W) : Serves { M with rules := R } H :=
  ⟨h.1, h.2, fun w u v hu => (h.3 w u v hu).imp fun W z a b d => (z a b d).imp_left (p W), h.4⟩
omit k in
theorem deals_thin {fs} (h : Deals (body fs)) (p : (both fs).all (·.reads [] [])) : Deals (thinned fs) := deals_with h fun W b f r => by
  refine .all (List.forall_mem_cons.2 ⟨fun x o => ⟨List.forall_mem_append.2 ⟨fun y m => (r.of_all (.head _) x o).zero y (List.mem_append_left _ m), fun y m => ?_⟩, List.forall_mem_nil _, List.forall_mem_nil _⟩, fun _ m => r.of_all (.tail _ m)⟩)
  obtain ⟨V, v, s, z⟩ := f.1
  rw [Ex.reads_eq (D := []) (keys := []) v ⟨b.small, nofun⟩ s.symm nofun y (List.all_eq_true.1 p y m) o]
  exact (z.of_all (.head _) x o).zero y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))
theorem line_deals : Deals (thinned (families c)) := deals_thin (body_deals k) (of_decide_eq_true k).2.2.2.1.2.2.2
omit k in
theorem serves_thin {fs H} (h : Serves (body fs) H) : Serves (thinned fs) H := serves_with h fun W r =>
  .all (List.forall_mem_cons.2 ⟨fun x o => ⟨fun y m => (r.of_all (.head _) x o).zero y ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_filter.1 m).1), List.forall_mem_nil _, List.forall_mem_nil _⟩, fun _ m => r.of_all (.tail _ m)⟩)
theorem all_served (r : absent.once.reads absent.onceKeys []) : ∀ F ∈ families c, Served F := have ⟨⟨a, _⟩, f, p, _⟩ := of_decide_eq_true k; have s := seated k
  every c ((Int.served f.1 a f.2.1 f.2.2.1 s.2).inParts p.1) (((Super.Hybrid.Far.served a f.2.2.2 s.1).inParts p.2.1).inParts p.2.2) (unserved_served r)
omit k [Depth] [Deal] in
/-- F's function with G's rules. -/
def mix (F G : Family) : Family := { F with data := G.data, tabs := G.tabs, rules := G.rules, nowEx := G.nowEx, laterEx := G.laterEx, promised := G.promised, naming := G.naming }
omit k [Deal] in
theorem body_mix (fs : List Family) (g : Family → Family) : let N := body (fs.map fun F => mix F (g F)); N = { body fs with cappedEx := N.cappedEx, data := N.data, tabs := N.tabs, rules := N.rules } ∧
    Menu.honest (fs.map fun F => mix F (g F)) = { Menu.honest fs with promised := (Menu.honest (fs.map fun F => mix F (g F))).promised } := by
  have m : masks (fs.map fun F => mix F (g F)) = masks fs := by simp only [masks, List.flatMap_map]; rfl
  have s (i) : switches (fs.map fun F => mix F (g F)) i = switches fs i := by simp only [switches, List.flatMap_map, List.map_map]; rfl
  have r : rooms (fs.map fun F => mix F (g F)) = rooms fs := by simp only [rooms, byFamily, List.map_map]; rfl
  have c : common (fs.map fun F => mix F (g F)) = common fs := by
    have l : layerOnce (fs.map fun F => mix F (g F)) = layerOnce fs := funext fun i => by simp only [layerOnce, List.flatMap_map, List.map_map]; rfl
    simp only [common, both, m, s, r, l, byFamily, List.flatMap_map, List.map_map]; rfl
  have o (w f) : own (fs.map fun F => mix F (g F)) w f = own fs w fun F => f (mix F (g F)) := by simp only [own, List.map_map]; rfl
  constructor
  · simp only [body, Body.mk.injEq, true_and, c, o, funext_iff, formed, caps, List.forall_mem_map, List.flatMap_map, List.map_map]
    exact ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl⟩
  · simp only [Menu.honest, commonKeys, body, Body.Honest.mk.injEq, and_true, c, r, funext_iff, List.forall_mem_map, List.flatMap_map, List.map_map]
    exact ⟨fun _ => rfl, rfl, rfl⟩
omit k in
theorem families_mix : families c = (@families _ c ⟨2⟩).map fun F => mix F (if F.name = "ints" then ints c else if F.name = "super" then super else F) := by
  have a : ints c = mix (@ints _ c ⟨2⟩) (ints c) := by computes
  have b : super = mix (@super _ ⟨2⟩) super := by computes
  simp only [families, List.map_append, apply_ite (List.map _), List.map, show (@ints _ c ⟨2⟩).name = "ints" from rfl, show (@super _ ⟨2⟩).name = "super" from rfl, show unserved.name = "wide" from rfl, String.reduceEq, if_true, if_false, ← a, ← b]; rfl
theorem alike : Alike (body (@families _ c ⟨2⟩)) (thinned (families c)) := ⟨by
    have := (body_mix (@families _ c ⟨2⟩) fun F => if F.name = "ints" then ints c else if F.name = "super" then super else F).1; rw [← families_mix] at this
    generalize families c = fs, @families _ c ⟨2⟩ = gs at this ⊢
    rw [show thinned fs = { body fs with rules := (thinned fs).rules } from rfl]; generalize (thinned fs).rules = R; generalize body fs = X, body gs = Y at this ⊢
    cases X; cases Y; cases this; rfl,
  (of_decide_eq_true k).2.2.2.2, by simp [body], renamed_off (.inr (by simp [body, headInput])), fun _ => renamed_off (.inr (by simp [body]))⟩
omit k in
theorem honest_alike : Menu.honest (families c) = { Menu.honest (@families _ c ⟨2⟩) with promised := (Menu.honest (families c)).promised } := by
  have := (body_mix (@families _ c ⟨2⟩) fun F => if F.name = "ints" then ints c else if F.name = "super" then super else F).2; rwa [← families_mix] at this
omit k in
theorem out_alike : (body (families c)).out = (body (@families _ c ⟨2⟩)).out ∧ (body (families c)).Format = (body (@families _ c ⟨2⟩)).Format := by
  have := (body_mix (@families _ c ⟨2⟩) fun F => if F.name = "ints" then ints c else if F.name = "super" then super else F).1; rw [← families_mix] at this
  generalize body (families c) = X, body (@families _ c ⟨2⟩) = Y at this ⊢; cases X; cases Y; cases this; exact ⟨rfl, rfl⟩
end KL.Reach
