-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The families by kinds. -/
import Direct.MenuViewCuts
namespace Readable.Direct
open KL hiding Parts varsOf
open KL.Spec Function
open KL.Menu (Depth Parts Family)
variable (G : Family) (B : Batch) (i : ℕ)
/-- The rules read each table. -/
def ReadsTabs [Depth] : Prop := ∀ i ≤ KL.Menu.layers, ∀ t ∈ G.tabs B i, ∃ y g, .add (.leaf t.cell.table (y :: t.cell.ixs)) g ∈ (G.rules B i).zero
/-- y is y', or y' at one of 32 marks. -/
def AtMark (K : Masks) (y y' : Cell × ℕ) : Prop := y = y' ∨ ∃ l : List Spec.Ix, ∃ k, y = (⟨y'.1.table, l ++ [.num k]⟩, y'.2) ∧ y'.1.ixs = l ++ [.on [⟨31, 14⟩]] ∧ k < 32 ∧
  ∀ v ∈ varsOf l ++ K.switch.free, v.name ≠ 14
structure ByKinds (ks : Kinds) (more : Rules) (now later : Spec.Ex) : Prop where
  (rules : G.rules B i = ks.rules) (tabs : G.tabs B i = ks.tabs) (caps : now = G.nowEx B i ∧ later = G.laterEx B i)
  bits : ∀ q ∈ ks, ∀ t ∈ q.2.1, (t.cell, t.width) ∈ q.2.2.bits
  promised : (∀ q ∈ ks, ∀ y' ∈ q.2.2.bits, ∃ y, AtMark q.1 y' y ∧ q.1.zeros ⟨y.1, y.2, [], {}⟩ ⊆ (G.rules B i).zero ++ (G.promised B i).zero) ∧
    more.zero ⊆ (G.promised B i).zero ∧ more.within ⊆ (G.promised B i).within
variable {G B i} {ks : Kinds} {more : Rules} {now later : Spec.Ex} {s : Var → Var}
theorem Kinds.zeros {q t} (m : q ∈ ks) (k : t ∈ q.2.1) : q.1.zeros t ⊆ ks.rules.zero := fun z j =>
  List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, k, j⟩))⟩
theorem ReadsTabs.kinds [Depth] {ks : ℕ → Kinds} (h : ∀ i, G.rules B i = (ks i).rules ∧ G.tabs B i = (ks i).tabs) : ReadsTabs G B := fun i _ t m => by
  rw [(h i).2] at m; obtain ⟨q, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨t, b, rfl⟩ := List.mem_map.1 m
  exact ⟨_, _, (h i).1 ▸ Kinds.zeros a b (.head _)⟩
theorem ReadsTabs.inParts [Depth] {P : Parts} {ms ax} (h : ReadsTabs G B) (c : KL.Menu.parted P G B) :
    ReadsTabs (G.inParts P ms ax) B := fun i le => List.forall_mem_map.2 fun t m => by
  obtain ⟨y, g, z⟩ := h i le t m; have := List.mem_map_of_mem (f := P.ex) z
  rw [Parts.ex, Parts.ex, if_neg (by simp [Parts.split, (((of_decide_eq_true c).2.2 i le).2.2.2 t m).1.2 _ (.head _)])] at this; exact ⟨_, _, this⟩
theorem ReadsTabs.parts [Depth] {K : ℕ → String → Masks} {l : ℕ → List Super.Hybrid.Part}
    (rules : ∀ i, G.rules B i = .all ((l i).map fun P => .all [(K i P.kind).rules P.rules, { zero := P.tabs.flatMap (K i P.kind).zeros }]))
    (tabs : ∀ i, G.tabs B i = (l i).flatMap fun P => P.tabs.map (K i P.kind).tab) : ReadsTabs G B := .kinds (ks := fun i => SuperCut.kinds (K i) (l i)) fun i =>
  ⟨by rw [rules, Kinds.rules, SuperCut.kinds, List.map_map]; rfl, by rw [tabs, Kinds.tabs, SuperCut.kinds, List.flatMap_map]⟩
theorem has_not [Depth] {P : Parts} (h : (G.masks i).all (!P.split ·.name) = true) : ¬KL.Menu.has P G i := fun k =>
  let ⟨m, a, b, _⟩ := (of_decide_eq_true k).2; by simpa [b] using List.all_eq_true.1 h m a
theorem ByKinds.to (h : ByKinds G B i ks more now later) (r : Resizes s) (mark : s ⟨31, 14⟩ = ⟨31, 14⟩ := by rfl) :
    ByKinds (G.to s) B i (ks.to s) (more.to s) (now.to s) (later.to s) := by
  refine ⟨?_, ?_, h.caps.imp (congrArg _) (congrArg _), List.forall_mem_map.2 fun q m => List.forall_mem_map.2 fun t k => List.mem_map_of_mem (h.bits q m t k),
    List.forall_mem_map.2 fun q m => List.forall_mem_map.2 fun y k => ?_, List.map_subset _ h.promised.2.1, List.map_subset _ h.promised.2.2⟩
  · simp only [Family.to, h.rules, Kinds.rules, Kinds.to, Rules.to_all, List.map_map, comp_def, List.map_cons, List.map_nil, r.rules]
    simp only [Rules.to, List.map_flatMap, List.flatMap_map, r.zeros, List.map_nil]
  · simp only [Family.to, h.tabs, Kinds.tabs, Kinds.to, List.map_flatMap, List.flatMap_map, List.map_map, comp_def, r.tab]
  · obtain ⟨u, a, b⟩ := h.promised.1 q m y k; have := List.map_subset (Ex.to s) b; rw [r.zeros, List.map_append] at this
    refine ⟨(u.1.to s, u.2), a.imp (congrArg fun u : Cell × ℕ => (u.1.to s, u.2)) ?_, this⟩
    rintro ⟨l, j, rfl, e, lt, z⟩
    refine ⟨l.map (.to s), j, by simp [Cell.to, Ix.to], by simp [Cell.to, Ix.to, e, mark], lt, ?_⟩
    rw [show varsOf (l.map _) = _ from r.free (a := .leaf _ l), Masks.to, r.free, ← List.map_append, List.forall_mem_map]; simp only [r.name]; exact z
theorem ByKinds.of {first} (rules : G.rules B i = ks.rules) (tabs : G.tabs B i = ks.tabs) (bits : ∀ q ∈ ks, ∀ t ∈ q.2.1, (t.cell, t.width) ∈ q.2.2.bits)
    (p : G.promised B i = .all (first :: ks.map fun q => {zero := (Sized.hashed q.2.2).flatMap q.1.zeros})) (sub : more.zero ⊆ first.zero ∧ more.within ⊆ first.within) :
    ByKinds G B i ks more (G.nowEx B i) (G.laterEx B i) :=
  ⟨rules, tabs, ⟨rfl, rfl⟩, bits, p ▸ ⟨fun _ m _ k => ⟨_, .inl rfl, fun _ j => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m,
    List.mem_flatMap.2 ⟨_, List.mem_map_of_mem k, j⟩⟩))⟩, fun _ j => List.mem_append_left _ (sub.1 j), fun _ j => List.mem_append_left _ (sub.2 j)⟩⟩
open Super.Hybrid in
theorem ByKinds.parts {K : String → Masks} {l : List Part} (rules : G.rules B i = .all (l.map fun P => .all [(K P.kind).rules P.rules, { zero := P.tabs.flatMap (K P.kind).zeros }]))
    (tabs : G.tabs B i = l.flatMap fun P => P.tabs.map (K P.kind).tab) (p : G.promised B i = .all (l.map fun P => .all [P.promised, { zero := P.laid.flatMap (K P.kind).zeros }]))
    (own : l.map (·.tabs.map fun t => (t.own.bits, t.cell.ixs, true)) = l.map fun P => P.tabs.map fun t : Tab => let u := t.cell.ixs.dropLast
      if t.cell.table.key = "mamba/steps/marks" then ((t.cell, t.width) :: (List.range 32).map fun k => (⟨t.cell.table, u ++ [.num k]⟩, t.width),
        u ++ [.on [⟨31, 14⟩]], (varsOf u ++ (K P.kind).switch.free).all (·.name ≠ 14)) else ([(t.cell, t.width)], t.cell.ixs, true)) :
    ByKinds G B i (SuperCut.kinds K l) (SuperCut.promised l) (G.nowEx B i) (G.laterEx B i) := by
  have own P (m : P ∈ l) t (k : t ∈ P.tabs) : (t.cell, t.width) ∈ t.own.bits ∧ ∀ y ∈ t.own.bits, AtMark (K P.kind) y (t.cell, t.width) := by
    have := List.map_inj_left.1 (List.map_inj_left.1 own P m) t k; dsimp only at this
    split at this <;> simp only [Prod.mk.injEq] at this <;> rw [this.1] <;> refine ⟨.head _, List.forall_mem_cons.2 ⟨.inl rfl, ?_⟩⟩; swap; · nofun
    exact List.forall_mem_map.2 fun j o => .inr ⟨_, j, rfl, this.2.1, List.mem_range.1 o, by simpa only [List.all_eq_true, decide_eq_true_eq] using this.2.2.symm⟩
  have bits (P : Part) y : y ∈ P.rules.bits ↔ (∃ t ∈ P.tabs, y ∈ t.own.bits) ∨ y ∈ P.others.bits := by simp [Part.rules, Rules.all]
  replace rules : G.rules B i = (SuperCut.kinds K l).rules := by rw [rules, Kinds.rules, SuperCut.kinds, List.map_map]; rfl
  refine ⟨rules, by rw [tabs, Kinds.tabs, SuperCut.kinds, List.flatMap_map], ⟨rfl, rfl⟩,
    List.forall_mem_map.2 fun P m t k => (bits ..).2 (.inl ⟨t, k, (own P m t k).1⟩), List.forall_mem_map.2 fun P m y k => ?_, ?_⟩
  · obtain ⟨t, u, k⟩ | k := (bits ..).1 k
    · exact ⟨_, (own P m t u).2 y k, fun z j => List.mem_append_left _ (rules ▸ Kinds.zeros (t := t) (List.mem_map_of_mem m) u j)⟩
    · exact ⟨_, .inl rfl, fun z j => List.mem_append_right _ (p ▸ List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, List.mem_append_right _
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem k, j⟩))⟩)⟩
  · simp only [p, SuperCut.promised, Rules.all, List.flatMap_map, List.subset_def, List.mem_flatMap]
    constructor <;> exact fun ⟨P, m, k⟩ => ⟨P, m, _, .head _, k⟩
macro "listed" : tactic => `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; repeat' apply And.intro) <;>
  repeat first | exact List.Mem.head _ | apply List.Mem.tail)
section
open KL.Sized KL.Ints
open Llama (Dial)
theorem ints_rooms [R : Reach] [d : Dial] [Depth] : ByKinds (@Sized.family R d _) B i (kinds B i) (letI := rooms; if i = 0 then {} else .all [promisedWhole B i, promisedPart B i]) 0 (spilled B i) := by
  refine .of (first := letI := rooms; if i = 0 then {} else .all [promisedWhole _ i, promisedPart _ i]) rfl rfl ?_ (by kernel_eq) ⟨fun _ => id, fun _ => id⟩
  obtain ⟨_ | _⟩ := d <;> cases i <;> simp only [kinds, tables, if_true, Nat.succ_ne_zero, if_false] <;> listed
theorem ints_kinds [R : Reach] [d : Dial] [Depth] (h : @KL.Menu.seats B R) :
    ByKinds ((@Sized.family R d _).to intsCut) B i (IntsCut.kinds B i) (IntsCut.promised B i) 0 (spilled B i) := by
  have := (ints_rooms (B := B) (i := i) (R := R) (d := d)).to resizes_ints; rwa [ints_cut h, ints_rest.1, ints_rest.2] at this
theorem wide_kinds [R : Reach] [Depth] : ByKinds (@Broad.family R _) B i (Broad.kinds B i) (widePromised B i) 0 (Broad.spilled B i) := by
  refine .of rfl rfl ?_ rfl (by unfold widePromised; split <;> simp [Rules.all])
  cases i <;> simp only [Broad.kinds, Broad.tables, Broad.normedKinds, List.map, if_true, Nat.succ_ne_zero, if_false] <;> listed
open KL.Reach
attribute [local instance] Reach.far
variable {c : Cells} [Deal] [Depth]
theorem far_rooms : ByKinds (Int.family c) room i (Int.kinds c i) (letI := rooms; if i = 0 then {} else .all [promisedWhole room i, promisedPart room i]) 0 (spilled room i) := by
  refine .of (first := letI := rooms; if i = 0 then {} else .all [promisedWhole _ i, promisedPart _ i]) rfl rfl ?_ (by kernel_eq) ⟨fun _ => id, fun _ => id⟩
  cases i <;> simp only [Int.kinds, Sized.kinds, Int.tables, if_true, Nat.succ_ne_zero, if_false, List.tail_cons]
  · listed
  refine List.forall_mem_cons.2 ⟨by listed, List.forall_mem_cons.2 ⟨List.forall_mem_map.2 fun l m => List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, ?_⟩, by listed⟩⟩
  repeat first | exact List.Mem.head _ | apply List.Mem.tail
theorem far_kinds : ByKinds ((Int.family c).to intsCut) room i (IntsCut.farKinds i c) (IntsCut.promised room i) 0 (spilled room i) := by
  have := (far_rooms (c := c) (i := i)).to resizes_ints; rwa [far_cut, ints_rest.1, ints_rest.2] at this
end
open KL.Super KL.Super.Hybrid
variable [Depth]
theorem super_kinds : ByKinds (Hybrid.family.to (pickCut ∘ nearCut)) B i (SuperCut.kinds (SuperCut.under i) (SuperCut.near B i))
    (SuperCut.promised (SuperCut.near B i)) (SuperCut.now B i) 0 := by
  have := (ByKinds.parts (G := Hybrid.family) (K := under i) (l := roomy B i) rfl rfl rfl (by
    unfold roomy; generalize Depth.reach = R; obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> cases i <;> kernel_eq)).to (resizes_near.comp resizes_pick)
  have k := kinds_to (K := under i) (K' := SuperCut.under i) (near_cut (B := B) (i := i)) (List.map_inj_left.1 (by cases i <;> kernel_eq))
  rwa [k.1, k.2, show Ex.to _ _ = SuperCut.now B i by cases i <;> kernel_eq] at this
open KL.Reach (Deal room)
theorem farSuper_kinds [D : Deal] (fair : Deal.ok) : ByKinds (Far.family.to (pickCut ∘ farCut)) room i (SuperCut.kinds (SuperCut.upon i) (SuperCut.far i))
    (SuperCut.promised (SuperCut.far i)) (SuperCut.now room i) 0 := by
  have := (ByKinds.parts (G := Far.family) (B := room) (K := Far.upon i) (l := Far.roomy i) rfl rfl rfl (by
    obtain ⟨n⟩ := D; rcases fair with h | h | h | h <;> obtain rfl : n = _ := h <;> cases i <;> kernel_eq)).to (resizes_far.comp resizes_pick)
  have k := kinds_to (K := Far.upon i) (K' := SuperCut.upon i) (farSuper_cut (i := i) fair) (List.map_inj_left.1 (by cases i <;> kernel_eq))
  rwa [k.1, k.2, show Ex.to _ _ = SuperCut.now room i by cases i <;> kernel_eq] at this
end Readable.Direct
