-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the stages of a batch in bf16 need of its schedule. -/
import Dyadic.Spot
import Dyadic.Twins.Order
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat Function
variable [Setting]
/-- Tables hold bits. -/
def Tame (θ : Tabs F) : Prop := ∀ i l, l.length = 5 → Bit (θ i l)
structure Bfloat.Plan.V.Met (x : Plan.V) (θ : Tabs F) (honest : Bool) : Prop where
  (closing : ∀ y ∈ x.closing, ∀ η, InRange η → y.At θ honest η) (due : ∀ a ∈ x.due, ∀ η, InRange η → Vanishes (a.val θ η))
  (exact : ∀ a ∈ x.exact, ∀ η, InRange η → a.val θ η = 0) (sites : ∀ y ∈ x.sites, ∀ η, InRange η → y.At θ honest η)
abbrev closings (plans : List Plan.V) : List Ruled.V := plans.flatMap (·.closing)
abbrev outputs (plans : List Plan.V) : List Model.Output.V := plans.flatMap (·.outputs)
/-- What the schedule leaves is in order. Tables have numbers from first on, under n. -/
structure Scheduled (first : ℕ) (plans : List Plan.V) (s : Sites.V) (r : Relation.V) (n : ℕ) : Prop where
  (sites : ∀ y ∈ s.all, y.Good ∧ y.table.Good ∧ y.entry ∈ Bf16.entries) (among : ∀ x ∈ plans, x.sites ⊆ s.all)
  (tables : ∀ y ∈ closings plans, y.Good ∧ first ≤ y.id ∧ y.id < n) (rules : ∀ x ∈ plans, ∀ a ∈ x.due ++ x.exact, a.Good)
  (named : ∀ a ∈ s.named, (a : Tensor.V).Good) (cached : Cached s)
  left : s.exact = #[] ∧ s.unchecked = [] ∧ s.copies = [] ∧ r.tables = [] ∧ r.rules = #[] ∧ r.unhashed = []
/-- With the weights of θ, all sums lie on their grids. -/
def Grids (first : ℕ) (all : List Site.V) (θ : Tabs F) : Prop :=
  ∀ θ', Tame θ' → (∀ i < first, θ' i = θ i) → ∀ y ∈ all, ∀ η, InRange η → y.Gridded θ' η

/-! ## The tests of the text -/
abbrev Ruled.V.hashed (y : Ruled.V) : Bool := y.toGrid.table.hashed
def Bfloat.Site.V.sums (x : Site.V) : List Tensor.V := x.S :: x.mask.toList
def Bfloat.Site.V.reads (x : Site.V) : List ℕ := x.sums.flatMap Tensor.reads.V
namespace Bfloat.Plan.V
variable (x : Plan.V) (weights rooted : List ℕ)
def hashed : List ℕ := ids (x.closing.filter (·.hashed))
def prescribed : List ℕ := ids (x.closing.filter (!·.hashed))
def roots : List ℕ := (x.ahead ++ x.behind).map (·.id) ++ rooted
def left : List ℕ := weights ++ x.stays ++ x.loose
def here : List ℕ := x.hashed ++ x.prescribed ++ x.left weights
end Bfloat.Plan.V
variable [Bfloat]
/-- The sites lie end to end. -/
def Covered (all : List Site.V) (t : Ruled.V) : Prop := let own := Site.on.V all t.toGrid; let widths := own.map (·.entry.width)
  widths ≠ [] ∧ own.map (·.first) = starts widths ∧ widths.sum = t.toGrid.table.width
structure Follows (all : List Site.V) (weights integers rooted loose : List ℕ) (x : Plan.V) : Prop where
  (nodup : (x.here weights).Nodup) (roots : (x.roots rooted).Perm (x.hashed ++ x.stays)) (loose : loose ⊆ x.prescribed ++ x.loose)
  due : ∀ a ∈ x.due ++ x.outputs.flatMap (·.parts.map (·.2.2)), Tensor.reads.V a ⊆ integers ++ x.roots rooted
  exact : ∀ a ∈ x.exact, blind.V all 8 a.terms ∧ Tensor.reads.V a ⊆ x.here weights
  sites : ∀ y ∈ x.sites, y.id ∈ x.roots rooted ++ x.prescribed ∧ y.reads ⊆ x.here weights
  sums : ∀ y ∈ all, y.id ∈ x.prescribed ++ x.loose → y.reads ⊆ y.id :: x.left weights
  closing : ∀ t ∈ x.closing, t.toGrid.card = Model.card ∧ t.rules = [] ∧ t.wholes = [] ∧ (∀ y ∈ Site.on.V all t.toGrid, Site.liesIn.V y t) ∧
    (t.hashed ∧ Ruled.decodes.V t ∨ Covered all t)
/-- Each stage follows the one before. -/
def Ordered (all : List Site.V) (weights integers : List ℕ) : (rooted loose : List ℕ) → List Plan.V → Prop
  | rooted, loose, [] => rooted = [] ∧ loose = []
  | rooted, loose, x :: later => Follows all weights integers rooted loose x ∧ Ordered all weights integers x.stays x.loose later
structure InOrder (all : List Site.V) (x : Site.V) : Prop where
  mask : x.mask.isSome ↔ x.entry.shape = .decay ∧ x.hashed = false
  (blind : ∀ a ∈ x.sums, blind.V all 8 a.terms ∧ a.axes ⊆ Grid.axes.V x.table) (older : ∀ y ∈ all, y.id ∈ x.reads → x.hashed ∨ y.hashed ∨ y.id ≤ x.id)
  own : ∀ a ∈ x.sums, ∀ t ∈ a.terms, ∀ f ∈ t.factors, x.id ∉ f.1.reads ∨ f.2 = Grid.axes.V x.table ∧ f.2 ⊆ a.axes ∧
    ∃ y ∈ all, y.id = x.id ∧ y.first < x.first ∧ y.value == f.1
/-- **The function's sites and tables**, which have numbers from first on. -/
structure Plated (first : ℕ) (all : List Site.V) (ys : List Ruled.V) : Prop where
  (nodup : (ids ys).Nodup) (sites : ∀ x ∈ all, x.Good ∧ x.entry ∈ Bf16.entries ∧ InOrder all x ∧ x.id ∈ ids ys)
  tables : ∀ t ∈ ys, t.Good ∧ first ≤ t.id ∧ t.rules = [] ∧ (∀ x ∈ Site.on.V all t.toGrid, Site.liesIn.V x t) ∧ (t.hashed ∨ Covered all t)
/-- A stage among them. Tables that are rooted or stay are hashed ones, loose ones are prescribed. -/
structure Staged (first : ℕ) (all : List Site.V) (ys : List Ruled.V) (weights integers rooted loose : List ℕ) (x : Plan.V) : Prop
    extends Follows all weights integers rooted loose x where
  (closes : x.closing ⊆ ys) (among : x.sites ⊆ all) (good : ∀ a ∈ x.due ++ x.exact, a.Good)
  (low : ∀ i ∈ weights, i < first) (whole : integers ⊆ weights)
  (stays : x.stays ⊆ ids (ys.filter (·.hashed))) (free : x.loose ⊆ ids (ys.filter (!·.hashed)))
  checked : ∀ y ∈ all, y.id ∈ x.prescribed → y ∈ x.sites
def AllStaged (first : ℕ) (all : List Site.V) (ys : List Ruled.V) (weights integers : List ℕ) : (rooted loose : List ℕ) → List Plan.V → Prop
  | rooted, loose, [] => rooted = [] ∧ loose = []
  | rooted, loose, x :: later => Staged first all ys weights integers rooted loose x ∧ AllStaged first all ys weights integers x.stays x.loose later
variable {all : List Site.V} {weights integers rooted loose : List ℕ} {x : Plan.V} {plans : List Plan.V} {first i : ℕ}
theorem ids_filter {ys zs : List Ruled.V} {p} (h : ys ⊆ zs) : ids (ys.filter p) ⊆ ids (zs.filter p) := map_subset _ (filter_subset _ h)
theorem follows_of (h : Plan.follows.V x all weights integers rooted loose) : Follows all weights integers rooted loose x := by
  simp only [Plan.follows.V, partition_eq_filter_filter, Prod.map, decide_eq_true_eq, all_eq_true, isPerm_iff, List.isEmpty_iff] at h
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h
  exact ⟨a, b, c, fun y m _ u => d (mem_flatMap.2 ⟨y, m, u⟩), e, f, g, k⟩
theorem ordered_of (h : inOrder.V all weights integers rooted loose plans) : Ordered all weights integers rooted loose plans := by
  induction plans generalizing rooted loose with
  | nil => simpa [inOrder.V, Ordered] using h
  | cons x _ ih => exact (Bool.and_eq_true_iff.1 h).imp follows_of ih
theorem inOrder_of {y} (h : Site.inOrder.V all y) : InOrder all y := by
  simp only [Site.inOrder.V, within, decide_eq_true_eq, all_eq_true, any_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, fun a m => ⟨(h.2 a m).1, (h.2 a m).2.1⟩, fun z m k => let ⟨a, u, v⟩ := mem_flatMap.1 k
    ((h.2 a u).2.2.1 z m).imp_right (.imp_right (·.resolve_right (· v))), fun a m => (h.2 a m).2.2.2⟩
theorem Ordered.ends (h : Ordered all weights integers rooted loose plans) :
    rooted ⊆ ids ((closings plans).filter (·.hashed)) ∧ loose ⊆ ids ((closings plans).filter (!·.hashed)) := by
  induction plans generalizing rooted loose with
  | nil => simp [h.1, h.2]
  | cons x _ ih =>
    simp only [closings, ids, flatMap_cons, filter_append, map_append]
    exact ⟨fun _ m => mem_append.2 ((mem_append.1 (h.1.roots.subset (mem_append_right _ m))).imp_right ((ih h.2).1 ·)),
      fun _ m => mem_append.2 ((mem_append.1 (h.1.loose m)).imp_right ((ih h.2).2 ·))⟩
theorem Ordered.each (h : Ordered all weights integers rooted loose plans) (m : x ∈ plans) : ∃ a b, Follows all weights integers a b x ∧
    x.stays ⊆ ids ((closings plans).filter (·.hashed)) ∧ x.loose ⊆ ids ((closings plans).filter (!·.hashed)) := by
  induction plans generalizing rooted loose with
  | nil => cases m
  | cons z l ih =>
    have s p : ids ((closings l).filter p) ⊆ ids ((closings (z :: l)).filter p) := ids_filter (subset_append_right ..)
    rcases mem_cons.1 m with rfl | m
    exacts [⟨_, _, h.1, fun _ k => s _ (h.2.ends.1 k), fun _ k => s _ (h.2.ends.2 k)⟩,
      let ⟨a, b, c, d, e⟩ := ih h.2 m; ⟨a, b, c, fun _ k => s _ (d k), fun _ k => s _ (e k)⟩]
theorem Ordered.staged {ys} (h : Ordered all weights integers rooted loose plans)
    (k : ∀ x ∈ plans, ∀ a b, Follows all weights integers a b x → Staged first all ys weights integers a b x) :
    AllStaged first all ys weights integers rooted loose plans := by
  induction plans generalizing rooted loose with
  | nil => exact h
  | cons x _ ih => exact ⟨k x (.head _) _ _ h.1, ih h.2 fun z m => k z (.tail _ m)⟩
theorem planned {s r n marks} {kept : List (ℕ × _)} (h : Scheduled first plans s r n) (w : wellPlanned.V s kept marks plans)
    (low : ∀ q ∈ kept, q.1 < first) : Plated first s.all (closings plans) ∧ (∀ y ∈ s.all, ∃ x ∈ plans, y ∈ x.sites) ∧
    (∀ a ∈ s.named, blind.V s.all 8 (a : Tensor.V).terms) ∧
    (marks ++ plans.flatMap fun x => x.ahead ++ x.behind).map Table.asHashed.V ⊆ (closings plans).map (Table.asHashed.V ·.toGrid.table) ∧
    AllStaged first s.all (closings plans) (kept.map (·.1)) ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) (marks.map (·.id)) [] plans := by
  simp only [wellPlanned.V, decide_eq_true_eq, all_eq_true, isPerm_iff, ← map_flatMap, map_map] at w
  obtain ⟨nodup, hashed, apart, once, order, named, O⟩ := w; replace O := ordered_of O
  have some y (m : y ∈ s.all) : ∃ x ∈ plans, y ∈ x.sites := by
    obtain ⟨z, a, e⟩ := mem_map.1 (once.symm.subset (mem_map_of_mem m)); obtain ⟨x, b, c⟩ := mem_flatMap.1 a
    exact ⟨x, b, inj_on_of_nodup_map apart (h.among x b c) m e ▸ c⟩
  have sub {x} (m : x ∈ plans) : x.closing ⊆ closings plans := fun _ k => mem_flatMap.2 ⟨x, m, k⟩
  have kind x (m : x ∈ plans) y (k : y ∈ x.sites) : y.id ∈ ids ((closings plans).filter (·.hashed)) ∨ y.id ∈ x.prescribed := by
    obtain ⟨a, b, f, u, -⟩ := O.each m
    exact (mem_append.1 (f.sites y k).1).imp_left fun c => (mem_append.1 (f.roots.subset c)).elim (ids_filter (sub m) ·) (u ·)
  refine ⟨⟨nodup, fun y m => ⟨(h.sites y m).1, (h.sites y m).2.2, inOrder_of (order y m), ?_⟩, fun t m => ?_⟩, some, fun a m => ?_, hashed,
    O.staged fun x m a b f => let ⟨_, _, _, u, v⟩ := O.each m
      ⟨f, sub m, h.among x m, h.rules x m, forall_mem_map.2 low, map_subset _ filter_sublist.subset, u, v, fun y k c => ?_⟩⟩
  · obtain ⟨x, a, b⟩ := some y m
    exact (kind x a y b).elim (map_subset _ filter_sublist.subset ·) (map_subset _ filter_sublist.subset <| ids_filter (sub a) ·)
  · obtain ⟨x, a, b⟩ := mem_flatMap.1 m; obtain ⟨_, _, f, -⟩ := O.each a; have c := f.closing t b
    exact ⟨(h.tables t m).1, (h.tables t m).2.1, c.2.1, c.2.2.2.1, c.2.2.2.2.imp_left And.left⟩
  · simp only [blind.V, all_cons, all_nil, Bool.and_true, all_map, all_eq_true] at named ⊢; exact named a m
  obtain ⟨z, p, q⟩ := some y k; obtain ⟨t, c, e⟩ := mem_map.1 c; obtain ⟨c, d⟩ := mem_filter.1 c
  rcases kind z p y q with g | g <;> obtain ⟨u, g, e'⟩ := mem_map.1 g <;> obtain ⟨g, j⟩ := mem_filter.1 g
  · obtain rfl := inj_on_of_nodup_map nodup (sub m c) g (e.trans e'.symm); simp [j] at d
  obtain rfl := inj_on_of_nodup_map nodup (sub m c) (sub p g) (e.trans e'.symm)
  by_contra n; have : Std.Symm (List.Disjoint on Plan.V.closing) := ⟨fun _ _ => .symm⟩
  exact (nodup_flatMap.1 (nodup.of_map _)).2.forall m p (fun e => n (e ▸ q)) c g
end Readable.Direct.Dy
