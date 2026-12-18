-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the stages close is what the function declared. -/
import Direct.Ledger
import Direct.StageRowsMath
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec List
variable [Setting] {θ θ' : Tabs F} {η : Place} {t u : Grid.V} {r s r' : Relation.V} {n m n' : ℕ} {l : Log} {v : Event} {x : Both}

abbrev _root_.Readable.Ruled.V.id (y : Ruled.V) : ℕ := y.toGrid.table.id
structure _root_.Readable.Ruled.V.Good (y : Ruled.V) : Prop where
  (grid : y.toGrid.Fair) (rules : ∀ a ∈ y.rules, a.Fair) (wholes : ∀ q ∈ y.wholes, (q.1 : Tensor.V).Fair) (exact : y.exact = [])
  under : ∀ a ∈ y.rules, y.toGrid.Under (among (Grid.sized.V y.toGrid) a.axes)
  dark : ∀ q ∈ y.wholes, ∀ θ η, ¬y.toGrid.live η → (q.1 : Tensor.V).val θ η = 0
/-- All that is asked of the table's entry at these indices. -/
structure _root_.Readable.Ruled.V.At (y : Ruled.V) (θ : Tabs F) (honest : Bool) (η : Place) : Prop where
  bits : ∀ k < y.toGrid.table.width, Bit (y.toGrid.at θ η k)
  entries : ∀ rule ∈ y.toGrid.table.rules, ruleAt rule y.toGrid.table.width (y.toGrid.at θ η) = 0
  rules : ∀ a ∈ y.rules, a.val θ η = 0
  wholes : ∀ q ∈ y.wholes, Small (2 ^ if honest then q.2 else q.1.bound) ((q.1 : Tensor.V).val θ η)
/-- The table without what is added after it is declared. -/
def _root_.Readable.Table.V.base (t : Table.V) : Table.V := { t with rules := [], keepsChunks := false }
def _root_.Readable.Grid.V.base (t : Grid.V) : Grid.V := { t with table := t.table.base }
def Event.closing : Event → List Ruled.V | .taken c _ => c | _ => []
def Event.due : Event → List Tensor.V | .taken _ d => d | _ => []
def Event.grid : Event → Option Grid.V | .table t .. => some t | _ => none
def Event.free : Event → Option Tensor.V | .rule a => some (Tensor.on.V a (Tensor.sized.V a true)) | .ruled a => some a | _ => none
/-- All that is asked, if the entry is live. -/
def _root_.Readable.Ruled.V.Lit (y : Ruled.V) (θ : Tabs F) (honest : Bool) (η : Place) : Prop := y.toGrid.live η → y.At θ honest η
/-- At all live entries of the place. -/
def _root_.Readable.Ruled.V.AtPlace (y : Ruled.V) (θ : Tabs F) (honest : Bool) (η : Place) : Prop := ∀ ξ, y.toGrid.Mates η ξ → y.Lit θ honest ξ
theorem _root_.Readable.Ruled.V.AtPlace.at {y : Ruled.V} {honest} (h : y.AtPlace θ honest η) (r : InRange η) : y.Lit θ honest η := h η ⟨r, fun _ _ => rfl⟩
abbrev Log.closings (l : Log) := l.flatMap (·.closing)
abbrev Log.dues (l : Log) := l.flatMap (·.due)
abbrev Log.grids (l : Log) := l.filterMap (·.grid)
def ids (ys : List Ruled.V) : List ℕ := ys.map (·.id)
def bases (ys : List Ruled.V) : List Grid.V := ys.map (·.toGrid.base)

theorem at_frame (h : Grid.frame.V t = Grid.frame.V u) : t.at θ η = u.at θ η ∧ t.table.width = u.table.width ∧ t.table.id = u.table.id := by
  obtain ⟨⟨⟩⟩ := t; obtain ⟨⟨⟩⟩ := u
  simp only [Grid.frame.V, Prod.mk.injEq, cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
theorem sized_frame (h : Grid.frame.V t = Grid.frame.V u) : Grid.sized.V t = Grid.sized.V u := by
  simp only [Grid.frame.V, Prod.mk.injEq, cons.injEq, and_true] at h; exact h.2.2.2.2.2.2.2
theorem live_frame (h : Grid.frame.V t = Grid.frame.V u) : t.live η ↔ u.live η := by rw [Grid.V.live, sized_frame h]; rfl
theorem _root_.Readable.Tensor.V.Good.onAll {a : Tensor.V} (g : a.Good) : Tensor.on.V a (Tensor.sized.V a true) = a := by
  rw [g.sized, g.on fun v m => (g.axes.2.1 v m).2]
theorem formOf_at {a f} (h : FormOf t a f) (G : t.Fair) (g : a.Fair) (r : InRange η) (l : t.live η) : f.at t.table.width (t.at θ η) = a.val θ η := by
  obtain ⟨⟨u, e⟩, c, d⟩ := h
  have cast {q : ℚ} (h : q.den = 1) : ((q.num : ℤ) : F) = q := by rw [Rat.cast_def, h]; simp
  rw [val_of_form' G g e r l, Form.at, add_comm, cast c]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => congrArg (· * _) (cast ?_))
  unfold Form.coef; cases k : f.coefs.lookup p with
  | none => rfl
  | some q => obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 k; exact d (p, q) (by simp [e])
theorem taken_perm {L : List Ruled.V} {is : List ℕ} (h : (ids L).Nodup) (k : is.Nodup) :
    (is.filterMap (fun id => L.find? (·.toGrid.table.id = id)) ++ L.filter (·.toGrid.table.id ∉ is)).Perm L := by
  have found {id y} (e : L.find? (·.toGrid.table.id = id) = some y) : y ∈ L ∧ y.id = id := ⟨mem_of_find?_eq_some e, by simpa using find?_some e⟩
  refine .trans (.append_right _ ((perm_ext_iff_of_nodup (k.filterMap fun a b y p q => (found p).2.symm.trans (found q).2)
    ((h.of_map _).filter (·.toGrid.table.id ∈ is))).2 fun y => ?_)) (by simpa using filter_append_perm (·.toGrid.table.id ∈ is) L)
  simp only [mem_filterMap, mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨id, a, b⟩ => ⟨(found b).1, by rw [show y.toGrid.table.id = id from (found b).2]; exact a⟩, fun ⟨a, b⟩ => ⟨_, b, ?_⟩⟩
  cases e : L.find? (·.toGrid.table.id = y.toGrid.table.id) with
  | none => simpa using find?_eq_none.1 e y a
  | some z => rw [inj_on_of_nodup_map h (found e).1 a (found e).2]

/-- What a step does to tables and constraints. -/
structure MovesOn (r : Relation.V) (n : ℕ) (l : Log) (s : Relation.V) (m : ℕ) : Prop where
  bases : (bases (l.closings ++ s.tables)).Perm (bases r.tables ++ l.grids.map (·.base))
  fresh : n ≤ m ∧ (l.grids.map (·.table.id)).Nodup ∧ ∀ t ∈ l.grids, t.Fair ∧ n ≤ t.table.id ∧ t.table.id < m
  weights : s.weights ⊆ r.weights ∧ ∀ w, .weight w ∈ l → w ∈ r.weights
  hashed : ∀ among ts, .hashed among ts ∈ l → ∀ t ∈ ts, ∃ g ∈ Direct.bases r.tables ++ l.grids.map (·.base), g.table = t.base
  rules : (l.dues ++ s.rules.toList.map (·.1)).Perm (r.rules.toList.map (·.1) ++ l.filterMap (·.free))
  good : (∀ v ∈ l, v.Good) → (∀ y ∈ r.tables, y.Good) → ∀ y ∈ l.closings ++ s.tables, y.Good
  holds : (∀ v ∈ l, v.Good) → ∀ x id η, InRange η → ((∀ y ∈ l.closings ++ s.tables, y.id = id → y.Lit x.θ x.honest η) ↔
    (∀ y ∈ r.tables, y.id = id → y.Lit x.θ x.honest η) ∧ ∀ v ∈ l, v.owner = id → v.live η → v.At x η)
  seats : ∀ v ∈ l, ∀ id ∈ v.owner, ∃ g ∈ Direct.bases r.tables ++ l.grids.map (·.base), g.table.id = id ∧ ∀ η, v.live η ↔ g.live η
def NumberedTables (r : Relation.V) (n : ℕ) : Prop := (ids r.tables).Nodup ∧ ∀ y ∈ r.tables, y.id < n
theorem MovesOn.ids (h : MovesOn r n l s m) : (ids (l.closings ++ s.tables)).Perm (ids r.tables ++ l.grids.map (·.table.id)) := by
  simpa only [Direct.bases, Direct.ids, map_append, map_map] using! h.bases.map (·.table.id)
theorem MovesOn.nodup (h : MovesOn r n l s m) (a : NumberedTables r n) : (Direct.ids (l.closings ++ s.tables)).Nodup ∧ ∀ y ∈ l.closings ++ s.tables, y.id < m := by
  refine ⟨h.ids.nodup_iff.2 (nodup_append.2 ⟨a.1, h.fresh.2.1, fun i p j q => ?_⟩), fun y p => ?_⟩
  · obtain ⟨y, p', rfl⟩ := mem_map.1 p; obtain ⟨t, q', rfl⟩ := mem_map.1 q
    exact ((a.2 y p').trans_le (h.fresh.2.2 t q').2.1).ne
  · rcases mem_append.1 (h.ids.subset (mem_map_of_mem p)) with q | q <;> obtain ⟨z, q, e⟩ := mem_map.1 q
    exacts [e ▸ (a.2 z q).trans_le h.fresh.1, e ▸ (h.fresh.2.2 z q).2.2]
theorem MovesOn.apart (h : MovesOn r n l s m) (a : NumberedTables r n) : NumberedTables s m :=
  ⟨(h.nodup a).1.sublist ((sublist_append_right ..).map _), fun y p => (h.nodup a).2 y (mem_append_right _ p)⟩
theorem MovesOn.same (le : n ≤ m) (a : s.tables = r.tables) (b : s.rules.toList.map (·.1) = r.rules.toList.map (·.1) ++ v.free.toList)
    (c : s.weights ⊆ r.weights) (d : ∀ w, v = .weight w → w ∈ r.weights) (e : v.closing = [] ∧ v.due = [] ∧ v.grid = none ∧ v.owner = none)
    (f : ∀ among ts, v = .hashed among ts → ∀ t ∈ ts, ∃ g ∈ Direct.bases r.tables, g.table = t.base) : MovesOn r n [v] s m :=
  ⟨by simp [a, e], by simp [le, e], ⟨c, fun w p => d w (mem_singleton.1 p).symm⟩, fun _ _ p => by simpa [e] using f _ _ (mem_singleton.1 p).symm,
    by simp only [flatMap_singleton, e, nil_append, b]; cases k : v.free <;> simp [k],
    by simp [a, e], by simp [a, e], by simp [e]⟩
theorem MovesOn.changed {f} (le : n ≤ m) (a : NumberedTables r n) (h : changed r t f s) (base : ∀ y, (f y).toGrid.base = y.toGrid.base)
    (e : v.closing = [] ∧ v.due = [] ∧ v.grid = none ∧ v.free = none ∧ (∀ w, v ≠ .weight w) ∧ ∀ a b, v ≠ .hashed a b)
    (good : v.Good → ∀ y, Grid.frame.V y.toGrid = Grid.frame.V t → y.Good → (f y).Good) (o : ∀ id ∈ v.owner, id = t.table.id ∧ ∀ η, v.live η ↔ t.live η)
    (holds : v.Good → ∀ x η y, InRange η → t.live η → Grid.frame.V y.toGrid = Grid.frame.V t →
      ((f y).At x.θ x.honest η ↔ y.At x.θ x.honest η ∧ (v.owner = t.table.id → v.At x η))) : MovesOn r n [v] s m := by
  obtain ⟨⟨z, zm, zf⟩, rfl⟩ := h
  have id y : (f y).id = y.id := congrArg (·.table.id) (base y)
  have zi : z.id = t.table.id := (at_frame (θ := 0) (η := 0) zf).2.2
  have one y (p : y ∈ r.tables) (q : y.toGrid.table.id = t.table.id) : y = z := inj_on_of_nodup_map a.1 p zm (q.trans zi.symm)
  refine ⟨?_, by simp [le, e], ⟨fun _ p => p, fun w p => absurd (mem_singleton.1 p).symm (e.2.2.2.2.1 w)⟩,
    fun _ _ p => absurd (mem_singleton.1 p).symm (e.2.2.2.2.2 _ _), by simp [e], fun g k => ?_, fun g x i η ok => ?_,
    forall_mem_singleton.2 fun i q => ⟨_, mem_append_left _ (mem_map_of_mem zm), zi.trans (o i q).1.symm, fun η => ((o i q).2 η).trans (live_frame zf).symm⟩⟩
  · simp only [Direct.bases, flatMap_singleton, e, nil_append, filterMap_cons, filterMap_nil, map_nil, append_nil, map_map]
    exact .of_eq (map_congr_left fun y _ => by dsimp only [Function.comp]; split <;> simp [base])
  · simp only [flatMap_singleton, e, nil_append, forall_mem_map]
    intro y p; split; exacts [good (g v (by simp)) y (one y p ‹_› ▸ zf) (k y p), k y p]
  · simp only [flatMap_singleton, e, nil_append, forall_mem_map, forall_mem_singleton]
    have H : (f z).Lit x.θ x.honest η ↔ z.Lit x.θ x.honest η ∧ (v.owner = t.table.id → v.live η → v.At x η) := by
      have e : (f z).toGrid.live η ↔ t.live η := (show (f z).toGrid.base.live η ↔ z.toGrid.base.live η by rw [base]).trans (live_frame zf)
      rw [Ruled.V.Lit, Ruled.V.Lit, e, live_frame zf]
      by_cases c : t.live η
      · simp only [c, true_imp_iff, holds (g v (by simp)) x η z ok c zf]
        exact and_congr_right' (imp_congr_right fun w => by rw [(o _ w).2]; simp [c])
      · exact iff_of_true (absurd · c) ⟨(absurd · c), fun w l => absurd (((o _ w).2 η).1 l) c⟩
    refine ⟨fun k => ⟨fun y p q => ?_, fun q => ?_⟩, fun k y p => ?_⟩
    · have := k y p; split at this
      · rename_i c; rw [one y p c] at this q ⊢; exact (H.1 (this ((id z).trans q))).1
      · exact this q
    · have c := (o i q).1; have := k z zm; rw [if_pos zi] at this; exact (H.1 (this ((id z).trans (zi.trans c.symm)))).2 (c ▸ q)
    · split
      · rename_i c; rw [one y p c, id]; exact fun q => H.2 ⟨k.1 z zm q, fun w => k.2 (w.trans (congrArg _ (zi.symm.trans q)))⟩
      · exact k.1 y p
theorem Event.Step.moves (h : v.Step r n s m) (le : n ≤ m) (a : NumberedTables r n) : MovesOn r n [v] s m := by
  cases v with
  | table t k g =>
    obtain ⟨i, ⟨G, e⟩, rfl⟩ := h
    refine ⟨by simp [bases, closing, grid], by simp [grid, *], by simp, by simp, by simp [due, free], fun _ k => ?_, fun _ x id η _ => ?_,
      forall_mem_singleton.2 fun _ q => ⟨t.base, by simp [grid], Option.some.inj q, fun _ => .rfl⟩⟩
    · simpa [closing, or_imp, forall_and] using ⟨k, G, nofun, nofun, rfl, nofun, nofun⟩
    · simp only [flatMap_singleton, closing, nil_append, forall_mem_append, forall_mem_singleton, owner, Option.some.injEq]
      exact and_congr_right' (imp_congr_right fun _ => imp_congr_right fun _ => ⟨(·.bits), fun b => ⟨b, by simp [e], nofun, nofun⟩⟩)
  | entry t ps =>
    obtain ⟨rule, F, h⟩ := h
    refine .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun _ y _ k => ⟨{ k.1 with }, k.2, k.3, k.4, k.5, k.6⟩)
      (by simp [owner, live]) fun g x η y ok l e => ?_
    have : ruleAt rule y.toGrid.table.width (y.toGrid.at x.θ η) = (ps.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum := by
      rw [(at_frame e).1, (at_frame (θ := 0) (η := 0) e).2.1, ruleAt]; have := g.2; have G := g.1; clear g h
      induction F with
      | nil => rfl
      | cons p _ ih => simp only [map_cons, sum_cons, forall_mem_cons] at this ⊢; rw [ih this.2, formOf_at p.1 G this.1.1 ok l, formOf_at p.2 G this.1.2 ok l]
    exact ⟨fun k => ⟨⟨k.1, fun q p => k.2 q (mem_sortBy.2 (mem_append_left _ p)), k.3, k.4⟩, fun _ => this.symm.trans (k.2 _ (mem_sortBy.2 (by simp)))⟩,
      fun k => ⟨k.1.1, fun q p => (mem_append.1 (mem_sortBy.1 p)).elim (k.1.2 q) fun p => mem_singleton.1 p ▸ this.trans (k.2 rfl), k.1.3, k.1.4⟩⟩
  | own t b =>
    exact .changed le a h.2 (fun _ => rfl) (by simp [closing, due, grid, free]) (fun g y e k => ⟨k.1, forall_mem_append.2 ⟨k.2, by simpa using! g⟩, k.3, k.4,
        forall_mem_append.2 ⟨k.5, forall_mem_singleton.2 fun η u => (live_frame e).2 (h.1 η (sized_frame e ▸ u))⟩, k.6⟩)
      (by simp [owner, live]) fun g x η y ok _ e => ⟨fun k => ⟨⟨k.1, k.2, (forall_mem_append.1 k.3).1, k.4⟩, fun _ => k.3 b (by simp)⟩,
        fun k => ⟨k.1.1, k.1.2, forall_mem_append.2 ⟨k.1.3, by simpa using! k.2 rfl⟩, k.1.4⟩⟩
  | whole t b bits =>
    exact .changed le a h.2 (fun _ => rfl) (by simp [closing, due, grid, free]) (fun g y e k => ⟨k.1, k.2, forall_mem_append.2 ⟨k.3, by simpa using! g⟩, k.4,
        k.5, forall_mem_append.2 ⟨k.6, forall_mem_singleton.2 fun θ η u => h.1 θ η g (mt (live_frame e).2 u)⟩⟩)
      (by simp [owner, live]) fun g x η y ok _ e => ⟨fun k => ⟨⟨k.1, k.2, k.3, (forall_mem_append.1 k.4).1⟩, fun _ => k.4 (b, bits) (by simp)⟩,
        fun k => ⟨k.1.1, k.1.2, k.1.3, forall_mem_append.2 ⟨k.1.4, forall_mem_singleton.2 (k.2 rfl)⟩⟩⟩
  | chunks t keeps =>
    exact .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun _ y _ k => ⟨{ k.1 with }, k.2, k.3, k.4, k.5, k.6⟩)
      (by simp [owner]) fun g x η y ok _ e => ⟨fun k => ⟨⟨k.1, k.2, k.3, k.4⟩, fun _ => trivial⟩, fun k => ⟨k.1.1, k.1.2, k.1.3, k.1.4⟩⟩
  | taken c d =>
    obtain ⟨is, p, ⟨k, -⟩, rfl, rfl, rfl⟩ := h
    have P := taken_perm a.1 k
    refine ⟨by simpa [closing, Log.grids, grid, bases] using P.map (·.toGrid.base), by simp [Log.grids, grid, le], by simp, by simp, ?_,
      fun _ g y q => g y (P.subset (by simpa only [flatMap_singleton] using! q)), fun _ x id η _ => ?_, by simp [owner]⟩
    · simpa [due, free] using (filter_append_perm p r.rules.toList).map (·.1)
    · simp only [flatMap_singleton, closing, P.mem_iff]; simp [owner]
  | hashed among ts =>
    obtain ⟨rfl, rfl⟩ := h
    refine .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ ?_
    rintro _ _ ⟨⟩ t p
    obtain ⟨g, -, e⟩ := mem_filterMap.1 p; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, mem_map_of_mem (mem_of_find?_eq_some e'), rfl⟩
  | weight w => obtain ⟨k, rfl⟩ := h; exact .same le rfl (by simp [free]) (fun _ p => p) (by rintro _ ⟨⟩; exact k) ⟨rfl, rfl, rfl, rfl⟩ nofun
  | spent w => obtain rfl := h; exact .same le rfl (by simp [free]) (fun _ p => mem_of_mem_filter p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
  | last w => obtain rfl := h; exact .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
  | _ => obtain ⟨_, rfl⟩ := h; exact .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
theorem MovesOn.append {l'} (h : MovesOn r n l s m) (g : MovesOn s m l' r' n') : MovesOn r n (l ++ l') r' n' := by
  have turn {α} {a b c d e f k : List α} (p : (a ++ b).Perm (c ++ d)) (q : (e ++ f).Perm (b ++ k)) : (a ++ e ++ f).Perm (c ++ (d ++ k)) := by
    rw [append_assoc, ← append_assoc c]; exact (q.append_left a).trans (append_assoc .. ▸ p.append_right k)
  have a := h.bases; have b := g.bases; have := h.fresh.1; have := g.fresh.1
  simp only [Direct.bases, map_append] at a b
  refine ⟨by simpa only [Direct.bases, map_append, flatMap_append, filterMap_append] using turn a b, ⟨by omega, ?_, ?_⟩,
    ⟨fun _ p => h.weights.1 (g.weights.1 p), fun w p => (mem_append.1 p).elim (h.weights.2 w) fun p => h.weights.1 (g.weights.2 w p)⟩, fun _ _ p t q => ?_,
    ?_, fun G k => ?_, fun G x id η ok => ?_, ?_⟩ <;> simp only [flatMap_append, filterMap_append, map_append, forall_mem_append] at *
  · refine nodup_append.2 ⟨h.fresh.2.1, g.fresh.2.1, fun i p j q => ?_⟩
    obtain ⟨y, p', rfl⟩ := mem_map.1 p; obtain ⟨t, q', rfl⟩ := mem_map.1 q
    exact ((h.fresh.2.2 y p').2.2.trans_le (g.fresh.2.2 t q').2.1).ne
  · exact ⟨fun t p => (h.fresh.2.2 t p).imp_right (by omega), fun t p => (g.fresh.2.2 t p).imp_right (by omega)⟩
  · rw [← append_assoc]; rcases mem_append.1 p with p | p
    · exact (h.hashed _ _ p t q).imp fun _ k => ⟨mem_append_left _ k.1, k.2⟩
    · exact (g.hashed _ _ p t q).imp fun _ k => ⟨(mem_append.1 k.1).elim (fun k => mem_append_left _ (a.subset (mem_append_right _ k))) (mem_append_right _), k.2⟩
  · exact turn h.rules g.rules
  · have p := forall_mem_append.1 (h.good G.1 k); have q := forall_mem_append.1 (g.good G.2 p.2); exact ⟨⟨p.1, q.1⟩, q.2⟩
  · have p := h.holds G.1 x id η ok; have q := g.holds G.2 x id η ok
    simp only [forall_mem_append] at p q; rw [and_assoc, q, ← and_assoc, p, and_assoc]
  · rw [← append_assoc]
    exact ⟨fun v p i q => (h.seats v p i q).imp fun _ k => ⟨mem_append_left _ k.1, k.2⟩, fun v p i q => (g.seats v p i q).imp fun _ k =>
      ⟨(mem_append.1 k.1).elim (fun k => mem_append_left _ (a.subset (mem_append_right _ k))) (mem_append_right _), k.2⟩⟩
theorem Steps.moves (h : Steps r n l s m) (a : NumberedTables r n) : MovesOn r n l s m := by
  induction h with
  | nil le => exact ⟨by simp, by simp [le], by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons le p _ ih => exact (p.moves le a).append (ih ((p.moves le a).apart a))
theorem Steps.table_le (h : Steps r n l s m) {k g} (p : .table t k g ∈ l) : n ≤ t.table.id := by
  induction h with
  | nil => cases p
  | cons le q _ ih => exact (mem_cons.1 p).elim (fun e => by subst e; exact q.1.1) fun p => le.trans (ih p)
/-- Stored tensors have proper axes and read no later table. -/
theorem Steps.kept (h : Steps r n l s m) : (∀ a k g, .kept a k g ∈ l → Proper a.axes) ∧
    l.Pairwise fun u v => ∀ a k g t k' g', u = .kept a k g → v = .table t k' g' → t.table.id ∉ a.reads := by
  induction h with
  | nil => simp
  | cons le q rest ih =>
    refine ⟨fun a k g p => (mem_cons.1 p).elim (fun e => by subst e; exact q.1.1) (ih.1 a k g), .cons ?_ ih.2⟩
    rintro _ p a k g t k' g' rfl rfl c; exact (q.1.2 _ c).not_ge (rest.table_le p)
end Readable.Direct
