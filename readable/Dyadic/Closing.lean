-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the stages close is what the function declared. -/
import Dyadic.Ledger
import Direct.StageRowsMath
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List
variable [Setting] {θ θ' : Tabs F} {η : Place} {t u : Grid.V} {r s r' : Relation.V} {n m n' : ℕ} {l : Log} {v : Event} {x : Both}

abbrev _root_.Readable.Direct.Dy.Ruled.V.id (y : Ruled.V) : ℕ := y.toGrid.table.id
structure _root_.Readable.Direct.Dy.Ruled.V.Good (y : Ruled.V) : Prop where
  (grid : y.toGrid.Good) (rules : ∀ a ∈ y.rules, a.Good) (wholes : ∀ q ∈ y.wholes, (q.1 : Tensor.V).Good) (exact : y.exact = [])
/-- All that is asked of the table's entry at these indices. -/
structure _root_.Readable.Direct.Dy.Ruled.V.At (y : Ruled.V) (θ : Tabs F) (honest : Bool) (η : Place) : Prop where
  bits : ∀ k < y.toGrid.table.width, Bit (y.toGrid.at θ η k)
  entries : ∀ rule ∈ y.toGrid.table.rules, Vanishes (ruleAt rule y.toGrid.table.width (y.toGrid.at θ η))
  rules : ∀ a ∈ y.rules, Vanishes (a.val θ η)
/-- The table without what is added after it is declared. -/
def _root_.Readable.Table.V.bared (t : Table.V) : Table.V := { t with rules := [], keepsChunks := false, coded := [], aside := false }
def _root_.Readable.Direct.Dy.Grid.V.base (t : Grid.V) : Grid.V := { t with table := t.table.bared }
def Event.closing : Event → List Ruled.V | .taken c _ => c | _ => []
def Event.due : Event → List Tensor.V | .taken _ d => d | _ => []
def Event.grid : Event → Option Grid.V | .table t .. => some t | _ => none
def Event.free : Event → Option Tensor.V | .rule a => some a | _ => none
abbrev Log.closings (l : Log) := l.flatMap (·.closing)
abbrev Log.dues (l : Log) := l.flatMap (·.due)
abbrev Log.grids (l : Log) := l.filterMap (·.grid)
def ids (ys : List Ruled.V) : List ℕ := ys.map (·.id)
def bases (ys : List Ruled.V) : List Grid.V := ys.map (·.toGrid.base)

theorem at_frame (h : Grid.frame.V t = Grid.frame.V u) : t.at θ η = u.at θ η ∧ t.table.width = u.table.width ∧ t.table.id = u.table.id := by
  obtain ⟨⟨⟩⟩ := t; obtain ⟨⟨⟩⟩ := u
  simp only [Grid.frame.V, Prod.mk.injEq, cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
theorem formOf_at {a f} (h : FormOf t a f) (G : t.Good) (g : a.Good) (r : InRange η) : f.at t.table.width (t.at θ η) = a.val θ η := by
  obtain ⟨⟨u, e⟩, c, d⟩ := h
  have cast {q : ℚ} (h : q.den = 1) : ((q.num : ℤ) : F) = q := by rw [← Halved.cast_intCast, Rat.coe_int_num_of_den_eq_one h]
  rw [val_of_form G g e r, Form.at, add_comm, cast c]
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
  fresh : n ≤ m ∧ (l.grids.map (·.table.id)).Nodup ∧ ∀ t ∈ l.grids, t.Good ∧ n ≤ t.table.id ∧ t.table.id < m
  weights : s.weights ⊆ r.weights ∧ ∀ w, .weight w ∈ l → w ∈ r.weights
  hashed : ∀ among ts, .hashed among ts ∈ l → ∀ t ∈ ts, ∃ g ∈ Dy.bases r.tables ++ l.grids.map (·.base), g.table = t.bared
  rules : (∀ v ∈ l, v.Good) → (l.dues ++ s.rules.toList.map (·.1)).Perm (r.rules.toList.map (·.1) ++ l.filterMap (·.free))
  good : (∀ v ∈ l, v.Good) → (∀ y ∈ r.tables, y.Good) → ∀ y ∈ l.closings ++ s.tables, y.Good
  holds : (∀ v ∈ l, v.Good) → ∀ x id η, InRange η → ((∀ y ∈ l.closings ++ s.tables, y.id = id → y.At x.θ x.honest η) ↔
    (∀ y ∈ r.tables, y.id = id → y.At x.θ x.honest η) ∧ ∀ v ∈ l, v.owner = id → v.At x η)
def NumberedTables (r : Relation.V) (n : ℕ) : Prop := (ids r.tables).Nodup ∧ ∀ y ∈ r.tables, y.id < n
theorem MovesOn.ids (h : MovesOn r n l s m) : (ids (l.closings ++ s.tables)).Perm (ids r.tables ++ l.grids.map (·.table.id)) := by
  simpa only [Dy.bases, Dy.ids, map_append, map_map] using! h.bases.map (·.table.id)
theorem MovesOn.nodup (h : MovesOn r n l s m) (a : NumberedTables r n) : (Dy.ids (l.closings ++ s.tables)).Nodup ∧ ∀ y ∈ l.closings ++ s.tables, y.id < m := by
  refine ⟨h.ids.nodup_iff.2 (nodup_append.2 ⟨a.1, h.fresh.2.1, fun i p j q => ?_⟩), fun y p => ?_⟩
  · obtain ⟨y, p', rfl⟩ := mem_map.1 p; obtain ⟨t, q', rfl⟩ := mem_map.1 q
    exact ((a.2 y p').trans_le (h.fresh.2.2 t q').2.1).ne
  · rcases mem_append.1 (h.ids.subset (mem_map_of_mem p)) with q | q <;> obtain ⟨z, q, e⟩ := mem_map.1 q
    exacts [e ▸ (a.2 z q).trans_le h.fresh.1, e ▸ (h.fresh.2.2 z q).2.2]
theorem MovesOn.apart (h : MovesOn r n l s m) (a : NumberedTables r n) : NumberedTables s m :=
  ⟨(h.nodup a).1.sublist ((sublist_append_right ..).map _), fun y p => (h.nodup a).2 y (mem_append_right _ p)⟩
theorem MovesOn.same (le : n ≤ m) (a : s.tables = r.tables) (b : v.Good → s.rules.toList.map (·.1) = r.rules.toList.map (·.1) ++ v.free.toList)
    (c : s.weights ⊆ r.weights) (d : ∀ w, v = .weight w → w ∈ r.weights) (e : v.closing = [] ∧ v.due = [] ∧ v.grid = none ∧ v.owner = none)
    (f : ∀ among ts, v = .hashed among ts → ∀ t ∈ ts, ∃ g ∈ Dy.bases r.tables, g.table = t.bared) : MovesOn r n [v] s m :=
  ⟨by simp [a, e], by simp [le, e], ⟨c, fun w p => d w (mem_singleton.1 p).symm⟩, fun _ _ p => by simpa [e] using f _ _ (mem_singleton.1 p).symm,
    fun g => by simp only [flatMap_singleton, e, nil_append, b (g v (by simp))]; cases k : v.free <;> simp [k],
    by simp [a, e], by simp [a, e]⟩
theorem MovesOn.changed {f} (le : n ≤ m) (a : NumberedTables r n) (h : changed r t f s) (base : ∀ y, (f y).toGrid.base = y.toGrid.base)
    (e : v.closing = [] ∧ v.due = [] ∧ v.grid = none ∧ v.free = none ∧ (∀ w, v ≠ .weight w) ∧ ∀ a b, v ≠ .hashed a b)
    (good : v.Good → ∀ y, y.Good → (f y).Good) (o : ∀ id ∈ v.owner, id = t.table.id)
    (holds : v.Good → ∀ x η y, InRange η → Grid.frame.V y.toGrid = Grid.frame.V t →
      ((f y).At x.θ x.honest η ↔ y.At x.θ x.honest η ∧ (v.owner = t.table.id → v.At x η))) : MovesOn r n [v] s m := by
  obtain ⟨⟨z, zm, zf⟩, rfl⟩ := h
  have id y : (f y).id = y.id := congrArg (·.table.id) (base y)
  have zi : z.id = t.table.id := (at_frame (θ := 0) (η := 0) zf).2.2
  refine ⟨?_, by simp [le, e], ⟨fun _ p => p, fun w p => absurd (mem_singleton.1 p).symm (e.2.2.2.2.1 w)⟩,
    fun _ _ p => absurd (mem_singleton.1 p).symm (e.2.2.2.2.2 _ _), by simp [e], fun g k => ?_, fun g x i η ok => ?_⟩
  · simp only [Dy.bases, flatMap_singleton, e, nil_append, filterMap_cons, filterMap_nil, map_nil, append_nil, map_map]
    exact .of_eq (map_congr_left fun y _ => by dsimp only [Function.comp]; split <;> simp [base])
  · simp only [flatMap_singleton, e, nil_append, forall_mem_map]
    intro y p; split; exacts [good (g v (by simp)) y (k y p), k y p]
  · simp only [flatMap_singleton, e, nil_append, forall_mem_map, forall_mem_singleton]
    have H := holds (g v (by simp)) x η z ok zf
    have one y (p : y ∈ r.tables) (q : y.toGrid.table.id = t.table.id) : y = z := inj_on_of_nodup_map a.1 p zm (q.trans zi.symm)
    refine ⟨fun k => ⟨fun y p q => ?_, fun q => ?_⟩, fun k y p => ?_⟩
    · have := k y p; split at this
      · rename_i c; rw [one y p c] at this q ⊢; exact (H.1 (this ((id z).trans q))).1
      · exact this q
    · have c := o i q; have := k z zm; rw [if_pos zi] at this; exact (H.1 (this ((id z).trans (zi.trans c.symm)))).2 (c ▸ q)
    · split
      · rename_i c; rw [one y p c, id]; exact fun q => H.2 ⟨k.1 z zm q, fun w => k.2 (w.trans (congrArg _ (zi.symm.trans q)))⟩
      · exact k.1 y p
theorem Event.Step.moves (h : v.Step r n s m) (le : n ≤ m) (a : NumberedTables r n) : MovesOn r n [v] s m := by
  cases v with
  | table t k g =>
    obtain ⟨i, ⟨G, e⟩, rfl⟩ := h
    refine ⟨by simp [bases, closing, grid], by simp [grid, *], by simp, by simp, by simp [due, free], fun _ k => ?_, fun _ x id η _ => ?_⟩
    · simpa [closing, or_imp, forall_and] using ⟨k, G, nofun, nofun, rfl⟩
    · simp only [flatMap_singleton, closing, nil_append, forall_mem_append, forall_mem_singleton, owner, Option.some.injEq]
      exact and_congr_right' (imp_congr_right fun _ => ⟨(·.bits), fun b => ⟨b, by simp [e], nofun⟩⟩)
  | entry t ps =>
    obtain ⟨rule, F, h⟩ := h
    refine .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun _ y k => ⟨⟨k.1.1, k.1.2, k.1.3, k.1.4, k.1.5, k.1.6⟩, k.2, k.3, k.4⟩)
      (by simp [owner]) fun g x η y ok e => ?_
    have : ruleAt rule y.toGrid.table.width (y.toGrid.at x.θ η) = (ps.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum := by
      rw [(at_frame e).1, (at_frame (θ := 0) (η := 0) e).2.1, ruleAt]; have := g.2; have G := g.1; clear g h
      induction F with
      | nil => rfl
      | cons p _ ih => simp only [map_cons, sum_cons, forall_mem_cons] at this ⊢; rw [ih this.2, formOf_at p.1 G this.1.1 ok, formOf_at p.2 G this.1.2 ok]
    exact ⟨fun k => ⟨⟨k.1, fun q p => k.2 q (mem_sortBy.2 (mem_append_left _ p)), k.3⟩, fun _ => (congrArg Vanishes this).mp (k.2 _ (mem_sortBy.2 (by simp)))⟩,
      fun k => ⟨k.1.1, fun q p => (mem_append.1 (mem_sortBy.1 p)).elim (k.1.2 q) fun p => mem_singleton.1 p ▸ (congrArg Vanishes this).mpr (k.2 rfl), k.1.3⟩⟩
  | own t b =>
    exact .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun g y k => ⟨k.1, forall_mem_append.2 ⟨k.2, by simpa using! g⟩, k.3, k.4⟩)
      (by simp [owner]) fun g x η y ok e => ⟨fun k => ⟨⟨k.1, k.2, (forall_mem_append.1 k.3).1⟩, fun _ => k.3 b (by simp)⟩,
        fun k => ⟨k.1.1, k.1.2, forall_mem_append.2 ⟨k.1.3, by simpa using! k.2 rfl⟩⟩⟩
  | whole t b bits =>
    exact .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun g y k => ⟨k.1, k.2, forall_mem_append.2 ⟨k.3, by simpa using! g⟩, k.4⟩)
      (by simp [owner]) fun g x η y ok e => ⟨fun k => ⟨⟨k.1, k.2, k.3⟩, fun _ => trivial⟩, fun k => ⟨k.1.1, k.1.2, k.1.3⟩⟩
  | chunks t | coded t =>
    exact .changed le a h (fun _ => rfl) (by simp [closing, due, grid, free]) (fun _ y k => ⟨⟨k.1.1, k.1.2, k.1.3, k.1.4, k.1.5, k.1.6⟩, k.2, k.3, k.4⟩)
      (by simp [owner]) fun g x η y ok e => ⟨fun k => ⟨⟨k.1, k.2, k.3⟩, fun _ => trivial⟩, fun k => ⟨k.1.1, k.1.2, k.1.3⟩⟩
  | taken c d =>
    obtain ⟨is, p, ⟨k, -⟩, rfl, rfl, rfl⟩ := h
    have P := taken_perm a.1 k
    refine ⟨by simpa [closing, Log.grids, grid, bases] using P.map (·.toGrid.base), by simp [Log.grids, grid, le], by simp, by simp, fun _ => ?_,
      fun _ g y q => g y (P.subset (by simpa only [flatMap_singleton] using! q)), fun _ x id η _ => ?_⟩
    · simpa [due, free] using (filter_append_perm p r.rules.toList).map (·.1)
    · simp only [flatMap_singleton, closing, P.mem_iff]; simp [owner]
  | rule b =>
    obtain ⟨is, rfl⟩ := h
    exact .same le rfl (fun g => by simp [free, Tensor.V.Good.sized g, Tensor.V.Good.on g fun v m => (g.axes.2.1 v m).2]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
  | hashed among ts =>
    obtain ⟨rfl, rfl⟩ := h
    refine .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ ?_
    rintro _ _ ⟨⟩ t p
    obtain ⟨g, -, e⟩ := mem_filterMap.1 p; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, mem_map_of_mem (mem_of_find?_eq_some e'), rfl⟩
  | weight w => obtain ⟨k, rfl⟩ := h; exact .same le rfl (by simp [free]) (fun _ p => p) (by rintro _ ⟨⟩; exact k) ⟨rfl, rfl, rfl, rfl⟩ nofun
  | spent w => obtain rfl := h; exact .same le rfl (by simp [free]) (fun _ p => mem_of_mem_filter p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
  | last w => obtain rfl := h; exact .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
  | _ => obtain ⟨-, rfl⟩ := h; exact .same le rfl (by simp [free]) (fun _ p => p) nofun ⟨rfl, rfl, rfl, rfl⟩ nofun
theorem MovesOn.append {l'} (h : MovesOn r n l s m) (g : MovesOn s m l' r' n') : MovesOn r n (l ++ l') r' n' := by
  have turn {α} {a b c d e f k : List α} (p : (a ++ b).Perm (c ++ d)) (q : (e ++ f).Perm (b ++ k)) : (a ++ e ++ f).Perm (c ++ (d ++ k)) := by
    rw [append_assoc, ← append_assoc c]; exact (q.append_left a).trans (append_assoc .. ▸ p.append_right k)
  have a := h.bases; have b := g.bases; have := h.fresh.1; have := g.fresh.1
  simp only [Dy.bases, map_append] at a b
  refine ⟨by simpa only [Dy.bases, map_append, flatMap_append, filterMap_append] using turn a b, ⟨by omega, ?_, ?_⟩,
    ⟨fun _ p => h.weights.1 (g.weights.1 p), fun w p => (mem_append.1 p).elim (h.weights.2 w) fun p => h.weights.1 (g.weights.2 w p)⟩, fun _ _ p t q => ?_,
    fun G => ?_, fun G k => ?_, fun G x id η ok => ?_⟩ <;> simp only [flatMap_append, filterMap_append, map_append, forall_mem_append] at *
  · refine nodup_append.2 ⟨h.fresh.2.1, g.fresh.2.1, fun i p j q => ?_⟩
    obtain ⟨y, p', rfl⟩ := mem_map.1 p; obtain ⟨t, q', rfl⟩ := mem_map.1 q
    exact ((h.fresh.2.2 y p').2.2.trans_le (g.fresh.2.2 t q').2.1).ne
  · exact ⟨fun t p => (h.fresh.2.2 t p).imp_right (by omega), fun t p => (g.fresh.2.2 t p).imp_right (by omega)⟩
  · rw [← append_assoc]; rcases mem_append.1 p with p | p
    · exact (h.hashed _ _ p t q).imp fun _ k => ⟨mem_append_left _ k.1, k.2⟩
    · exact (g.hashed _ _ p t q).imp fun _ k => ⟨(mem_append.1 k.1).elim (fun k => mem_append_left _ (a.subset (mem_append_right _ k))) (mem_append_right _), k.2⟩
  · exact turn (h.rules G.1) (g.rules G.2)
  · have p := forall_mem_append.1 (h.good G.1 k); have q := forall_mem_append.1 (g.good G.2 p.2); exact ⟨⟨p.1, q.1⟩, q.2⟩
  · have p := h.holds G.1 x id η ok; have q := g.holds G.2 x id η ok
    simp only [forall_mem_append] at p q; rw [and_assoc, q, ← and_assoc, p, and_assoc]
theorem Steps.moves (h : Steps r n l s m) (a : NumberedTables r n) : MovesOn r n l s m := by
  induction h with
  | nil le => exact ⟨by simp, by simp [le], by simp, by simp, by simp, by simp, by simp⟩
  | cons le p _ ih => exact (p.moves le a).append (ih ((p.moves le a).apart a))
theorem Steps.table_le (h : Steps r n l s m) {k g} (p : .table t k g ∈ l) : n ≤ t.table.id := by
  induction h with
  | nil => cases p
  | cons le q _ ih => exact (mem_cons.1 p).elim (fun e => by subst e; exact q.1.1) fun p => le.trans (ih p)
theorem Steps.step (h : Steps r n l s m) (p : v ∈ l) : ∃ r n s m, v.Step r n s m := by
  induction h with
  | nil => cases p
  | cons _ q _ ih => exact (mem_cons.1 p).elim (fun e => e ▸ ⟨_, _, _, _, q⟩) ih
end Readable.Direct.Dy
