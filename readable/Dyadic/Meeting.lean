-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constraints of all stages give the function's rules, prescribe their tables, and follow from the rules. -/
import Dyadic.Spot
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Dy
open KL KL.Spec List
variable [Setting] {θ θ' : Tabs F} {η : Place} {t : Grid.V} {r r' : Relation.V} {n n' : ℕ} {l : Log} {v : Event} {W W' : Spec.World} {k : Nm} {g : List Axes}

def indicesAt (g : List Axes) (is : List ℕ) : Place := if h : ∃ η, InRange η ∧ g.map (index · η) = is then h.choose else 0
theorem indicesAt_eq {A} (c : Covers g A) (p : Proper A) (r : InRange η) : ∀ a ∈ A, indicesAt g (g.map (index · η)) a = η a := fun a m => by
  have x : ∃ ξ, InRange ξ ∧ g.map (index · ξ) = g.map (index · η) := ⟨η, r, rfl⟩
  rw [indicesAt, dif_pos x]
  by_cases s : a.size = 1
  · have := x.choose_spec.1 a (by omega); have := r a (by omega); omega
  · exact indices_inj (fun v m => p.2.2 v (c.2.1 m)) x.choose_spec.1 r x.choose_spec.2 a (c.2.2 a m s)
theorem same_of_key {α β γ} {l : List α} {f : α → Option β} {g : β → γ} (h : ((l.filterMap f).map g).Nodup) {a b x y} (p : a ∈ l) (q : b ∈ l)
    (u : f a = some x) (w : f b = some y) (e : g x = g y) : a = b :=
  have H := pairwise_filterMap.1 (pairwise_map.1 h)
  Pairwise.forall_of_forall_of_flip (R := fun a b => ∀ x y, f a = some x → f b = some y → g x = g y → a = b) (fun _ _ _ _ _ _ _ => rfl)
    (H.imp fun k x y u w e => absurd e (k x u y w)) (H.imp fun k x y u w e => absurd e.symm (k y w x u)) p q x y u w e
def Event.value (θ : Tabs F) : Event → List ℕ → ℚ
  | .table t _ g, is => (t.at θ (indicesAt g is.tail) (is.headD 0)).rat
  | .kept a _ g, is => (a : Tensor.V).rat θ (indicesAt g is)
  | .long f _ g k _, is => f θ (indicesAt g is) * 2 ^ k
  | _, _ => 0
/-- The world with the log's tables and stored tensors. -/
def worldOf (l : Log) (θ : Tabs F) (W : Spec.World) : Spec.World := fun n =>
  (l.find? (·.name = some n)).elim (W n) fun v is => ⌊v.value θ is⌋
/-- The tables that a world has under the log's names. -/
def tablesOf (l : Log) (W : Spec.World) (θ : Tabs F) : Tabs F := fun id => match l.find? (·.grid.any (·.table.id = id)) with
  | some (.table t n g) => t.fill fun η k c => c = W n (k :: g.map (index · η))
  | _ => θ id
theorem worldOf_congr (h : W k = W' k) : worldOf l θ W k = worldOf l θ W' k := by rw [worldOf, h]; rfl
variable [Booked]
/-- The commitments hold the world's weights. -/
def HasWeights (r : Relation.V) (θ : Tabs F) (W : Spec.World) : Prop := ∀ w ∈ r.weights, (Event.weight w).Given ⟨θ, W, false, ⊤⟩
/-- **All that a function declared** behind its weights. It gives names among N, of which what is known ahead (H) doesn't speak. -/
structure Entire (N : Nm → Prop) (r : Relation.V) (n : ℕ) (l : Log) (H R : Known) (tabs : List Tab) : Prop where
  booked : ∀ a k g, Booked.has a k g ∨ Booked.float a k g → ¬N k
  steps : ∃ r' n', Steps r n l r' n' ∧ r'.tables = [] ∧ r'.rules = #[]
  start : r.tables = [] ∧ r.rules = #[] ∧ Shaped r ∧ ∀ w ∈ r.weights, ∀ i ∈ w.reads, i < n
  means : ∃ names, Says H l names R tabs ∧ names.Nodup ∧ ∀ k ∈ names, N k
  base : ∀ x x', (∀ k, ¬N k → x'.W k = x.W k) → H x → ∀ {_ : ∀ i < n, x'.θ i = x.θ i}, H x'
/-- All constraints hold. -/
def Met (l : Log) (θ : Tabs F) (honest : Bool) : Prop :=
  ∀ η, InRange η → (∀ y ∈ l.closings, y.At θ honest η) ∧ (∀ a ∈ l.dues, Vanishes (a.val θ η)) ∧
    (∀ a, .exact a ∈ l → a.val θ η = 0) ∧ (∀ y, .site y ∈ l → y.At θ honest η) ∧
    ∀ a : Atom.V, .named a ∈ l → honest → Slight ((a : Tensor.V).rat θ η)
namespace Entire
variable {H R : Known} {tabs : List Tab} {N : Nm → Prop} (h : Entire N r n l H R tabs) {x : Both}
include h
theorem moves : ∃ r' n', MovesOn r n l r' n' ∧ r'.tables = [] ∧ r'.rules = #[] :=
  let ⟨r', n', s, e⟩ := h.steps; ⟨r', n', s.moves (by simp [NumberedTables, ids, h.start.1]), e⟩
theorem grids : (l.grids.map (·.table.id)).Nodup ∧ ∀ t ∈ l.grids, t.Good ∧ n ≤ t.table.id :=
  let ⟨_, _, m, _⟩ := h.moves; ⟨m.fresh.2.1, fun t p => (m.fresh.2.2 t p).imp_right And.left⟩
theorem closings : (bases l.closings).Perm (l.grids.map (·.base)) := by
  obtain ⟨_, _, m, a, -⟩ := h.moves; simpa [a, h.start.1, bases] using m.bases
theorem nodup : (ids l.closings).Nodup := by
  obtain ⟨_, _, m, a, -⟩ := h.moves; simpa [a] using (m.nodup (by simp [NumberedTables, ids, h.start.1])).1
/-- A table under a root is one that closes, but for later constraints. -/
theorem hashed {among ts} (p : .hashed among ts ∈ l) : ∀ u ∈ ts, ∃ y ∈ l.closings, y.toGrid.table.bared = u.bared := fun u q => by
  obtain ⟨_, _, m, -⟩ := h.moves; obtain ⟨g, a, b⟩ := m.hashed _ _ p u q
  obtain ⟨y, c, rfl⟩ := mem_map.1 (h.closings.symm.subset (by simpa only [h.start.1, bases, map_nil, nil_append] using a)); exact ⟨y, c, b⟩
theorem off (c : ¬N k) : worldOf l θ W k = W k := by
  obtain ⟨_, s, -, e⟩ := h.means
  rw [worldOf, find?_eq_none.2 fun v m p => c (e k (s.names.subset (mem_filterMap.2 ⟨v, m, by simpa using p⟩)))]; rfl
theorem on (m : v ∈ l) (e : v.name = some k) : worldOf l θ W k = fun is => ⌊v.value θ is⌋ := by
  obtain ⟨_, s, d, -⟩ := h.means
  cases c : l.find? (·.name = some k) with
  | none => simpa [e] using find?_eq_none.1 c v m
  | some u =>
    rw [worldOf, c, same_of_key (g := id) (by simpa using s.names.nodup_iff.2 d) (mem_of_find?_eq_some c) m (by simpa using find?_some c) e rfl]; rfl
/-- x with the log's cells. -/
def _root_.Readable.Direct.Dy.Both.filled (x : Both) (l : Log) : Both := ⟨x.θ, worldOf l x.θ x.W, x.honest, (.site · ∈ l)⟩
theorem weighed {w} (m : .weight w ∈ l) (p : HasWeights r θ W) (e : ∀ k, ¬N k → x.W k = W k) (u : ∀ i < n, x.θ i = θ i) :
    (Event.weight w).Given x := by
  obtain ⟨_, _, o, -⟩ := h.moves; have q := o.weights.2 w m
  have v η : (w : Tensor.V).val x.θ η = (w : Tensor.V).val θ η := by
    rw [val_atom, val_atom, (Atom.V.good_iff.1 (good_atom.1 (h.start.2.2.1 w q).1).1).1.reads _ _ fun i c => u i (h.start.2.2.2 w q i c)]
  exact ⟨fun k g b η s => by rw [v, e k (h.booked _ _ _ (.inl b))]; exact (p w q).1 k g b η s,
    fun k g b η s => by rw [Tensor.V.rat, v, e k (h.booked _ _ _ (.inr b))]; exact (p w q).2 k g b η s⟩
theorem kept (m : v ∈ l) (w : v.Whole (x.filled l)) : v.Kept (x.filled l) := by
  obtain ⟨_, s, -⟩ := h.means; obtain ⟨_, _, p, -⟩ := h.steps; obtain ⟨_, _, _, _, p⟩ := p.step m
  cases v with
  | kept a k g =>
    intro η r; obtain ⟨z, e⟩ := w η r; have e' := e; rw [val_atom, ← map_congr_left (indicesAt_eq (s.laid _ m).1 p.1.1 r), ← val_atom] at e'
    simp only [Both.filled, h.on m rfl, Event.value, Tensor.V.rat] at *; simp [e, e']
  | long f k g j A =>
    intro η r; obtain ⟨z, e⟩ := w η r
    simp only [Both.filled, h.on m rfl, Event.value, p.1.2 _ _ _ (indicesAt_eq (s.laid _ m).1 p.1.1 r)] at *; simp [e]
  | _ => trivial
section
variable (b : H x) (w : HasWeights r x.θ x.W) (z : ∀ t ∈ l.grids, ∀ η, t.Whole x.θ η)
include b w z
theorem whole : H.after l (x.filled l) ∧ ∀ v ∈ l, v.Whole (x.filled l) := by
  obtain ⟨_, s, -⟩ := h.means
  have all {K : Known} {u : Log} (p : Prescribed K tabs u) (sub : u ⊆ l) (k : K (x.filled l)) : ∀ v ∈ u, v.Whole (x.filled l) := by
    induction u generalizing K with
    | nil => nofun
    | cons v u ih => exact forall_mem_cons.2 ⟨p.1 _ k, ih p.2 (fun _ m => sub (.tail _ m)) ⟨k, h.kept (sub (.head _)) (p.1 _ k)⟩⟩
  have base := @h.base x (x.filled l) (fun _ c => h.off c) b fun _ _ => rfl
  have given : ∀ v ∈ l, v.Given (x.filled l) := fun v m => by
    cases v with
    | table t k g =>
      intro η r j lt; have i := mem_filterMap.2 ⟨_, m, (rfl : Event.grid _ = some t)⟩; obtain ⟨c, e⟩ := z t i η j lt
      simp only [Both.filled, h.on m rfl, Event.value, tail_cons, headD_cons, at_congr (indicesAt_eq (s.laid _ m) (h.grids.2 t i).1.axes r) rfl, e]; simp
    | weight => exact h.weighed m w (fun _ c => h.off c) fun _ _ => rfl
    | site => exact m
    | _ => trivial
  have := all s.one (fun _ => id) ⟨base, given⟩
  exact ⟨⟨base, given, fun v m => h.kept m (this v m)⟩, this⟩
theorem events : ∀ v ∈ l, v.Good := let ⟨_, s, _⟩ := h.means; s.good _ (h.whole b w z).1
end
variable (G : ∀ v ∈ l, v.Good)
include G
/-- **All is in order.** -/
theorem good : (∀ y ∈ l.closings, y.Good) ∧ ∀ a ∈ l.dues, a.Good := by
  obtain ⟨_, _, m, p, q⟩ := h.moves
  refine ⟨by simpa only [p, append_nil] using m.good G (by simp [h.start.1]), fun a c => ?_⟩
  obtain ⟨v, i, e⟩ := mem_filterMap.1 (by simpa only [h.start.2.1, map_nil, nil_append] using (m.rules G).subset (mem_append_left _ c))
  cases v <;> cases e; exact G _ i
theorem owned (z : Both) {id} (r : InRange η) : (∀ y ∈ l.closings, y.id = id → y.At z.θ z.honest η) ↔ ∀ v ∈ l, v.owner = id → v.At z η := by
  obtain ⟨_, _, m, p, -⟩ := h.moves; simpa only [p, h.start.1, append_nil, not_mem_nil, false_imp_iff, implies_true, true_and] using m.holds G z id η r
theorem met (z : Both) : Met l z.θ z.honest ↔ ∀ η, InRange η → ∀ v ∈ l, v.At z η := forall₂_congr fun η r => by
  obtain ⟨_, _, m, -, q⟩ := h.moves; have P := m.rules G
  simp only [q, h.start.2.1, map_nil, nil_append, append_nil] at P
  refine ⟨fun k v i => ?_, fun k => ⟨fun y i => (h.owned G z r).2 (fun v i _ => k v i) y i rfl, fun a i => ?_, fun _ => k _, fun _ => k _, fun _ => k _⟩⟩
  · cases v with
    | rule a => exact k.2.1 a (P.symm.subset (mem_filterMap.2 ⟨_, i, rfl⟩))
    | table | entry | own | whole => exact (h.owned G z r).1 (fun y i _ => k.1 y i) _ i rfl
    | exact => exact k.2.2.1 _ i
    | site => exact k.2.2.2.1 _ i
    | named => exact k.2.2.2.2 _ i
    | _ => trivial
  · obtain ⟨v, i, e⟩ := mem_filterMap.1 (P.subset i); cases v <;> cases e; exact k _ i
/-- **Soundness.** -/
theorem sound (a : H.after l x) (k : Met l x.θ x.honest) : R x :=
  let ⟨_, s, _⟩ := h.means; (s.all _ a.1 a.2.1).1 fun v m => ⟨a.2.2 v m, fun η r => (h.met G x).1 k η r v m⟩
omit G
theorem tablesOf_on (m : .table t k g ∈ l) : tablesOf l W θ t.table.id = t.fill fun η j c => c = W k (j :: g.map (index · η)) := by
  cases c : l.find? (·.grid.any (·.table.id = t.table.id)) with
  | none => simpa [Event.grid] using find?_eq_none.1 c _ m
  | some u =>
    obtain ⟨t', e, same⟩ := (Option.any_eq_true ..).1 (find?_some c :)
    rw [tablesOf, c, same_of_key h.grids.1 (mem_of_find?_eq_some c) m e rfl (of_decide_eq_true same)]
theorem tablesOf_off {i} (c : i ∉ ids l.closings) : tablesOf l W θ i = θ i := by
  rw [tablesOf, find?_eq_none.2 fun v m p => ?_]
  obtain ⟨t, e, same⟩ := (Option.any_eq_true ..).1 p
  obtain ⟨y, a, b⟩ := mem_map.1 (h.closings.symm.subset (mem_map_of_mem (mem_filterMap.2 ⟨v, m, e⟩)))
  exact c (mem_map.2 ⟨y, a, (congrArg (·.table.id) b).trans (of_decide_eq_true same :)⟩)
theorem tablesOf_congr (e : ∀ k, N k → W k = W' k) : tablesOf l W θ = tablesOf l W' θ := by
  obtain ⟨_, s, -, c⟩ := h.means
  funext i; unfold tablesOf; split; swap; · rfl
  rename_i p; rw [e _ (c _ (s.names.subset (mem_filterMap.2 ⟨_, mem_of_find?_eq_some p, rfl⟩)))]
theorem le {y} (m : y ∈ l.closings) : n ≤ y.id := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); exact (h.grids.2 t tm).2.trans_eq (congrArg (·.table.id) tb)
theorem tablesOf_low {i} (lt : i < n) : tablesOf l W θ i = θ i := h.tablesOf_off fun c => let ⟨y, a, e⟩ := mem_map.1 c; (e ▸ lt).not_ge (h.le a)
/-- x with the tables of its world. -/
def _root_.Readable.Direct.Dy.Both.laid (x : Both) (l : Log) : Both := { x with θ := tablesOf l x.W x.θ, lodged := (.site · ∈ l) }
variable (b : H x) (w : HasWeights r x.θ x.W)
include w in
theorem given : ∀ v ∈ l, v.Given (x.laid l) := fun v m => by
  cases v with
  | table t k g =>
    obtain ⟨_, s, -⟩ := h.means; intro η r j lt
    obtain ⟨ξ, -, u, e⟩ := fill_at (h.grids.2 t (mem_filterMap.2 ⟨_, m, rfl⟩)).1 (h.tablesOf_on (W := x.W) (θ := x.θ) m) r lt rfl
    exact e.trans (by rw [map_congr_left fun A a => index_congr fun v p => u v ((s.laid _ m).2.1 (mem_flatten.2 ⟨A, a, p⟩))]; rfl)
  | weight => exact h.weighed m w (fun _ _ => rfl) fun _ => h.tablesOf_low
  | site => exact m
  | _ => trivial
theorem padded {y} (m : y ∈ l.closings) : y.toGrid.Padded (tablesOf l W θ) := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
  obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
  exact show y.toGrid.base.Padded _ from tb ▸ show t.Padded _ from fill_padded (h.grids.2 t tm).1 (h.tablesOf_on vm)
include b w
/-- **Completeness.** -/
theorem complete (k : R (x.laid l)) : Met l (x.laid l).θ x.honest ∧ H.after l (x.laid l) :=
  let ⟨_, s, _⟩ := h.means; have a := @h.base x (x.laid l) (fun _ _ => rfl) b fun _ => h.tablesOf_low
  have k := (s.all _ a (h.given w)).2 k
  have a : H.after l (x.laid l) := ⟨a, h.given w, fun v m => (k v m).1⟩
  ⟨(h.met (s.good _ a) (x.laid l)).2 fun η r v m => (k v m).2 η r, a⟩
end Entire
end Readable.Direct.Dy
