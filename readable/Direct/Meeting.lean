-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constraints of all stages give the function's rules, prescribe their tables, and follow from the rules. -/
import Direct.Spot
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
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
def Event.value (θ : Tabs F) : Event → List ℕ → F
  | .table t _ g, is => if t.live (indicesAt g is.tail) then t.at θ (indicesAt g is.tail) (is.headD 0) else 0
  | .kept a _ g, is => (a : Tensor.V).val θ (indicesAt g is)
  | _, _ => 0
/-- The world with the log's tables and stored tensors. -/
def worldOf (l : Log) (θ : Tabs F) (W : Spec.World) : Spec.World := fun n =>
  (l.find? (·.name = some n)).elim (W n) fun v is => (v.value θ is).valMinAbs
/-- The tables that a world has under the log's names. -/
def tablesOf (l : Log) (W : Spec.World) (θ : Tabs F) : Tabs F := fun id => match l.find? (·.grid.any (·.table.id = id)) with
  | some (.table t n g) => t.fill fun η k c => t.live η ∧ c = W n (k :: g.map (index · η))
  | _ => θ id
def Least (W : Spec.World) : Prop := ∀ n l, 2 * |W n l| < Spec.prime
theorem least_valMinAbs (c : F) : 2 * |c.valMinAbs| < Spec.prime := by
  have := ZMod.natAbs_valMinAbs_le c; rw [prime_val, Int.abs_eq_natAbs]; generalize c.valMinAbs.natAbs = n at *; unfold Readable.prime at this; omega
theorem Least.worldOf (h : Least W) : Least (worldOf l θ W) := fun n is => by
  unfold Direct.worldOf; cases l.find? _; exacts [h n is, least_valMinAbs _]
theorem worldOf_congr (h : W k = W' k) : worldOf l θ W k = worldOf l θ W' k := by rw [worldOf, h]; rfl
variable [Booked]
/-- The commitments hold the world's weights. -/
def HasWeights (r : Relation.V) (θ : Tabs F) (W : Spec.World) : Prop := ∀ w ∈ r.weights, ∀ n g, Booked.names w.name n g →
  n.kind ≠ .cell ∧ ∀ η, InRange η → (w : Tensor.V).val θ η = W n (g.map (index · η))
/-- **All that a function declared** behind its weights. What is known ahead (H) speaks of no cell. -/
structure Entire (r : Relation.V) (n : ℕ) (l : Log) (H R : Known) (tabs : List Tab) : Prop where
  steps : ∃ r' n', Steps r n l r' n' ∧ r'.tables = [] ∧ r'.rules = #[]
  start : r.tables = [] ∧ r.rules = #[] ∧ Shaped r ∧ ∀ w ∈ r.weights, ∀ i ∈ w.reads, i < n
  means : ∃ names, Says H l names R tabs ∧ names.Nodup ∧ ∀ k ∈ names, k.kind = .cell
  base : ∀ x x', (∀ k, k.kind ≠ .cell → x'.W k = x.W k) → H x → H x'
/-- All constraints hold. -/
def Met (l : Log) (θ : Tabs F) (honest : Bool) : Prop :=
  ∀ η, InRange η → (∀ y ∈ l.closings, y.Lit θ honest η) ∧ ∀ a ∈ l.dues, a.val θ η = 0
namespace Entire
variable {H R : Known} {tabs : List Tab} (h : Entire r n l H R tabs) {x : Both}
include h
theorem moves : ∃ r' n', MovesOn r n l r' n' ∧ r'.tables = [] ∧ r'.rules = #[] :=
  let ⟨r', n', s, e⟩ := h.steps; ⟨r', n', s.moves (by simp [NumberedTables, ids, h.start.1]), e⟩
theorem grids : (l.grids.map (·.table.id)).Nodup ∧ ∀ t ∈ l.grids, t.Fair ∧ n ≤ t.table.id :=
  let ⟨_, _, m, _⟩ := h.moves; ⟨m.fresh.2.1, fun t p => (m.fresh.2.2 t p).imp_right And.left⟩
theorem closings : (bases l.closings).Perm (l.grids.map (·.base)) := by
  obtain ⟨_, _, m, a, -⟩ := h.moves; simpa [a, h.start.1, bases] using m.bases
theorem nodup : (ids l.closings).Nodup := by
  obtain ⟨_, _, m, a, -⟩ := h.moves; simpa [a] using (m.nodup (by simp [NumberedTables, ids, h.start.1])).1
/-- A table under a root is one that closes, but for later constraints. -/
theorem hashed {among ts} (p : .hashed among ts ∈ l) : ∀ u ∈ ts, ∃ y ∈ l.closings, y.toGrid.table.base = u.base := fun u q => by
  obtain ⟨_, _, m, -⟩ := h.moves; obtain ⟨g, a, b⟩ := m.hashed _ _ p u q
  obtain ⟨y, c, rfl⟩ := mem_map.1 (h.closings.symm.subset (by simpa only [h.start.1, bases, map_nil, nil_append] using a)); exact ⟨y, c, b⟩
theorem owner_live (m : .table t k g ∈ l) (p : v ∈ l) (c : v.owner = t.table.id) (lit : t.live η) : v.live η := by
  obtain ⟨_, _, o, -⟩ := h.moves; obtain ⟨u, a, b, e⟩ := o.seats v p _ c
  obtain ⟨u, q, rfl⟩ := mem_map.1 (show u ∈ l.grids.map (·.base) by simpa only [h.start.1, bases, map_nil, nil_append] using a)
  obtain rfl := inj_on_of_nodup_map h.grids.1 q (mem_filterMap.2 ⟨_, m, rfl⟩) b; exact (e η).2 lit
theorem off (c : k.kind ≠ .cell) : worldOf l θ W k = W k := by
  obtain ⟨_, s, -, e⟩ := h.means
  rw [worldOf, find?_eq_none.2 fun v m p => c (e k (s.names.subset (mem_filterMap.2 ⟨v, m, by simpa using p⟩)))]; rfl
theorem on (m : v ∈ l) (e : v.name = some k) : worldOf l θ W k = fun is => (v.value θ is).valMinAbs := by
  obtain ⟨_, s, d, -⟩ := h.means
  cases c : l.find? (·.name = some k) with
  | none => simpa [e] using find?_eq_none.1 c v m
  | some u =>
    rw [worldOf, c, same_of_key (g := id) (by simpa using s.names.nodup_iff.2 d) (mem_of_find?_eq_some c) m (by simpa using find?_some c) e rfl]; rfl
theorem cell (m : .table t k g ∈ l) (r : InRange η) (j) :
    worldOf l θ W k (j :: g.map (index · η)) = (if t.live η then t.at θ η j else 0).valMinAbs := by
  obtain ⟨_, s, -⟩ := h.means; have G := (h.grids.2 t (mem_filterMap.2 ⟨_, m, rfl⟩)).1
  have e := indicesAt_eq (s.laid _ m) G.axes r
  rw [h.on m rfl, ← live_congr G e, ← at_congr e rfl]; rfl
theorem spread (m : .table t k g ∈ l) (e : x.W k = worldOf l θ W k) (u : x.θ t.table.id = θ t.table.id) : Spread x k g t := fun η r c j _ => by
  rw [e, h.cell m r, if_pos c, ZMod.coe_valMinAbs, at_congr (fun _ _ => rfl) u]
theorem unlit (m : .table t k g ∈ l) (e : x.W k = worldOf l θ W k) : Unlit x k g t := fun η r c j _ => by
  rw [e, h.cell m r, if_neg c, ZMod.valMinAbs_zero]
theorem called {a : Atom.V} (m : .kept a k g ∈ l) (e : x.W k = worldOf l θ W k) (u : a.val x.θ = a.val θ) : Called x k g a := fun η r => by
  obtain ⟨_, s, -⟩ := h.means; obtain ⟨_, _, p, -⟩ := h.steps
  rw [e, h.on m rfl, ZMod.coe_valMinAbs, Event.value, val_atom, val_atom, u, map_congr_left (indicesAt_eq (s.laid _ m) (p.kept.1 a k g m) r)]
theorem weighed {w} (m : .weight w ∈ l) (p : HasWeights r θ W) (e : ∀ k, k.kind ≠ .cell → x.W k = W k) (u : ∀ i < n, x.θ i = θ i) :
    (Event.weight w).Given x := fun k g b η s => by
  obtain ⟨_, _, o, -⟩ := h.moves; have q := o.weights.2 w m
  rw [e k (p w q k g b).1, ← (p w q k g b).2 η s, val_atom, val_atom,
    (Atom.V.good_iff.1 (fair_atom.1 (h.start.2.2.1 w q).1).1).1.reads _ _ fun i c => u i (h.start.2.2.2 w q i c)]
/-- x with the log's cells. -/
def _root_.Readable.Direct.Both.filled (x : Both) (l : Log) : Both := ⟨x.θ, worldOf l x.θ x.W, x.honest, Least.worldOf x.small⟩
variable (b : H x) (w : HasWeights r x.θ x.W)
include b w
theorem after : H.after l (x.filled l) :=
  ⟨h.base _ _ (fun _ c => h.off c) b, fun v m => by
    cases v with
    | table => exact h.spread m rfl rfl
    | weight => exact h.weighed m w (fun _ c => h.off c) fun _ _ => rfl
    | _ => trivial,
  fun v m => by cases v with | kept => exact h.called m rfl rfl | table => exact h.unlit m rfl | _ => trivial⟩
theorem events : ∀ v ∈ l, v.Good := let ⟨_, s, _⟩ := h.means; s.good _ (h.after b w)
/-- **All is in order.** -/
theorem good : (∀ y ∈ l.closings, y.Good) ∧ ∀ a ∈ l.dues, a.Fair := by
  obtain ⟨_, _, m, p, q⟩ := h.moves; have G := h.events b w
  refine ⟨by simpa only [p, append_nil] using m.good G (by simp [h.start.1]), fun a c => ?_⟩
  obtain ⟨v, i, e⟩ := mem_filterMap.1 (by simpa only [h.start.2.1, map_nil, nil_append] using m.rules.subset (mem_append_left _ c))
  cases v <;> cases e; exacts [(Tensor.V.Good.onAll (G _ i)).symm ▸ (G _ i).1, G _ i]
theorem owned (z : Both) {id} (r : InRange η) : (∀ y ∈ l.closings, y.id = id → y.Lit z.θ z.honest η) ↔ ∀ v ∈ l, v.owner = id → v.live η → v.At z η := by
  obtain ⟨_, _, m, p, -⟩ := h.moves; simpa only [p, h.start.1, append_nil, not_mem_nil, false_imp_iff, implies_true, true_and] using m.holds (h.events b w) z id η r
theorem met (z : Both) : Met l z.θ z.honest ↔ ∀ η, InRange η → ∀ v ∈ l, v.live η → v.At z η := forall₂_congr fun η r => by
  obtain ⟨_, _, m, -, q⟩ := h.moves; have P := m.rules; have G := h.events b w
  simp only [q, h.start.2.1, map_nil, nil_append, append_nil] at P
  refine ⟨fun k v i => ?_, fun k => ⟨fun y i => (h.owned b w z r).2 (fun v i _ => k v i) y i rfl, fun a i => ?_⟩⟩
  · cases v with
    | rule a => exact fun _ => k.2 a (P.symm.subset (mem_filterMap.2 ⟨_, i, congrArg some (Tensor.V.Good.onAll (G _ i))⟩))
    | ruled a => exact fun _ => k.2 a (P.symm.subset (mem_filterMap.2 ⟨_, i, rfl⟩))
    | table | entry | own | whole => exact (h.owned b w z r).1 (fun y i _ => k.1 y i) _ i rfl
    | _ => exact fun _ => trivial
  · obtain ⟨v, j, e⟩ := mem_filterMap.1 (P.subset i); cases v <;> cases e
    exacts [(Tensor.V.Good.onAll (G _ j)).symm ▸ k _ j trivial, k _ j trivial]
/-- **Soundness.** -/
theorem holds (k : Met l x.θ x.honest) : ∀ v ∈ l, v.Holds (x.filled l) :=
  fun v m => ⟨(h.after b w).2.2 v m, fun η r => (h.met b w (x.filled l)).1 k η r v m⟩
theorem sound (k : Met l x.θ x.honest) : R (x.filled l) :=
  let ⟨_, s, _⟩ := h.means; (s.all _ (h.after b w).1 (h.after b w).2.1).1 (h.holds b w k)
omit h b w in
theorem _root_.Readable.Direct.Prescribed.split {H a c} (p : Prescribed H tabs (a ++ .table t k g :: c)) (u : t.table.hashed = false) :
    Pins (fun x => H x ∧ ∀ v ∈ a, v.Kept x) tabs t k g (.table t k g :: c) := by
  induction a generalizing H with
  | nil => simpa using p.1 t k g rfl u
  | cons v a ih => simpa only [forall_mem_cons, and_assoc] using ih p.2
/-- **One setting** of each prescribed table, entry by entry. -/
theorem one {D Format} (o : ∀ q ∈ tabs, q.One D Format) (d : Based D x.W) (c : ∀ q ∈ D, q.1.kind ≠ .cell) (f : Format x.W.weights)
    {y} (m : y ∈ l.closings) (u : y.toGrid.table.hashed = false) (e : ∀ i, i ≠ y.id → θ i = x.θ i) (s : InRange η) (lit : y.toGrid.live η)
    (p : y.AtPlace x.θ x.honest η) (q : y.AtPlace θ x.honest η) : ∀ j < y.toGrid.table.width, y.toGrid.at θ η j = y.toGrid.at x.θ η j := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
  obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
  have fr : Grid.frame.V t = Grid.frame.V y.toGrid := (congrArg Grid.frame.V tb :)
  have id : t.table.id = y.id := congrArg (·.table.id) tb
  obtain ⟨a, a', split⟩ := append_of_mem vm; obtain ⟨_, S, -⟩ := h.means; obtain ⟨_, _, steps, -⟩ := h.steps
  obtain ⟨B, Bm, ⟨Bk, Bw⟩, own⟩ := Prescribed.split (t := t) (split ▸ S.one) ((congrArg (·.table.hashed) tb).trans u)
  rw [← split] at own; replace lit := (live_frame fr).2 lit
  obtain ⟨ε, M, sp, own⟩ := own η s lit
  let z : Both := ⟨θ, fun n => worldOf l (if n ∈ B.cell.table :: B.inner then θ else x.θ) x.W n, x.honest, fun n => Least.worldOf x.small n⟩
  have A := h.after b w; have sub : .table t k g :: a' ⊆ l := split ▸ subset_append_right ..
  have tz : Spread z k g t := h.spread vm rfl (by simp [z, Bk])
  have Z : ∀ v ∈ l, v.Given z := fun v i => by
    cases v with
    | table t' k' g' =>
      by_cases same : t'.table.id = t.table.id
      · cases same_of_key h.grids.1 i vm rfl rfl same; exact tz
      · exact h.spread i rfl (by dsimp only [z]; split; exacts [rfl, e _ (id ▸ same)])
    | weight => exact h.weighed i w (fun _ c => h.off c) fun j lt => e j (id ▸ (lt.trans_le (h.grids.2 t tm).2).ne)
    | _ => trivial
  have only (z : Both) (q : y.AtPlace z.θ z.honest η) ξ (s : t.Mates η ξ) (lit : t.live ξ) v (i : v ∈ .table t k g :: a') (c : v.owner = t.table.id) :
      v.At z ξ := (h.owned b w z s.1).1 (fun y' i' c => inj_on_of_nodup_map h.nodup m i' (id.symm.trans c.symm) ▸
        q ξ (show y.toGrid.base.Mates η ξ from tb ▸ s)) v (sub i) c (h.owner_live vm (sub i) c lit)
  have based (z : Both) (k : ∀ n, n.kind ≠ .cell → z.W n = x.W n) : Based D z.W := ⟨z.small, fun q i => k _ (c q i) ▸ d.data q i⟩
  have := o B Bm (x.filled l).W z.W ε M (based _ fun _ c => h.off c) (based z fun _ c => h.off c)
    (by rwa [show (x.filled l).W.weights = x.W.weights from funext₂ fun _ _ => h.off nofun]) (fun n c => by simp only [z, if_neg c]; rfl)
    (own _ ⟨⟨A.1, A.2.1⟩, fun v i => A.2.2 v (split ▸ mem_append_left _ i)⟩ (fun v i _ _ _ => A.2.2 v (sub i)) (only _ p))
    (own z ⟨⟨h.base _ _ (fun _ c => h.off c) b, Z⟩, fun v i => ?_⟩ (fun v i n c inner => ?_) (only z q))
  · intro j lt; rw [← (at_frame (θ := 0) (η := 0) fr).2.1] at lt
    rw [← (at_frame fr).1, ← (at_frame fr).1]
    refine (tz η s lit j lt).trans (.trans ?_ (A.2.1 _ vm η s lit j lt).symm)
    rw [← sp, ← Bk]; exact congrArg _ (this j (Bw ▸ lt))
  · have i' : v ∈ l := split ▸ mem_append_left _ i
    cases v with
    | kept a₁ k' g' =>
      refine h.called i' rfl ?_; dsimp only [z]; split; · rfl
      have P := steps.kept.2; rw [split] at P
      exact (Atom.V.good_iff.1 (fair_atom.1 (h.events b w _ i')).1).1.reads _ _ fun j c => e j fun u =>
        (pairwise_append.1 P).2.2 _ i _ mem_cons_self _ _ _ _ _ _ rfl rfl (id ▸ u ▸ c)
    | table => exact h.unlit i' rfl
    | _ => trivial
  · cases v with
    | kept =>
      cases c; refine h.called (sub i) rfl ?_; dsimp only [z]; split; · rfl
      exact (Atom.V.good_iff.1 (fair_atom.1 (h.events b w _ (sub i))).1).1.reads _ _ fun j c => e j fun u =>
        inner.elim (fun p => ‹¬_› (mem_cons_of_mem _ p)) (· (id ▸ u ▸ c))
    | table => exact h.unlit (sub i) rfl
    | _ => trivial
omit b w
theorem tablesOf_on (m : .table t k g ∈ l) : tablesOf l W θ t.table.id = t.fill fun η j c => t.live η ∧ c = W k (j :: g.map (index · η)) := by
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
theorem tablesOf_congr (e : ∀ k, k.kind = .cell → W k = W' k) : tablesOf l W θ = tablesOf l W' θ := by
  obtain ⟨_, s, -, c⟩ := h.means
  funext i; unfold tablesOf; split; swap; · rfl
  rename_i p; rw [e _ (c _ (s.names.subset (mem_filterMap.2 ⟨_, mem_of_find?_eq_some p, rfl⟩)))]
theorem le {y} (m : y ∈ l.closings) : n ≤ y.id := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); exact (h.grids.2 t tm).2.trans_eq (congrArg (·.table.id) tb)
/-- x with the tables of its world. -/
def _root_.Readable.Direct.Both.laid (x : Both) (l : Log) : Both := { x with θ := tablesOf l x.W x.θ }
include w in
theorem given : ∀ v ∈ l, v.Given (x.laid l) := fun v m => by
  cases v with
  | table t k g =>
    obtain ⟨_, s, -⟩ := h.means; intro η r c j lt
    obtain ⟨ξ, -, u, -, e⟩ := fill_at (h.grids.2 t (mem_filterMap.2 ⟨_, m, rfl⟩)).1 (h.tablesOf_on (W := x.W) (θ := x.θ) m) r lt ⟨c, rfl⟩
    exact e.trans (by rw [map_congr_left fun A a => index_congr fun v p => u v ((s.laid _ m).2.1 (mem_flatten.2 ⟨A, a, p⟩))]; rfl)
  | weight => exact h.weighed m w (fun _ _ => rfl) fun i lt => h.tablesOf_off fun c => let ⟨y, a, e⟩ := mem_map.1 c; (e ▸ lt).not_ge (h.le a)
  | _ => trivial
theorem padded {y} (m : y ∈ l.closings) : y.toGrid.Padded (tablesOf l W θ) := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
  obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
  exact show y.toGrid.base.Padded _ from tb ▸ show t.Padded _ from fill_padded (h.grids.2 t tm).1 (h.tablesOf_on vm)
theorem dark {y} (m : y ∈ l.closings) : y.toGrid.Dark (tablesOf l W θ) := by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (h.closings.subset (mem_map_of_mem m)); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
  obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
  exact show y.toGrid.base.Dark _ from tb ▸ show t.Dark _ from fill_dark (h.grids.2 t tm).1 (h.tablesOf_on vm)
include b w
/-- **Completeness.** -/
theorem met_of_holds (k : ∀ v ∈ l, v.Holds (x.laid l)) : Met l (x.laid l).θ x.honest := (h.met b w (x.laid l)).2 fun η r v m => (k v m).2 η r
theorem complete (k : R (x.laid l)) : Met l (x.laid l).θ x.honest ∧ H.after l (x.laid l) :=
  let ⟨_, s, _⟩ := h.means; have a := h.base x (x.laid l) (fun _ _ => rfl) b; have k := (s.all _ a (h.given w)).2 k
  ⟨h.met_of_holds b w k, a, h.given w, fun v m => (k v m).1⟩
end Entire
end Readable.Direct
