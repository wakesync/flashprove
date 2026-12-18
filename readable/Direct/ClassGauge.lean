-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weights and cells of the families ints and wide. -/
import Direct.ClassTold
import Direct.ClassCells
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is gaugeAxis gaugeFine gaugeFinest pB cB pI cI)
open KL.Llama (pA cA member)
local notation "𝔽" => Direct.F
/-- A cell that a rule defines. -/
theorem defined {D W i key ixs} {x : KL.Spec.Ex} (b : Based D W) (hD : ∀ q ∈ D, q.1.kind = .data) (t : (x.reads [] D ∧ x.free ⊆ (KL.Spec.Ex.leaf ⟨.cell, 0, ""⟩ ixs).free : Bool)) :
    ∃ U, Twin D W U ∧ ∀ e, Ok e → ((KL.Spec.Ex.leaf ⟨.cell, i, key⟩ ixs + x).val U e : 𝔽) = 0 := by
  classical
  obtain ⟨r, free⟩ := of_decide_eq_true t
  obtain ⟨φ, h⟩ := (fill_field (i := i) key fun l => if h : ∃ e, Ok e ∧ vals e ixs = l then -(x.val W h.choose : 𝔽) else 0).world (D := D)
    fun q m y => nomatch (hD q m).symm.trans y.2.1
  obtain ⟨p, q, same, -⟩ := h W b
  have w : (φ W).weights = W.weights := funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])
  refine ⟨_, ⟨p, w⟩, fun e he => ?_⟩
  have k : ∃ e', Ok e' ∧ vals e' ixs = vals e ixs := ⟨e, he, rfl⟩
  rw [Ex.val_add, Ex.val_leaf, Int.cast_add, q, dif_pos k, Ex.reads_eq b p w (by simp [Keyed]) x r he, x.val_free (e' := e) fun v m => ?_, neg_add_cancel]
  obtain ⟨_ | _, y, z⟩ := List.mem_flatMap.1 (free m); swap; · cases z
  exact radix_inj k.choose_spec.1 he (List.map_inj_left.1 k.choose_spec.2 _ y) v z
variable [Setting] [Outline] [Stating]
section
variable {c : Scene} {a us zs us' f A name β} {k : Atom.V → GV β} {R : β → Prop} {C} {N : Knows}
theorem Adds.stored (pad ixs) (h : Sees c a us zs f) (s : spelt c.toGating pad ixs A (groupsIn c.toGating ixs) us') (z : c.Sizes A us') (t : (us ⊆ us' : Bool))
    (g : ∀ y : Atom.V, y.axes = bare A → Sees c y us' us' f → Adds N (k y) R C) : Adds N (StateT.lift (StateT.lift (stored.V name a A)) >>= k) R C := by
  obtain ⟨u, big⟩ := spelt_sized s z; obtain ⟨-, -, -, p, l⟩ := of_decide_eq_true s
  refine .made (fun _ => (gives_stored' u.1).mono fun _ _ _ k => And.intro k.1 k.2.2.2) fun y ⟨b, v⟩ => g y b.1.1 ?_
  have v θ := v θ _ (.self h.fair)
  refine .living _ _ part_sub (v 0).1 (b.1.1 ▸ p) (fun _ _ => b.bears.1) z l fun θ W n η e m => ((v θ).2 η m.range).trans ?_
  have o := Sees.alive z (fun u i => let ⟨q, j, e⟩ := List.mem_map.1 (l.1 (List.mem_map_of_mem i)); ⟨q, part_sub j, congrArg Prod.fst e⟩) n m
  dsimp only; rw [alive_many big]
  by_cases l : Alive A η; swap; · simp [l]
  rw [(h.val θ W n η e m).1 fun u i => o.1 l u (of_decide_eq_true t i)]
/-- New names, by pairs of variables. -/
def moved (l : List (Var × Var)) (v : Var) : Var := (l.lookup v).getD v
theorem rename_seen {B l} (h : Sees c a us zs f) (_ : (varsOn c.toGating A).zip (varsOn c.toGating B) = l) (t : (let ρ n := ((l.map fun q => (q.1.name, q.2.name)).lookup n).getD n
      ((∀ v ∈ A ++ B, v.copy = 0 ∧ v.masks = []) ∧ (∀ p ∈ A.zip B, p.1.size = p.2.size) ∧ ∀ q ∈ l, q.2.top = q.1.top ∧ ρ q.1.name ≠ q.1.name) ∧
      (∀ q ∈ c.D, (moved l q.1, q.2.map (newName A B)) ∈ c.D ∧ (moved l q.1).name = ρ q.1.name) ∧
      (∀ u ∈ us ++ zs, (c.has u → ρ u.1 = u.1 ∧ c.lead u.1 ∉ A) ∧ (c.has (ρ u.1, u.2) → ρ u.1 = u.1)) : Bool)) :
    Sees c (Tensor.rename.V a A B) (us.map fun u => (((l.map fun q => (q.1.name, q.2.name)).lookup u.1).getD u.1, u.2)) zs fun W e => f W fun v => e (moved l v) := by
  obtain ⟨⟨x, y, z⟩, p, q⟩ := of_decide_eq_true t
  refine h.rename (moved l) (fun n => ((l.map fun q => (q.1.name, q.2.name)).lookup n).getD n) (List.forall_mem_append.1 x).1 (List.forall_mem_append.1 x).2 y (fun v => ?_) p q
  unfold moved; cases e : l.lookup v; · exact ⟨rfl, fun _ => rfl⟩
  exact (z _ (mem_of_lookup e)).imp_right fun n => (absurd · n)
end
theorem _root_.Readable.Direct.Once.Gating.Open.elim {Γ : Gating} {W us e l} {p : Prop} (o : Γ.Open W us e) (h : (us.filter Γ.has).map Γ.ex = l) (k : (∀ x ∈ l, x.val W e = 1) → p) : p :=
  k (h ▸ List.forall_mem_map.2 fun u m => o u (List.mem_filter.1 m).1 (List.mem_filter.1 m).2)
theorem ite_bind {α β c} [Decidable c] {x y : GV α} {k : α → GV β} : (if c then x else y) >>= k = if c then x >>= k else y >>= k := by split <;> rfl
def Vanishes (x : KL.Spec.Ex) (W : KL.Spec.World) : Prop := ∀ e, Ok e → (x.val W e : 𝔽) = 0
/-- The same but for the cell n. -/
def But (D : Data) (n : Nm) (W U : KL.Spec.World) : Prop := Twin D W U ∧ ∀ m ≠ n, U m = W m
omit [Setting] [Outline] [Stating] in
theorem But.val {D n W U} (h : But D n W U) {l : List KL.Spec.Ex} (t : l.all (·.names.all (·.key ≠ n.key))) : ∀ x ∈ l, x.val U = x.val W := fun x m => funext fun e =>
  x.val_congr e fun k j => h.2 k fun z => of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 t x m) k j) (congrArg _ z)
omit [Setting] [Outline] [Stating] in
theorem But.met {D n W U} (h : But D n W U) {q : Ask} (t : (q.a :: q.gates).all (·.names.all (·.key ≠ n.key))) (k : q.Met W) : q.Met U := fun e he o =>
  h.val t _ (.head _) ▸ k e he fun x m => h.val t x (.tail _ m) ▸ o x m
variable [Depth] {H D}
/-- A group that defines a cell. -/
theorem Adds.group {α} {m : GV α} {C} (g : Group) {i key ixs x} (e : (g.core.zero, g.core.bits) = ([.add (.leaf ⟨.cell, i, key⟩ ixs) x], [])) (d : Coherent D)
    (t : (x.reads [] D ∧ x.free ⊆ (KL.Spec.Ex.leaf ⟨.cell, 0, ""⟩ ixs).free : Bool)) {n} (u : (.leaf ⟨.cell, i, key⟩ ixs + x).names.all (·.key ≠ Nm.key n))
    (h : ∀ N : Knows, (∀ θ W, N θ W → (knows H D θ W ∧ Vanishes (.leaf ⟨.cell, i, key⟩ ixs + x) W) ∧ ∀ U, But D n W U → N θ U) → Says N m C)
    (sound : ∀ W, Based D W → C W → ∃ U, But D n W U ∧ (∀ q ∈ g.core.within, Item.Holds q U) ∧ ∀ q ∈ g.asks, q.Met U)
    (fill : ∀ W, Based D W → (∀ q ∈ g.core.within, Item.Holds q W) → (∀ q ∈ g.asks, q.Met W) → C W) : Says (knows H D) m (g.Some D) := by
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have k {W U} (b : But D n W U) (v : Vanishes (.leaf ⟨.cell, i, key⟩ ixs + x) W) : Vanishes _ U := fun e he => b.val (l := [_]) ((Bool.and_true _).trans u) _ (.head _) ▸ v e he
  unfold Group.Some; simp only [Group.Met, hold_iff e', e, List.forall_mem_singleton]
  refine (h _ fun θ W o => ⟨o, fun U b => ⟨o.1.twin b.1, k b o.2⟩⟩).pull (fun W U => Twin D W U ∧ Vanishes _ U) (fun _ _ _ o r => ⟨o.twin r.1, r.2⟩) (fun θ W o => ?_)
    fun θ W o ⟨U, a, ⟨v, w⟩, q⟩ => ⟨U, ⟨a, v⟩, fill U a.1 w q⟩
  obtain ⟨U, a, v⟩ := defined (i := i) (key := key) o.1 d.1 t
  exact ⟨U, ⟨a, v⟩, fun c => let ⟨U', b, w, q⟩ := sound U a.1 c; ⟨U', ⟨b.1.1, b.1.2.trans a.2⟩, ⟨k b v, w⟩, q⟩⟩

/-! ## Weights -/
section
variable (b : Bool) (j : ℕ) (key : String)
@[reducible] def kinShape : KL.Sized.Shape := if b then KL.Broad.rooms.toShape else KL.Sized.rooms
def headVars : List Var := if b then [⟨63, 170⟩, ⟨1, 20⟩] else if key ∈ ["q", "o"] then [⟨15, 11⟩, ⟨31, 12⟩] else [⟨31, 12⟩]
def inExperts : Bool := key ∈ expertKeys
def expertVar : Var := if b then ⟨255, 173⟩ else ⟨511, 15⟩
/-- The lines of a weight on features. -/
def lineVars : List Var := if key ∈ ["q", "k", "v"] then headVars b key ++ [pA, cA] else
  (if inExperts key then [expertVar b] else []) ++ [halfVar b (inExperts key), member]
def weightVars : List Var := let c : Var := ⟨8191, 6⟩
  if key ∈ ["q", "k", "v"] then lineVars b key ++ [KL.Ints.three, c] else if key ∈ ["first_k", "first_v"] then lineVars b "k" else
  if key ∈ ["o", "second_o"] then c :: lineVars b "q" else if key ∈ ["down", "second_down"] then c :: lineVars b key else
  if key = "router" then [expertVar b, c] else if key = "routed_down" then [expertVar b, c, halfVar b true, member] else lineVars b key ++ [KL.Ints.two, c]
def padOf : List ℕ := if b ∧ key ∈ ["q", "o", "second_o"] then [97] else []
/-- The labels of a tensor on these variables that has the switch of this weight. -/
def labelled (vs : List Var) : List Label := let ns := ((each vs).map (cut b).ix).flatMap namesIn
  (ns.head!, 0) :: (ns.head!, if inExperts key then 2 else if key = "second_o" then 5 else if key = "second_down" then 6 else 1) :: (ns.tail ++ padOf b key).map (·, 0)
def rangeItem : Item := (⟨.weight, j, lead b ++ key⟩, (each (weightVars b key)).map (cut b).ix, weightRange s!"{""}/{kin b}/{key}" 0)
def kinKeys : List String := blockKeys ++ (if b then ["second_o", "second_down"] else []) ++ expertKeys
def cardOf : Axis := if key = "router" then axis "share" 8 else { name := "owner", size := 8, isCard := true }
def gaugeOf : Group := let _ := kinShape b; let r := inExperts key; let finest := key ∈ ["q", "k", "v"]; let n := ["q", "k"].idxOf key
  gaugeGroup (cut b) (under b r j (switchEx b j (halfKind r))) j (if r ∧ !b then KL.Sized.live else 1) (if finest then "words/cap" else "words/inner_cap")
    (if finest then gaugeFinest else gaugeFine) (lineVars b key) key
    ((((if b then @KL.Broad.heads j KL.Broad.rooms else KL.Sized.heads).drop n).take 1).map (·.limbs j))
    (((if b then @KL.Broad.reachRooms j KL.Broad.rooms else KL.Sized.headRooms j).drop (2 * n)).take 2)
def gaugedKeys := ["q", "k", "v", "gate", "up", "routed_gate", "routed_up"]
def entryOf (i : ℕ) : String × List Axes × Axes := ((if b then wideWeights s!"layer{i}" else intsWeights s!"layer{i}").lookup key).getD default
def laidOf (i : ℕ) : Axes := laidOn (viewOf s!"layer{i}" (kin b) (entryOf b key i).1) (entryOf b key i).2.2
end
variable {b : Bool} {i : ℕ} {key : String} {weight} {N : Knows}
theorem Given.weighs (G : Given H weight) (lt : i < KL.Menu.layers) (m : key ∈ kinKeys b) (h : ∀ θ W, N θ W → knows H D θ W) : let name := s!"{s!"layer{i}"}/{kin b}/{key}"
    ∃ bits, Weighs N (weight name) name bits (laidOf b key i) ⟨.weight, i + 1, lead b ++ key⟩ ((entryOf b key i).2.1.map bare) ∧
      weightRange name bits = (rangeItem b (i + 1) key).2.2 := by
  have k : (key, entryOf b key i) ∈ (if b then wideWeights s!"layer{i}" else intsWeights s!"layer{i}") := by
    unfold entryOf; cases e : List.lookup key _; swap; · exact mem_of_lookup e
    refine absurd e (Option.isSome_iff_ne_none.1 ((List.all_eq_true (p := fun key => (List.lookup key _).isSome)).1 ?_ _ m))
    clear * -; cases b <;> evident
  have n := List.all_eq_true.1 (show (kinKeys b).all fun key => backwards (kin b) = [kin b] ∧ backwards key = [key] by cases b <;> decide +kernel) _ m
  have r bits : weightRange s!"{s!"layer{i}"}/{kin b}/{key}" bits = (rangeItem b (i + 1) key).2.2 := by
    simp only [rangeItem, weightRange, (bits_named n).1]; cases b <;> simp [kin]
  cases b
  · obtain ⟨_, w⟩ := G.ints i lt; exact ⟨_, (w _ k).weak fun θ W o => (h θ W o).less, r _⟩
  · obtain ⟨_, w⟩ := G.wide i lt; exact ⟨_, (w _ k).weak fun θ W o => (h θ W o).less, r _⟩
def gaugeRows (key : String) : List Row := [if key ∈ ["q", "k", "v"] then plainRow 2 34 "gauge3" else plainRow 1 34 "gauge2", plainRow 5 26 "limb6"]
/-- The weight of this key lies on the variables of its rules. -/
def Seated (Γ : Gating) (b : Bool) (i : ℕ) (key : String) : Prop := let us := labelled b key (weightVars b key)
  spelt Γ (padOf b key) (rangeItem b (i + 1) key).2.1 (laidOf b key i) ((entryOf b key i).2.1.map bare) us ∧ Γ.Sizes (laidOf b key i) us
variable [Fact Sane] [Menu.Reach] [Hybrid.Bounds] {c} (r : Ready H weight c) (lt : i < KL.Menu.layers)
omit [Outline] [Stating] [Fact Sane] [Menu.Reach] [Hybrid.Bounds] in
theorem rows_fit (b i key) : ((cardOf key).size = 8 ∧ (∀ r ∈ gaugeRows key, r.mask = none) ∧ rowsOk (blockRows b i (cardOf key) ++ gaugeRows key) : Bool) := by
  unfold cardOf gaugeRows; cases b <;> split_ifs <;> evident
variable (h : ∀ θ W, N θ W → knows H (blockData b) θ W)
/-- The scene of a weight. -/
abbrev Ready.at (key : String) : Scene := block r.filing lt (rows_fit b i key) fun θ W n => ⟨(h θ W n).1, (h θ W n).2.1⟩
theorem Ready.seated : ∀ key ∈ kinKeys b, Seated (r.at lt h key).toGating b i key ∧ (let x := (rangeItem b (i + 1) key).2.2
    (-2 ^ 126 ≤ x.1 ∧ x.1 ≤ 0) ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 ^ 126 : Bool) := by
  obtain ⟨_, _, _, rfl, -⟩ := r.sizes
  cases b <;> (repeat refine List.forall_mem_cons.2 ⟨⟨⟨by evident, by evident⟩, by evident⟩, ?_⟩) <;> exact nofun
include r lt h
theorem says_range (m : key ∈ kinKeys b) : Says N (inRange.V (weight s!"{s!"layer{i}"}/{kin b}/{key}")) (rangeItem b (i + 1) key).Holds :=
  let ⟨_, w, e⟩ := r.weighs lt m h; let ⟨s, t⟩ := r.seated lt h key m
  Weighs.inRange (c := r.at lt h key) _ _ _ w s.1 s.2 e (of_decide_eq_true t)
end Readable.Menu.Said
