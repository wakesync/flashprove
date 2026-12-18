-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Kit
/- Tests on one layer hold on later ones, which have the same rules under other names. -/
open KL KL.Bridge KL.Spec KL.Menu Lean Elab Meta
set_option linter.unusedSimpArgs false
namespace Consts.Class
/-- ∀ j : ℕ, p j, from p at a closed number that the kernel can't open. -/
elab "hidden_number" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let .forallE n d b i := t | throwError "∀"
  let p := Expr.lam n d b i; let q ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← mkArrow (p.beta #[x]) t)
  let name ← mkAuxDeclName `_number; let type := mkApp2 (mkConst ``Subtype [1]) d q
  addDecl (.opaqueDecl { name, levelParams := [], type, value := mkApp (mkConst `Consts.Class.worst) p, isUnsafe := false })
  let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[mkApp3 (mkConst ``Subtype.val [1]) d q (mkConst name)])
  g.assign (mkApp (mkApp3 (mkConst ``Subtype.property [1]) d q (mkConst name)) m); Tactic.replaceMainGoal [m.mvarId!]
noncomputable def worst (p : ℕ → Prop) : {n // p n → ∀ j, p j} := ⟨Classical.epsilon (¬p ·), fun h j => by_contra fun n => Classical.epsilon_spec (p := (¬p ·)) ⟨j, n⟩ h⟩
def above (b x : ℕ) : ℕ := let low := if b % 1024 = 0 then x else b % 1024 + x; if b < 1024 then low else b / 1024 * 1024 + low
/-- Layers 1 and 2 go to j + 1 and j + 2. -/
def moved (j l : ℕ) : ℕ := if l % 128 = 1 then above (l - 1) (j + 1) else if l % 128 = 2 then above (l - 2) (j + 2) else l
theorem moved_eq (j l) : moved j l = if l % 128 = 1 ∨ l % 128 = 2 then l + j else l := by simp only [moved, above]; split_ifs <;> omega
def later (j : ℕ) (n : Nm) : Nm := ⟨n.kind, if n.kind = .data then n.layer else moved j n.layer, n.key⟩
variable {g : Nm → Nm}
@[simp] theorem free_as : ∀ a : Ex, (a.as g).free = a.free
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, Ex.free, free_as a, free_as b]
  | .sum _ a => by simp only [Ex.as, Ex.free, free_as a]
def masksAs (g : Nm → Nm) (K : Masks) : Masks := ⟨K.axes.map fun q => (q.1, g q.2), K.switch.as g, K.stored⟩
variable {K : Masks} {M : Marks}
theorem find_as (v) : (masksAs g K).find v = (K.find v).map fun q => (q.1, g q.2) := by simp [Masks.find, masksAs, List.find?_map, Function.comp_def]
theorem known_as : (masksAs g K).known = K.known := funext fun v => by simp [Masks.known, find_as, Option.all_map, Function.comp_def]
theorem first_as : (masksAs g K).first = K.first := funext fun v => by simp [Masks.first, find_as, known_as]
theorem fine_as : ∀ a : Ex, (masksAs g K).fine (a.as g) = K.fine a
  | .num _ => rfl | .tie .. | .leaf .. => by simp only [Ex.as, Masks.fine, first_as, known_as]
  | .add a b | .mul a b => by simp only [Ex.as, Masks.fine, fine_as a, fine_as b]
  | .sum _ a => by simp only [Ex.as, Masks.fine, fine_as a, known_as]
theorem masked_as (v) (a : Ex) : (masksAs g K).masked v (a.as g) = (K.masked v a).as g := by unfold Masks.masked; rw [find_as]; cases K.find v <;> rfl
theorem sums_as : ∀ a : Ex, (masksAs g K).sums (a.as g) = (K.sums a).as g
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, Masks.sums, sums_as a, sums_as b]
  | .sum _ a => by simp only [Ex.as, Masks.sums, sums_as a, masked_as]
theorem live_as (vs) (a : Ex) : (masksAs g K).live vs (a.as g) = (K.live vs a).as g := by
  refine congrArg (Ex.mul _) ?_; induction vs.dedup with | nil => rfl | cons v l ih => rw [List.foldr_cons, ih, masked_as]; rfl
def Follows (g : Nm → Nm) (M : Marks) : Prop := ∀ n, M (g n) = (M n).map fun q => (g q.1, q.2.map (·.map g))
theorem covers_as (h : Follows g M) : ∀ (a : Ex) {up up'}, (∀ x ∈ up, (g x.1, x.2) ∈ up') → M.covers up a → M.covers up' (a.as g)
  | .num _, _, _, _, _ | .tie .., _, _, _, _ => rfl
  | .add a b, _, _, u, c => decide_eq_true ((of_decide_eq_true c).imp (covers_as h a u) (covers_as h b u))
  | .sum v a, _, _, u, c => covers_as h a (fun x m => List.mem_filter.2 ((List.mem_filter.1 m).imp_left (u x))) c
  | .mul a b, _, _, u, c => decide_eq_true ((of_decide_eq_true c).imp (covers_as h a u) (covers_as h b (by
      split; iterate 2 exact List.forall_mem_cons.2 ⟨.head _, fun x m => .tail _ (u x m)⟩
      split; iterate 2 exact fun x m => .tail _ (u x m)
      exact u)))
  | .leaf m ixs, _, _, u, c => by
    simp only [Ex.as, Marks.covers, h m, Option.all_map, Option.all_eq_true, Function.comp, decide_eq_true_eq, List.zip_map_left, List.all_eq_true, List.forall_mem_map, Prod.map, id, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at c ⊢
    refine fun q k => (c q k).imp (u _) fun c x y z e => ?_
    have := c x y z e; split at this; exacts [decide_eq_true (u _ (of_decide_eq_true this)), nomatch this]
theorem marked_as (h : Follows g M) {x m ixs} (c : K.marked M x m ixs) : (masksAs g K).marked M (g x) (g m) ixs := by
  simp only [Masks.marked, h m, Option.any_map, Option.any_eq_true, Function.comp, decide_eq_true_eq, List.zip_map_left, List.any_map, List.any_eq_true, find_as, Option.mem_def, Option.map_eq_some_iff] at c ⊢
  obtain ⟨q, k, rfl, c⟩ := c; refine ⟨q, k, rfl, ?_⟩; rintro v a _ ⟨y, b, rfl⟩; obtain ⟨z, d, e⟩ := c v a y b
  refine ⟨z, d, ?_⟩; split at e; swap; · cases e
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true e; simp
abbrev Job := Masks × Nm × List Nm × List Tab × Rules
def Job.cuts (M : Marks) (x : Job) : Bool := x.1.cuts M x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def Job.as (g : Nm → Nm) (x : Job) : Job := (masksAs g x.1, g x.2.1, x.2.2.1.map g, x.2.2.2.1.map (·.as g), x.2.2.2.2.as g)
theorem cuts_as (h : Follows g M) {x : Job} (s : ∀ n, x.1.stored (g n) = x.1.stored n) (c : x.cuts M) : (x.as g).cuts M := by
  obtain ⟨K, x, also, ts, R⟩ := x
  simp only [Job.cuts, Job.as, Masks.cuts, Masks.takes, Rules.as, Tab.as, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, fine_as, first_as, h x, free_as, sums_as, live_as, Option.map_eq_none_iff] at c s ⊢
  obtain ⟨a, b, c, d, ⟨e, e'⟩, f⟩ := c
  refine ⟨a, List.forall_mem_map.2 fun q m => by rw [h, b q m]; rfl, c, fun y m => (d y m).imp (covers_as h _ (by simpa using fun _ m => ⟨_, m, rfl⟩)) fun k => ?_,
    ⟨fun q m => (e q m).imp_right (marked_as h), fun q m => (e' q m).imp_right (marked_as h)⟩, fun q m => decide_eq_true ((f q m).imp_right (marked_as h))⟩
  cases y <;> try rfl
  rename_i y _; have : (masksAs g K).head (y.as g) = (K.head y).map fun q => (g q.1, q.2) := by
    rcases y with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _, _ | _ | _ | _ | _ | _⟩ | _ <;> simp [Ex.as, Masks.head, masksAs, s]
  simp only [Ex.as, this, Option.all_map, Option.all_eq_true, Function.comp] at k ⊢; exact fun q u => marked_as h (k q u)
theorem jobs {J : ℕ → List Job} (h : ∀ j < 99, Follows (later j) M) (s : ∀ x ∈ J 2, ∀ j n, x.1.stored (later j n) = x.1.stored n) (e : ∀ j, J (j + 2) = (J 2).map (Job.as (later j)))
    (a : (J 0).all (·.cuts M) = true) (b : (J 1).all (·.cuts M) = true) (c : (J 2).all (·.cuts M) = true) : ∀ i ≤ 64, ∀ x ∈ J i, x.cuts M
  | 0, _ => List.all_eq_true.1 a | 1, _ => List.all_eq_true.1 b
  | j + 2, _ => e j ▸ List.forall_mem_map.2 fun x m => cuts_as (h j (by omega)) (s x m j) (List.all_eq_true.1 c x m)

/-! Parts -/
section
variable {P : Menu.Parts} {has : ℕ → Bool} {j : ℕ}
theorem spot_later (n) : P.spot (later j n) = P.spot n := rfl
theorem split_later (n) : P.split (later j n) = P.split n := rfl
theorem nil_as {any v t} : ∀ a : Ex, P.nil any v t (a.as (later j)) = P.nil any v t a
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, Parts.nil, nil_as a, nil_as b]
  | .sum _ a => by simp only [Ex.as, Parts.nil, nil_as a]
theorem along_mono {f f' : Var → Bool} (h : ∀ v, f v → f' v) : ∀ k l, P.along f k l → P.along f' k l ∧ ∃ v, f v := fun k l => by
  fun_induction P.along f k l with
  | case1 v l => exact fun c => ⟨decide_eq_true ((of_decide_eq_true c).imp_left (h v)), v, (of_decide_eq_true c).1⟩
  | case2 k x l ih => exact fun c => have c := of_decide_eq_true c; ⟨decide_eq_true ⟨c.1, (ih c.2).1⟩, (ih c.2).2⟩
  | case3 => nofun
theorem fit_as (h : ∀ l, has l → has (moved j l)) {i} : ∀ a : Ex, P.fit has i a → P.fit has (moved j i) (a.as (later j)) ∧
    (P.layer a = 0 ∧ P.layer (a.as (later j)) = 0 ∨ P.layer a = i ∧ P.layer (a.as (later j)) = moved j i)
  | .num _, c | .tie .., c => ⟨c, .inl ⟨rfl, rfl⟩⟩
  | .add a b, c | .mul a b, c => by
    have x := fit_as h a (of_decide_eq_true c).1; have y := fit_as h b (of_decide_eq_true c).2
    exact ⟨decide_eq_true ⟨x.1, y.1⟩, by simp only [Ex.as, Parts.layer]; omega⟩
  | .sum v a, c => by have x := fit_as h a (of_decide_eq_true c).1; exact ⟨decide_eq_true ⟨x.1, by simpa only [nil_as] using (of_decide_eq_true c).2⟩, x.2⟩
  | .leaf n ixs, c => by
    simp only [Ex.as, Parts.fit, Parts.layer, spot_later, split_later] at c ⊢
    by_cases s : P.split n
    · have k : (later j n).layer = moved j n.layer := if_neg (by rw [(of_decide_eq_true s).1]; nofun)
      simp only [s, if_true, true_or, decide_eq_true_eq, k] at c ⊢; obtain ⟨⟨rfl, x⟩, y⟩ := c; exact ⟨⟨⟨rfl, h _ x⟩, y⟩, .inr ⟨rfl, rfl⟩⟩
    simp only [s, if_false, false_or, Bool.false_eq_true] at c ⊢
    cases o : P.spot n; · simpa [o] using c
    have k : (later j n).layer = moved j n.layer := if_neg fun d => by simp [Parts.spot, d] at o
    rename_i q; simp only [o, Option.elim, Option.any_some, decide_eq_true_eq, k] at c ⊢
    by_cases t : q.2 = 255 <;> simp only [t, if_true, if_false] at c ⊢; swap; · simpa using c
    obtain ⟨x, _, y⟩ := along_mono (f' := fun v => decide (v = P.flat ∧ moved j n.layer = moved j i)) (fun v u => decide_eq_true ((of_decide_eq_true u).imp_right (congrArg _))) _ _ c
    exact ⟨x, .inr ⟨(of_decide_eq_true y).2, congrArg _ (of_decide_eq_true y).2⟩⟩
theorem claims_as (R : Rules) : (R.as g).claims = R.claims.map fun q => (q.1.as g, q.2) := by
  simp [Rules.claims, Rules.as, List.map_flatMap, List.flatMap_map, Function.comp_def, Ex.as, Cell.plane]
theorem whole_as (R : Rules) : P.whole (R.as (later j)) = P.whole R := by simp only [Parts.whole, Rules.as, List.forall_mem_append, List.forall_mem_map, split_later]
theorem takes_as (h : ∀ l, has l → has (moved j l)) {R : Rules} (c : P.takes has R) : P.takes has (R.as (later j)) := by
  simp only [Parts.takes, whole_as, claims_as, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, free_as, nil_as] at c ⊢
  refine ⟨c.1, fun q m => (c.2 q m).imp_left fun c => ?_⟩
  obtain ⟨x, ⟨y, z⟩ | ⟨-, z⟩⟩ := fit_as h _ c; exacts [by rw [z]; rwa [y] at x, z ▸ x]
def taken (P : Menu.Parts) (has : ℕ → Bool) (c : Stated) : Bool := let free := c.1.free; P.fit has (P.layer c.1) c.1 ∧ ∀ q ∈ P.less, q.1 ∈ free → P.nil true q.1 q.2.top c.1 ∧ ∀ r ∈ c.2, r.1 ≤ 0 ∧ 0 ≤ r.2
theorem takes_of {R : Rules} (a : P.whole R = true) (b : R.claims.all (taken P has) = true) : P.takes has R := decide_eq_true ⟨a, b⟩
theorem ex_free : ∀ a : Ex, (P.ex (a.as (later j))).free = (P.ex a).free
  | .num _ | .tie .. => rfl
  | .leaf n _ => by cases h : P.split n <;> simp only [Ex.as, Parts.ex, split_later, h] <;> rfl
  | .add a b | .mul a b => by simp only [Ex.as, Parts.ex, Ex.free, ex_free a, ex_free b]
  | .sum _ a => by simp only [Ex.as, Parts.ex]; split <;> simp only [Ex.free, ex_free a]
abbrev Slice := (Rules × Rules) × (Ex × Ex) × List Tab
def Slice.of (F : Family) (B : Batch) (i : ℕ) : Slice := ((F.rules B i, F.promised B i), (F.nowEx B i, F.laterEx B i), F.tabs B i)
def Slice.as (g : Nm → Nm) (x : Slice) : Slice := ((x.1.1.as g, x.1.2.as g), (x.2.1.1.as g, x.2.1.2.as g), x.2.2.map (·.as g))
def shut (P : Menu.Parts) (h : ℕ → Bool) (a : Ex) : Bool := P.fit h 0 a ∧ (a.free ++ (P.ex a).free).all P.plain
def tabOk (P : Menu.Parts) (h : ℕ → Bool) (i : ℕ) (t : Tab) : Bool := (P.whole t.own ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧ ∀ a ∈ t.own.claims.map (·.1) ++ (List.range t.width).map t.cell.plane, P.fit h i a
structure Slice.Ok (P : Menu.Parts) (h : ℕ → Bool) (i : ℕ) (x : Slice) : Prop where
  (a : P.takes h x.1.1 = true) (b : (P.takes h x.1.2 && (shut P h x.2.1.1 && shut P h x.2.1.2)) = true) (c : x.2.2.all (tabOk P h i) = true)
theorem Slice.Ok.as (h : ∀ l, has l → has (moved j l)) {x : Slice} (c : x.Ok P has 2) : (x.as (later j)).Ok P has (j + 2) := by
  have s {a} (c : shut P has a) : shut P has (a.as (later j)) := decide_eq_true ((of_decide_eq_true c).imp (fun c => (fit_as h _ c).1) fun c => by rwa [free_as, ex_free])
  obtain ⟨a, b, c⟩ := c; simp only [Bool.and_eq_true] at b
  refine ⟨takes_as h a, by simp only [Bool.and_eq_true]; exact ⟨takes_as h b.1, s b.2.1, s b.2.2⟩, List.all_eq_true.2 (List.forall_mem_map.2 fun t m => ?_)⟩
  have c := List.all_eq_true.1 c t m
  simp only [tabOk, Tab.as, whole_as, claims_as, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons] at c ⊢
  exact ⟨c.1, fun q m => (fit_as h _ (c.2.1 q m)).1, fun q m => (fit_as h _ (c.2.2 q m)).1⟩
theorem takes_all {l : List Rules} (h : ∀ R ∈ l, P.takes has R) : P.takes has (.all l) := by
  simp only [Parts.takes, Parts.whole, decide_eq_true_eq] at h ⊢
  simp only [Rules.claims, Rules.all, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap] at h ⊢
  exact ⟨⟨fun R m => (h R m).1.1, fun R m => (h R m).1.2⟩, fun R m => (h R m).2.1, fun R m => (h R m).2.2.1, fun R m => (h R m).2.2.2⟩
theorem rules_all (l : List Rules) : P.rules (.all l) = .all (l.map P.rules) := by simp [Parts.rules, Rules.all, List.map_flatMap, List.flatMap_map]
end
theorem reads_all {k D} {l : List Rules} (h : ∀ R ∈ l, R.reads k D) : (Rules.all l).reads k D := by
  simp only [Rules.reads, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff] at h ⊢
  exact ⟨fun R m => (h R m).1, fun R m => (h R m).2.1, fun R m => (h R m).2.2⟩
theorem only_all {p} {l : List Rules} (h : ∀ R ∈ l, R.only p) : (Rules.all l).only p := by
  simp only [Rules.only, Rules.all, Bool.and_eq_true, List.all_eq_true (l := l.flatMap _), List.forall_mem_flatMap] at h ⊢
  exact ⟨⟨fun R m => List.all_eq_true.1 (h R m).1.1, fun R m => List.all_eq_true.1 (h R m).1.2⟩, fun R m => List.all_eq_true.1 (h R m).2⟩
theorem three {p : ℕ → Prop} (a : p 0) (b : p 1) (c : ∀ j, p (j + 2)) : ∀ i, p i | 0 => a | 1 => b | j + 2 => c j
theorem layered {p : Rules → Prop} {R n} {f : ℕ → Rules} (a : p R) (b : ∀ i < n, p (f i)) : ∀ x ∈ R :: (List.range n).map f, p x := List.forall_mem_cons.2 ⟨a, List.forall_mem_map.2 fun i m => b i (List.mem_range.1 m)⟩
section
variable [Depth] {P : Menu.Parts} {F : Family} {B : Batch}
theorem deep : layers ≤ 64 := by unfold layers; split <;> omega
def level (P : Menu.Parts) (F : Family) : Bool := (List.range layers).all fun i => has P F (i + 1) == has P F 1
theorem has_moved (c : level P F) {j} (le : j + 2 ≤ layers) (l) (h : has P F l) : has P F (moved j l) := by
  have k i (m : i < layers) : has P F (i + 1) = has P F 1 := by simpa using List.all_eq_true.1 c i (List.mem_range.2 m)
  have := (of_decide_eq_true h).1; have := deep; rw [moved_eq]; split; swap; · exact h
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  exacts [by rwa [add_comm, k j (by omega)], by rwa [add_comm, k (j + 1) le, ← k 1 (by omega)]]
attribute [local instance] Depth.reach
def opening (K : Menu.Parts) (F : Family) (B : Batch) : Bool := (K.ok ∧ (∀ k ∈ wide.name.key :: "model/capped" :: numbers.map ("model/" ++ ·.1) ++ ("family" :: F.whole :: F.parts.flatMap fun q => q.1 :: q.2).map F.key, kept K .weight k) ∧
    (∀ k ∈ ["stream", "stream/x", "stream/features", "embedded"], kept K .cell k) ∧ (∀ q ∈ F.fixed, K.spot ⟨.weight, 0, q.1⟩ = none ∧ ¬K.split ⟨.weight, 0, q.1⟩) ∧
    (∀ q ∈ F.data B ++ F.onceData, q.1.kind = .data) ∧ ∀ q ∈ Menu.tileData B ++ B.layout (fun _ _ _ => false), q.1.kind = .data ∧ q.1.key ∉ K.data) ∧
  ((Menu.closed K F F.squares ∧ ∀ n ∈ F.squares.names, n.kind = .weight) ∧ ∀ x ∈ F.ownHead, Menu.closed K F (x B)) ∧ level K F ∧
  ∀ i ≤ layers, (∀ m ∈ F.masks i, maskOk K m) ∧ ∀ q ∈ F.needs i, maskOk K q.2 ∧ kept K .weight (F.key q.1)
theorem parted_of (once : P.takes (has P F) F.once) (c : opening P F B) (e : ∀ j, Slice.of F B (j + 2) = (Slice.of F B 2).as (later j))
    (x : (Slice.of F B 0).Ok P (has P F) 0) (y : (Slice.of F B 1).Ok P (has P F) 1) (z : (Slice.of F B 2).Ok P (has P F) 2) : parted P F B := by
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true c
  have k : ∀ i, i ≤ layers → (Slice.of F B i).Ok P (has P F) i := three (fun _ => x) (fun _ => y) fun j m => e j ▸ z.as (has_moved c m)
  refine decide_eq_true ⟨a, ⟨once, b⟩, fun i m => ?_⟩
  obtain ⟨u, v, w⟩ := k i m; simp only [Bool.and_eq_true] at v
  exact ⟨d i m, ⟨u, v.1⟩, v.2, fun t m => of_decide_eq_true (List.all_eq_true.1 w t m)⟩
omit [Depth] in
def spotted (K : Menu.Parts) (F : Family) : List (String × ℕ × ℕ) := (((F.rules ⟨8, 1, 32, false⟩ 1 ++ F.once).claims.map (·.1)).foldr leavesOf []).filterMap fun (n, ixs) =>
  if n.kind ≠ .cell then none else ixs.zipIdx.findSome? fun | (.on [v], k) => if v = K.flat ∨ K.short v ≠ v then some (n.key, k, (K.short v).top) else none | _ => none
end

/-! Sizes -/
theorem size_as {M M' : Marked} (h : ∀ n q, M n = some q → M' (g n) = some q) : ∀ (a : Ex) {x}, K.size M a = some x → (masksAs g K).size M' (a.as g) = some x
  | .num _, _, c | .tie .., _, c => c
  | .add a b, _, c | .mul a b, _, c => by
    simp only [Ex.as, Masks.size, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c ⊢; obtain ⟨_, x, _, y, z⟩ := c; exact ⟨_, size_as h a x, _, size_as h b y, z⟩
  | .sum _ a, _, c => by simp only [Ex.as, Masks.size, known_as, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at c ⊢; obtain ⟨x, _, y, z⟩ := c; exact ⟨x, _, size_as h a y, z⟩
  | .leaf .., _, c => by
    have : (masksAs g K).inside = K.inside := funext₂ fun x v => by unfold Masks.inside; simp only [find_as, known_as, Option.map_eq_none_iff]
    simp only [Ex.as, Masks.size, this, Option.bind_eq_some_iff] at c ⊢; obtain ⟨_, x, y⟩ := c; exact ⟨_, h _ _ x, y⟩
abbrev Task := Masks × Bool × List Room
def Task.tame (M : Bool → Marked) (x : Task) : Bool := x.2.2.all (x.1.tame (M x.2.1))
def Task.as (g : Nm → Nm) (x : Task) : Task := (masksAs g x.1, x.2.1, x.2.2.map fun q => { q with a := q.a.as g })
def bare (l : List Ex) : List Room := l.map (⟨"", [], 0, ·⟩)
theorem bare_small {M l} (h : (bare l).all (K.tame M)) : l.all (K.small M) := by simp only [bare, List.all_eq_true, List.forall_mem_map] at h ⊢; exact fun a m => (of_decide_eq_true (h a m)).2.2
theorem tasks {M : ℕ → Bool → Marked} {J : ℕ → List Task} (h : ∀ j b n q, M 2 b n = some q → M (j + 2) b (later j n) = some q) (e : ∀ j, J (j + 2) = (J 2).map (Task.as (later j)))
    (a : (J 0).all (·.tame (M 0)) = true) (b : (J 1).all (·.tame (M 1)) = true) (c : (J 2).all (·.tame (M 2)) = true) : ∀ i, (J i).all (·.tame (M i)) := three a b fun j => by
  rw [e j]; simp only [Task.tame, Task.as, Masks.tame, Masks.small, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq] at c ⊢
  exact fun x m q k => (c x m q k).imp_right (.imp_right (.imp fun _ => .imp_left (size_as (h j _) _)))
end Consts.Class
