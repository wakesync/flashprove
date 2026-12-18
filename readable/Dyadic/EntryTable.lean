-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of entries with their entry constraints. -/
import Dyadic.SiteForms
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Bfloat Bfloat Bf16 List
variable [Setting] {α β : Type} {t : Grid.V} {y : Site.V} {θ : Tabs F} {η : Place} {s : Sites.V} {r r' : Relation.V} {n n' : ℕ}
    {l : Log}
local instance nothingBooked : Booked := ⟨fun _ _ _ => False, fun _ _ _ => False⟩
/-- m returns a, and its events are those with P. -/
def Logs (m : XV α) (a : α) (P : Event → Prop) : Prop :=
  ∀ s r n, Gives (m s r) n fun z n' => z.1 = (a, s) ∧ ∃ l, Steps r n l z.2 n' ∧ ∀ v, v ∈ l ↔ P v
theorem Logs.after {m : XV α} {a P} {b : β} (h : Logs m a P) : Logs (m >>= fun _ => pure b) b P :=
  fun s r n => gives_next (h s r n) fun _ _ _ q => .pure ⟨by rw [q.1], q.2⟩
theorem Logs.forIn {k : α → PUnit → XV (ForInStep PUnit)} {xs : List α} {P : α → Event → Prop} (h : ∀ x ∈ xs, Logs (k x ⟨⟩)
    (.yield ⟨⟩) (P x)) :
    Logs (forIn xs ⟨⟩ k) ⟨⟩ (∃ x ∈ xs, P x ·) := by
  induction xs with
  | nil => exact fun _ _ _ => .pure ⟨rfl, [], .nil le_rfl, by simp⟩
  | cons x xs ih =>
    rw [forIn_cons]; refine fun s r n => gives_next (h x (.head _) s r n) ?_
    rintro ⟨_, _⟩ _ _ ⟨rfl, l, a, b⟩
    exact (ih (fun x m => h x (.tail _ m)) _ _ _).mono fun _ _ _ ⟨e, _, c, d⟩ => ⟨e, _, a.append c, by simp [b, d]⟩
theorem Logs.change {φ} {v : Event} (h : ∀ r n r' n', changed r t φ r' → v.Step r n r' n') : Logs (StateT.lift (Grid.change.V t
    φ)) ⟨⟩ (· = v) :=
  fun _ _ _ => Gives.require.bind fun _ _ le p => .pure ⟨rfl, [v], .cons le (h _ _ _ _ ⟨by simpa using p, rfl⟩) (.nil le_rfl), by
      simp⟩
theorem Logs.zeroProducts {ps} : Logs (StateT.lift (Grid.zeroProducts.V t ps)) ⟨⟩ (· = .entry t ps) := fun s r n => by
  unfold Grid.zeroProducts.V; extract_lets form
  have one (a n) : Gives (form a r) n fun f _ => f.2 = r ∧ FormOf t a f.1 := by
    unfold form FormOf; rcases Tensor.form?.V (Grid.form.V t 0 0 + a) with _ | ⟨u, f⟩
    exacts [.fail, Gives.require.bind fun _ _ _ p => .pure ⟨rfl, ⟨u, rfl⟩, by simpa using p⟩]
  clear_value form
  refine Gives.bind (Q := fun f _ => f.2 = r ∧ Forall₂ (fun p q => FormOf t p.1 q.1 ∧ FormOf t p.2 q.2) ps f.1)
    (m := (mapM _ ps : RV EntryRule) r) ?_ ?_
  · induction ps generalizing n with
    | nil => exact .pure ⟨rfl, .nil⟩
    | cons p ps ih =>
      rw [mapM_cons]; refine (one _ _).bind ?_; rintro ⟨_, _⟩ _ _ ⟨rfl, a⟩; refine (one _ _).bind ?_; rintro ⟨_, _⟩ _ _ ⟨rfl, b⟩
      exact (ih _).bind fun _ _ _ q => .pure ⟨q.1, .cons ⟨a, b⟩ q.2⟩
  · rintro ⟨_, _⟩ _ le ⟨rfl, h⟩
    exact (change (v := .entry t ps) (fun _ _ _ _ c => ⟨_, h, c⟩) s _ _).mono fun _ _ _ ⟨e, l, a, b⟩ => ⟨e, l, a.earlier le, b⟩
theorem gives_made {m : V α} {k : α → XV β} {P R} (h : Makes m P) (g : ∀ y n', n ≤ n' → P y → Gives (k y s r) n' R) :
    Gives ((StateT.lift (StateT.lift m) >>= k : XV β) s r) n R := (h n).bind g
def Bfloat.Site.V.products (y : Site.V) (r : Never) : List (Tensor.V × Tensor.V) := r.map fun q => (Site.form.V y q.1,
    Site.form.V y q.2)
omit [Setting] in
theorem mem_swap {a : Array α} {i j x} : x ∈ a.swapIfInBounds i j ↔ x ∈ a := by
  unfold Array.swapIfInBounds; split_ifs; exacts [(Array.swap_perm ..).mem_iff, .rfl, .rfl]
variable [M : Bfloat] {name : String} {entries : List Entry} {j1 along j2 slots lanes block : Axes} {hashed : Bool} {fill : ℕ}
/-- The table and its sites. -/
structure Entered (entries : List Entry) (j1 along j2 slots lanes block : Axes) (hashed : Bool) (t : Grid.V) (ys : List Site.V)
    : Prop where
  (fields : Fields t [("planes", (entries.map (·.width)).sum)] hashed) (plain : t.table.rules = [] ∧ t.table.coded = [])
  axes : t.card = Model.card ∧ t.j1 = j1 ∧ t.along = along ∧ t.j2 = j2 ∧ t.slots = slots ∧ t.lanes = lanes
  sites : Forall₂ (fun q y => y.Laid ∧ y.table = t ∧ (y.entry, y.first) = q ∧ y.block = block ∧ y.mask = none)
    (entries.zip (starts (entries.map (·.width)))) ys
theorem steps_entryTable (k g) (p : Bare (j1 ++ along ++ j2 ++ slots ++ lanes)) (m : entries ⊆ allEntries) :
    Gives (entryTable.V name entries j1 along j2 slots lanes block hashed fill s r) n fun z n' => ∃ t l,
      (Entered entries j1 along j2 slots lanes block hashed t z.1.1 ∧ t.table.name = name) ∧
      z.1.2 = { s with unchecked := s.unchecked ++ if hashed then [t] else [] } ∧
      Steps r n (.table t k g :: l) z.2 n' ∧ ∀ v, v ∈ l ↔ ∃ y ∈ z.1.1, ∃ q ∈ y.entry.rules, v = .entry t (y.products q) := by
  refine gives_lift (gives_table p) ?_
  rintro ⟨t, _⟩ n₁ le ⟨i, u, f, e, a⟩; dsimp only at i u f e a ⊢; subst e
  refine gives_made (makes_sitesOn ⟨f.good.axes, f.good.masks⟩ (by simp [f.width]) m) fun ys n₂ le' h => ?_
  refine gives_next (Logs.forIn (fun y _ => (Logs.forIn fun q _ => Logs.zeroProducts.after).after) s _ n₂) ?_
  rintro ⟨_, _⟩ n₃ _ ⟨rfl, l, b, c⟩
  have := And.intro (Steps.cons (v := .table t k g) le ⟨i, ⟨f.good, u.1⟩, by rw [f.hashed]⟩ (b.earlier le')) fun v => (c v).trans
    (exists_congr fun y => and_congr_right fun _ => exists_congr fun q => and_congr_left' (b := q ∈ y.entry.rules) (by
        split <;> simp [mem_swap]))
  cases hashed <;> exact .pure ⟨t, l, ⟨⟨f, u.imp_right And.left, a, h⟩, u.2.2⟩, by simp, this⟩
omit M
theorem Bfloat.Site.V.products_good (h : y.Laid) (q) : ∀ p ∈ y.products q, p.1.Good ∧ p.2.Good :=
  forall_mem_map.2 fun _ _ => have {f} := (has_formAt ⟨h.table.1, h.table.2.1⟩ (θ := 0) (first := y.first) (f := f)).1; ⟨this,
      this⟩
theorem Bfloat.Site.V.products_val (h : y.Laid) (i : InRange η) (q) :
    ((y.products q).map fun p => p.1.val θ η * p.2.val θ η).sum = ruleAt (y.ruled q) y.table.table.width (y.table.at θ η) := by
  have (f : Spec.Lin) : (Site.form.V y f).val θ η = (formOf y.table.table.width y.first f).at y.table.table.width (y.table.at θ
      η) := by
    rw [Form.at, add_comm]; refine ((has_formAt ⟨h.table.1, h.table.2.1⟩).2 η i).trans (congrArg₂ _ rfl (Finset.sum_congr rfl
        fun p m => ?_))
    rw [formOf, coef_form, if_pos (Finset.mem_range.1 m), coefOf_cast, Rat.num_intCast]
  simp [products, ruleAt, Function.comp_def, this]
abbrev Grid.V.ruled (t : Grid.V) (rules : List EntryRule) : Ruled.V := ⟨{ t with table.rules := rules }, [], [], []⟩
theorem Steps.entered (h : Steps r n l r' n') (G : t.Good) (all : ∀ v ∈ l, v.Good ∧ ∃ ps, v = .entry t ps) {ys R} (e : r.tables
    = ys ++ [t.ruled R])
    (old : ∀ u ∈ ys, u.id ≠ t.table.id) : ∃ R', r' = { r with tables := ys ++ [t.ruled R'] } ∧ ∀ x : Both, ∀ η, InRange η →
      ((∀ ρ ∈ R', Vanishes (ruleAt ρ t.table.width (t.at x.θ η))) ↔ (∀ ρ ∈ R, Vanishes (ruleAt ρ t.table.width (t.at x.θ η))) ∧
          ∀ v ∈ l, v.At x η) := by
  induction h generalizing R with
  | nil => exact ⟨R, by rw [← e], by simp⟩
  | cons _ p _ ih =>
    obtain ⟨g, ps, rfl⟩ := all _ (.head _); obtain ⟨ρ, f, -, rfl⟩ := p
    obtain ⟨R', rfl, k⟩ := ih (fun v m => all v (.tail _ m)) (R := (R ++ [ρ]).sortBy (·.length ≤ ·.length)) (by
      simp only [e, map_append, map_cons, if_true, map_nil]; rw [map_congr_left fun u m => if_neg (old u m), map_id']; rfl)
    refine ⟨R', rfl, fun x η i => (k x η i).trans ?_⟩
    have : ruleAt ρ t.table.width (t.at x.θ η) = (ps.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum := by
      replace g := g.2; clear * - f g G i; induction f with
      | nil => rfl
      | cons a _ ih =>
        exact congrArg₂ _ (congrArg₂ _ (formOf_at a.1 G (g _ (.head _)).1 i) (formOf_at a.2 G (g _ (.head _)).2
          i)) (ih fun p m => g p (.tail _ m))
    simp [mem_sortBy, or_imp, forall_and, and_assoc, this, Event.At]
omit [Setting] in
theorem starts_cover (φ : α → ℕ) {l : List α} {n k} (a : n ≤ k) (b : k < n + (l.map φ).sum) :
    ∃ q ∈ l.zip (starts (l.map φ) n), q.2 ≤ k ∧ k < q.2 + φ q.1 := by
  induction l generalizing n with
  | nil => simp at b; omega
  | cons x l ih =>
    rw [show starts ((x :: l).map φ) n = n :: starts (l.map φ) (n + φ x) by cases l <;> simp [starts]]
    by_cases c : k < n + φ x; · exact ⟨_, .head _, a, c⟩
    exact (ih (not_lt.1 c) (by simpa [add_assoc] using b)).imp fun _ => .imp_left (.tail _)
omit [Setting] in
theorem forall₂_left {R : α → β → Prop} {l m} (h : Forall₂ R l m) : (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h <;> simp_all
include M
theorem Entered.site {ys} (h : Entered entries j1 along j2 slots lanes block hashed t ys) (m : y ∈ ys) : y.Laid ∧ y.table = t ∧
    y.entry ∈ entries :=
  let ⟨_, a, b⟩ := (forall₂_left h.sites).2 y m; ⟨b.1, b.2.1, (of_mem_zip (b.2.2.1 ▸ a :)).1⟩
/-- **Outside the log.** -/
theorem gives_entryNamed (N : NumberedTables r n) (p : Bare (j1 ++ along ++ j2 ++ slots ++ lanes)) (m : entries ⊆ allEntries) :
    Gives (entryTable.V name entries j1 along j2 slots lanes block hashed fill s r) n fun z n' => ∃ t R, t.table.name = name ∧
      Entered entries j1 along j2 slots lanes block hashed t z.1.1 ∧ (n ≤ t.table.id ∧ t.table.id < n') ∧
      z.1.2 = { s with unchecked := s.unchecked ++ if hashed then [t] else [] } ∧
      z.2 = { r with tables := r.tables ++ [t.ruled R], unhashed := r.unhashed ++ if hashed then [t] else [] } ∧
      ∀ θ honest η, InRange η → ((t.ruled R).At θ honest η ↔ t.Whole θ η ∧ ∀ y ∈ z.1.1, y.entry.Laid (y.bits θ η)) := by
  refine (steps_entryTable ⟨.cell, 0, ""⟩ [] p m).mono ?_
  rintro ⟨⟨ys, _⟩, _⟩ _ _ ⟨t, l, ⟨E, named⟩, u, _ | ⟨_, ⟨i, -, rfl⟩, a⟩, b⟩
  obtain ⟨R, rfl, k⟩ := a.entered E.fields.good (R := []) (ys := r.tables) (fun v m => by
    obtain ⟨y, c, q, -, rfl⟩ := (b v).1 m; exact ⟨⟨E.fields.good, Site.V.products_good (E.site c).1 q⟩, _, rfl⟩) (by
        rw [← E.plain.1])
    fun u m => ((N.2 u m).trans_le i.1).ne
  refine ⟨t, R, named, E, ⟨i.1, i.2.trans_le a.le⟩, u, by rw [E.fields.hashed], fun θ honest η o => ?_⟩
  have L (w : t.Whole θ η) y (c : y ∈ ys) := Site.V.laid_iff (E.site c).1 (m (E.site c).2.2) (θ := θ) (η := η) ((E.site c).2.1
      ▸ w)
  replace k := k ⟨θ, 0, honest, ⊤⟩ η o
  refine ⟨fun h => have w : t.Whole θ η := whole_of_bits h.bits; ⟨w, fun y c => (L w y c).2 ⟨fun j lt => ?_, fun q d => ?_⟩⟩,
    fun ⟨w, h⟩ => ⟨fun j lt => ?_, k.2 ⟨nofun, fun v m => ?_⟩, nofun⟩⟩
  · obtain ⟨e, rfl, -⟩ := E.site c; exact h.bits _ (by have := e.table.2.2; show _ < y.table.table.width; omega)
  · exact Site.V.products_val (E.site c).1 o q ▸ (k.1 h.entries).2 _ ((b _).2 ⟨y, c, q, d, rfl⟩)
  · obtain ⟨q, c, d, e⟩ := starts_cover (·.width) j.zero_le (l := entries) (by simpa [E.fields.width] using lt)
    obtain ⟨y, c', -, rfl, rfl, -⟩ := (forall₂_left E.sites).1 q c; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le d
    exact ((L w y c').1 (h y c')).1 j (by simpa using e)
  · obtain ⟨y, c, q, d, rfl⟩ := (b v).1 m
    exact (congrArg Vanishes (Site.V.products_val (E.site c).1 o q)).mpr (((L w y c).1 (h y c)).2 q d)
theorem gives_entryTable (N : NumberedTables r n) (p : Bare (j1 ++ along ++ j2 ++ slots ++ lanes)) (m : entries ⊆ allEntries) :
    Gives (entryTable.V name entries j1 along j2 slots lanes block hashed fill s r) n fun z n' => ∃ t R,
      Entered entries j1 along j2 slots lanes block hashed t z.1.1 ∧ (n ≤ t.table.id ∧ t.table.id < n') ∧
      z.1.2 = { s with unchecked := s.unchecked ++ if hashed then [t] else [] } ∧
      z.2 = { r with tables := r.tables ++ [t.ruled R], unhashed := r.unhashed ++ if hashed then [t] else [] } ∧
      ∀ θ honest η, InRange η → ((t.ruled R).At θ honest η ↔ t.Whole θ η ∧ ∀ y ∈ z.1.1, y.entry.Laid (y.bits θ η)) :=
  (gives_entryNamed N p m).mono fun _ _ _ ⟨t, R, _, h⟩ => ⟨t, R, h⟩
end Readable.Direct.Dy
