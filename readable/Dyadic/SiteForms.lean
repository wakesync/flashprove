-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of a site are forms of its planes. -/
import Dyadic.Outside
import Dyadic.Entry
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Bfloat Bfloat Bf16
/-- The form of the text. -/
def formOf (w first : ℕ) (f : Spec.Lin) : Form :=
  ⟨((List.range w).map fun p => (p, ((f.ks.filter (first + ·.1 = p)).map fun q => (q.2 : ℚ)).sum)).filter (·.2 ≠ 0), f.c⟩
def coefOf (first : ℕ) (f : Spec.Lin) (p : ℕ) : ℤ := ((f.ks.filter (first + ·.1 = p)).map (·.2)).sum
theorem coefOf_cast {first p} {f : Spec.Lin} : ((f.ks.filter (first + ·.1 = p)).map fun q => (q.2 : ℚ)).sum = coefOf first f
    p := by
  simp [coefOf, Function.comp_def]
theorem sum_coefOf {R} [CommRing R] {w first} {f : Spec.Lin} (h : ∀ q ∈ f.ks, first + q.1 < w) {x : ℕ → R} {b : ℕ → ℤ}
    (e : ∀ k, first + k < w → x (first + k) = b k) : f.c + ∑ p ∈ range w, (coefOf first f p : R) * x p = f.val b := by
  obtain ⟨c, l⟩ := f; simp only [Lin.val, coefOf, Int.cast_add, add_right_inj]
  induction l with
  | nil => simp
  | cons q l ih =>
    have := h q (.head _)
    rw [List.map_cons, List.sum_cons, Int.cast_add, ← ih fun q m => h q (.tail _ m), Int.cast_mul, ← e _ this,
      ← (if_pos (mem_range.2 this) : _ = (q.2 : R) * x (first + q.1)), ← sum_ite_eq _ _ fun p => (q.2 : R) * x p,
          ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by by_cases c : first + q.1 = p <;> simp [c, add_mul]
theorem formOf_val {R} [CommRing R] {w first} {f : Spec.Lin} (h : ∀ q ∈ f.ks, first + q.1 < w) {x : ℕ → R} {b : ℕ → ℤ}
    (e : ∀ k, first + k < w → x (first + k) = b k) : (formOf w first f).at w x = f.val b := by
  rw [← sum_coefOf h e, Form.at, add_comm]
  exact congrArg₂ _ rfl (sum_congr rfl fun p m => by rw [formOf, coef_form, if_pos (mem_range.1 m), coefOf_cast, Rat.num_intCast])
theorem ruleOf_val {R} [CommRing R] {w n first} {r : Never} (s : r.small n) (le : first + n ≤ w) {x : ℕ → R} {b : ℕ → ℤ}
    (e : ∀ k, first + k < w → x (first + k) = b k) : ruleAt (r.map (.map (formOf w first) (formOf w first))) w x = r.val b := by
  rw [ruleAt, Never.val, Int.cast_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  have := (of_decide_eq_true s).1 q m
  simp only [Function.comp, Prod.map, Int.cast_mul]
  rw [formOf_val (fun y u => by have := this.1 y u; omega) e, formOf_val (fun y u => by have := this.2 y u; omega) e]
theorem makes_mapM {α β} {k : α → V β} {l : List α} {S : α → β → Prop} (h : ∀ y ∈ l, Makes (k y) (S y)) : Makes (l.mapM k)
    (List.Forall₂ S l) := by
  induction l with
  | nil => exact .pure .nil
  | cons y l ih =>
    rw [List.mapM_cons]; exact (h y (by simp)).bind fun _ p => (ih fun y m => h y (by simp [m])).bind fun _ q =>
      .pure (.cons p q)

variable [Setting] {t : Grid.V} {y : Site.V} {a b : Tensor.V} {id first : ℕ} {f g : (ℕ → ℤ) → ℚ} {θ : Tabs F} {η : Place}
theorem form?_formAt {f} : (Tensor.form?.V (Bfloat.formAt.V t first f)).get!.2 = formOf t.table.width first f := by
  rw [Bfloat.formAt.V, form?_form]; rfl
/-- All factors read only this table. -/
def Solely (id : ℕ) (a : Tensor.V) : Prop :=
  ∀ s ∈ a.terms, ∀ q ∈ s.factors, (∀ i ∈ q.1.reads, i = id) ∧ ∀ u φ, q.1.kind = .form u φ → u.table.id = id
namespace Solely
theorem reads (h : Solely id a) : ∀ i ∈ Tensor.reads.V a, i = id := fun i m => let ⟨s, u, q, v, w⟩ := mem_reads.1 m; (h s u q
    v).1 i w
theorem form {coef c} : Solely t.table.id (Grid.form.V t coef c) := by simp +contextual [Solely, Grid.form.V]
theorem number {c} : Solely id (Tensor.number.V c) := by unfold Solely Tensor.number.V; split <;> simp
theorem of_form {φ coef c} (h : Solely id a) (k : Tensor.form?.V a = some (t, φ)) : Solely id (Grid.form.V t coef c) := by
  obtain ⟨x, e, rfl⟩ := form?_some k; exact (h _ (.head _) _ (.head _)).2 _ _ e ▸ form
theorem atom {x : Atom.V} {s} (h : Solely id a) (r : x.reads = Tensor.reads.V a) (k : x.kind = .named s) : Solely id x := by
  simpa [Solely, r, k] using h.reads
theorem add (h : Solely id a) (k : Solely id b) : Solely id (a + b) := by
  obtain ⟨_, _, -, -, e⟩ | ⟨_, _, _, ⟨x, -⟩ | ⟨x, -⟩, e⟩ | ⟨_, -, e⟩ | ⟨_, _, _, _, x, -, -, -, e⟩ | e := add_cases a b <;> rw [e]
  exacts [number, h.of_form x, k.of_form x, List.forall_mem_append.2 ⟨k, h⟩, h.of_form x, List.forall_mem_append.2 ⟨h, k⟩]
theorem mul (h : Solely id a) (k : Solely id b) : Solely id (a * b) := by
  have u {x} (h : Solely id x) : Solely id (united a b x) := by unfold united; split; exacts [h.atom rfl rfl, h]
  obtain ⟨_, _, _, ⟨x, -⟩ | ⟨x, -⟩, e⟩ | e := mul_cases a b <;> rw [e]
  exacts [h.of_form x, k.of_form x, List.forall_mem_flatMap.2 fun s m => List.forall_mem_map.2 fun s' m' =>
    List.forall_mem_append.2 ⟨u h s m, List.forall_mem_map.2 (u k s' m')⟩]
end Solely
def planesAt (t : Grid.V) (first : ℕ) (θ : Tabs F) (η : Place) (k : ℕ) : ℤ := ⌊(t.at θ η (first + k)).rat⌋
theorem Grid.V.Whole.planes (h : t.Whole θ η) (k) (lt : first + k < t.table.width) : t.at θ η (first + k) = planesAt t first θ
    η k := by
  obtain ⟨z, e⟩ := h _ lt; rw [planesAt, e, map_intCast, Int.floor_intCast]
theorem whole_of_bits (h : ∀ k < t.table.width, Bit (t.at θ η k)) : t.Whole θ η := fun k lt =>
  (h k lt).elim (⟨0, by simpa using ·⟩) (⟨1, by simpa using ·⟩)
/-- The tensor has these values of the planes from first on. -/
def OnPlanes (t : Grid.V) (first : ℕ) (a : Tensor.V) (f : (ℕ → ℤ) → ℚ) : Prop :=
  a.Good ∧ Solely t.table.id a ∧ a.axes ⊆ Grid.axes.V t ∧ ∀ θ η, InRange η → t.Whole θ η → a.rat θ η = f (planesAt t first θ η)
theorem rat_add (h : a.Good) (k : b.Good) (r : InRange η) : (a + b).rat θ η = a.rat θ η + b.rat θ η :=
  (congrArg _ (((Has.self h).add (.self k)).2 η r)).trans (map_add ..)
theorem rat_sub (h : a.Good) (k : b.Good) (r : InRange η) : (a - b).rat θ η = a.rat θ η - b.rat θ η :=
  (congrArg _ (((Has.self h).sub (.self k)).2 η r)).trans (map_sub ..)
theorem rat_mul (h : a.Good) (k : b.Good) (r : InRange η) : (a * b).rat θ η = a.rat θ η * b.rat θ η :=
  (congrArg _ (((Has.self h).mul (.self k)).2 η r)).trans (map_mul ..)
theorem has_two {z : ℤ} : Has (two.V z) θ fun _ => (2 ^ z : ℚ) := .number (by simp)
theorem rat_two {z : ℤ} (r : InRange η) : (two.V z).rat θ η = 2 ^ z := (congrArg _ (has_two.2 η r)).trans (Dya.rat_cast (by simp))
theorem makes_stored {name A} (p : Bare A) : Makes (stored.V name a A) fun x => (x.axes = A ∧ Proper A) ∧
    (x.reads = Tensor.reads.V a ∧ x.kind = .named true ∧ ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) ∧ ∀ θ f, Has a θ f → Has x θ f :=
        fun _ =>
  .bind .require fun _ _ _ h => gives_numbered.mono fun y _ _ ⟨id, lt, k, e⟩ => by
    rw [axes_named p] at k; have P : Proper A := ⟨k.1, p, k.2.1⟩
    simp only [p.unmasked.bare, within, decide_eq_true_eq, List.all_eq_true, List.mem_filter, and_imp] at h
    exact e ▸ ⟨⟨axes_named p, P⟩, ⟨rfl, rfl, h.1⟩, fun θ f g => has_named g P h.1 (fun _ => rfl) nofun⟩
namespace OnPlanes
theorem reads (h : OnPlanes y.table y.first a f) : y.Reads a f := ⟨h.1, h.2.1.reads, h.2.2⟩
theorem congr (h : OnPlanes t first a f) (e : ∀ b, f b = g b) : OnPlanes t first a g := funext e ▸ h
theorem two {z : ℤ} : OnPlanes t first (two.V z) fun _ => 2 ^ z := ⟨(has_two (θ := 0)).1, .number, List.nil_subset _, fun _ _ r
    _ => rat_two r⟩
theorem zero : OnPlanes t first 0 fun _ => 0 :=
  ⟨(Has.ofNat (θ := 0)).1, .number, List.nil_subset _, fun _ η r _ => (congrArg _ (Has.ofNat.2 η r)).trans (by simp)⟩
theorem add (h : OnPlanes t first a f) (k : OnPlanes t first b g) : OnPlanes t first (a + b) fun b => f b + g b :=
  ⟨((Has.self (θ := 0) h.1).add (.self k.1)).1, h.2.1.add k.2.1, fun _ m => (mem_add.1 m).elim (h.2.2.1 ·) (k.2.2.1 ·),
    fun θ η r w => by rw [rat_add h.1 k.1 r, h.2.2.2 θ η r w, k.2.2.2 θ η r w]⟩
theorem mul (h : OnPlanes t first a f) (k : OnPlanes t first b g) : OnPlanes t first (a * b) fun b => f b * g b :=
  ⟨((Has.self (θ := 0) h.1).mul (.self k.1)).1, h.2.1.mul k.2.1, fun _ m => (mem_mul.1 m).elim (h.2.2.1 ·) (k.2.2.1 ·),
    fun θ η r w => by rw [rat_mul h.1 k.1 r, h.2.2.2 θ η r w, k.2.2.2 θ η r w]⟩
theorem stored {name} (p : Bare (Grid.axes.V t)) (h : OnPlanes t first a f) :
    Makes (stored.V name a (Grid.axes.V t)) fun x => OnPlanes t first x f ∧ x.axes = Grid.axes.V t :=
  (makes_stored p).mono fun _ ⟨u, v, w⟩ => ⟨⟨(w 0 _ (.self h.1)).1, h.2.1.atom v.1 v.2.1, fun _ m => u.1 ▸ m,
    fun θ η r k => (congrArg _ ((w θ _ (.self h.1)).2 η r)).trans (h.2.2.2 θ η r k)⟩, u.1⟩
end OnPlanes
variable (p : Proper (Grid.axes.V t) ∧ ∀ m ∈ t.masks, m = [])
include p
theorem has_formAt {f : Spec.Lin} : Has (Bfloat.formAt.V t first f) θ fun η => f.c + ∑ k ∈ range t.table.width, coefOf first f k *
    t.at θ η k := by
  simp only [Bfloat.formAt.V, coefOf_cast]; exact (has_form p.1 p.2 (by simp)).congr fun _ _ => by simp
theorem onPlanes_formAt {f : Spec.Lin} (w : ∀ q ∈ f.ks, first + q.1 < t.table.width) : OnPlanes t first (Bfloat.formAt.V t first f)
    (f.val ·) :=
  ⟨(has_formAt p (θ := 0)).1, .form, fun _ => id, fun θ η r k => by
    rw [Tensor.V.rat, (has_formAt p).2 η r]; dsimp only; rw [sum_coefOf w k.planes, map_intCast]⟩
omit p [Setting] in
theorem starts_le {α} (φ : α → ℕ) {l : List α} (n) : ∀ q ∈ l.zip (starts (l.map φ) n), q.2 + φ q.1 ≤ n + (l.map φ).sum := by
  induction l generalizing n with
  | nil => nofun
  | cons a l ih =>
    rw [show starts ((a :: l).map φ) n = n :: starts (l.map φ) (n + φ a) by cases l <;> simp [starts]]
    exact List.forall_mem_cons.2 ⟨by simp, fun q m => by have := ih _ q m; simp; omega⟩
omit p [Setting] in
theorem cell_facts (E : Entry) (b) : (E.cell.rate.ks = [] → E.cell.rate.val b = 1) ∧ (E.cell.line.ks = [] → E.cell.line.val b =
    0) ∧
    (E.cell.edge.ks = [] → E.cell.edge.val b = 0) ∧ (E.shape = .square → E.cell.E1.val b = 1 ∧ E.cell.valuePoint = 42) := by
  have (f : Spec.Lin) (c) (e : f.ks = [] → f.c = c) (h : f.ks = []) : f.val b = c := by simp [Lin.val, h, e h]
  refine ⟨this _ _ ?_, this _ _ ?_, this _ _ ?_, fun e => by rw [Entry.cell, e]; exact ⟨Lin.val_one, rfl⟩⟩ <;>
    unfold Entry.cell <;> cases E.shape <;> decide +kernel
theorem makes_sitesOn {entries : List Entry} {block} (w : (entries.map (·.width)).sum ≤ t.table.width) (m : entries ⊆
    allEntries) :
    Makes (sitesOn.V t entries block) (List.Forall₂ (fun q y => y.Laid ∧ y.table = t ∧ (y.entry, y.first) = q ∧ y.block = block
        ∧ y.mask = none)
      (entries.zip (starts (entries.map (·.width))))) := by
  refine makes_mapM fun ⟨E, first⟩ q => ?_
  have le : first + E.width ≤ t.table.width := by have := starts_le _ _ _ q; simp only at this; omega
  have form (f : Spec.Lin) (h : f ∈ E.forms := by simp [Entry.forms]) := onPlanes_formAt p (first := first) (f := f) fun y u => by
    have := (all_fine E (m (List.of_mem_zip q).1)).2.1 f h y u; omega
  have c := cell_facts E
  extract_lets named part
  have N {role a f} (h : OnPlanes t first a f) : Makes (named role a) _ := h.stored p.1.2.1
  have P {role unit} (f : Spec.Lin) (h : f ∈ E.forms := by simp [Entry.forms]) : Makes (part role f unit) (OnPlanes t first ·
      fun b => f.val b * 2 ^ unit) :=
    (N ((form f h).mul .two)).bind fun _ k => .pure k.1
  clear_value named part
  refine (P _).bind fun E2 h2 => (P _).bind fun size hs => ?_
  extract_lets -underBinder j1
  suffices ∀ e, OnPlanes t first e E.scale → Makes (j1 e) _ by
    split
    · exact this _ ((h2.mul .two).congr fun b => by simp [Entry.scale, ((c b).2.2.2 ‹_›).1, mul_comm])
    · exact (P _).bind fun _ h1 => (N (h1.mul h2)).bind fun _ k => this _ (k.1.congr fun b => by
          simp [Entry.scale, div_eq_mul_inv])
  intro e he; unfold j1; extract_lets -underBinder j2
  suffices ∀ e, OnPlanes t first e (fun b => E.cell.size.val b * E.cell.rate.val b) → Makes (j2 e) _ by
    split
    · exact this _ (hs.congr fun b => by simp [(c b).1 ‹_›])
    · exact (P _).bind fun _ h1 => (N (hs.mul h1)).bind fun _ k => this _ (k.1.congr fun b => by simp)
  intro man hm; unfold j2; extract_lets -underBinder j3
  suffices ∀ e, OnPlanes t first e (fun b => if E.shape = .whole then E.cell.size.val b else (E.part b 0 "value").2) → Makes
      (j3 e) _ by
    split; · exact this _ ((form _).congr fun b => (if_pos ‹_›).symm)
    split <;> rename_i u v <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at v
    · exact this _ ((he.mul hm).congr fun b => ((if_neg u).trans (if_neg v)).symm)
    · exact (P _).bind fun _ h1 => (N (hs.mul hs)).bind fun _ k => this _ (((h1.mul k.1).mul .two).congr fun b =>
        .trans (by simp [Entry.squared, ((c b).2.2.2 v).2, div_eq_mul_inv]) ((if_neg u).trans (if_pos v)).symm)
  intro val hv; unfold j3; extract_lets -underBinder j4
  suffices ∀ e, OnPlanes t first e (fun b => E.cell.line.val b / 2 ^ E.cell.lineUnit) → Makes (j4 e) _ by
    split
    · exact this _ (OnPlanes.zero.congr fun b => by simp [(c b).2.1 ‹_›])
    · exact (P _).bind fun _ h1 => this _ ((h1.mul .two).congr fun b => by simp [div_eq_mul_inv])
  intro line hl; unfold j4; extract_lets -underBinder j5
  suffices ∀ e, OnPlanes t first e (fun b => E.scale b * E.cell.edge.val b * 2 ^ E.cell.edgeUnit) → Makes (j5 e) _ by
    split
    · exact this _ (OnPlanes.zero.congr fun b => by simp [(c b).2.2.1 ‹_›])
    · exact (P _).bind fun _ h1 => this _ (((he.mul h1).mul .two).congr fun b => by simp)
  exact fun edge hd => (N hv).bind fun _ v => (P _).bind fun _ d => (N (form _)).bind fun _ u => (N (form _)).bind fun _ z =>
    (P _).bind fun _ b1 => (P _).bind fun _ b2 => (N (b1.mul b2)).bind fun _ B => .pure ⟨⟨⟨p.1, p.2, le⟩, v.1.reads, u.1.reads,
        z.1.reads,
      (hl.add hd).reads, (d.congr fun b => by simp).reads, (B.1.congr fun b => by simp [mul_comm]).reads,
      by simp [Site.V.outputs, v.2, u.2, z.2]⟩, rfl, rfl, rfl, rfl⟩
omit p
theorem makes_summing {S} (h : y.Laid) (m : y.entry ∈ allEntries) : Makes (Site.summing.V y S) fun z =>
    ∃ psi, z = { y with S, psi } ∧ (S.Good → ∀ mask, (∀ a ∈ mask, a.Good) → Site.V.Good { z with mask }) :=
  (makes_stored h.table.1.2.1).bind fun d ⟨_, u, v⟩ => (makes_stored h.table.1.2.1).bind fun ψ ⟨w, _, z⟩ => .pure ⟨_, rfl,
      fun G mask k => by
    have D θ := v θ _ ((Has.self G).sub (.self h.boundary.1))
    have P θ := z θ _ ((((D θ).mul (.self h.B.1)).sub (.self h.D.1)).sub has_two)
    refine ⟨⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, m, ⟨G, fun a i => u.2.2 a (mem_sub.2 (.inl i))⟩, k, (P 0).1, w.1, fun θ η
        r o => ?_⟩
    have a := h.boundary.2.2.2 θ η r o; have b := h.B.2.2.2 θ η r o; have c := h.D.2.2.2 θ η r o
    refine (congrArg _ ((P θ).2 η r)).trans ?_
    simp only [Tensor.V.rat] at a b c ⊢
    rw [map_sub, map_sub, map_mul, map_sub, a, b, c, Dya.rat_cast (.two_zpow _)]; exact congrArg₂ _ rfl (by norm_num)⟩
/-- The entry constraints, as the table holds them. -/
abbrev Bfloat.Site.V.ruled (y : Site.V) (r : Never) : EntryRule := r.map (.map (formOf y.table.table.width y.first) (formOf
    y.table.table.width y.first))
theorem Bfloat.Site.V.laid_iff (h : y.Laid) (m : y.entry ∈ allEntries) (w : y.table.Whole θ η) : y.entry.Laid (y.bits θ η) ↔
    (∀ k < y.entry.width, Bit (y.table.at θ η (y.first + k))) ∧
    ∀ r ∈ y.entry.rules, Vanishes (ruleAt (y.ruled r) y.table.table.width (y.table.at θ η)) := by
  have le := h.table.2.2
  have e : ∀ k, _ → _ = (y.bits θ η k : F) := w.planes
  generalize y.bits θ η = b at e
  refine (and_congr_right fun b => forall₂_congr fun r i => ?_).trans (and_congr_left' (forall₂_congr fun k lt => ?_))
  · rw [ruleOf_val (rules_small m r i) le e, cast_zero]
    exact ⟨fun z => z ▸ dvd_zero _, Never.zero b (rules_small m r i)⟩
  · rw [e k (by omega)]; exact (or_congr Int.cast_eq_zero Int.cast_eq_one).symm
theorem liesIn_iff {t : Ruled.V} : Site.liesIn.V y t ↔ let u := t.toGrid.table
    Grid.frame.V y.table = Grid.frame.V t.toGrid ∧ y.hashed = u.hashed ∧ (∀ r ∈ y.entry.rules, y.ruled r ∈ u.rules) ∧
    (u.coded = [] ∨ u.hashed ∧ y.entry.width = u.width ∧ u.coded = y.entry.hashed.map (formOf y.table.table.width y.first)) ∧
        u.align = 4 := by
  simp [Site.liesIn.V, Site.form.V, form?_formAt]
theorem Bfloat.Site.V.laid_of {t : Ruled.V} {honest} (h : y.Good) (k : Site.liesIn.V y t) (a : t.At θ honest η) :
    y.entry.Laid (y.bits θ η) := by
  obtain ⟨f, -, r, -⟩ := liesIn_iff.1 k; obtain ⟨e, w, -⟩ := at_frame (θ := θ) (η := η) f
  have b := a.bits; have c := a.entries; rw [← e, ← w] at b c; have := h.table.2.2
  exact (laid_iff h.toLaid h.entry (whole_of_bits b)).2 ⟨fun k lt => b _ (by omega), fun _ i => c _ (r _ i)⟩
end Readable.Direct.Dy
