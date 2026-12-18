-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of sites and of words are those of KL.Bf16. -/
import Dyadic.Declares
import Dyadic.EntryTable
import Dyadic.Spot
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Bfloat Bfloat
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.sized.V Tensor.V.val Grid.V.run
variable [Setting] {D : Dict} {g : List Axes} {t : Grid.V} {y : Site.V} {s : Bf16.Site}
theorem Sits.form {x c first f} (h : Sits x D t c) (w : ∀ q ∈ f.ks, first + q.1 < t.table.width) : Is x D (Bfloat.formAt.V t first f)
    ((f.ex c first).val x.W) :=
  .of (has_formAt ⟨h.1.axes, h.1.masks⟩) fun η e m => by rw [Lin.val_ex]; exact sum_coefOf w fun k lt => h.2 η e m _ lt
/-- The site of the text is s, on the axes A. -/
structure Sited (D : Dict) (g : List Axes) (A : Axes) (hashed : Bool) (s : Bf16.Site) (y : Site.V) : Prop where
  (laid : y.Laid) (good : y.table.Good) (same : y.entry = s.entry ∧ y.first = s.first ∧ y.table.table.width = s.width ∧
      y.hashed = hashed)
  (valid : D.Valid) (spells : Spells D s.table.ixs g) (covers : Covers g (Grid.axes.V y.table)) (axes : (Grid.axes.V
      y.table).Perm A)
  entry : s.entry ∈ Bf16.entries
/-- The exact rules of a site with the sum z, and what an honest prover keeps. -/
def Summed (hashed : Bool) (s : Bf16.Site) (z : Spec.Dy) (x : Both) : Prop := Spec.Both.Hold ⟨{}, (s.rules z).exact⟩ x.W ∧
  (x.honest → ∀ e, Ok e → s.entry.Firm hashed (s.bits x.W e) (z.val x.W e))
/-- The log has the site, with its sum. -/
def Both.Lodges (x : Both) (y : Site.V) : Prop := ∃ S psi mask, x.lodged { y with S, psi, mask }
theorem rules_iff {z W} : (s.rules z).Hold W ↔ s.laid.Hold W ∧ Spec.Both.Hold ⟨{}, (s.rules z).exact⟩ W :=
  ⟨fun h => ⟨(h · · |>.1), fun e o => ⟨⟨nofun, nofun, nofun⟩, (h e o).2⟩⟩, fun h e o => ⟨h.1 e o, (h.2 e o).2⟩⟩
theorem Equals.dy {x a η e} {z : Spec.Dy} (h : Equals x D a (z.val x.W)) (m : Match D η e) : a.rat x.θ η = z.val x.W e := h.2 η
    e m
theorem Alters.cons' {s u l} {v : Event} (h : v.Alters s u) (k : Alters u l u) : Alters s (v :: l) u := .cons h k
theorem Sited.alike {A hashed x η e} (h : Sited D g A hashed s y) (k : Spread x s.table.table g y.table) (m : Match D η e) :
    y.table.Whole x.θ η ∧ Bf16.Alike (s.bits x.W e) (y.bits x.θ η) 0 s.entry.width := by
  have u := (k.sits h.good h.spells).2 η e m; have := h.laid.table.2.2; rw [h.same.1] at this
  exact ⟨fun k lt => ⟨_, u k lt⟩, fun k _ lt => by
      rw [Site.V.bits, u _ (by omega), map_intCast, Int.floor_intCast, h.same.2.1]; rfl⟩
theorem Sited.form {A hashed x f} (h : Sited D g A hashed s y) (k : Spread x s.table.table g y.table) (m : f ∈ s.entry.forms) :
    Is x D (Site.form.V y f) ((s.form f).val x.W) := by
  have := h.laid.table.2.2; rw [h.same.1] at this; rw [Bf16.Site.form, ← h.same.2.1]
  exact (k.sits h.good h.spells).form fun q u => by have := (Bf16.all_fine _ (List.mem_append_left _ h.entry)).2.1 f m q u; omega
omit [Setting] in
theorem diff_tail {A B : Axes} (h : B <:+ A) : (A.diff B ++ B).Perm A :=
  List.perm_append_comm.trans (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 h.sublist.subperm))
variable [Booked] [M : Bfloat] {H : Known} {name : String} {hashed : Bool} {A features rows : Axes}
/-- The sites lie end to end on the cell c. -/
theorem Yields.siteTable' (ss : List Bf16.Site) (c : Spec.Cell) {j1 fill slots} (V : D.Valid) (p : Spells D c.ixs g)
    (laid : Covers g (Model.card :: j1 ++ rows ++ features)) (b : Bare (j1 ++ rows ++ features)) (ne : ss ≠ [])
    (h : ss.map (·.first) = starts (ss.map (·.entry.width)) ∧ (hashed → ss.length = 1) ∧
      ∀ s ∈ ss, s.table = c ∧ s.width = (ss.map (·.entry.width)).sum ∧ s.entry ∈ Bf16.entries) :
    Yields (fun _ => True) (siteTable.V name (ss.map (·.entry)) features hashed j1 rows fill slots)
      (fun ys => List.Forall₂ (Sited D g (Model.card :: j1 ++ rows ++ features) hashed) ss ys ∧ ∀ y ∈ ys, y.table.table.name = name)
      [c.table] (fun x => ∀ s ∈ ss, s.laid.Hold x.W)
      fun ys x => ∀ y ∈ ys, Spread x c.table g y.table := by
  unfold siteTable.V; extract_lets last; intro s r n cs _
  have tail : last 32 <:+ features := by
    unfold last; cases e : List.find? _ _; exacts [List.nil_suffix, by simpa using List.mem_of_find?_eq_some e]
  generalize last 32 = L, _ - _ - slots = k, _ :: last 128 = block at tail; rw [List.splitAt_eq]
  have perm : (j1 ++ rows ++ (features.diff L).take k ++ (features.diff L).drop k ++ L).Perm (j1 ++ rows ++ features) := by
    rw [List.append_assoc _ _ (List.drop ..), List.take_append_drop, List.append_assoc]; exact (diff_tail tail).append_left _
  have all : ss.map (·.entry) ⊆ Bf16.allEntries := List.forall_mem_map.2 fun s m => List.mem_append_left _ (h.2.2 s m).2.2
  refine gives_next (steps_entryTable c.table g (fun a m => b a (perm.subset m)) all) ?_
  rintro ⟨⟨ys, _⟩, _⟩ _ _ ⟨t, l, ⟨E, N⟩, rfl, a, u⟩
  refine gives_next (Logs.forIn (P := fun (y : Site.V) v => hashed ∧ v = .coded y.table (y.entry.hashed.map fun f =>
    (Tensor.form?.V (Site.form.V y f)).get!.2)) (fun y _ => ?_) _ _ _) ?_
  · split
    · simp only [*, true_and]; exact (Logs.change (v := .coded ..) fun _ _ _ _ => id).after
    · exact fun _ _ _ => .pure ⟨rfl, [], .nil le_rfl, by simp [*]⟩
  rintro ⟨_, _⟩ _ _ ⟨rfl, l', a', u'⟩
  have G := E.fields.good
  have axes : (Grid.axes.V t).Perm (Model.card :: j1 ++ rows ++ features) := by
      simpa [Grid.axes.V, Grid.place.V, E.axes] using perm
  have cover : Covers g (Grid.axes.V t) := ⟨laid.1, fun _ m => axes.symm.subset (laid.2.1 m), fun a m => laid.2.2 a
      (axes.subset m)⟩
  have wide : t.table.width = (ss.map (·.entry.width)).sum := by simp [E.fields.width, Function.comp_def]
  have S : List.Forall₂ (fun s y => Sited D g (Model.card :: j1 ++ rows ++ features) hashed s y ∧ y.table = t) ss ys := by
    have := E.sites; rw [List.map_map, Function.comp_def, ← h.1, List.zip_map', List.forall₂_map_left_iff] at this
    refine ((List.forall₂_and_left ..).2 ⟨h.2.2, this⟩).imp ?_
    rintro s y ⟨⟨rfl, w, m⟩, L, rfl, e, -⟩
    exact ⟨⟨L, G, ⟨congrArg (·.1) e, congrArg (·.2) e, wide.trans w.symm, E.fields.hashed⟩, V, p, cover, axes, m⟩, rfl⟩
  have q {P : Event → Prop} (i : ∀ ps, P (.entry t ps)) (j : ∀ t f, P (.coded t f)) : ∀ v ∈ l ++ l', P v :=
      List.forall_mem_append.2
    ⟨fun v m => let ⟨_, _, _, _, e⟩ := (u v).1 m; e ▸ i _, fun v m => let ⟨_, _, _, e⟩ := (u' v).1 m; e ▸ j ..⟩
  refine .pure ⟨.table t c.table g :: (l ++ l'), ⟨a.append a', .cons' ⟨rfl, rfl, rfl, rfl⟩ (.same (q (fun _ => ⟨rfl, rfl, rfl,
      rfl⟩)
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)), cs⟩, ⟨S.imp fun _ _ => And.left, fun y m => (E.site m).2.1 ▸ N⟩,
      List.forall_mem_cons.2 ⟨trivial, q (fun _ => trivial)
        fun _ _ => trivial⟩,
    .mono (.table V p G cover rfl (.enters (r := fun c => ss.flatMap fun s => s.entry.rules.map (·.ex c s.first)) ⟨fun v m =>
        ?_, fun _ v m => ?_,
      fun x D' c η e k m => ?_⟩ V (fun _ k => k.2.2) (names := []) (R := fun _ => True) ?_) fun _ => trivial) (fun _ => id)
          .rfl (fun x _ => ?_) fun _ => id⟩
  · obtain ⟨_, _, _, _, e⟩ := (u v).1 m; exact .inl ⟨_, e⟩
  · obtain ⟨_, c, _, _, rfl⟩ := (u v).1 m; exact ⟨G, Site.V.products_good (E.site c).1 _⟩
  · have val {s y} (i : Sited D g (Model.card :: j1 ++ rows ++ features) hashed s y ∧ y.table = t) ρ (j : ρ ∈ s.entry.rules) :
        (Event.entry t (y.products ρ)).At x η ↔ Spec.prime ∣ (ρ.ex c s.first).val x.W e := by
      obtain ⟨i, rfl⟩ := i
      rw [Event.At, Site.V.products_val i.laid m.range, Never.val_ex, ← i.same.2.1, ruleOf_val (Bf16.rules_small
          (List.mem_append_left _ i.entry) ρ j)
        (i.same.1 ▸ i.laid.table.2.2) fun k' lt => k.2 η e m _ lt, cast_zero]
    simp only [List.forall_mem_flatMap, List.forall_mem_map]
    refine ⟨fun w s i ρ j => ?_, fun w v i => ?_⟩
    · obtain ⟨y, o, z⟩ := (forall₂_left S).1 s i; exact (val z ρ j).1 (w _ ((u _).2 ⟨y, o, ρ, z.1.same.1 ▸ j, rfl⟩))
    · obtain ⟨y, o, ρ, j, rfl⟩ := (u v).1 i; obtain ⟨s, i, z⟩ := (forall₂_left S).2 y o
      exact (val z ρ (z.1.same.1 ▸ j)).2 (w s i ρ (z.1.same.1 ▸ j))
  · replace u' v m := ((u' v).1 m).imp fun _ z => z.2.2
    clear a' q; induction l' with
    | nil => exact .nil fun x k y m => (E.site m).2.1 ▸ k.2.1
    | cons v l' ih =>
      obtain ⟨_, rfl⟩ := u' v (.head _)
      exact (ih fun v m => u' v (.tail _ m)).skip ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ => trivial⟩⟩
  · have (s) (m : s ∈ ss) : s.laid.Hold x.W ↔ x.Bits (c, t.table.width) ∧ ∀ ρ ∈ s.entry.rules, x.Zero (ρ.ex c s.first) := by
      simp [x.hold_iff, Bf16.Site.laid, h.2.2 s m, wide, and_comm]
    obtain ⟨s, m⟩ := List.exists_mem_of_ne_nil _ ne
    simp only [List.forall_mem_flatMap, List.forall_mem_map, and_true]
    exact ⟨fun w s m => (this s m).2 ⟨w.1, w.2 s m⟩, fun w => ⟨((this s m).1 (w s m)).1, fun s m => ((this s m).1 (w s m)).2⟩⟩
theorem Yields.siteTable (ss : List Bf16.Site) (c : Spec.Cell) {j1 fill slots} (V : D.Valid) (p : Spells D c.ixs g)
    (laid : Covers g (Model.card :: j1 ++ rows ++ features)) (b : Bare (j1 ++ rows ++ features)) (ne : ss ≠ [])
    (h : ss.map (·.first) = starts (ss.map (·.entry.width)) ∧ (hashed → ss.length = 1) ∧
      ∀ s ∈ ss, s.table = c ∧ s.width = (ss.map (·.entry.width)).sum ∧ s.entry ∈ Bf16.entries) :
    Yields (fun _ => True) (siteTable.V name (ss.map (·.entry)) features hashed j1 rows fill slots)
      (List.Forall₂ (Sited D g (Model.card :: j1 ++ rows ++ features) hashed) ss) [c.table] (fun x => ∀ s ∈ ss, s.laid.Hold x.W)
      fun ys x => ∀ y ∈ ys, Spread x c.table g y.table :=
  Declares.mono (siteTable' ss c V p laid b ne h) fun _ _ => .imp_left And.left
omit M in
/-- Values on the axes A get names. -/
theorem Yields.longs {ι β} {u : XV β} {C names R post} (is : List ι) (φ : ι → Tabs F → Place → ℚ) (n : ι → Nm) (k : ι → ℕ)
    (laid : Covers g A)
    (P : Proper A) (long : ∀ i, (n i).kind = .long) (only : ∀ i ∈ is, ∀ θ η ξ, (∀ v ∈ A, η v = ξ v) → φ i θ η = φ i θ ξ)
    (grid : ∀ x, H x → ∀ i ∈ is, ∀ η, InRange η → Bf16.Grid (k i) (φ i x.θ η))
    (h : Yields (fun x => H x ∧ ∀ i ∈ is, Long x (n i) g (k i) (φ i)) u C names R post) :
    Yields H u C (is.map n ++ names) (fun x => (∀ i ∈ is, Long x (n i) g (k i) (φ i)) ∧ R x) post := by
  induction is generalizing H with
  | nil => simpa using h
  | cons i is ih =>
    have := ih (H := fun x => H x ∧ Long x (n i) g (k i) (φ i)) (fun i m => only i (.tail _ m)) (fun x a i m => grid x a.1 i
        (.tail _ m))
      (by simpa [and_assoc] using h)
    exact Declares.note (.long (φ i) (n i) g (k i) A) (fun _ _ _ => ⟨⟨⟨P, only i (.head _)⟩, rfl⟩, rfl, rfl, rfl, rfl⟩) <|
        Declares.mono this fun _ _ q =>
      ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, (Tells.cons (v := .long ..) (by
          first | exact laid | exact ⟨laid, long i⟩) (fun _ _ => trivial)
        (fun _ _ _ => and_iff_left fun _ _ => trivial) (fun _ a _ b => ⟨a, b⟩) q.2.2 fun x a => grid x a i (.head _)).mono
            (fun _ => id) .rfl
        (by simp [and_assoc, Event.Kept]) fun _ => id⟩
omit M [Setting] [Booked] in
theorem firm_congr {E : Bf16.Entry} {b b' S} (m : E ∈ Bf16.allEntries) (a : Bf16.Alike b b' 0 E.width) : E.Firm hashed b' S ↔
    E.Firm hashed b S := by
  have v := Bf16.Entry.values_congr m a
  rw [Bf16.Entry.Firm, v.2.1, v.2.2.1]
  exact and_congr_right' (and_congr_right' (imp_congr_right fun _ => ⟨(·.congr m fun k u w => (a k u w).symm), (·.congr m a)⟩))
omit M in
theorem Yields.equals' (h : Sited D g A hashed s y) {S mask} (z : Spec.Dy) (point : z.point ≤ s.entry.point) (w : Option Spec.Dy)
    (decay : w.isSome → s.entry.shape = .decay) (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W) ∧
      Option.Rel (fun a (u : Spec.Dy) => Equals x D a (u.val x.W)) mask w) :
    Yields H (Site.equals.V y S mask) (fun _ => True) (s.roles.map s.name)
      (fun x => Summed hashed s z x ∧ ∀ u ∈ w, x.Nil (s.part "masked" - u)) fun _ x =>
      (("value" ∈ s.roles → Titled x (s.name "value") g s.entry.cell.valuePoint y.value) ∧
      ("highest" ∈ s.roles → Titled x (s.name "highest") g 0 y.highest)) ∧ x.Lodges y := by
  have m : s.entry ∈ Bf16.allEntries := List.mem_append_left _ h.entry
  refine .made (makes_summing h.laid (h.same.1 ▸ m)) ?_
  rintro _ ⟨ψ, rfl, G⟩
  replace G x (a : H x) := G (k x a).2.1.1 mask (by
      obtain _ | _ := (k x a).2.2; exacts [by rintro _ ⟨⟩; exact ‹Equals ..›.1, nofun])
  let φ role θ η := (s.entry.part (y.bits θ η) (S.rat θ fun v => if v ∈ Grid.axes.V y.table then η v else 0) role).2
  have val x (a : H x) η e (i : Match D η e) role : φ role x.θ η = (s.entry.part (s.bits x.W e) (z.val x.W e) role).2 := by
    rw [← (k x a).2.1.dy i, ← s.entry.part_congr m (h.alike (k x a).1 i).2]
    refine congrArg (fun q => (s.entry.part _ (Dya.rat q) role).2) (val_congr fun v u => ite_eq_left_iff.2 fun c => ?_)
    have o := not_not.1 (mt ((G x a).S.2 v u) c); have := i.range v (by omega); omega
  have long x (a : H x) role : Long x (s.name role) g (s.entry.part 0 0 role).1 (φ role) ↔
      ∀ e, Ok e → (s.part role (s.entry.part 0 0 role).1).val x.W e = (s.entry.part (s.bits x.W e) (z.val x.W e) role).2 :=
    h.valid.forall_iff fun η e i => by rw [val x a η e i, Bf16.Site.part, Dy.val_leaf, h.spells η e i, eq_comm]
  have read x (a : H x) {b f} (u : y.Reads b f) role (o : ∀ b S, f b = (s.entry.part b S role).2) η (i : InRange η) : b.rat x.θ
      η = φ role x.θ η :=
    let ⟨e, j⟩ := h.valid.env i; (u.2.2.2 _ η i (h.alike (k x a).1 j).1).trans (o ..)
  refine .mono (.longs s.roles φ s.name (s.entry.part 0 0 · |>.1) h.covers h.good.axes (fun _ => rfl) (fun role _ θ η ξ e =>
      ?_) (fun x a role _ η i => ?_)
    (names := []) (R := fun x => (x.Sized (s.psi, 32) ∧ (∀ u ∈ w, x.Nil (s.part "masked" - u)) ∧
      (x.honest → ∀ e, Ok e → s.entry.Firm hashed (s.bits x.W e) (z.val x.W e))) ∧ True)
    fun _ _ _ c _ => .pure ⟨[.site _], ⟨.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl), .cons' ⟨rfl, rfl, rfl, rfl⟩ (.nil ⟨rfl, rfl,
        rfl, rfl⟩), c⟩, trivial,
      by simp [Event.Inside], .cons (v := .site _) trivial (fun x a => ⟨G x a.1, h.good, h.same.1 ▸ h.entry⟩) (fun x a _ =>
          (and_iff_right trivial).trans ?_) (fun _ a b _ => And.intro a b)
        (.nil fun x ⟨a, b⟩ => ⟨
          ⟨fun u => ⟨h.laid.value.1, fun η i => .trans ?_ (a.2 _ u η i)⟩, fun u => ⟨h.laid.highest.1, fun η i =>
            .trans ?_ (a.2 _ u η i)⟩⟩, _, _, _, b⟩)
        fun x a η i => ?_⟩) (by simp) fun x a => ?_
  · exact congrArg₂ (fun b q => (s.entry.part b (S.rat θ q) role).2) (funext fun k => by rw [Site.V.bits, at_congr e rfl]; rfl)
      (funext fun v => ite_congr rfl (e v) fun _ => rfl)
  · obtain ⟨e, j⟩ := h.valid.env i
    rw [val x a η e j, Bf16.Entry.part_point]; exact s.entry.part_grid (Bf16.all_fine _ m).1 (grid_of_point point ..) ..
  · refine (h.valid.forall_iff (Q := fun e => |s.psi.val x.W e| ≤ (32 : ℕ) ∧ (∀ u ∈ w, (s.part "masked" - u).val x.W e = 0) ∧
      (x.honest → s.entry.Firm hashed (s.bits x.W e) (z.val x.W e))) fun η e i => ?_).trans
      ⟨fun u => ⟨(u · · |>.1), fun q j e o => (u e o).2.1 q j, fun j e o => (u e o).2.2 j⟩, fun u e o => ⟨u.1 e o, (u.2.1 · · e
          o), (u.2.2 · e o)⟩⟩
    obtain ⟨W, al⟩ := h.alike (k x a.1).1 i; have total := (k x a.1).2.1.dy i
    refine and_congr ?_ (and_congr ?_ (imp_congr_right fun _ => ?_))
    · rw [(G x a.1).psi.2.2 _ η i.range W, show s.psi.val x.W e = _ - 1 / 2 from (long x a.1 "psi").1 (a.2 _ (by
          simp [Bf16.Site.roles])) e i.ok,
        ← (Bf16.Entry.values_congr m al).2.1, ← total, ← h.same.1]; rfl
    · obtain @⟨b, u, j⟩ | _ := (k x a.1).2.2; swap; · simp [Site.V.Masked]
      have := (long x a.1 "masked").1 (a.2 _ (by simp [Bf16.Site.roles, decay rfl])) e i.ok
      rw [← val x a.1 η e i, ← read x a.1 h.laid.masked _ (fun _ _ => h.same.1 ▸ rfl) η i.range] at this
      simp only [Site.V.Masked, Option.mem_def, Option.some.injEq, forall_eq', Dy.val_sub, sub_eq_zero, ← j.dy i]
      exact Dya.rat_inj.eq_iff.symm.trans (Eq.congr_left this.symm)
    · rw [← firm_congr m al, ← total, ← h.same.1, ← h.same.2.2.2]; rfl
  · exact read x a.1 h.laid.value _ (fun _ _ => h.same.1 ▸ if_neg fun c => by simp [Bf16.Site.roles, ← h.same.1, c] at u) η i
  · exact read x a.1 h.laid.highest _ (fun _ _ => h.same.1 ▸ rfl) η i
  · obtain ⟨e, j⟩ := h.valid.env i; show Bf16.Grid y.entry.point (S.rat x.θ η)
    rw [(k x a.1).2.1.dy j, h.same.1]; exact grid_of_point point ..
  · rw [Summed, x.exact_iff rfl, forall₂_congr fun role _ => long x a role, show (∀ r ∈ s.roles, ∀ e, Ok e → _) ↔ ∀ q ∈
        (s.rules z).exact.zero, x.Nil q from
      ⟨fun u q j e o => Bf16.Site.parts_iff.1 (u · · e o) q j, fun u q j e o => Bf16.Site.parts_iff.2 (u · · e o) q j⟩]
    simp only [x.hold_iff, show (s.rules z).exact.sized = [(s.psi, 32)] from rfl, List.forall_mem_singleton]; tauto
omit M in
theorem Yields.equals (h : Sited D g A hashed s y) {S mask} (z : Spec.Dy) (point : z.point ≤ s.entry.point) (w : Option Spec.Dy)
    (decay : w.isSome → s.entry.shape = .decay) (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W) ∧
      Option.Rel (fun a (u : Spec.Dy) => Equals x D a (u.val x.W)) mask w) :
    Yields H (Site.equals.V y S mask) (fun _ => True) (s.roles.map s.name)
      (fun x => Summed hashed s z x ∧ ∀ u ∈ w, x.Nil (s.part "masked" - u)) fun _ x =>
      ("value" ∈ s.roles → Titled x (s.name "value") g s.entry.cell.valuePoint y.value) ∧
      ("highest" ∈ s.roles → Titled x (s.name "highest") g 0 y.highest) :=
  Declares.mono (equals' h z point w decay k) fun _ _ => .imp_right (.imp_right (.imp_right fun u x m => (u x m).1))
/-- The table of words w. -/
structure Worded (D : Dict) (g : List Axes) (A : Axes) (w : Bf16.Words) (t : Grid.V) : Prop where
  (fields : Fields t [("on", 1)] true) (slots : t.slots = [wordAxis w.n]) (lanes : t.lanes = [bitLane])
  (axes : Grid.axes.V t = A ++ [wordAxis w.n, bitLane]) (covers : Covers g A) (spells : Spells D w.ixs g)
  valid : Dict.Valid ((Bf16.word w.n, [wordAxis w.n]) :: (Bf16.lane, [bitLane]) :: D)
abbrev Both.Words (x : Both) (g : List Axes) (w : Bf16.Words) (t : Grid.V) : Prop := Spread x w.cell.table (g ++ [[wordAxis
    w.n], [bitLane]]) t
variable {w : Bf16.Words} {first count : ℕ}
theorem Worded.cell (h : Worded D g A w t) : Spells ((Bf16.word w.n, [wordAxis w.n]) :: (Bf16.lane, [bitLane]) :: D) w.cell.ixs
    (g ++ [[wordAxis w.n], [bitLane]]) := (h.spells.mono (by intro; simp; tauto)).append (.one (by simp) (.one (by simp) .nil))
theorem Worded.proper (h : Worded D g A w t) : Proper A := have := h.axes ▸ h.fields.good.axes
  this.of_sub (List.nodup_append.1 this.1).1 (List.subset_append_left ..)
theorem Worded.on (h : Worded D g A w t) {x : Both} (k : x.Words g w t) :
    Is x ((Bf16.word w.n, [wordAxis w.n]) :: (Bf16.lane, [bitLane]) :: D) (Grid.field.V t "on") ((w.cell.plane 0).val x.W) := by
  rw [h.fields.field]; show Is _ _ (t.run 0 1) _; exact (Is.run (first := 0) (k := 1) (k.sits h.fields.good h.cell)
      h.fields.width.ge).congr fun _ _ _ => by simp [spell]
theorem Yields.wordTable (w : Bf16.Words) (n : w.n = roundUp count 4) (V : Dict.Valid ((Bf16.word w.n, [wordAxis w.n]) ::
    (Bf16.lane, [bitLane]) :: D))
    (p : Spells D w.ixs g) (laid : Covers g (Model.card :: rows ++ features)) (b : Bare (rows ++ features)) :
    Yields (fun _ => True) (wordTable.V name count features rows) (Worded D g (Model.card :: rows ++ features) w) [w.cell.table]
      (·.Bits (w.cell, 1)) fun t x => x.Words g w t := by
  unfold wordTable.V; rw [← n]
  refine .lift ((Does.table w.cell.table (g ++ [[wordAxis w.n], [bitLane]]) ?_).mono ?_)
  · simpa [Bare, or_imp, forall_and, Model.axis, bitLane] using b
  rintro t _ ⟨rfl, f, a⟩
  have h : Worded D g _ w t := ⟨f, a.2.2.2.2.1, a.2.2.2.2.2, by simp [Grid.axes.V, Grid.place.V, a, wordAxis], laid, p, V⟩
  have N := List.nodup_append.1 (h.axes ▸ f.good.axes.1)
  refine ⟨h, rfl, .mono (.table V h.cell f.good ?_ f.width (.nil fun _ k => k.2.1) fun _ => trivial) (fun _ => id) .rfl (fun _
      _ => and_iff_left trivial) fun _ => id⟩
  rw [h.axes, Covers, List.flatten_append]
  exact ⟨List.nodup_append.2 ⟨laid.1, N.2.1, fun a m => N.2.2 a (laid.2.1 m)⟩, List.append_subset.2 ⟨fun _ m =>
      List.mem_append_left _ (laid.2.1 m),
    List.subset_append_right ..⟩, fun a m s => List.mem_append.2 ((List.mem_append.1 m).imp_left (laid.2.2 a · s))⟩
omit M [Setting] [Booked] in
theorem powers_at {n step i} : (Bfloat.powers n step).getD i 0 = if i < n then 2 ^ (step * i) else 0 := by
  split <;> simp [Bfloat.powers, *]
omit M [Setting] [Booked] in
theorem powers_dyad {n step} : ∀ c ∈ Bfloat.powers n step, Dyad c := by simp [Bfloat.powers]
omit M in
theorem Declares.made {α β} {m : V α} {P} {j : α → XV β} {Q} (h : Makes m P) (k : ∀ y, P y → Declares (j y) Q) :
    Declares (StateT.lift (StateT.lift m) >>= j) Q := (lift ((Does.lift h).mono fun _ _ q => ⟨q, by simp [q.1]⟩)).bind fun y _
        q => q.1 ▸ k y q.2
theorem Declares.numberIn (h : Worded D g A w t) : Declares (numberIn.V t first count) fun a l => l = [] ∧ a.axes ⊆ A ∧ ∀ x :
    Both,
    Based [Bf16.wordData w.n first count, Bf16.powers 31] x.W → x.Words g w t → Equals x D a ((w.spell first count).val x.W) := by
  unfold numberIn.V; rw [h.slots, h.lanes]
  refine (placed Names.bare powers_dyad).bind ?_; rintro a _ ⟨rfl, a1, a2⟩
  refine (placed Names.bare powers_dyad).bind ?_; rintro b _ ⟨rfl, b1, b2⟩
  have f : _ = t.run 0 1 := h.fields.field "on"
  have G := (((f ▸ Has.run (θ := 0) (first := 0) (n := 1) h.fields.good h.fields.width.ge).mul ((a2 0).mul (b2 0))).summed
    (Names.nodup ([wordAxis w.n] ++ [bitLane])) Names.bare).1
  dsimp only; rw [G.sized]
  refine .made (makes_stored G.axes.2.1) fun y q => .pure ⟨rfl, fun v m => ?_, fun x d k => ?_⟩
  · have := (mem_summed Names.bare).1 (q.1.1 ▸ m :)
    simp only [mem_mul, a1, b1, f, axes_run, h.axes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simpa [this.2] using this.1
  let E : Dict := [(Bf16.word w.n, [wordAxis w.n]), (Bf16.lane, [bitLane])]
  have u : Equals x (E ++ D) a ((Spec.Dy.leaf (Bf16.wordData w.n first count).1 (Nemotron.each [Bf16.word w.n]) 0).val x.W) :=
      .of (a2 _) fun η e m => by
    have := d.data _ (.head _) _ (.cons (m.ok (Bf16.word w.n)) .nil)
    rw [← m.get (.head _), Dy.val_leaf, show vals e (Nemotron.each [Bf16.word w.n]) = [e (Bf16.word w.n)] by
        simp, this, powers_at]
    generalize e _ = i; show _ = ((if first ≤ i ∧ i < first + count then 2 ^ (32 * (i - first)) else 0 : ℤ) : ℚ) / _
    split_ifs <;> first | omega | simp [map_ofNat]
  have v : Equals x (E ++ D) b ((Bf16.power Bf16.lane).val x.W) := .of (b2 _) fun η e m => by
    have o := m.ok Bf16.lane; have := d.data _ (.tail _ (.head _)) _ (.cons o .nil)
    rw [← m.get (.tail _ (.head _)), Bf16.power, Bf16.long, Dy.val_leaf, show vals e (Nemotron.each [Bf16.lane]) = [e
        Bf16.lane] by simp]
    erw [this]; simp [-List.getD_eq_getElem?_getD, powers_at, Bf16.powers, show e Bf16.lane < 32 from Nat.lt_succ_of_le o,
        map_ofNat]
  exact (Equals.sums E (z := w.cell.plane 0 * (_ * _)) (((h.on k).equals.mul (u.mul v)).congr fun _ _ _ => by
    rw [Dy.val_mul, Dy.val_mul, Dy.val_whole]) h.valid .rfl).of_has q.2.2
theorem Declares.signedIn (h : Worded D g A w t) {grid} : Declares (signedIn.V t grid first) fun a l => l = [] ∧ ∀ x : Both,
    Based [Bf16.wordData w.n first (w.n - first), Bf16.powers 31] x.W → x.Words g w t → Equals x D a ((w.value grid first).val
        x.W) := by
  unfold signedIn.V; rw [show Readable.volume t.slots = w.n by simp [h.slots, wordAxis, Model.axis]]
  exact (numberIn h).bind fun _ _ q => .pure ⟨by simp [q.1], fun x d k => ((((q.2.2 x d k).mul .two).sub .two).mul .two).congr
    fun _ _ _ => by simp [Bf16.Words.value]⟩
/-- The fields of w are among those of the text. -/
theorem Yields.words (w : Bf16.Words) {fields : List ℕ} (n : w.n = roundUp fields.sum 4) (all : ∀ f ∈ w.fields, f.2 ∈ (starts
    fields).zip fields)
    (V : Dict.Valid ((Bf16.word w.n, [wordAxis w.n]) :: (Bf16.lane, [bitLane]) :: D)) (p : Spells D w.ixs g)
    (laid : Covers g (Model.tokens ++ features)) (b : Bare (Model.tokens ++ features)) :
    Yields (fun x => Based (Bf16.powers 31 :: w.data) x.W) (words.V name fields features) (fun y => Worded D g (Model.tokens ++
        features) w y.1)
      (w.cell.table :: w.fields.map fun f => ⟨.long, w.layer, w.key ++ "/" ++ f.1⟩) (fun x => w.rules.Hold x.W) fun y x =>
          x.Words g w y.1 ∧
      List.Forall₂ (fun q a => ∀ f ∈ w.fields, f.2 = q → Titled x ⟨.long, w.layer, w.key ++ "/" ++ f.1⟩ g 0 a) ((starts
          fields).zip fields) y.2 := by
  refine .mono (.bind (R' := fun x => ∀ f ∈ w.fields, x.Nil (w.field f.1 - w.spell f.2.1 f.2.2))
    (.wordTable w n V p laid fun a m => b a (.tail _ m)) (fun _ _ => trivial) fun t h => .quiet (.mapM fun q _ => .numberIn h)
        fun as u => ?_)
    .rfl fun x _ => ?_
  swap; · simp [x.exact_iff, x.hold_iff, Bf16.Words.rules, -Prod.forall, -Prod.exists]
  choose! a m sub val using (forall₂_left u).1
  have d {x : Both} (k : Based (Bf16.powers 31 :: w.data) x.W) f (i : f ∈ w.fields) : Based [Bf16.wordData w.n f.2.1 f.2.2,
      Bf16.powers 31] x.W :=
    ⟨List.forall_mem_cons.2 ⟨k.data _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, i, rfl⟩)), List.forall_mem_singleton.2
        (k.data _ (.head _))⟩⟩
  refine .mono (.longs w.fields (fun f => (a f.2).rat) _ (fun _ => 0) laid h.proper (fun _ => rfl)
    (fun f i _ _ _ e => congrArg Dya.rat (val_congr fun v m => e v (sub _ (all f i) m))) (fun x k f i η r => ?_)
    (.pure h fun x k => ⟨k.1.2, u.imp ?_⟩)) (.of_eq (List.append_nil _)) fun x k => (and_iff_left trivial).trans (forall₂_congr
        fun f i => V.tail.tail.forall_iff fun η e j => ?_)
  · obtain ⟨e, j⟩ := V.tail.tail.env r; exact (val _ (all f i) x (d k.1 f i) k.2).dy j ▸ grid_of_point (Nat.le_refl 0) ..
  · rintro _ c z f i rfl; have z := z.2 x (d k.1.1 f i) k.1.2
    exact ⟨z.1, fun η r => let ⟨e, j⟩ := V.tail.tail.env r
      ((z.2 η e j).trans ((val _ (all f i) x (d k.1.1 f i) k.1.2).2 η e j).symm).trans (k.2 f i η r)⟩
  · rw [(val _ (all f i) x (d k.1 f i) k.2).dy j, Dy.val_sub, sub_eq_zero, ← p η e j, eq_comm]; rfl
omit M [Setting] [Booked] in
theorem prod_powers {η : Place} : (A.zipIdx.map fun q => (2 : ℚ) ^ (Readable.volume (A.drop (q.2 + 1)) * η q.1)).prod = 2 ^
    index A η := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.zipIdx_cons', List.map_cons, List.prod_cons, List.map_map, index, pow_add, ← ih]; rfl
omit M in
theorem Declares.spelled {bits v} (V : Dict.Valid ((v, A) :: D)) : Declares (spelled.V bits A) fun a l => l = [] ∧ ∀ x (z :
    Spec.Dy),
    Based [Bf16.powers v.top] x.W → Equals x ((v, A) :: D) bits (z.val x.W) → Equals x D a ((Spec.Dy.sum v (z * Bf16.power
        v)).val x.W) := by
  unfold spelled.V; rw [mapIdxM_eq]
  refine (mapM (S := fun q a => a.Good ∧ ∀ θ η, InRange η → a.rat θ η = 2 ^ (Readable.volume (A.drop (q.2 + 1)) * η q.1)) fun q
      m => ?_).bind ?_
  · have m := List.fst_mem_of_mem_zipIdx m
    refine (placed (List.forall_mem_singleton.2 (V.proper.2.1 _ m)) powers_dyad).mono fun _ _ u => ⟨u.1, (u.2.2 0).1, fun θ η
        r => ?_⟩
    rw [Tensor.V.rat, (u.2.2 θ).2 η r]; simp [-List.getD_eq_getElem?_getD, powers_at, r _ (V.proper.2.2 _ m), map_ofNat]
  rintro ws _ ⟨rfl, u⟩
  have (G : bits.Good) : (ws.foldl (· * ·) bits).Good ∧ ∀ θ η, InRange η → (ws.foldl (· * ·) bits).rat θ η = bits.rat θ η * 2 ^
      index A η := by
    simp only [← prod_powers]; generalize A.zipIdx = L at u
    induction u generalizing bits with
    | nil => simp [G]
    | cons a _ ih => exact (ih ((Has.self (θ := 0) G).mul (.self a.1)).1).imp_right fun k θ η r => (k θ η r).trans (by
        simp [rat_mul G a.1 r, a.2 θ η r, mul_assoc])
  refine .pure ⟨rfl, fun x z d k => Equals.sums [(v, A)] ⟨(this k.1).1, fun η e m => ?_⟩ V (by simp [Dict.axes])⟩
  rw [(this k.1).2 _ η m.range, k.dy m]; dsimp only; rw [Dy.val_mul, ← m.get (.head _)]
  have := d.data _ (.head _) [e v] (.cons (m.ok v) .nil)
  simp [Bf16.power, Bf16.long, Dy.val_leaf, Bf16.powers] at this ⊢; simp [this]
end Readable.Direct.Dy
