-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of rows and scores, weights, and the average of the values. -/
import Direct.MenuHeads
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
open KL.Menu (channel)
open KL.Spec.Reach (more)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ) (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m]
  {E F : Dict} [X : HeadVars Z K x.toAxles E F] {H : Known}
abbrev rowFields' (ties m rest : ℕ) := [("top", 35), ("ties", ties), ("m", m), ("rest", rest), ("room", rest)]
include X in
/-- The table of a row's words. -/
theorem Does.rowWordsOn {keys finer further} : let w := cell i "heads" (tok B E.vars); let ties := (keys - 1).size
    Does (Site.rowWords.V x keys finer further) fun t l => ((∀ v ∈ l, v.Inside) ∧
      Tabled t x.m (x.toAxles.query :: x.toAxles.heads) (rowFields' ties (19 + more + finer) (34 + more + further)) true) ∧
      Tells (Fit' K Z · E) l [w.table] (Dimmed K · {bits := [(w, 35 + ties + (19 + more + finer) + (34 + more + further) + (34 + more + further))]}) []
        (SitsOn Z · (headsOn B E) t w) := by
  intro w ties
  have h := X.asks; have := h.listed; have := h.marks
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone
  refine (Does.siteWords Z x w.table (Seats.groups B ++ E.map (·.2))).mono ?_
  rintro t _ ⟨rfl, T⟩
  exact ⟨⟨by simp [Event.Inside], T⟩, (Tells.sited Z E (Dict.valid _) (.of_eq h.axes.symm) T
    (w := 35 + ties + (19 + more + finer) + (34 + more + further) + (34 + more + further)) ⟨by simp [T.width, ties, add_assoc], by omega⟩
    (fun v m => h.fresh v (List.map_subset _ (List.subset_append_left ..) m)) (fun _ k => (h.fit k).mono (by inside)) (.nil fun _ k => k.2.2)
    (by simp [T.hashed])).mono (fun _ => id) .rfl (fun _ _ => by simp [masked_iff, w, cell]) fun _ => id⟩
include X S in
/-- The table of scores. -/
theorem Does.scoreTableOn (n g) {name fold fields} [Z.Marks [fold]] : Does (Site.scoreTable.V x name fold fields) fun t l => l = [.table t n g] ∧
    FieldsOn t fields false ∧ (Grid.sized.V t).Perm (card :: x.m.slot :: row :: fold :: Model.pos :: Model.key :: x.toAxles.query :: x.toAxles.heads) := by
  have h := X.asks; have := h.marks
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone
  obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem X.bounded.choose_spec.1)
  have fit : Fitted (x.m.slot :: row :: fold :: Model.pos :: x.toAxles.query :: x.toAxles.heads) := (Zone.Marks.sized Z).1.1
  unfold Site.scoreTable.V
  rw [e] at fit ⊢
  refine (Does.tableOn n g (fit.sub fun _ => by simp; tauto) (by simp [Unmasked, Model.key, axis])).mono fun t l ⟨a, b, c, _⟩ => ⟨a, b, c ▸ List.perm_iff_count.2 fun _ => ?_⟩
  simp only [List.count_append, List.count_cons, List.count_nil, List.head!_cons, List.tail_cons]; omega
omit S [Usual K] [Kinded Z x.m] X in
/-- A single term with the masks and axes of a table. -/
theorem sized_single {D g} {t : Grid.V} (u : Z.Spans D (Grid.sized.V t)) (laid : Covers g (Grid.axes.V t)) {a : Tensor.V} (G : a.Fair)
    (w : ∀ v m, a.Bears v m ↔ Bounds' (Grid.sized.V t) v m) (l : a.terms.length = 1) (e : a.axes.Perm (Grid.axes.V t)) :
    (Z.Spans D (Tensor.sized.V a false) ∧ Covers g (Readable.bare (Tensor.sized.V a false))) ∧
      ∀ v m, Bounds' (Tensor.sized.V a false) v m ↔ Bounds' (Grid.sized.V t) v m := by
  have q v m : Bounds' (Tensor.sized.V a false) v m ↔ Bounds' (Grid.sized.V t) v m := by
    rw [← w, G.bounds]; obtain ⟨s, e⟩ := List.length_eq_one_iff.1 l
    exact and_iff_left_of_imp fun ⟨_, s', i, j⟩ s'' k _ => by rw [e, List.mem_singleton] at i k; exact k ▸ i ▸ j
  refine ⟨⟨⟨fun o v m k => u.1 o v m ((q v m).1 k), fun η r l => u.2 η r fun v i m j => ?_⟩, G.bare.symm ▸ ⟨laid.1, fun _ k => e.symm.subset (laid.2.1 k),
    fun v i => laid.2.2 v (e.subset i)⟩⟩, q⟩
  obtain ⟨i, big⟩ := List.mem_filter.1 i
  obtain ⟨w, c, d, e⟩ := (q _ m).2 ⟨v, i, rfl, j⟩
  exact d ▸ l w (List.mem_filter.2 ⟨c, by simpa [show w.size = v.size from congrArg (·.size) d] using big⟩) m e
omit S [Usual K] [Kinded Z x.m] X in
theorem sized_form {D g} {t : Grid.V} (u : Z.Spans D (Grid.sized.V t)) (laid : Covers g (Grid.axes.V t)) {a : Tensor.V} (G : a.Fair) (f : FormOn t a) :
    (Z.Spans D (Tensor.sized.V a false) ∧ Covers g (Readable.bare (Tensor.sized.V a false))) ∧
      ∀ v m, Bounds' (Tensor.sized.V a false) v m ↔ Bounds' (Grid.sized.V t) v m :=
  sized_single Z u laid G (let ⟨_, f⟩ := f; ((Val.self (θ := 0) G).of_form f).2.2.1) f.axes.2 (.of_eq f.axes.1)
omit S [Usual K] [Kinded Z x.m] X in
/-- The stored factors of a weight, and their product. -/
theorem Does.weightsOn {α D g ixs} {t : Grid.V} {a b : Tensor.V} {k : Atom.V → RV α} {Q} (n n' p : Nm) (f f' : Spec.Ex) (G : t.Fair) (V : Dict.Valid D) (sp : Spells D ixs g)
    (u : Z.Spans D (Grid.sized.V t)) (laid : Covers g (Grid.axes.V t)) (form : FormOn t a ∧ FormOn t b) (fair : a.Fair ∧ b.Fair)
    (o : (K.stored n ∧ K.stored n' ∧ K.stored p) ∧ Exactly K D (varsOf ixs) ∧ f.free ++ f'.free ⊆ varsOf ixs)
    (h : ∀ (w : Atom.V) l, (∀ v ∈ l, v.Inside ∧ v.owner = none) → Tells (fun y => Fit' K Z y D ∧ Zoned Z y D a ((K.sums f).val y.W) ∧ Zoned Z y D b ((K.sums f').val y.W)) l [n, n', p]
      (Dimmed K · {zero := [.leaf n ixs - f, .leaf n' ixs - f', .leaf p ixs - .leaf n ixs * .leaf n' ixs]}) [] (fun y => Zoned Z y D w ((Spec.Ex.leaf p ixs).val y.W)) →
      Does (k w) fun r l' => Q r (l ++ l')) :
    Does (StateT.lift (stored.V "coarse" a (Tensor.sized.V a false)) >>= fun u => StateT.lift (stored.V "fine" b (Tensor.sized.V b false)) >>= fun v =>
      StateT.lift (stored.V "P" (u * v) (Tensor.sized.V (u * v) false)) >>= k) Q := by
  obtain ⟨A, qa⟩ := sized_form Z u laid fair.1 form.1; obtain ⟨C, qc⟩ := sized_form Z u laid fair.2 form.2
  refine .one (.storedOn n g fair.1.fitted) fun y hy => .one (.storedOn n' g fair.2.fitted) fun v hv => ?_
  have Gy := Tensor.V.Fair.stores hy fair.1; have Gv := Tensor.V.Fair.stores hv fair.2; have Gp := Gy.mul Gv
  have ay : y.axes = Grid.axes.V t := hy.1.1.1.trans (fair.1.bare.trans form.1.axes.1)
  have av : v.axes = Grid.axes.V t := hv.1.1.1.trans (fair.2.bare.trans form.2.axes.1)
  obtain ⟨P, -⟩ := sized_single Z u laid Gp (fun w m => ⟨fun k => (bears_mul Gy Gv k).elim (fun k => (qa w m).1 (hy.1.bears.1 k)) fun k => (qc w m).1 (hv.1.bears.1 k),
    fun k => ((hy.1.shares ((qa w m).2 k)).mul Gy Gv (by simp)).1⟩) (single_mul rfl rfl)
    ((List.perm_ext_iff_of_nodup Gp.axes.1 G.axes.1).2 fun w => by rw [mem_mul]; simp [ay, av])
  refine .one (.storedOn p g Gp.fitted) fun w hw => h w [_, _, _] (by simp [Event.Inside, Event.owner]) ?_
  have sub := List.append_subset.1 o.2.2
  refine (Tells.keptK V f sp hy A.2 A.1 ⟨o.1.1, o.2.1, sub.1⟩ (fun z k => ⟨k.1, k.2.1.1⟩)
    (.keptK V f' sp hv C.2 C.1 ⟨o.1.2.1, o.2.1, sub.2⟩ (fun z k => ⟨k.1.1, k.1.2.2.1⟩)
    (.keptK V (.leaf n ixs * .leaf n' ixs) sp hw P.2 P.1 ⟨o.1.2.2, o.2.1, List.append_subset.2 ⟨fun _ => id, fun _ => id⟩⟩
      (fun z k => ⟨k.1.1.1, ((k.1.2.on sp A.1.1).mul (k.2.on sp C.1.1)).1.congr fun _ _ _ _ => rfl⟩) (.nil fun z k => k.2.on sp P.1.1)))).mono (fun _ => id) .rfl
    (fun z _ => by simp [masked_iff]) fun _ => id
include X in
/-- **The average.** times and total are m and the total of the weights, times the factor. -/
theorem Does.averageOn {sums coarser further ties m rest} {T : Tensor.V × Tensor.V × Tensor.V} (marks total mix scale times : Spec.Ex)
    (R : Tabled sums x.m (x.toAxles.query :: x.toAxles.heads) (rowFields' ties m rest) true) (pos : 0 < ties ∧ 0 < m ∧ 0 < rest) (c : Coarse coarser)
    (under : ∀ z ∈ [marks, total, scale, times], MaskedIn K E z) (free : mix.free ⊆ varsOf (tok B E.entries)) (loose : K.head (2 * total) = none) :
    let w := cell i "heads" (tok B E.vars); let n := 35 + ties; let o := cell i "o" (tok B E.entries)
    let twice := w.number (n + m) rest + w.number (n + m + rest) rest + 1; let out := outputBy B i E.entries (40 + more + further) times
    Does (Site.average.V x sums T coarser further) fun r l => ((∀ v ∈ l, v.Inside) ∧ ∀ u, u ∈ r.axes ↔ u ∈ tokens ++ Readable.bare x.toAxles.queries) ∧ Tells
      (fun y => (Fit' K Z y E ∧ SitsOn Z y (headsOn B E) sums w ∧ HeadWords i E x "o" [] y) ∧
        Eqs Z y (headsOn B E) (T.1 - 1) ((K.sums (marks - 1)).val y.W) ∧ (∃ f g, Eqs Z y (headsOn B E) coarser f ∧ Eqs Z y (headsOn B E) T.2.1 g ∧
          ∀ e, (K.sums total).val y.W e = f e * g e ∧ (K.sums times).val y.W e = f e * (w.number n m).val y.W e) ∧
        (∀ e, (K.sums scale).val y.W e = 2 ^ further * (Ints.weight i "words/o" (each E.vars)).val y.W e) ∧
        Eqs Z y (entriesOn B E) T.2.2 ((K.sums mix).val y.W))
      l (["mix", "o", "o/value", "o/rest"].map (⟨.cell, i, ·⟩))
      (fun y => Dimmed K y out.own ∧ Dimmed K y {bits := [(o, 16)], zero := [marks - 1 - w.number 35 ties, 2 * total - twice,
        (2 * w.number n m - 1) * twice + 2 * w.number (n + m) rest - 4 * scale, held i "mix" o.ixs - mix,
        held i "o/value" o.ixs - (o.number 0 16 - pow2 15 - 128)]}) [K.tab out]
      fun y => Zoned Z y (entriesOn B E) r ((held i "o/value" o.ixs + 128).val y.W) := by
  have ps : 0 < 40 + more + further := by omega
  generalize hs : 40 + more + further = s at ps ⊢
  intro w n o twice out
  have h := X.asks; have := h.listed; have := h.marks
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone
  have : Z.Marks x.toAxles.queries := inferInstanceAs (Z.Marks ((x.toAxles.query :: x.toAxles.heads) ++ pair :: coordinate))
  have Vh : (headsOn B E).Valid := Dict.valid _
  have Vq : (entriesOn B E).Valid := Dict.valid _
  have p : (Readable.bare x.toAxles.queries).Perm (E ++ inOneHead).axes := h.perm
  have sq : Spells (entriesOn B E) o.ixs (entryGroups B E) := spells_with _ rfl fun _ => id
  have up : headsOn B E ⊆ entriesOn B E := by inside
  have uh := spans_kind (Z := Z) E (.of_eq h.axes.symm) R.sized
  have xh : Exactly K (headsOn B E) (cellVars w) := Usual.exact K E
  have xq : Exactly K (entriesOn B E) (cellVars o) := Usual.exact K _
  have lq : Z.Lights (entriesOn B E) (Bounds' (x.m.tokens ++ x.toAxles.queries)) := (spans_kind _ p .rfl).1
  simp only [List.forall_mem_cons] at under
  obtain ⟨u1, u2, u3, u4, -⟩ := under
  replace u1 := u1.mono (E := headsOn B E) (by inside); replace u2 := u2.mono (E := headsOn B E) (by inside)
  replace u3 := u3.mono (E := headsOn B E) (by inside); replace u4 := u4.mono (E := entriesOn B E) (by inside)
  have pl f k : MaskedIn K (headsOn B E) (w.number f k) := .planar xh .number
  have wr : sums.table.width = n + m + rest + rest := by simp [R.width, n, add_assoc]
  have e1 : Grid.field.V sums "ties" = sums.run 35 ties := R.field _
  have e2 : Grid.field.V sums "m" = sums.run n m := R.field _
  have e3 : Grid.field.V sums "rest" = sums.run (n + m) rest := by rw [add_assoc]; exact R.field _
  have e4 : Grid.field.V sums "room" = sums.run (n + m + rest) rest := by rw [add_assoc, add_assoc]; exact R.field _
  have G := R.fair
  have among' {a : Tensor.V} (k : Grid.axes.V sums ⊆ a.axes) : Fitted (Grid.sized.V sums) ∧ Z.Spans (headsOn B E) (among (Grid.sized.V sums) a.axes) :=
    ⟨G.masks, uh.among fun _ i _ => k (R.axes ▸ mem_bare i)⟩
  have two : FormOn sums (sums.run (n + m) rest + sums.run (n + m + rest) rest + 1) := by form_on
  unfold Site.average.V
  simp only [e1, e2, e3, e4, hs]
  refine .one .ruled fun _ _ => .one .ruled fun _ _ => .made (makes_headWords (i := i) (E := E) (Z := Z) [] (by simpa using h.axes) (by decide)) ?_
  rintro _ ⟨u, rfl, ⟨bu, -⟩, hu⟩
  refine .one .ruled fun _ _ => .one (.siteStore Z x ⟨.cell, i, "mix"⟩ (entryGroups B E)) fun y hy =>
    .one (.siteTable Z x ⟨.cell, i, "o"⟩ (entryGroups B E) h.last) fun a ⟨C, _⟩ => .one (.siteStore Z x ⟨.cell, i, "o/value"⟩ (entryGroups B E)) fun v hv =>
    .one (.siteTable Z x ⟨.cell, i, "o/rest"⟩ (entryGroups B E) h.last) fun b ⟨T', _⟩ => .one .own fun _ _ => .pure ⟨⟨by simp [Event.Inside], fun u => ?_⟩, ?_⟩
  · rw [← Inner.bare_with Z (m := x.m), ← hv.1.1.1]
    exact (mem_named fun w k => unmasked_bare w (hv.1.1.1 ▸ (mem_add.1 k).resolve_right nofun)).trans (mem_add.trans (or_iff_left nofun))
  have wa : a.table.width = 16 := by simp [C.width]
  have wb : b.table.width = s := by simp [T'.width]
  rw [show Grid.field.V a "code" = a.run 0 16 from C.field _] at hv
  rw [show Grid.field.V b "low" = b.run 0 s from T'.field _]
  have ub := spans_kind (Z := Z) _ p T'.sized
  have f z (r : SitsOn Z z (headsOn B E) sums w) (k : ∃ f g, Eqs Z z (headsOn B E) coarser f ∧ Eqs Z z (headsOn B E) T.2.1 g ∧
      ∀ e, (K.sums total).val z.W e = f e * g e ∧ (K.sums times).val z.W e = f e * (w.number n m).val z.W e) (t : SitsOn Z z (entriesOn B E) b out.cell)
      (p : NamedOn z ⟨.cell, i, "o/value"⟩ (entryGroups B E) (x.m.tokens ++ x.toAxles.queries) v)
      (q : NamedOn z ⟨.cell, i, "mix"⟩ (entryGroups B E) (x.m.tokens ++ x.toAxles.queries) y) :
      Eqs Z z (entriesOn B E) (coarser * sums.run n m * y + 2 ^ (s - 1) - b.run 0 s - 2 ^ s * (v + 128)) ((K.sums (out.own.zero.headD 0)).val z.W) := by
    obtain ⟨_, _, k, -, e⟩ := k
    have p := p.on sq lq
    have ne : (v : Tensor.V).axes ≠ [] := hv.1.1.1 ▸ by simp [Readable.bare, Menu.View.tokens]
    refine ((((c.mul (k.mono up) .run ((R.axes' Z).symm.subset (by simp [tokens])) (.run (r.mono up) (by omega)) (q.on sq lq)).add_on
      (Zoned.ofNat (k := 2)).pow (.inr ?_)).sub_on (.run t (by omega)) (by simp [axes_run, Grid.axes.V])).sub_on
      ((Zoned.ofNat (k := 2)).pow.mul (p.add .ofNat)) ?_).congr fun _ _ _ _ => by simp [out, outputBy, o, tab, cell, e, held]
    · exact (Solid.right (by simp [Solid, Grid.V.run, Grid.number.V, Grid.form.V])).formless (by simp [Solid])
        ⟨List.ne_nil_of_mem (mem_mul.2 (.inr (.head _))), hy.1.1.1 ▸ by simp [Readable.bare, Menu.View.tokens]⟩
    · exact let ⟨_, k⟩ := List.exists_mem_of_ne_nil _ ne; List.ne_nil_of_mem (mem_mul.2 (.inr (mem_add.2 (.inl k))))
  have xo : MaskedIn K (entriesOn B E) (out.own.zero.headD 0) := by
    have q k : MaskedIn K (entriesOn B E) (held i k (tok B E.entries)) := .of xq fun _ => id
    have : MaskedIn K (entriesOn B E) (out.cell.number 0 s) := .planar (c := out.cell) xq .number
    exact MaskedIn.sub.2 ⟨MaskedIn.sub.2 ⟨MaskedIn.add.2 ⟨MaskedIn.mul.2 ⟨u4, q _⟩, .pow2⟩, this⟩, MaskedIn.mul.2 ⟨.pow2, MaskedIn.add.2 ⟨q _, .ofNat⟩⟩⟩
  refine (Tells.ruledK Vh (marks - 1 - w.number 35 ties) ⟨.sub rfl, MaskedIn.exactly (by simp [*]) xh (Touches.number pos.1).right.2.2⟩
      (among' fun _ k => mem_sub.2 (.inr k)) (fun z k => ⟨(h.fit k.1.1).mono up, k.2.1.sub_on (.run k.1.2.1 (by omega)) (by simp [axes_run, Grid.axes.V])
        |>.congr fun _ _ _ _ => by simp⟩)
    (.ruledK Vh (2 * total - twice) ⟨.sub loose, MaskedIn.exactly (by simp [twice, *]) xh (Touches.number pos.2.2).left.1.left.1.right.2.2⟩
      (among' fun _ k => mem_sub.2 (.inr (two.axes.1 ▸ k))) (fun z k => ⟨(h.fit k.1.1).mono up, ?_⟩)
    (.ruleK Vh ((2 * w.number n m - 1) * twice + 2 * w.number (n + m) rest - 4 * scale)
      ⟨.sub rfl, MaskedIn.exactly (by simp [twice, *]) xh (Touches.number pos.2.2).right.2.1.right.1.left.2.2⟩ uh (fun z k => ⟨(h.fit k.1.1).mono up, ?_⟩)
    (.stored Z _ Vq p mix hy ⟨Usual.stored i _ (by decide), free⟩ (fun z k => ⟨h.fit k.1.1, k.2.2.2.2⟩)
    (.sited Z _ Vq p C ⟨wa, by omega⟩ h.fresh (fun z k => h.fit k.1.1.1)
    (.stored Z _ Vq p (o.number 0 16 - pow2 15 - 128) hv ⟨Usual.stored i _ (by decide), Planar.free (c := o) (by simp)⟩ (fun z k => ⟨h.fit k.1.1.1.1, ?_⟩)
    (.sited Z _ Vq p T' ⟨wb, ps⟩ h.fresh (fun z k => h.fit k.1.1.1.1.1)
    (.ownK Vq _ ⟨.sub rfl, xo.exactly (c := out.cell) xq (Touches.left (y := 128) fun _ => id).1.right.2.1.right.2.2⟩ T'.fair ub
      (fun z k => ⟨h.fit k.1.1.1.1.1.1, f z k.1.1.1.1.1.2.1 k.1.1.1.1.2.2.1 k.2.2 k.1.2 k.1.1.1.2⟩)
      (.nil fun z k => ((k.1.2.on sq lq).add .ofNat).named))
      fun _ => .masked (q := out) (.head _) Vq T'.fair ub ⟨rfl, wb.symm⟩ sq (List.forall_mem_cons.2 ⟨xq.sub fun _ => id, List.forall_mem_singleton.2 xo⟩)
        fun z k => ⟨h.fit k.1.1.1.1.1.1, fun _ η e mt i ow => ?_⟩))
    (by simp [C.hashed])))))).mono (fun _ => id) .rfl (fun z _ => ?_) fun _ => id
  · obtain ⟨⟨-, r, -⟩, -, ⟨_, _, k, k', e⟩, -⟩ := k
    refine ((((Zoned.ofNat (k := 2)).1.mul k (.inl rfl)).mul k' (.inl (reads_mul ⟨.inl rfl, .inl c.formless⟩ rfl c.1))).sub_on (by lit)
      (two.axes.1 ▸ by simp [Grid.axes.V])).congr fun _ _ _ _ => by simp [twice, e, mul_assoc]
  · obtain ⟨⟨-, r, d⟩, -, -, e, -⟩ := k
    have := hu z (headsOn B E) d (by inside)
    refine ⟨by wears, Zoned.congr (by lit) fun _ _ _ _ => ?_⟩
    simp [twice, e, pow_add, mul_assoc]
  · have := k.2.2
    exact (Zoned.congr (by lit) fun _ _ _ _ => by simp [o, cell]).1
  · have t : SitsOn Z z _ b out.cell := Spread.on (k.2 _ (.head _)) T'.fair sq ub.1
    exact ⟨List.forall_mem_singleton.2 (((f z k.1.1.1.1.1.2.1 k.1.1.1.1.2.2.1 t k.1.2 k.1.1.1.2).zero_at mt i).1 (ow (.own b _) (by simp) rfl)),
      List.forall_mem_singleton.2 (wb ▸ (t.bits_at mt i).1 (ow _ (.head _) rfl)), nofun⟩
  · simp only [masked_iff, out, o, outputBy, tab, List.forall_mem_cons, cell, held]
    same_parts
end Readable.Direct
