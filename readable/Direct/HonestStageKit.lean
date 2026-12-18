-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps that keep the honest invariant of the stages. -/
import Direct.HonestStages
import Direct.HonestRoom
import Direct.FingerprintHonest
import Direct.RegionLaws
import Direct.StagesLift
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] {A : Aim} {a a' a'' : Spot'} {g g' g'' : Aside} {r r' : Hid → F} {x : Stage.V} {light : Prop}
local notation "c" => cardCount
theorem entry_congr {t : Slab} {θ θ' : Tabs F} (e : θ' t.id = θ t.id) : t.entry θ' = t.entry θ := by unfold Slab.entry; rw [e]
theorem laid_congr {L : Layout} {θ θ' : Tabs F} (e : ∀ t ∈ L.tables, t.entry θ' = t.entry θ) : L.laid θ' = L.laid θ := by
  funext _ _ _ _ _; exact congrArg List.sum (List.map_congr_left fun t m => by rw [e t m])
theorem sure_thought {b : Binary.V} {Ω o s L L'} (ok : b.Sure Ω o s L) (G : L.Grown L') (barred : ∀ z, L'.barred z → L.barred z) :
    b.Sure Ω o s L' ∧ ∀ h μ, b.Owes Ω L' h μ ↔ b.Owes Ω L h μ :=
  have g x m := (ok.known x m).later G; have has {x v} (u : L.Has x v) : L'.Has x v := fun _ _ _ p => u _ _ _ (G.allows p)
  ⟨{ ok with
    known x m := (g x m).1, laid h x m t u := (g x m).2 h ▸ ok.laid h x m t u
    spelt x m := (ok.spelt x m).imp_right (.imp fun _ v => ⟨has v.1, fun h h' e => v.2 h h' (G.le.same h h' e)⟩)
    odd q m := (ok.odd q m).imp_right (.imp fun _ v => ⟨v.1.mono G.le, has v.2⟩)
    masks m u := let ⟨x, e, f1, f2, f3, f4⟩ := ok.masks m u; ⟨x, e, f1, has f2, f3, fun t v j z => mt (barred _) (f4 t v j z)⟩ },
    fun h μ => by rw [Binary.V.Owes, Binary.V.worthAt_congr fun x m => (g x m).2]; rfl⟩
namespace Spot'
theorem On.entry (k : a.On g a' g') {t : Slab} (lt : t.id < a.s.count) (h) : t.entry (a'.θ h) = t.entry (a.θ h) := entry_congr (k.tables _ lt h)
theorem On.sheets (k : a.On g a' g') : ∀ i : ℕ, ∀ y ∈ a.o.sheets[i]?, ∃ y' ∈ a'.o.sheets[i]?, y'.all = y.all ∧ y'.maskedWeights = y.maskedWeights ∧ y'.grain = y.grain :=
  let ⟨_, p⟩ := k.grown.some; (k.later _ _ _ (a'.L.allows p)).sheets
theorem On.last (k : a.On g a' g') (n : a'.w.2.d.queries.size = a.w.2.d.queries.size) : ∃ l, a'.w.last = { a.w.last with onCopies := l } := by
  by_cases h : a.w.2.d.queries.size - 1 < a.w.2.d.queries.size
  · obtain ⟨l, e⟩ := k.queries _ _ (Array.getElem?_eq_getElem h)
    exact ⟨l, by simp only [All.last, n, getElem!_def, e, Array.getElem?_eq_getElem h]⟩
  · exact ⟨_, by rw [All.last, All.last, getElem!_neg a'.w.2.d.queries _ (n ▸ h), getElem!_neg a.w.2.d.queries _ h]⟩
theorem On.refl (h : a.Base) : a.On g a g := ⟨grown_refl h.sure, fun _ _ _ _ => later_refl, rfl, le_rfl, fun _ => id, fun _ _ _ => rfl, fun _ _ => rfl,
  fun _ _ _ => rfl, rfl, rfl, fun _ => .refl, fun _ _ m => ⟨_, m⟩, fun _ => id⟩
theorem On.trans (h : a.On g a' g') (k : a'.On g' a'' g'') : a.On g a'' g'' := ⟨h.grown.trans k.grown,
  fun x D μ u => later_trans (h.later x D μ (k.grown.allows u)) (k.later x D μ u), k.own.trans h.own, h.count.trans k.count, fun n m => k.fixed n (h.fixed n m),
  fun x n m => (k.odd x n (h.fixed n m)).trans (h.odd x n m), fun n m => (k.registers n m).trans (h.registers n m),
  fun n m x => (k.tables n (m.trans_le h.count) x).trans (h.tables n m x), k.base.trans h.base, k.kept.trans h.kept, fun x => (h.hashed x).trans (k.hashed x),
  fun n q m => let ⟨l, e⟩ := h.queries n q m; k.queries n { q with onCopies := l } e, fun _ m => k.links (h.links m)⟩
theorem On.means (k : a.On g a' g') {h D μ} (m : a'.Means h D μ) : a.Means h D μ :=
  ⟨k.grown.allows m.1, fun n u f => (m.2 n u (k.fixed n f)).trans (k.odd h n f)⟩
theorem On.valid (k : a.On g a' g') {h D μ} (m : a'.L.Allows h D μ) (v : a'.L.valid h) : a.L.valid h := (k.grown.le.good h ⟨m.path, v⟩).2
theorem Same.refl : a.Same a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans (h : a.Same a') (k : a'.Same a'') : a.Same a'' := by simp_all [Same]
theorem Right.on {t} (h : a.Right t) (k : a.On g a' g') : a'.Right t := ⟨h.1, h.2.1.trans_le k.count, fun z p => by
  simpa only [Table.V.Clean, Table.V.Columns, k.entry (t := t.slab) h.2.1, k.tables _ h.2.1] using h.2.2 z (k.grown.le.path p)⟩
theorem Fair.on {t} (h : a.Fair t) (k : a.On g a' g') : a'.Fair t := ⟨h.1, h.2.1.trans_le k.count, fun z p => by
  simpa only [lives_congr (k.tables _ h.2.1 z), k.tables _ h.2.1] using h.2.2 z (k.grown.le.path p)⟩
theorem Paged.on {R} (h : a.Paged R) (k : a.On g a' g') (f : R.Fine) (lt : ∀ i ∈ R.id :: R.ids, i < a.s.count) : a'.Paged R := fun z p => by
  have e i m := k.tables i (lt i m) z; have e' t (m : t ∈ R.members) := e _ (.tail _ (List.mem_map_of_mem m))
  obtain ⟨⟨u, v⟩, w⟩ := h z (k.grown.le.path p)
  exact ⟨⟨by rwa [e _ (.head _), Fine.gather_congr f fun i m => e i (.tail _ m)], fun t m => (lives_congr (e' t m)).2 (v t m)⟩,
    fun i n => by rw [e' _ (member_mem n), e _ (.head _), w i n]⟩
theorem Gathers.on {S} (h : a.Gathers g S) (k : a.On g a' g') : a'.Gathers g' S := ⟨k.base ▸ h.1.more k.count, fun R m z => by
  obtain ⟨f, -, lt⟩ := h.1.each R (List.mem_append_right _ m)
  rw [k.tables _ (lt _ (.head _)), Fine.gather_congr f fun i m => k.tables i (lt i (.tail _ m)) z, h.2 R m]⟩
theorem Copied.on {y} (h : a.Copied g y) (k : a.On g a' g') (before : a'.w.1.before = a.w.1.before) (size : a'.w.2.d.queries.size = a.w.2.d.queries.size) :
    a'.Copied g' y := by
  obtain ⟨l, last⟩ := k.last size; obtain ⟨n, -, e, -⟩ := h.of.pieces
  have whole : y.whole.slab.id < a.s.count := by have := h.right.2.1; rwa [e] at this
  refine ⟨size ▸ h.some, by rw [last, before]; exact h.last, by rw [last, before, size]; exact h.of, h.right.on k, k.base ▸ h.rider,
    fun d m => (h.sources d m).on k, fun z d m => ?_, fun z D μ u => ?_⟩ <;> rw [last]
  · simpa only [Copy.V.source', k.entry whole, k.entry (t := d.table.slab) (h.sources d m).2.1] using! h.is z d m
  · have : y.fold a'.w.1.before (a'.θ z) = y.fold a.w.1.before (a.θ z) := by unfold Copy.V.fold; rw [before, k.entry whole]
    rw [this]; exact h.folds z D μ (k.grown.allows u)
theorem Idle.on (h : a.Idle g) (k : a.On g a' g') (same : a.Same a') (rows : ∀ id y, a'.w.1.Has id y → id ≺ g.base ∨ ∃ y, a.w.1.Has id y) : a'.Idle g' := by
  obtain ⟨-, before, copies, syndromes, size, regions⟩ := same
  exact { syndromes Y m := (h.syndromes Y (syndromes ▸ m)).imp (·.on k) (k.base ▸ ·)
          rows id y m := by rw [k.base, syndromes]; exact (rows id y m).elim .inl fun ⟨y, m⟩ => h.rows id y m
          copies y m := (h.copies y (copies ▸ m)).on k before size
          lodged := ⟨by simpa only [Stages.V.Riding, *] using h.lodged.1, regions ▸ fun R m => (h.named R m).elim ((h.lodged.2 R m).on k)⟩
          named := regions ▸ fun R m => (h.named R m).imp_right fun u i v => (u i v).trans_le k.count }
theorem Within.on (h : a.Within g x) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) : a'.Within g' x ∧ a'.X x = a.X x := by
  have X : a'.X x = a.X x := funext fun z => laid_congr (List.forall_mem_map.2 fun t m => k.entry (h.tables t m).2.1 z)
  have lodged := h.lodged.imp (·.more k.count) fun u R m => let ⟨f, v, lt⟩ := h.lodged.1.each R m; let ⟨t, v, e⟩ := List.mem_map.1 v
    (u R m).on k f (List.forall_mem_cons.2 ⟨(e ▸ h.tables t v).2.1, lt⟩)
  refine ⟨{ h with lodged, matrix := signs ▸ h.matrix, tables := fun t m => (h.tables t m).on k, Y := k.base ▸ h.Y.imp_left (·.on k), sums := fun z D μ u => ?_ }, X⟩
  have e : a'.L.mind.committed x.layout x.A z = a.L.mind.committed x.layout x.A z := by
    unfold Mind.committed Mind.syndromeSums; rw [show x.layout.laid _ = x.layout.laid _ from congrFun X z]
  simpa only [e, Layout.spelled, k.tables x.Y.slab.id h.Y.1.2.1] using h.sums z D μ (k.grown.allows u)
theorem Begun.on (h : a.Begun g x) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) : a'.Begun g' x := ⟨(h.toWithin.on k signs).1, fun f m =>
  let ⟨u, v⟩ := h.print f m; ⟨u.imp_left (·.mono fun t n => (k.hashed default t n).1), fun y n => ⟨(v y n).1, fun z p => by
    obtain ⟨t, b, e⟩ := (v y n).1
    have := entry_congr (t := y.slab) (shown_congr (f := f) (k.tables _ (show y.toTable.id < _ from e ▸ (h.tables t b).2.1) z))
    have pair : y.slab.pair (f.shown (a'.θ z)) = y.slab.pair (f.shown (a.θ z)) := by unfold Slab.pair; rw [this]
    simpa only [Slab.Bits, Printed.V.Agrees, this, pair, u.1.target (k.hashed z) y n] using (v y n).2 z (k.grown.le.path p)⟩⟩⟩
theorem Rooted.on {y} (h : a.Rooted g x y) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) (closed : a'.w.1.onU = none) : a'.Rooted g' x y := by
  obtain ⟨w, X⟩ := h.toWithin.on k signs
  have box {G : SecretV} {z v} (m : a.s.Fixed G.key) (b : Boxed (a.ν z) G v) : Boxed (a'.ν z) G v := by simpa only [Boxed, k.odd z _ m] using b
  refine ⟨w, closed, ?_, ?_⟩ <;> rw [X]
  · exact h.grams.imp fun _ _ => .imp fun _ _ ⟨o, m, s, b⟩ => ⟨o, k.fixed _ m, s, fun z => box m (b z)⟩
  · exact h.chained.imp fun _ _ ⟨o, m, s, b⟩ => ⟨o, k.fixed _ m, s, fun z => box m (b z)⟩
theorem Veils.on {y f L H} (h : a.Veils g y f L H) (b : a'.Base) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) (size : a'.w.2.d.queries.size = a.w.2.d.queries.size)
    (onU : g'.onU = g.onU) (weights : a'.L.mind.get "stage" 5 = a.L.mind.get "stage" 5) (owed : a'.w.1.owed = a.w.1.owed := by rfl) : a'.Veils g' y f L H := by
  refine { h with
    u := h.u.imp_right (.imp_left (k.fixed _)), sheet := ?_, stage := ⟨size ▸ h.stage.1, size ▸ h.stage.2.1, fun q m => ?_⟩
    matrix := signs ▸ h.matrix, weights := weights ▸ h.weights, worth := fun z D μ u => onU ▸ owed ▸ h.worth z D μ (k.grown.allows u) }
  · obtain ⟨z, m, e⟩ := h.sheet; obtain ⟨i, m⟩ := Array.getElem?_of_mem m; obtain ⟨z', m', u⟩ := k.sheets i z m
    exact ⟨z', Array.mem_of_getElem? m', by rwa [u.1, u.2.1, u.2.2]⟩
  · have e := Array.getElem?_eq_getElem (size ▸ (Array.getElem?_eq_some_iff.1 m).1)
    obtain ⟨_, u⟩ := k.queries _ _ e
    exact (congrArg (·.toFolded) (Option.some.inj (u.symm.trans m))).symm.trans (h.stage.2.2 _ e)
theorem Base.next (h : a.Base) (k : a.On g a' g') (sure : a'.o.Sure a'.s a'.L) (tables : a'.L.Settled a'.θ) (d : a'.w.2.d.Fine a'.s)
    (rows : ∀ id y, a'.w.1.Has id y → a.w.1.Has id y ∧ ∀ z, a'.θ z id = a.θ z id) : a'.Base := ⟨sure, tables, d, fun i y m =>
  let ⟨e, f, u⟩ := h.rows i y (rows i y m).1; ⟨e, fun z => { f z with
    z := (f z).z.imp_right (.imp_right (.imp_left (k.fixed _))), means := (k.odd z _ (f z).z.2.2.1).trans ((f z).means.trans (by
      unfold RowValues.V.read Slab.read; rw [entry_congr (t := y.table.slab) (θ := a.θ z) (θ' := a'.θ z) (by subst e; exact (rows _ y m).2 z)])) },
    fun j w n => u j w (rows j w n).1⟩⟩
theorem Steady.next (h : a.Steady g) (k : a.On g a' g') (base : a'.Base)
    (b : a'.w.2.b.Sure g'.Ω a'.o a'.s a'.L ∧ ∀ h (D : Decoding) μ, a'.Means h D μ → a'.L.valid h → a'.w.2.b.Owes g'.Ω a'.L h μ)
    (hashed : ∀ t ∈ a'.w.2.b.hashed, t ∈ a.w.2.b.hashed ∨ t.id < a'.s.count ∧ ∀ h, ∀ card < c, ∀ j1 < t.J1, ∀ x < t.A, ∀ k < t.J2 * t.rows / 2,
      g'.Ω h t card j1 x k = a'.L.mind.tableWord h t card j1 x k) (index : a'.w.2.i.Fine a.s ∧ a'.w.2.i.signs = a.w.2.i.signs)
    (held : ∀ i : ℕ, ∀ y ∈ a.o.sheets[i]?, ∀ y' ∈ a'.o.sheets[i]?, y'.held + a.o.bounds i + a.w.2.b.holds i = y.held + a'.o.bounds i + a'.w.2.b.holds i)
    (plain : a'.Gathers g' a'.w.1) (weights : a'.L.Settled (a'.L.mind.get "stage" 5))
    (onU : a'.w.1.onU.elim (g'.onU = fun _ => a'.w.1.owed) fun x => ∃ L H, a'.Veils g' x a'.w.1.before L H) : a'.Steady g' := by
  refine ⟨base, b, fun t m => (hashed t m).elim (fun m => ⟨(h.hashed t m).1.trans_le k.count, fun z => ?_⟩) id,
    ⟨(IndexState.V.stable (μ := 0) index.1 fun n _ f => ⟨k.fixed n f, rfl⟩).1, fun z D μ u => ?_⟩, fun q m => ?_, k.base ▸ h.base.trans k.count, plain, weights, onU⟩
  · have : a'.L.mind.tableWord z t = a.L.mind.tableWord z t := by
      unfold Mind.tableWord; rw [show a'.L.mind.get "table" t.id z = _ from k.tables _ (h.hashed t m).1 z]; rfl
    rw [this, (k.hashed z t m).2]; exact (h.hashed t m).2 z
  · simpa only [IndexState.V.Laid, k.kept] using (h.i.2 z D μ (k.grown.allows u)).later (k.later z D μ u).stack
  · obtain ⟨u, y, n, lt⟩ := h.signs q (index.2 ▸ m); obtain ⟨y', n', -⟩ := k.sheets _ y n
    exact ⟨fun _ _ _ v => u _ _ _ (k.grown.allows v), y', n', by have := held _ y n y' n'; omega⟩
theorem Steady.veils (h : a.Steady g) (b : a'.Base) (k : a.On g a' g') (S : a'.w.1.onU = a.w.1.onU ∧ a'.w.1.before = a.w.1.before)
    (signs : a'.w.2.i.signs = a.w.2.i.signs) (size : a'.w.2.d.queries.size = a.w.2.d.queries.size) (onU : g'.onU = g.onU)
    (weights : a.w.1.onU ≠ none → a'.L.mind.get "stage" 5 = a.L.mind.get "stage" 5) (owed : a'.w.1.owed = a.w.1.owed := by rfl) :
    a'.w.1.onU.elim (g'.onU = fun _ => a'.w.1.owed) fun x => ∃ L H, a'.Veils g' x a'.w.1.before L H := by
  have := h.onU; rw [S.1, S.2, owed]; revert this weights; cases a.w.1.onU; · exact fun _ => onU.trans
  exact fun w => .imp fun _ => .imp fun _ u => u.on b k signs size onU (w nofun) owed
theorem on_after (sure : a'.o.Sure a'.s a'.L) (p : a.o.After a.s a.L a'.o a'.s a'.L) (odd : ∀ h k, a.s.Fixed k → a'.ν h k = a.ν h k) (base : g'.base = g.base)
    (kept : a'.w.2.i.kept = a.w.2.i.kept) (hashed : ∀ h, a.w.2.b.Later (g.Ω h) a'.w.2.b (g'.Ω h))
    (queries : ∀ k : ℕ, ∀ q ∈ a.w.2.d.queries[k]?, ∃ l, a'.w.2.d.queries[k]? = some { q with onCopies := l }) (links : a.w.2.d.links ⊆ a'.w.2.d.links) :
    a.On g a' g' ∧ a'.θ = a.θ ∧ a'.L.mind.get "stage" = a.L.mind.get "stage" :=
  have θ : a'.θ = a.θ := by unfold θ Ledger.tables; rw [p.registers _ (by decide)]
  ⟨⟨p.grown sure, fun z D μ u => (p.allows z D μ u).2, p.own, p.count, p.fixed, odd, fun n m => p.registers n (by simp_all), fun _ _ _ => θ ▸ rfl,
    base, kept, hashed, queries, links⟩, θ, p.registers _ (by decide)⟩
/-- B, I and what S has on u stay. -/
theorem Steady.under (h : a.Steady g) (k : a.On g a' g) (b : a'.Base) (after : a.o.After a.s a.L a'.o a'.s a'.L) (frame : a.o.Frame a.L a'.o a'.s a'.L)
    (S : a'.w.1 = { a.w.1 with rowValues := a'.w.1.rowValues }) (B : a'.w.2.b = a.w.2.b) (i : a'.w.2.i = a.w.2.i)
    (size : a'.w.2.d.queries.size = a.w.2.d.queries.size) : a'.Steady g :=
  have u := h.b.1.stable b.sure after frame.holding; have w := after.registers "stage" (by decide)
  h.next k b (B ▸ ⟨u.1, fun z D μ m v => (u.2 z μ).2 (h.b.2 z D μ (k.means m) (k.valid m.1 v))⟩) (fun _ m => .inl (B ▸ m)) (by rw [i]; exact ⟨h.i.1, rfl⟩)
    (fun n y m y' m' => by rw [B, (frame n y m y' m').2.1]) (S ▸ h.plain.on k) (w ▸ h.weights.mono after.le)
    (h.veils b k (S ▸ ⟨rfl, rfl⟩) (i ▸ rfl) size rfl (fun _ => w ▸ rfl) (S ▸ rfl))
theorem Steady.past (h : a.Steady g) (p : a.Past a' light) (b : a'.Base) : a'.Steady g ∧ a.On g a' g ∧ a.Same a' ∧ a'.owing g = a.owing g := by
  have k : a.On g a' g := (on_after b.sure p.after p.odd rfl (by rw [p.i]) (fun _ => p.b ▸ .refl) (fun _ _ m => ⟨_, by rw [p.d.1]; exact m⟩) (by rw [p.d.2]; exact fun _ => id)).1
  exact ⟨h.under k b p.after p.frame p.S p.b p.i (by rw [p.d.1]), k, by rw [Same, p.S, p.i, p.d.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold owing; rw [p.i]⟩
/-- From a on, and in order. -/
def Till (a : Spot') (g : Aside) (a' : Spot') (g' : Aside) (r : Hid → F) : Prop := a.On g a' g' ∧ a'.Stands g' r
theorem Stands.till (h : a.Stands g r) : a.Till g a g r := ⟨.refl h.1.toBase, h⟩
theorem Till.trans (h : a.Till g a' g' r) (k : a'.Till g' a'' g'' r') : a.Till g a'' g'' r' := ⟨h.1.trans k.1, k.2⟩
namespace Stands
variable (st : a.Stands g r)
include st
/-- **A step of O and D**, with meanings for new odd keys. -/
theorem below {d o s L ν} (sure : Oracles.V.Sure o s L) (after : a.o.After a.s a.L o s L) (frame : a.o.Frame a.L o s L)
    (odd : ∀ h k, a.s.Fixed k → ν h k = a.ν h k) (fine : QueryState.V.Fine d s) (size : d.queries.size = a.w.2.d.queries.size)
    (queries : ∀ n : ℕ, ∃ l, d.queries[n]! = { a.w.2.d.queries[n]! with onCopies := l }) (links : a.w.2.d.links ⊆ d.links) :
    let a' : Spot' := ⟨(a.w.1, a.w.2.b, d, a.w.2.i, o, s), L, ν⟩
    (∀ h (D : Decoding) μ, a'.Means h D μ → a.Means h D μ → L.valid h → ∀ z, a.o.Holds μ a.s (z + r h + a.w.2.d.owed μ) → o.Holds μ s (z + r' h + d.owed μ)) →
    a.Till g a' g r' := by
  intro a' holds
  obtain ⟨k, θ, -⟩ := on_after (g := g) (g' := g) (a' := a') sure after odd rfl rfl (fun _ => .refl) (fun n q m => by
    obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.1 m; obtain ⟨l, e⟩ := queries n
    rw [getElem!_pos a.w.2.d.queries _ lt, getElem!_pos d.queries _ (size ▸ lt)] at e; exact ⟨l, e ▸ Array.getElem?_eq_getElem _⟩) links
  have b := st.1.toBase.next k sure (θ ▸ st.1.tables.mono after.le) fine fun _ _ m => ⟨m, fun _ => θ ▸ rfl⟩
  exact ⟨k, st.1.under k b after frame rfl rfl rfl size, fun z D μ m v => holds z D μ m (k.means m) v _ (st.2 z D μ (k.means m) (k.valid m.1 v))⟩
theorem went {o s L ν} {t u : [Decoding] → _} (w : Went a.o a.s a.L o s L @t @u) (odd : ∀ h k, a.s.Fixed k → ν h k = a.ν h k) :
    let a' : Spot' := ⟨(a.below o s L).w, L, ν⟩
    (∀ h (D : Decoding) μ, a'.Means h D μ → a.Means h D μ → L.good h → r h + u h μ = r' h + t h μ) → a.Till g a' g r' := fun e =>
  st.below w.sure w.after w.frame odd ⟨st.1.d.1, fun q m => (st.1.d.2 q m).imp_right (w.after.fixed _)⟩ rfl (fun _ => ⟨_, rfl⟩) (fun _ => id)
    fun z D μ m n v y o => by
      convert w.holds z D μ m.1 v (y + r z + a.w.2.d.owed μ - t z μ) (by simpa using o) using 1
      linear_combination -e z D μ m n ⟨m.1.path, v⟩
theorem gains {s δ ν} (w : Gains a.s s δ) (odd : ∀ h k, a.s.Fixed k → ν h k = a.ν h k) : let a' : Spot' := ⟨(a.below a.o s a.L).w, a.L, ν⟩
    (∀ h (D : Decoding) μ, a'.Means h D μ → a.Means h D μ → a.L.good h → r h = r' h + δ μ) → a.Till g a' g r' := fun e =>
  st.went (went_gains st.1.sure w) odd fun z D μ m n v => (add_zero _).trans (e z D μ m n v)
theorem thinks {s f} (w : Gains a.s s 0) (keeps : ∀ name ∉ ["next", "operand", "stage", "masked weights", "table"], (f a.L.mind).get name = a.L.mind.get name)
    (weights : (f a.L.mind).get "stage" 5 = a.L.mind.get "stage" 5 ∨ a.w.1.onU = none ∧ a.L.Settled ((f a.L.mind).get "stage" 5))
    (old : ∀ id, id < a.s.count ∨ (∃ y, a.w.1.Has id y) → (f a.L.mind).get "table" id = a.L.mind.get "table" id) (settled : a.L.Settled (f a.L.mind).tabs) :
    a.Till g (a.below a.o s (a.L.think f)) g r := by
  obtain ⟨k, u, claim⟩ := st.gains (r' := r) w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm
  obtain ⟨sure, G, -⟩ := sure_think (f := f) u.sure fun n m => keeps n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> decide)
  have k' : a.On g (a.below a.o s (a.L.think f)) g := { k with
    grown := G, later z D μ v := k.later z D μ (G.allows v), registers n m := keeps n (by simp_all), tables n m := congrFun (old n (.inl m)) }
  have b := st.1.toBase.next k' sure (settled.mono G.le) u.d fun n y m => ⟨m, congrFun (old n (.inr ⟨y, m⟩))⟩
  have B := sure_thought u.b.1 G fun _ => id
  exact ⟨k', st.1.next k' b ⟨B.1, fun z D μ m v => (B.2 z μ).2 (u.b.2 z D μ ⟨G.allows m.1, m.2⟩ v)⟩ (fun _ => .inl) ⟨st.1.i.1, rfl⟩
    (fun _ _ m _ m' => by cases m.symm.trans m'; rfl) (st.1.plain.on k') ((weights.elim (· ▸ st.1.weights) (·.2)).mono G.le)
    (st.1.veils b k' ⟨rfl, rfl⟩ rfl rfl rfl fun n => weights.resolve_right (n ·.1)), fun z D μ m v => claim z D μ ⟨G.allows m.1, m.2⟩ v⟩
/-- A hint that leaves the tables and the weights on u. -/
theorem think {f} (keeps : ∀ name ∉ ["next", "operand", "stage", "masked weights"], (f a.L.mind).get name = a.L.mind.get name)
    (weights : (f a.L.mind).get "stage" 5 = a.L.mind.get "stage" 5 ∨ a.w.1.onU = none ∧ a.L.Settled ((f a.L.mind).get "stage" 5)) :
    a.Till g ⟨a.w, a.L.think f, a.ν⟩ g r :=
  have e := keeps "table" (by decide); let ⟨_, _, fine⟩ := st.1.sure.shape
  st.thinks (.refl fine.state.1) (fun n m => keeps n (by simp_all)) weights (fun _ _ => e ▸ rfl) (by unfold Mind.tabs; rw [e]; exact st.1.tables)
/-- New tables: a hint, behind a step that has numbered them. -/
theorem newTables {s f} (w : Gains a.s s 0) (keeps : ∀ name ∉ ["next", "operand", "table"], (f a.L.mind).get name = a.L.mind.get name)
    (old : ∀ id < a.s.count, (f a.L.mind).get "table" id = a.L.mind.get "table" id) (settled : a.L.Settled (f a.L.mind).tabs)
    (rows : a.w.1.Open (· < a.s.count)) : a.Till g (a.below a.o s (a.L.think f)) g r :=
  st.thinks w (fun n m => keeps n (by simp_all)) (.inl (keeps "stage" (by decide) ▸ rfl)) (fun n m => old n (m.elim id fun ⟨y, m⟩ => rows n y m)) settled
/-- A step of B. -/
theorem goes {b Ω o s L ν} (w : a.w.2.b.Goes g.Ω a.o a.s a.L b Ω o s L) (odd : ∀ h k, a.s.Fixed k → ν h k = a.ν h k)
    (hashed : ∀ t ∈ b.hashed, t ∈ a.w.2.b.hashed ∨ t.id < s.count ∧ ∀ h, ∀ card < c, ∀ j1 < t.J1, ∀ x < t.A, ∀ k < t.J2 * t.rows / 2,
      Ω h t card j1 x k = a.L.mind.tableWord h t card j1 x k) : let a' : Spot' := ⟨(a.w.1, b, a.w.2.d, a.w.2.i, o, s), L, ν⟩
    (∀ h (D : Decoding) μ, a'.Means h D μ → L.valid h → ∀ z, a.o.Holds μ a.s z ∧ a.w.2.b.Owes g.Ω a.L h μ → o.Holds μ s z ∧ b.Owes Ω L h μ) →
    a.Till g a' { g with Ω } r := by
  intro a' holds
  obtain ⟨k, θ, e⟩ := on_after (g := g) (g' := { g with Ω }) (a' := a') w.below w.after odd rfl rfl w.later (fun _ _ m => ⟨_, m⟩) fun _ => id
  have B := st.1.toBase.next k w.below (θ ▸ st.1.tables.mono w.after.le) ⟨st.1.d.1, fun q m => (st.1.d.2 q m).imp_right (w.after.fixed _)⟩ fun _ _ m => ⟨m, fun _ => θ ▸ rfl⟩
  have both z D μ m v := holds z D μ m v _ ⟨st.2 z D μ (k.means m) (k.valid m.1 v), st.1.b.2 z D μ (k.means m) (k.valid m.1 v)⟩
  exact ⟨k, st.1.next k B ⟨w.sure, fun z D μ m v => (both z D μ m v).2⟩ (by simpa only [a', Mind.tableWord, w.after.registers "table" (by decide)] using hashed)
    ⟨st.1.i.1, rfl⟩ (fun n y m y' m' => (w.frame n y m y' m').1) (st.1.plain.on k) (e ▸ st.1.weights.mono w.after.le)
    (st.1.veils B k ⟨rfl, rfl⟩ rfl rfl rfl fun _ => e ▸ rfl), fun z D μ m v => (both z D μ m v).1⟩
/-- A change of the states of S and I, and of what is owed on u. -/
theorem above {S : Stages.V} {i : IndexState.V} {onU} (plain : a.Gathers g S)
    (rows : ∀ id y, S.Has id y → y.table.id = id ∧ (∀ h, y.Fine (a.ν h) (a.θ h) a.s) ∧ ∀ id' z, S.Has id' z → y.z.key = z.z.key → y = z)
    (index : i.Fine a.s ∧ i.signs = a.w.2.i.signs ∧ i.kept = a.w.2.i.kept) : let a' : Spot' := ⟨(S, a.w.2.b, a.w.2.d, i, a.o, a.s), a.L, a.ν⟩
    (S.onU.elim (onU = fun _ => S.owed) fun x => ∃ L H, a'.Veils { g with onU } x S.before L H) →
    (∀ h (D : Decoding) μ, a.Means h D μ → a.L.good h → i.owed μ + onU h + r' h = a.w.2.i.owed μ + g.onU h + r h) → a.Till g a' { g with onU } r' := by
  intro a' onU' e
  have k : a.On g a' { g with onU } := { On.refl (g := g) st.1.toBase with kept := index.2.2 }
  exact ⟨k, st.1.next k { st.1.toBase with rows } st.1.b (fun _ => .inl) ⟨index.1, index.2.1⟩ (fun _ _ m _ m' => by cases m.symm.trans m'; rfl) plain st.1.weights onU',
    fun z D μ m v => (congrArg (a.o.Holds μ a.s <| · + a.w.2.d.owed μ) (e z D μ m ⟨m.1.path, v⟩)).mpr (st.2 z D μ m v)⟩
theorem rowed {S : Stages.V} (plain : a.Gathers g S)
    (rows : ∀ id y, S.Has id y → y.table.id = id ∧ (∀ h, y.Fine (a.ν h) (a.θ h) a.s) ∧ ∀ id' z, S.Has id' z → y.z.key = z.z.key → y = z)
    (same : S.onU = a.w.1.onU ∧ S.before = a.w.1.before) (owed : S.owed = a.w.1.owed := by rfl) : a.Till g ⟨(S, a.w.2), a.L, a.ν⟩ g r :=
  st.above plain rows ⟨st.1.i.1, rfl, rfl⟩ (st.1.veils (a' := ⟨(S, a.w.2), a.L, a.ν⟩) { st.1.toBase with rows } { On.refl (g := g) st.1.toBase with } same rfl rfl rfl (fun _ => rfl) owed)
    fun _ _ _ _ _ => rfl
/-- S changes in what the invariant doesn't read, or loses row values. -/
theorem books {S : Stages.V} (plain : a.Gathers g S) (rows : ∀ id y, S.Has id y → a.w.1.Has id y)
    (same : S.onU = a.w.1.onU ∧ S.before = a.w.1.before) (owed : S.owed = a.w.1.owed := by rfl) : a.Till g ⟨(S, a.w.2), a.L, a.ν⟩ g r :=
  st.rowed plain (fun n y m => (st.1.rows n y (rows n y m)).imp_right (.imp_right fun u j z v => u j z (rows j z v))) same owed
end Stands
theorem Stands.linked (h : a.Stands g r) {links n} (sub : a.w.2.d.links ⊆ links) (le : a.s.count ≤ n) (ok : ({ a.w.2.d with links } : QueryState.V).Ok) :
    let b : Spot' := ⟨(a.w.1, a.w.2.b, { a.w.2.d with links }, a.w.2.i, a.o, { a.s with count := n }), a.L, a.ν⟩; a.On g b g ∧ b.Stands g r :=
  let ⟨_, _, f⟩ := h.1.sure.shape; have w := f.state.1.more le; let ⟨u, v, z, _⟩ := sure_gains h.1.sure w
  h.below u v z (fun _ _ _ => rfl) ⟨ok, fun q m => (h.1.d.2 q m).imp_right (w.keeps _)⟩ rfl (fun _ => ⟨_, rfl⟩) sub
    fun y D μ _ m _ _ o => (holds_gains (h.1.sure.fine y D μ m.1).1 w).2 (by simpa using! o)
/-- Before all stages. -/
theorem Base.steady (b : a.Base) {base} (S : (∀ id y, ¬a.w.1.Has id y) ∧ a.w.1.copies = [] ∧ a.w.1.syndromes = [] ∧ a.w.1.onU = none)
    (plain : a.w.1.regions = [] ∧ a.w.1.regionCopies = [] ∧ a.w.1.addressed = [])
    (B : Binary.empty.V a.w.2.b ∧ a.w.2.b.masks = [] ∧ a.w.2.b.held = [] ∧ a.w.2.b.hashed = []) (fine : a.w.2.i.Fine a.s) (signs : a.w.2.i.signs = none)
    (laid : ∀ h (D : Decoding) μ, a.L.Allows h D μ → a.w.2.i.Laid a.o) (weights : a.L.Settled (a.L.mind.get "stage" 5)) (le : base ≼ a.s.count) :
    a.Steady ⟨base, 0, 0⟩ ∧ a.Idle ⟨base, 0, 0⟩ :=
  have e := Binary.V.Sure.of_empty (Ω := 0) B.1 B.2.1 B.2.2.1
  ⟨⟨b, ⟨e.1, fun h _ μ _ _ => e.2 h μ⟩, by simp [B], ⟨fine, laid⟩, by simp [signs], le, by simp [Gathers, Stages.V.Housing, plain, Housed.nil], weights, by simp [S, plain, Stages.V.owed]; rfl⟩,
    by simp [S], fun n y m => (S.1 n y m).elim, by simp [S], by simp [plain, Stages.V.Riding], by simp [plain]⟩
end Spot'
/-- New row values are kept. -/
theorem hp_keep (st : a.Stands g r) {t y} (table : y.table.id = t.id) (fine : ∀ h, y.Fine (a.ν h) (a.θ h) a.s) (new : ∀ id z, a.w.1.Has id z → z.z.key ≠ y.z.key) :
    hp A (keep.V t y) a.w a.L fun _ w L => L = a.L ∧ w.2 = a.w.2 ∧ w.1 = { a.w.1 with rowValues := w.1.rowValues } ∧
      (∀ id z, w.1.Has id z ↔ a.w.1.Has id z ∨ id = t.id ∧ z = y) ∧ a.Till g ⟨w, L, a.ν⟩ g r := by
  have has id z : Stages.V.Has { a.w.1 with rowValues := a.w.1.rowValues.alter t.id fun l => some (l.getD [] ++ [y]) } id z ↔ a.w.1.Has id z ∨ id = t.id ∧ z = y := by
    simp only [Stages.V.Has, Assoc.get?_alter]; split
    · subst id; cases a.w.1.rowValues[t.id]? <;> simp
    · simp [*, eq_comm]
  letI := A.judge; refine hp_modifyGet ?_
  refine ⟨rfl, rfl, rfl, has, st.rowed st.1.plain (fun n z m => ?_) ⟨rfl, rfl⟩⟩
  rcases (has ..).1 m with m | ⟨rfl, rfl⟩
  · exact (st.1.rows n z m).imp_right (.imp_right fun b n' z' m' e => ((has ..).1 m').elim (b n' z' · e) fun p => (new n z m (p.2 ▸ e)).elim)
  · exact ⟨table, fine, fun n' z' m' e => ((has ..).1 m').elim (fun p => (new _ _ p e.symm).elim) (·.2.symm)⟩
end Readable.Direct
