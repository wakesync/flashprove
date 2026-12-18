-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copy of a prescribed table of sites, with its second entries. -/
import Dyadic.Restrict
import Dyadic.Seconds
import Dyadic.Completed
import Dyadic.EntryTable
import KL.MixIdle
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Function
variable [Setting] [Bfloat]
/-- The copy's planes keep the source's entry constraints. -/
def Narrow (t : Grid.V) (y : Ruled.V) (θ : Tabs F) (η : Place) : Prop :=
  ∀ rule ∈ y.toGrid.table.rules, Vanishes (ruleAt rule y.toGrid.table.width (t.at θ η))
/-- c is the copy of y, and z the table of its second entries. -/
structure Copied (first : ℕ) (all : List Site.V) (y : Ruled.V) (far : Axes) (σ : List ℕ → List ℕ) (c z : Ruled.V) (more : List Site.V) : Prop where
  (plain : c.rules = [] ∧ c.wholes = []) (its : ∀ x ∈ more, x.id = z.id)
  reads : ∀ i ∈ more.flatMap (·.reads) ++ c.exact.flatMap Tensor.reads.V,
    i ∈ z.id :: c.id :: (Site.on.V all y.toGrid).flatMap (·.reads)
  sound : ∀ θ η, Tame θ → Grids first all θ → Led c.toGrid far σ η → Narrow c.toGrid y θ η → z.At θ false η →
    (∀ x ∈ more, x.At θ false η) → (∀ a ∈ c.exact, a.val θ η = 0) → ∃ T, Settles all y (update θ y.id T) true η ∧
      ∀ k < y.toGrid.table.width, c.toGrid.at θ η k = y.toGrid.at (update θ y.id T) η k
  honest : ∀ θ, Tame θ → Grids first all θ → (∀ η, Led c.toGrid far σ η → ∀ k < y.toGrid.table.width, c.toGrid.at θ η k = y.toGrid.at θ η k) →
    (∀ x ∈ all, x.id = y.id → ∀ η, InRange η → x.At θ true η) → ∃ P, let θ' := update θ z.id (z.toGrid.fill P); Tame θ' ∧ ∀ η, InRange η →
      z.At θ' true η ∧ (∀ x ∈ more, x.Gridded θ' η ∧ x.At θ' true η) ∧ ∀ a ∈ c.exact, a.val θ' η = 0
  name : z.toGrid.table.name = y.toGrid.table.name ++ "/copy/second"
  idle : ∀ θ, Tame θ → (∀ η, Led c.toGrid far σ η → ∀ k < y.toGrid.table.width, c.toGrid.at θ η k = y.toGrid.at θ η k) → (∀ x ∈ all, x.id = y.id →
    x.entry.shape ≠ .logistic ∧ ∀ η, InRange η → x.S.rat θ η = 0 ∧ Bf16.Alike x.entry.still (x.bits θ η) 0 x.entry.width) → ∀ η, InRange η →
    z.At θ false η → (∀ x ∈ more, x.At θ false η) → (∀ a ∈ c.exact, a.val θ η = 0) → ∀ x ∈ more, Bf16.Alike x.entry.still (x.bits θ η) 0 x.entry.width
variable {first n : ℕ} {all more : List Site.V} {ys : List Ruled.V} {y c z : Ruled.V} {far : Axes} {σ : List ℕ → List ℕ} {link : Atom.V} {t : Grid.V}
  {s : Sites.V} {r : Relation.V} {θ θ' : Tabs F} {η : Place}
/-- **The copy has the reference's entries.** -/
theorem Copied.forced (h : Copied first all y far σ c z more) (P : Plated first all ys) (m : y ∈ ys) (free : y.hashed = false) (t : Tame θ')
    (G : Grids first all θ') (k : Akin all θ' (reference all θ ys)) (l : Led c.toGrid far σ η) (a : Narrow c.toGrid y θ' η) (b : z.At θ' false η)
    (d : ∀ x ∈ more, x.At θ' false η) (e : ∀ a ∈ c.exact, a.val θ' η = 0) :
    ∀ j < y.toGrid.table.width, c.toGrid.at θ' η j = y.toGrid.at (reference all θ ys) η j :=
  let ⟨_, u, v⟩ := h.sound θ' η t G l a b d e; fun j w => (v j w).trans (P.forced m free k l.1 u j w)
theorem reads_form {x : Site.V} (h : x.Laid) {f : Spec.Lin} (w : ∀ q ∈ f.ks, q.1 < x.entry.width) : x.Reads (Site.form.V x f) (f.val ·) :=
  (onPlanes_formAt ⟨h.table.1, h.table.2.1⟩ fun q m => by have := w q m; have := h.table.2.2; omega).reads
theorem exists_related {α β} {R : α → β → Prop} {l m} (h : Forall₂ R l m) {a} (k : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with | nil => cases k | cons p _ ih => rcases mem_cons.1 k with rfl | k; exacts [⟨_, .head _, p⟩, (ih k).imp fun _ => .imp_left (.tail _)]
theorem axes_frame {u} (h : Grid.frame.V t = Grid.frame.V u) : Grid.axes.V t = Grid.axes.V u := by
  simp only [Grid.frame.V, Prod.mk.injEq, cons.injEq] at h; simp only [Grid.axes.V, Grid.place.V, h]
theorem Tame.fill (h : Tame θ) {P i} (b : ∀ η k c, P η k c → Bit c) : Tame (update θ i (t.fill P)) := fun j l e => by
  rw [update_apply]; split; swap; · exact h j l e
  unfold Grid.V.fill; split; swap; · exact .inl rfl
  rename_i x; obtain ⟨_, -, _, -, -, p⟩ := x.choose_spec; exact b _ _ _ p
theorem Leads.beside {source} (L : Leads link t source far σ) (G : source.Good) (h : Tame θ) (l : Led t far σ η) :
    ∃ T, Tame (update θ source.table.id T) ∧ Beside t source far σ θ (update θ source.table.id T) η := by
  let P (ξ : Place) k c := ∃ ζ, t.seat.map ζ = t.seat.map η ∧ (∀ v ∈ Grid.axes.V source, ξ v = ζ v) ∧ c = t.at θ ζ k
  have T := h.fill (t := source) (P := P) (i := source.table.id) fun _ _ _ ⟨_, _, _, e⟩ => e ▸ h _ _ rfl
  refine ⟨_, T, l, fun i n => (update_of_ne n ..).symm, fun _ => ⟨h.whole _ _, T.whole _ _⟩, fun ξ r a k lt => ?_⟩
  obtain ⟨_, -, u, ζ, b, c, d⟩ := fill_at G (P := P) (update_self _ _ θ) r.1 lt ⟨ξ, a, fun _ _ => rfl, rfl⟩
  refine (congrFun (at_congr (fun v m => ?_) rfl) k).trans d.symm
  have k (m : v ∈ Grid.axes.V source) := (u v m).trans (c v m)
  have := map_inj_left.1 (a.trans b.symm) v
  simp only [L.its, Grid.V.seat, mem_append, mem_cons, cons_append] at k this; simp only [Grid.axes.V, mem_append, mem_cons, cons_append] at m; tauto
/-- x lies in y, and c in the same planes of the copy. -/
structure PairedUp (y : Ruled.V) (t : Grid.V) (x c : Site.V) : Prop where
  (good : x.Good) (entry : x.entry ∈ Bf16.entries) (lies : Site.liesIn.V x y) (laid : c.Laid)
  same : c.table = t ∧ c.entry = x.entry ∧ c.first = x.first
variable {x u w : Site.V} {ms : List Tensor.V} {g : Grid.V}
theorem PairedUp.frame (p : PairedUp y t x u) : Grid.frame.V x.table = Grid.frame.V y.toGrid ∧ x.hashed = y.hashed :=
  (of_decide_eq_true p.lies).imp_right And.left
theorem PairedUp.alike (p : PairedUp y t x u) (B : Beside t y.toGrid far σ θ θ' η) : x.table.Whole θ' η ∧ u.table.Whole θ η ∧
    Bf16.Alike (x.bits θ' η) (u.bits θ η) 0 x.entry.width := by
  have f := at_frame (θ := θ') (η := η) p.frame.1; have := p.good.table.2.2
  exact ⟨fun k lt => f.1 ▸ (B.whole η).2 k (f.2.1 ▸ lt), p.same.1 ▸ (B.whole η).1, fun k _ _ => by
    simp only [Site.V.bits, p.same, f.1, B.bits η B.led rfl (x.first + k) (by omega)]⟩
theorem PairedUp.owned (p : PairedUp y t x u) : Owned t y.toGrid far σ [(x.value, u.value), (x.masked, u.masked)] := by
  have one {a b : Atom.V} {f g} (h : x.Reads a f) (k : u.Reads b g) (m : a ∈ x.outputs ∧ b ∈ u.outputs)
      (e : ∀ b b', Bf16.Alike b b' 0 x.entry.width → g b' = f b) : Owned t y.toGrid far σ [(a, b)] :=
    forall_mem_singleton.2 ⟨(good_atom.1 h.1).1, (p.good.axes a m.1).trans (axes_frame p.frame.1), k.1, p.same.1 ▸ p.laid.axes b m.2,
      fun θ θ' η B => have ⟨i, j, l⟩ := p.alike B
        Dya.rat_inj ((k.2.2.2 θ η B.led.1 j).trans ((e _ _ l).trans (h.2.2.2 θ' η B.led.1 i).symm))⟩
  refine forall_mem_append.2 ⟨one p.good.value p.laid.value (by simp [Site.V.outputs]) fun b b' a => ?_,
    one p.good.masked p.laid.masked (by simp [Site.V.outputs]) fun b b' a => ?_⟩ <;> have := Bf16.Entry.forms_congr p.good.entry a <;>
    simp only [Bf16.Entry.forms, forall_mem_cons] at this <;>
    simp [p.same, this, Bf16.Entry.part, lookup, Bf16.Entry.values_congr p.good.entry a]
/-- The copy with its sum and the constraint on its mask. -/
structure SiteCopied (y : Ruled.V) (t : Grid.V) (far σ) (x : Site.V) (o : Site.V × List Tensor.V) : Prop extends PairedUp y t x o.1 where
  (copy : o.1.Good) (summed : Instead t y.toGrid far σ x.S.val o.1.S)
  masks : Forall₂ (fun a => Instead t y.toGrid far σ a.val) (Site.masking.V x) o.2
theorem PairedUp.copySite (p : PairedUp y t x u) (n : u.mask = none) (o : InOrder all x) {deeper} (h : Restricts t y.toGrid far σ deeper) :
    Keeps t y.toGrid far σ (copySite.V deeper x u) (SiteCopied y t far σ x) := by
  have one {a : Tensor.V} (G : a.Good) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ Grid.axes.V x.table) :
      Keeps t y.toGrid far σ (deeper a.terms) (Instead t y.toGrid far σ a.val) := fun own k => (h _ G.terms own k).mono fun _ q =>
    ⟨q.1, q.2.1, q.2.2.1, fun θ θ' η B => (q.2.2.2 θ θ' η B).trans (axes_frame p.frame.1 ▸ (Has.self G).sumVal p.good.table.1.2.1 s B.led.1)⟩
  refine (one p.good.S.1 p.good.S.2).bind fun S a => .push p.owned <| .made (makes_summing p.laid (p.same.2.1 ▸ p.good.entry)) ?_
  rintro _ ⟨psi, rfl, G⟩
  have G := G a.1 u.mask (by simp [n])
  refine (Keeps.mapM (forall_mem_map.2 fun b m => ?_)).bind fun _ k => .pure ⟨{ p with laid := G.toLaid }, G, a, k⟩
  exact one ((Has.self (θ := 0) p.good.masked.1).sub (.self (p.good.mask b (by simpa using m)))).1 fun v i _ =>
    (mem_sub.1 i).elim (p.good.masked.2.2.1 ·) ((o.blind b (.tail _ m)).2 ·)
/-- And the second entry w, on the table g. -/
structure Trio (y : Ruled.V) (t : Grid.V) (far σ) (g : Grid.V) (q : Site.V × (Site.V × List Tensor.V) × Site.V) : Prop
    extends SiteCopied y t far σ q.1 q.2.1 where
  (second : q.2.2.Good) (its : q.2.2.table = g ∧ q.2.2.entry = q.1.entry.second ∧ q.2.2.S = q.2.1.1.psi + two.V (-1) ∧ q.2.2.mask = none)
  old : ∀ a ∈ q.2.2.S :: q.2.1.2, ∀ i ∈ Tensor.reads.V a, i < g.table.id
def short (u w : Site.V) : Tensor.V := Site.form.V u u.entry.short - Site.form.V w (.number 0 2)
namespace Trio
variable (p : Trio y t far σ g (x, (u, ms), w))
include p
theorem short_iff : (short u w).Good ∧ ∀ θ η, Tame θ → InRange η →
    ((short u w).val θ η = 0 ↔ x.entry.short.val (u.bits θ η) = Spec.spell (w.bits θ η) 0 2) := by
  have a := reads_form p.laid ((Bf16.Entry.listed _ p.copy.entry).2.1 u.entry.short (by simp [Bf16.Entry.forms]))
  have b := reads_form (f := .number 0 2) p.second.toLaid (by
    rw [p.its.2.1]; simp [Spec.Lin.number, Spec.Lin.weighed, Bf16.Entry.width, Bf16.Entry.k1, Bf16.Entry.room]; omega)
  have H θ := (Has.self (θ := θ) a.1).sub (.self b.1)
  refine ⟨(H 0).1, fun θ η T r => ?_⟩
  rw [short, (H θ).2 η r, sub_eq_zero, ← Dya.rat_inj.eq_iff, ← p.same.2.1, ← Spec.Lin.val_number, ← Int.cast_inj (α := ℚ)]
  exact Eq.congr (a.2.2.2 θ η r (T.whole _ _)) (b.2.2.2 θ η r (T.whole _ _))
theorem has : w.S.axes ⊆ Grid.axes.V t ∧ Has w.S θ fun η => u.psi.val θ η + ((2 : ℚ) ^ (-1 : ℤ) : ℚ) := by
  rw [show w.S = _ from p.its.2.2.1]
  exact ⟨fun v m => (mem_add.1 m).elim (fun k => p.same.1 ▸ p.copy.psi.2.1 ▸ k) nofun, (Has.self p.copy.psi.1).add has_two⟩
theorem key (B : Beside t y.toGrid far σ θ θ' η) : w.S.rat θ η = x.entry.phi (x.bits θ' η) (x.S.rat θ' η) ∧
    x.entry.short.val (u.bits θ η) = x.entry.short.val (x.bits θ' η) ∧ (x.Masked θ' η ↔ ∀ a ∈ ms, a.val θ η = 0) := by
  obtain ⟨-, b, c⟩ := p.alike B; have r := B.led.1
  refine ⟨?_, Bf16.Entry.forms_congr p.good.entry c _ (by simp [Bf16.Entry.forms]), ?_⟩
  · have := p.copy.psi.2.2 θ η r b
    rw [Tensor.V.rat, Tensor.V.rat, p.summed.2.2 θ θ' η B, p.same.2.1, (Bf16.Entry.values_congr p.good.entry c).2.1] at this
    rw [Tensor.V.rat, p.has.2.2 η r, map_add, this, Dya.rat_cast (.two_zpow _)]; norm_num [Tensor.V.rat]
  have := p.masks; have G := p.good.mask; unfold Site.V.Masked; dsimp only [Site.masking.V] at this G
  generalize x.mask = o at this G; cases o; · cases this; simp
  obtain _ | ⟨k, ⟨⟩⟩ := this
  simp [k.2.2 θ θ' η B, ((Has.self p.good.masked.1).sub (.self (G _ rfl))).2 η r, sub_eq_zero]
end Trio
theorem copied {l : List _} (p : ∀ q ∈ l, Trio y t far σ g q) (L : Leads link t y.toGrid far σ) (G : y.Good ∧ first ≤ y.id ∧ y.rules = [] ∧ y.hashed = false)
    (sites : l.map (·.1) = Site.on.V all y.toGrid) (ends : l.map (·.2.2.first) = starts (l.map (·.1.entry.second.width)))
    (Z : z.toGrid.Good ∧ Grid.frame.V z.toGrid = Grid.frame.V g ∧ g.table.hashed ∧ Grid.axes.V g = Grid.axes.V t ∧ t.table.id < z.id)
    (laid : ∀ θ b η, Tame θ → InRange η → (z.At θ b η ↔ ∀ q ∈ l, q.2.2.entry.Laid (q.2.2.bits θ η)))
    (reads : ∀ q ∈ l, ∀ a ∈ short q.2.1.1 q.2.2 :: q.2.2.S :: q.2.1.2,
      Tensor.reads.V a ⊆ z.id :: t.table.id :: (Site.on.V all y.toGrid).flatMap (·.reads))
    (name : z.toGrid.table.name = y.toGrid.table.name ++ "/copy/second") :
    Copied first all y far σ ⟨t, [], l.map (fun q => short q.2.1.1 q.2.2) ++ l.flatMap (·.2.1.2), []⟩ z (l.map (·.2.2)).reverse := by
  have id : z.id = g.table.id := (at_frame (θ := 0) (η := 0) Z.2.1).2.2
  have mem q (m : q ∈ l) : q.1 ∈ all ∧ q.1.id = y.id := mem_on.1 (sites ▸ mem_map_of_mem m)
  have moved θ η ξ (e : ∀ v ∈ Grid.axes.V t, η v = ξ v) q (m : q ∈ l) : q.2.2.S.rat θ η = q.2.2.S.rat θ ξ ∧ q.2.1.1.bits θ η = q.2.1.1.bits θ ξ :=
    ⟨congrArg Dya.rat (val_congr fun v k => e v ((Trio.has (θ := θ) (p q m)).1 k)), funext fun k => by
      rw [Site.V.bits, (p q m).same.1, at_congr e rfl, ← (p q m).same.1]; rfl⟩
  have range η (r : InRange η) : ∃ ξ, Led t far σ ξ ∧ ∀ v ∈ Grid.axes.V t, η v = ξ v := (L.range η r).imp fun ξ => .imp_right fun e v m => (e v fun k => by
    have := L.apart.2.2.1 v; have := L.apart.2.2.2 v
    simp only [Grid.axes.V, Grid.V.seat, mem_append, mem_cons, cons_append] at *; tauto).symm
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, fun θ η T grids led a b d e => ?_, fun θ T grids same firm => ?_, name, fun θ T same rest η r b d e => ?_⟩ <;>
    simp only [forall_mem_append, forall_mem_flatMap, mem_reverse, forall_mem_map] at *
  rotate_right
  · intro q m; obtain ⟨ξ, led, c⟩ := range η r; obtain ⟨n, rest⟩ := rest _ (mem q m).1 (mem q m).2; obtain ⟨zero, still⟩ := rest ξ led.1
    have k := Trio.key (p q m) ⟨led, fun _ _ => rfl, fun _ => ⟨T.whole _ _, T.whole _ _⟩, fun ζ a _ => same ζ a⟩
    have E := (p q m).entry; have i := (p q m).its.2.1; have I := Bf16.Entry.still_is (mem_append_left _ E) n
    obtain ⟨u, v, w⟩ := (I.1.congr (mem_append_left _ E) still).idle E n fun h => by
      rw [Bf16.Entry.forms_congr (p q m).good.entry still _ (by simp [Bf16.Entry.forms]), I.2.2.2, if_pos h]
    have S : q.2.2.S.rat θ η = 0 := by rw [(moved θ η ξ c q m).1, k.1, zero, v]
    have s := (p q m).second.psi.2.2 θ η r (T.whole _ _); rw [S, i] at s
    refine i ▸ Bf16.Entry.Loose.idleSecond E ⟨i ▸ (laid θ _ η T r).1 b q m, (Bf16.Grid.mono (by simpa using Bf16.Grid.int 0) (Nat.zero_le _)).sub
      (Bf16.Entry.boundary_grid (Bf16.Entry.second_mem E)), s ▸ (d q m).1⟩ ?_
    rw [← ((Trio.short_iff (p q m)).2 θ η T r).1 (e.1 q m), (moved θ η ξ c q m).2, k.2.1, w]
  · exact fun q m => by rw [id, Site.V.id, (p q m).its.1]
  · refine ⟨fun q m i k => ?_, fun q m _ k => reads q m _ (.head _) k, fun q m a j _ k => reads q m a (.tail _ (.tail _ j)) k⟩
    exact reads q m _ (.tail _ (.head _)) (by simpa [Site.V.reads, Site.V.sums, (p q m).its.2.2.2] using k)
  · obtain ⟨U, T', B⟩ := L.beside G.1.grid T led; have bits := B.bits η led rfl
    have A : y.At (update θ y.id U) false η := ⟨fun _ _ => T' _ _ rfl, fun r m => ruleAt_congr r bits ▸ a r m, by simp [G]⟩
    refine ⟨U, ⟨A, sites ▸ forall_mem_map.2 fun q m => ?_⟩, bits⟩
    have k := Trio.key (p q m) B; have s := (p q m).second.psi.2.2 θ η led.1 (T.whole _ _); have i := (p q m).its.2.1
    refine ⟨Bf16.Entry.strict_of_second (p q m).entry (Site.V.laid_of (p q m).good (p q m).lies A)
      (grids _ T' (fun i lt => update_of_ne (lt.trans_le G.2.1).ne ..) _ (mem q m).1 η led.1) (i ▸ (laid θ _ η T led.1).1 b q m) ?_
      (k.2.1 ▸ ((Trio.short_iff (p q m)).2 θ η T led.1).1 (e.1 q m)), k.2.2.2 (e.2 q m)⟩
    rw [← k.1, ← i, ← s]; exact (d q m).1
  let R η (b : ℕ → ℤ) := Bf16.AllBits b ∧ ∀ q ∈ l, 0 ≤ q.2.2.first ∧ ∃ c, (q.1.entry.second.Strict c (q.2.2.S.rat θ η) ∧
    q.1.entry.short.val (q.2.1.1.bits θ η) = Spec.spell c 0 2) ∧ Bf16.Alike c (fun k => b (q.2.2.first + k)) 0 q.1.entry.second.width
  replace moved := moved θ
  have each η (r : InRange η) : (∃ b, R η b) ∧ ∀ q ∈ l, Bf16.Grid q.1.entry.second.point (q.2.2.S.rat θ η) ∧ ∀ a ∈ q.2.1.2, a.val θ η = 0 := by
    obtain ⟨ξ, led, e⟩ := range η r
    have k q m := Trio.key (p q m) ⟨led, fun _ _ => rfl, fun _ => ⟨T.whole _ _, T.whole _ _⟩, fun ζ a _ => same ζ a⟩
    have f q m := firm _ (mem q m).1 (mem q m).2 ξ led.1
    refine ⟨Bf16.Entry.exists_column ends fun q m => ?_, fun q m => ⟨?_, fun a i => ?_⟩⟩
    · obtain ⟨c, x⟩ := (((f q m).2.2 rfl).2.2 ((p q m).frame.2.trans G.2.2.2)).exists_second (p q m).entry
      exact ⟨c, x.1.laid.1, by rwa [(moved η ξ e q m).1, (moved η ξ e q m).2, (k q m).1, (k q m).2.1]⟩
    · rw [(moved η ξ e q m).1, (k q m).1]
      exact Bf16.Entry.second_grid (p q m).entry (grids θ T (fun _ _ => rfl) _ (mem q m).1 ξ led.1)
    · obtain ⟨_, -, x⟩ := exists_related (p q m).masks.flip i
      exact (val_congr fun v j => e v (x.2.1 ▸ j)).trans ((k q m).2.2.1 (f q m).2.1 a i)
  have spec η r := Classical.epsilon_spec (each η r).1
  refine ⟨fun η k c => InRange η ∧ c = Classical.epsilon (R η) k, (fun T' => ⟨T', fun η r => ?_⟩) (T.fill fun η k c h => ?_)⟩
  · exact ((spec η h.1).1 _ k k.lt_succ_self).imp (by simp +contextual [h.2]) (by simp +contextual [h.2])
  generalize e : update θ z.id _ = θ' at T' ⊢
  have off i (lt : i < z.id) : θ' i = θ i := e ▸ update_of_ne lt.ne ..
  have col k (lt : k < g.table.width) : g.at θ' η k = Classical.epsilon (R η) k := by
    have f := at_frame (θ := θ') (η := η) Z.2.1
    obtain ⟨ξ, -, a, -, b⟩ := fill_at (θ := θ') Z.1 (e ▸ update_self ..) r (f.2.1 ▸ lt) ⟨r, rfl⟩
    rw [← f.1, b, show R ξ = R η from funext fun b => propext (and_congr_right' (forall₂_congr fun q m => by
      have := moved η ξ (Z.2.2.2.1 ▸ axes_frame Z.2.1 ▸ a) q m; rw [this.1, this.2]))]
  have old q m (a : Tensor.V) i (G : a.Good) : a.val θ' η = a.val θ η := G.val_reads fun j k => off j (id ▸ (p q m).old a i j k)
  have strict q (m : q ∈ l) : q.2.2.S.rat θ' η = q.2.2.S.rat θ η ∧ q.2.2.entry.Strict (q.2.2.bits θ' η) (q.2.2.S.rat θ η) ∧
      (short q.2.1.1 q.2.2).val θ' η = 0 := by
    obtain ⟨-, c, ⟨a, b⟩, d⟩ := (spec η r).2 q m; have := (p q m).second.table.2.2; have i := (p q m).its; rw [i.1, i.2.1] at this
    replace d : Bf16.Alike c (q.2.2.bits θ' η) 0 _ := fun k u v => .trans (by simp [Site.V.bits, i.1, col (q.2.2.first + k) (by omega)]) (d k u v)
    refine ⟨congrArg Dya.rat (old q m _ (.head _) (p q m).second.S.1), i.2.1 ▸ a.congr (Bf16.Entry.second_mem (p q m).entry) d,
      ((Trio.short_iff (p q m)).2 θ' η T' r).2 (.trans ?_ (b.trans (spell_congr fun k _ => (d _ (Nat.zero_le _) ?_).symm)))⟩
    · unfold Site.V.bits; rw [at_congr (θ' := θ) (fun _ _ => rfl) (off _ ((p q m).same.1 ▸ Z.2.2.2.2))]
    · simp only [Bf16.Entry.width, Bf16.Entry.k1, Bf16.Entry.room]; omega
  refine ⟨(laid _ _ _ T' r).2 fun q m => (strict q m).2.1.laid, fun q m => ?_, fun q m => (strict q m).2.2, fun q m a i => ?_⟩
  · obtain ⟨a, b, -⟩ := strict q m; have i := (p q m).its; have := b.phi
    exact ⟨by rw [Site.V.Gridded, a, i.2.1]; exact ((each η r).2 q m).1, by rw [(p q m).second.psi.2.2 _ η r (T'.whole _ _), a]; exact b.near,
      by simp [Site.V.Masked, i], fun _ => a ▸ ⟨abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩, by simp [i, Bf16.Entry.second], fun _ => b⟩⟩
  · obtain ⟨_, -, x⟩ := exists_related (p q m).masks.flip i
    exact (old q m a (.tail _ i) x.1).trans (((each η r).2 q m).2 a i)
theorem gives_seconds {xs cs ws} (F : Forall₂ (SiteCopied y t far σ) xs cs) (G : Forall₂ (fun x w => w.Laid ∧ w.table = g ∧ w.entry = x.entry.second) xs ws)
    (old : ∀ c ∈ cs, ∀ a ∈ (c.1.psi + two.V (-1)) :: c.2, ∀ i ∈ Tensor.reads.V a, i < g.table.id) :
    Gives ((cs.zip ws).forM (fun q => Site.equals.V q.2 (q.1.1.psi + two.V (-1)) none) s r) n fun o _ => ∃ l : List _, (∀ q ∈ l, Trio y t far σ g q) ∧
      xs = l.map (·.1) ∧ cs = l.map (·.2.1) ∧ ws.map (·.first) = l.map (·.2.2.first) ∧ zipWith (short ·.1 ·) cs ws = l.map (fun q => short q.2.1.1 q.2.2) ∧
      (∀ θ η, (∀ w ∈ ws, w.entry.Laid (w.bits θ η)) ↔ ∀ q ∈ l, q.2.2.entry.Laid (q.2.2.bits θ η)) ∧
      o.1.2 = { s with all := (l.map (·.2.2)).reverse ++ s.all } ∧ o.2 = r := by
  induction F generalizing ws s n with
  | nil => cases G; exact .pure ⟨[], by simp⟩
  | cons p _ ih =>
    obtain _ | ⟨a, G⟩ := G
    refine (makes_summing a.1 (a.2.2 ▸ Bf16.Entry.second_mem p.entry) n).bind ?_
    rintro _ _ - ⟨psi, rfl, k⟩
    refine (ih G fun c m => old c (.tail _ m)).mono ?_
    rintro _ _ - ⟨l, b, rfl, rfl, c, d, e, f, h⟩
    exact ⟨(_, _, _) :: l, forall_mem_cons.2 ⟨⟨p, k ((Has.self (θ := 0) p.copy.psi.1).add has_two).1 none nofun, ⟨a.2.1, a.2.2, rfl, rfl⟩,
      old _ (.head _)⟩, b⟩, rfl, rfl, congrArg _ c, congrArg _ d, fun θ η => by rw [forall_mem_cons, forall_mem_cons, e]; rfl, by simp [f], h⟩
theorem sited {α} {R : Site.V → Prop} {E : α → Bf16.Entry} {xs fs ys} (h : Forall₂ (fun q y => y.Laid ∧ y.table = t ∧ (y.entry, y.first) = q ∧ R y)
    ((xs.map E).zip fs) ys) (e : fs.length = xs.length) : Forall₂ (fun x y => y.Laid ∧ y.table = t ∧ y.entry = E x) xs ys ∧ ys.map (·.first) = fs := by
  induction xs generalizing fs ys with
  | nil => cases h; exact ⟨.nil, (length_eq_zero_iff.1 e).symm⟩
  | cons x xs ih =>
    obtain _ | ⟨f, fs⟩ := fs; · cases e
    obtain _ | ⟨p, h⟩ := h; have := ih h (by simpa using e); have k := Prod.mk.inj p.2.2.1
    exact ⟨.cons ⟨p.1, p.2.1, k.1⟩ this.1, congrArg₂ _ k.2 this.2⟩
theorem made_then {α β} {m : V α} {k : α → XV β} {P R} (h : Makes m P) (g : ∀ a n', n ≤ n' → P a → Gives (k a s r) n' R) :
    Gives ((StateT.lift (StateT.lift m) >>= k : XV β) s r) n R := (h n).bind g
theorem Keeps.run {α u} {m : CopyingV α} {P} (h : Keeps t u far σ m P) : Makes (m.run' []) P := (h [] nofun).bind fun _ p => .pure p.2
theorem gives_copySites (P : Plated first all ys) (m : y ∈ ys) (free : y.hashed = false) (card : t.card = Model.card) (h : Between all s r n)
    (sites : Site.on.V s.all y.toGrid = Site.on.V all y.toGrid) (L : Leads link t y.toGrid far σ) (old : ∀ i ∈ t.table.id :: ids ys, i < n) :
    Gives (copySites.V y t link s r) n fun o n' => ∃ z more g, Copied first all y far σ o.1.1 z more ∧ o.1.1.toGrid = t ∧ n ≤ z.id ∧
      o.1.2 = { s with all := more ++ s.all, unchecked := s.unchecked ++ [g] } ∧
      o.2 = { r with tables := r.tables ++ [z], unhashed := r.unhashed ++ [g] } ∧
      ∀ named, Between all { o.1.2 with copies := s.copies ++ [o.1.1], named } o.2 n' := by
  obtain ⟨G, low, plain, lies, C⟩ := P.tables y m; obtain ⟨-, C, width⟩ := C.resolve_left (by simp [free])
  have site x (k : x ∈ Site.on.V all y.toGrid) := P.sites x (mem_on.1 k).1
  have seen : ∀ i ∈ t.table.id :: (Site.on.V all y.toGrid).flatMap (·.reads), i < n := forall_mem_cons.2
    ⟨old _ (.head _), forall_mem_flatMap.2 fun x k i j => (h.sites x (h.all (mem_on.1 k).1)).2.2 i (.tail _ j)⟩
  refine gives_next (m := sitesOf.V _) (Q := fun o k => o = ((Site.on.V all y.toGrid, s), r)) (.pure (by rw [sites])) ?_; rintro _ _ le rfl
  refine gives_next (Q := fun o k => o = ((s, s), r)) (.pure rfl) ?_; rintro _ n₀ le₀ rfl; replace le₀ := le.trans le₀; dsimp only
  refine gives_next (gives_entryNamed ⟨h.numbered.1, fun u k => (h.numbered.2 u k).trans_le le₀⟩ (fun v k => L.own.2.1 v (by
    simp only [Grid.axes.V, Grid.place.V, mem_append, mem_cons, not_mem_nil] at k ⊢; tauto))
    (forall_mem_map.2 (forall_mem_map.2 fun x k => Bf16.Entry.second_mem (site x k).2.1))) ?_
  rintro ⟨⟨ws, _⟩, _⟩ n₁ le₁ ⟨g, R, name, E, id, rfl, rfl, laid⟩
  obtain ⟨W, firsts⟩ := sited (map_map ▸ E.sites :) (by simp [starts])
  obtain _ | ⟨w, ws⟩ := ws; · exact .fail
  obtain rfl : w.table = g := (E.site (.head _)).2.1
  have fresh u k : Ruled.V.id u < w.table.table.id := (h.numbered.2 u k).trans_le (le₀.trans id.1)
  refine gives_lift (gives_change rfl (fun u k => (fresh u k).ne) rfl) ?_; rintro ⟨_, _⟩ n₂ le₂ rfl
  refine made_then (makes_sitesOn ⟨L.own, L.masks⟩ (((congrArg _ map_map).trans width).trans_le L.width)
    (forall_mem_map.2 fun x k => (site x k).1.entry)) fun us n₃ le₃ U => ?_
  rw [map_map, Function.comp_def, ← C, zip_map', forall₂_map_left_iff] at U
  refine made_then (Keeps.run (t := t) (u := y.toGrid) (far := far) (σ := σ) (.mapM (R := fun q => SiteCopied y t far σ q.1) fun q k => ?_))
    fun cs n₄ le₄ S => made_then .require fun _ n₅ le₅ p => ?_
  · have u := forall₂_zip U k; have x := (of_mem_zip k).1; have e := Prod.mk.inj u.2.2.1
    exact PairedUp.copySite ⟨(site _ x).1, (site _ x).2.1, lies _ x, u.1, u.2.1, e⟩ u.2.2.2.2 (site _ x).2.2.1
      (L.restricts (L.restricts fun _ _ _ _ _ => .fail))
  rw [← forall₂_map_left_iff (f := Prod.fst), map_fst_zip U.length_eq.le] at S
  simp only [decide_eq_true_eq, all_eq_true] at p
  refine gives_next (gives_seconds S W fun c k a j i u => (seen i (p.1 c k a j u)).trans_le (le₀.trans id.1)) ?_
  rintro ⟨⟨_, _⟩, _⟩ n₆ le₆ ⟨l, T, xs, rfl, a, b, d, rfl, rfl⟩
  erw [b] at p ⊢; rw [flatMap_map]
  have top : w.table.table.id < n₆ := by omega
  have Z := E.fields.good
  refine .pure ⟨_, _, _, (fun (K : Copied ..) => ⟨K, rfl, le₀.trans id.1, rfl, rfl, fun _ => ?_⟩) (copied T L ⟨G, low, plain, free⟩ xs.symm
    (by rw [← a, firsts, xs, map_map, map_map]; rfl) ⟨{ Z with }, rfl, E.fields.hashed, by simp [Grid.axes.V, Grid.place.V, E.axes, card, L.flat],
      (old _ (.head _)).trans_le (le₀.trans id.1)⟩ (fun θ c η t r => ?_) (fun q k => forall_mem_cons.2 ⟨p.2 _ (mem_map_of_mem k), fun c j =>
      subset_cons_of_subset _ (p.1 _ (mem_map_of_mem k) c ((T q k).its.2.2.1 ▸ j))⟩) name)⟩
  · exact .trans ⟨fun x => ⟨x.1, x.2, x.3⟩, fun x => ⟨x.1, x.2, x.3⟩⟩ ((laid θ c η r).trans ((and_iff_right (t.whole _ _)).trans (d θ η)))
  have le : n ≤ n₆ := by omega
  have reads i k : i < n₆ := (mem_cons.1 (K.reads i k)).elim (· ▸ top) fun k => (seen i k).trans_le le
  refine ⟨h.cached, h.exact, h.rules, subset_append_of_subset_right _ h.all, forall_mem_append.2 ⟨fun x k => ?_, fun x k =>
    (h.sites x k).imp_right (.imp_right fun u i j => (u i j).trans_le le)⟩, by simp [ids, h.unchecked], by simp [ids, h.unhashed],
    ⟨?_, forall_mem_append.2 ⟨fun u k => (fresh u k).trans top, forall_mem_singleton.2 top⟩⟩, forall_mem_append.2 ⟨h.tables, forall_mem_singleton.2
      ⟨⟨{ Z with }, nofun, nofun, rfl⟩, E.fields.hashed, E.plain.2, E.axes.1, rfl, rfl⟩⟩, forall_mem_append.2 ⟨fun c k a j =>
      (h.copies c k a j).imp_right fun u i j => (u i j).trans_le le, forall_mem_singleton.2 fun a j =>
      ⟨?_, fun i u => reads i (mem_append_right _ (mem_flatMap.2 ⟨a, j, u⟩))⟩⟩⟩
  · obtain ⟨q, j, rfl⟩ := mem_map.1 (mem_reverse.1 k)
    exact ⟨(T q j).second, .inr (T q j).its.2.2.2, forall_mem_cons.2 ⟨K.its _ k ▸ top, fun i u => reads i (mem_append_left _ (mem_flatMap.2 ⟨_, k, u⟩))⟩⟩
  · rw [ids, map_append]; exact nodup_append.2 ⟨h.numbered.1, nodup_singleton _, forall_mem_map.2 fun u k => forall_mem_singleton.2 (fresh u k).ne⟩
  · exact forall_mem_append.2 ⟨forall_mem_map.2 fun q k => (Trio.short_iff (T q k)).1,
      forall_mem_flatMap.2 fun q k a j => (exists_related (T q k).masks.flip j).choose_spec.2.1⟩ a j
end Readable.Direct.Dy
