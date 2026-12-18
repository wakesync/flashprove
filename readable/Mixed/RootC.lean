-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root C of a stage with houses. -/
import Mixed.Later
import Mixed.RootGrams
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
attribute [local irreducible] prime
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem wp_ownGram (fine : γ.Fine w) (X : Wide F) {t : Placed.V} (plain : t.toTable.Plain) :
    wp (liftO (.lift (entryConstraints.V t.toTable (Table.rows.V t.toTable) (Table.chunks.V t.toTable : ℤ)))) w fun G w' => ∃ μ,
      γ.Step w r { γ with μ } w' r (OnOwnGram x X t) ∧ w'.1 = w.1 ∧ w'.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
      Boxed μ G fun l => x.layout.gram X t.slab (l.getD 0 0) (l.getD 1 0) := by
  have f := fine.low.o; let v := boxed t.slab.rows (x.layout.gram X t.slab)
  refine wp_fromP (wp_mono (wp_entryConstraints _ _ _ f.state.1 (fun k m => Nat.even_iff.1 (f.pending k m).1) plain.zeros.1
    (w.2.s.worth γ.μ + (w.2.o.worth γ.μ + γ.rider w r + 0)) v) ?_)
  rintro G s ⟨⟨shape, -, odd, new, fixed⟩, definite, δ, g, -, luck⟩
  have k := (g.toKeeps γ.μ).update new v
  have step := fine.stepP (P := OnOwnGram x X t) (r := r) (a := 0) (b := 0) g k (fun k e => Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..)
    fun e => (luck sure (by rw [g.worth, f.state.1.worth k, Function.update_self] at e; linear_combination e)).imp_right fun u =>
      ⟨definite, u.congr (slots_fit plain) plain.zeros.1 fun i m j n => (boxed_at m n).symm⟩
  exact ⟨_, add_zero r ▸ step, rfl, fixed, shape, fun l => by rw [Function.update_self, shape]; rfl⟩
theorem Within.onGrams (h : Within x γ w) {X t} (m : t ∈ x.tables) (on : OnOwnGram x X t) : OnGrams x X t := fun θ bits j1 h1 j2 h2 a ha card hc lane hl => by
  obtain ⟨laid, ok, cards, -⟩ := h.laid; have plain := (h.tables t m).1
  rw [region_none h.bare]
  exact .congr (slots_fit plain) plain.zeros.1 (fun row hr => (bits _ h1 _ h2 _ ha _ hc _ hl row hr).1) ((keeps_columns (fun _ a _ b _ d _ e _ f _ k =>
    have u := bits _ a _ b _ d _ (cards ▸ e) _ f _ k; u.1 ▸ u.2) (slots_fit plain) plain.zeros.1 (cards ▸ on.1) (cards ▸ few_entries laid ok m plain)).1
    (by rw [cards]; exact_mod_cast on.2) _ h1 _ h2 _ ha _ (cards ▸ hc) _ hl)
/-- The usual step, but for what the entry constraints give. -/
theorem wp_rootBare {sheet P} {R : ℕ → Prop} (fine : γ.Fine w) (bare : x.regions = []) (D : Wide F)
    (chain : x.chain.Drawn x.layout ∧ (x.chain.sifting c).Lucky x.layout D (2 ^ 49))
    (few : c * (x.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum < 2 ^ 37) (plain : ∀ t ∈ x.tables, t.toTable.Plain)
    (shows : WillShow x.fingerprint γ.θ γ.Ω w.2.b P) (printed : ∀ f ∈ x.fingerprint, ∀ y ∈ f.tables, R y.toTable.id) :
    wp (Stage.rootC.V x sheet []) w fun y w' => ∃ γ', γ.Step w r γ' w' r (x.layout.Entries D (Small (16 * 2 ^ 49)) ∧ P) ∧ (w.1.onU = none ∧ w'.1.onU = none) ∧
      List.Forall₂ (fun t z => w'.2.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ Boxed γ'.μ z fun l =>
        x.layout.values D t.slab ((x.chain.sifting c).v y.onSums) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) x.tables y.chained ∧
      ∀ id z, w'.1.Has id z → w.1.Has id z ∨ R id := by
  obtain ⟨S, u⟩ := w
  unfold Stage.rootC.V
  refine wp_bind (wp_get (wp_bind (wp_fromP (wp_require fun closed => wp_bind (wp_fromP (wp_pure (wp_bind (wp_get ?_))))))))
  replace closed : S.onU = none := by simpa using closed
  refine wp_then (fine.spec spec_addPool r) ?_
  rintro _ _ ⟨μ₁, o₁, s₁, rfl, -, k₁⟩
  refine wp_then (wp_layRootC (r := r) k₁.fine shows) ?_
  rintro f₂ _ ⟨μ₂, b, o₂, s₂, rfl, k₂, shows, rel₂⟩
  dsimp only at k₂ shows
  refine wp_bind (wp_get ?_)
  extract_lets rest
  have start : SinceO _ _ r _ := ⟨_, _, _, rfl, .refl k₂.fine, fun _ => id⟩
  suffices ∀ v, SinceO _ _ r v → wp (rest ()) v _ from wp_ite (fun _ => wp_bind (wp_get (wp_bind (wp_fromP (wp_pure
    (wp_then (start.quiet spec_addSpare fun _ _ _ _ _ _ _ => id) fun _ v d => this v d.1)))))) fun _ => this _ start
  refine fun v d => wp_then (wp_mapM_each _ _ d fun n _ v d => wp_bind (wp_fromP (wp_ghost (wp_mono (d.spec (facts := fun z _ => z.entry = id ∧ Even z.key ∧ z.shape = [n.1])
    fun _ _ _ => spec_addShared.mono fun _ _ _ _ _ _ d => ⟨d.1.2.2.2.1 ▸ fun _ => id, d.2⟩) fun _ _ d => ⟨d.2.2, d.1⟩))))
    fun more v ⟨_, d⟩ => wp_bind (wp_fromP (wp_ghost (wp_then (d.spec (facts := fun Z o => Z.Picks ∧ Z.shape = [c, 16 * 12 / c, 12] ∧
      ⟨sheet, Z, chainWidth x.tables, none⟩ ∈ o.bounded) fun _ _ _ => spec_addChain.mono fun _ _ _ _ _ _ d => by simp [d])
    fun Z v ⟨d, _, picks, shape, waits⟩ => wp_then (d.quiet spec_commit fun _ _ _ _ _ _ _ => And.left) ?_)))
  rintro _ _ ⟨⟨μ₃, o₃, s₃, rfl, k₃, sub⟩, sub'⟩
  replace waits := sub' waits
  refine wp_then (P := fun f v => ∃ s, v = All.withO (All.withB (S, u) b o₃ s₃) o₃ s ∧ Ghost.Step _ _ r _ v r ∧ Option.Rel (·.Like ·) f₂ f ∧
    ∀ g ∈ f, g.Placed o₃ ∧ g.Pointed μ₃ γ.Ω (g.shown γ.θ) b s) (wp_optionMapM (fun e => ⟨_, rfl, .refl k₃.fine, by rw [e]; exact .none, fun _ m => by cases m⟩) fun g e => ?_) ?_
  · subst e; generalize x.fingerprint = f at rel₂
    cases rel₂; rename_i placed
    exact wp_mono (wp_stagePoint k₃.fine γ.θ (placed.2.imp_right (.imp fun _ => .imp_left (sub ·)))) fun _ _ ⟨s, a, b, d, e⟩ =>
      ⟨s, a, b, .some d, fun _ m => by cases m; exact e⟩
  rintro f₄ _ ⟨s₄, rfl, k₄, rel₄, ready⟩
  refine wp_bind (wp_fromO (wp_mono (wp_chainTest rfl chain.1 picks.linear D (Ghost.rider { γ with μ := μ₃ } (S, u) r + 0) k₄.fine.low.o) ?_))
  rintro ⟨zs, onSums⟩ ⟨o₅, s₅⟩ ⟨ν, μ₅, l₅, -, keeps, f₅, bounded, chained, back⟩
  have k₅ := k₄.fine.stepO l₅ keeps f₅ back
  rw [add_zero] at k₅
  refine wp_then (wp_keepClaims (r := r) k₅.fine (shows.like rel₄) fun g m => ⟨(ready g m).1.imp_right (bounded ▸ id),
    (ready g m).2.stable (ready g m).1.1 k₄.fine.low.b.toShaped fun k _ => keeps k⟩) ?_
  rintro _ w₆ ⟨γ₆, k₆, onU, has⟩
  have box {γ γ' : Ghost} {w w' r P} (g : γ.Step w r γ' w' r P) {G : SecretV} {v} (m : w.2.s.Fixed G.key) (b : Boxed γ.μ G v) :
    w'.2.s.Fixed G.key ∧ Boxed γ'.μ G v := (g.later.low.keeps _ m).imp_right fun e l => (congrFun e l).trans (b l)
  refine wp_then (wp_mapM (fun l ls v => ∃ γ', γ₆.Step w₆ r γ' v r (∀ t ∈ l, OnOwnGram x D t) ∧ v.1 = w₆.1 ∧ List.Forall₂ (fun t l =>
    ∃ G : SecretV, l = [G] ∧ v.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
      Boxed γ'.μ G fun l => x.layout.gram D t.slab (l.getD 0 0) (l.getD 1 0)) l ls) ⟨_, by simpa using Ghost.Step.refl k₆.fine, rfl, .nil⟩ ?_) ?_
  · rintro l t _ ls ⟨S', v⟩ e ⟨γ', k, same, all⟩
    rw [region_none bare]
    refine wp_then (wp_ownGram (r := r) k.fine _ (plain t (by simp [e]))) fun G _ ⟨μ, k', same', new⟩ => wp_pure ⟨_, ?_, same'.trans same,
      List.rel_append (all.imp fun _ _ ⟨G, a, b, d, e⟩ => ⟨G, a, (box k' b e).1, d, (box k' b e).2⟩) (.cons ⟨G, rfl, new⟩ .nil)⟩
    simpa only [List.forall_mem_append, List.forall_mem_singleton] using k.trans k'
  rintro grams w₇ ⟨γ₇, k₇, same, grams⟩
  rw [add_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at k₁
  have k := (((k₁.trans k₂).trans (k₃.trans k₄)).trans k₅).trans (k₆.trans k₇)
  have closed' : w₇.1.onU = none := same ▸ onU.trans closed
  refine wp_pure ⟨γ₇, ⟨k.later, k.fine, fun H => ?_⟩, ⟨closed, closed'⟩,
    chained.imp fun t z ⟨a, _, _, _, b, d⟩ => (box (k₆.trans k₇) b fun l => by rw [a]; exact congrFun d l).elim (⟨·, a, ·⟩),
    fun id z m => (has id z (same ▸ m)).imp_right fun ⟨g, m, t, a, e⟩ => ?_⟩
  · obtain ⟨old, ⟨-, right, range⟩, print, -⟩ := k.holds H
    exact ⟨old, chain_small chain.1.fits.cards chain.2 (Nat.size_le.2 (by rw [mul_assoc]; unfold cardCount at few; omega)) shape right (range _ waits rfl), print⟩
  · cases m; cases rel₄; generalize e' : x.fingerprint = f at rel₂
    cases rel₂; rename_i p _ q; exact e ▸ printed _ e' t (q.1.1 ▸ p.1 ▸ a)
def _root_.Readable.Placed.V.bare (t : Placed.V) : Placed.V :=
  ⟨{ t.toTable with rules := [], zeros := 0, slots := Table.rows.V t.toTable, width := 1, coded := [], hashed := false }, t.first⟩
def _root_.Readable.Stage.V.bare (x : Stage.V) : Stage.V := { x with tables := x.tables.map (·.bare) }
theorem bare_rows {t : Placed.V} (h : t.toTable.Plain) : Table.rows.V t.bare.toTable = Table.rows.V t.toTable ∧ t.bare.slab = t.slab ∧ t.bare.toTable.Plain := by
  have : Table.rows.V t.bare.toTable = Table.rows.V t.toTable := by
    have := h.align
    simp only [Table.rows.V, Placed.V.bare, roundUp, mul_one]; generalize ceilDiv (t.toTable.slots * _) _ = n
    rw [ceilDiv, Nat.add_sub_assoc this, mul_comm n, Nat.mul_add_div this, Nat.div_eq_of_lt (by omega), add_zero, mul_comm]
  exact ⟨this, by simp only [Placed.V.slab, Table.V.slab, this]; rfl, h.paged, (absurd rfl ·), h.align, Nat.zero_le _, fun _ => rfl⟩
theorem bare_layout (h : ∀ t ∈ x.tables, t.toTable.Plain) : x.bare.layout = x.layout ∧ (x.bare.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable) =
    x.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable := by
  simp only [Stage.V.layout, Stage.V.bare, layoutOf, List.map_map, Function.comp_def]
  exact ⟨by rw [List.map_congr_left fun t m => (bare_rows (h t m)).2.1], List.map_congr_left fun t m => by rw [(bare_rows (h t m)).1]; rfl⟩
theorem Within.bitsOf (h : Within x γ w) (near : x.Near γ w) (small : x.layout.Entries (x.decoded γ w) (Small (16 * 2 ^ 49)))
    (diag : ∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals (x.decoded γ w) t i = x.layout.gram (x.decoded γ w) t i i) :
    x.layout.Entries (x.decoded γ w) Bit := by
  obtain ⟨-, ok, cards, -⟩ := h.laid
  have few := (laid_sizes h.laid.1).1
  refine bits_of_totals (e := Matrix.errorsOf x.A.g) (R := 16 * 2 ^ 49) (Y := x.layout.laid γ.ref) ok
    ((congrArg (x.layout.Close _ · _) (dif_pos near)).mpr near.choose_spec.2) (fun t j1 j2 a m card hc row hr lane hl => ?_) small diag ?_
  · obtain ⟨t, u, rfl⟩ := List.mem_map.1 m.1
    have := (h.tables t u).2.1
    rw [ok.part_laid m, if_pos hr]
    unfold Table.V.Refers at this; split at this
    · exact (congrArg Bit (congrFun this _)).mpr (under_bit ..)
    · exact (this.2 _ m.2.1 _ m.2.2.1 _ m.2.2.2 _ (cards ▸ hc) _ hl row hr).1
  · have half : x.layout.half ≤ 8 := (Nat.le_mul_of_pos_left _ (by have := ok.sides; omega)).trans (cards.trans_le few)
    have : Matrix.errorsOf x.A.g ≤ 4973 := by unfold Matrix.errorsOf; split_ifs <;> omega
    exact (Nat.mul_le_mul this (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ half))).trans_lt (by norm_num)
theorem Lodges.decodes {n} (h : Lodges l x n) : x.decoded (γ.inner l) w = x.decoded γ w ∧ (x.Near (γ.inner l) w ↔ x.Near γ w) := by
  have : x.layout.laid (γ.inner l).ref = x.layout.laid γ.ref := by
    funext _ _ _ _ _
    refine congrArg List.sum (List.map_congr_left (List.forall_mem_map.2 fun t m => ?_))
    have : (γ.inner l).ref t.slab.id = γ.ref t.slab.id := if_neg fun ⟨y, u, e⟩ => (h.apart.2 y u).2.2 t m e.symm
    simp only [Slab.entry, this]
  unfold Stage.V.decoded Stage.V.Near; rw [this]; exact ⟨rfl, .rfl⟩
theorem Lodges.isHouse {n} (h : Lodges l x n) (once : (x.tables.map (·.toTable.id)).Nodup) {t} (m : t ∈ x.tables) {X}
    (e : l.houses.find? (·.toTable.id = t.toTable.id) = some X) : X ∈ l.houses ∧ t.toTable = X.toTable := by
  have u := List.mem_of_find?_eq_some e; obtain ⟨s, k, is⟩ := List.mem_map.1 (h.houses X u).2.1
  exact ⟨u, List.inj_on_of_nodup_map once k m (by rw [is]; simpa using List.find?_some e) ▸ is⟩
theorem Lodges.hasTable {n} (h : Lodges l x n) {X} (u : X ∈ l.houses) : ∃ t ∈ x.tables, t.toTable = X.toTable ∧ l.houses.find? (·.toTable.id = t.toTable.id) = some X := by
  obtain ⟨t, k, is⟩ := List.mem_map.1 (h.houses X u).2.1
  obtain ⟨Z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun Z : House.V => Z.toTable.id = t.toTable.id).2 ⟨X, u, by simp [is]⟩)
  exact ⟨t, k, is, List.inj_on_of_nodup_map h.once (List.mem_of_find?_eq_some e) u (by simpa [is] using List.find?_some e) ▸ e⟩
/-- What the entry constraints give of a table. -/
def RulingIn (σ : Sides) (l : Lodging.V) (x : Stage.V) (D : Wide F) (t : Placed.V) : Prop := (l.houses.find? (·.toTable.id = t.toTable.id)).elim (OnOwnGram x D t) fun X =>
  X.Definite ∧ X.trace σ x.layout D t.slab = 0 ∧ ∀ y ∈ X.tenants, X.Ruled y (X.gram σ x.layout D t.slab y)
theorem BegunIn.clean (h : BegunIn σ l x γ w) (near : x.Near γ w) (small : x.layout.Entries (x.decoded γ w) (Small (16 * 2 ^ 49)))
    (diag : ∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals (x.decoded γ w) t i = x.layout.gram (x.decoded γ w) t i i)
    (ruled : ∀ t ∈ x.tables, RulingIn σ l x (x.decoded γ w) t) : x.CleanIn σ l γ.θ := by
  obtain ⟨e, n⟩ := h.toLodges.decodes (γ := γ) (w := w)
  obtain ⟨laid, ok, cards, -⟩ := h.within.laid
  have bits := h.within.bitsOf (n.2 near) (e ▸ small) (e ▸ diag)
  have switched : γ.θ = _ := h.within.switch
  rw [e] at bits switched; generalize x.decoded γ w = D at *
  have house t (m : t ∈ x.tables) X (f : l.houses.find? (·.toTable.id = t.toTable.id) = some X) := let ⟨u, is⟩ := h.toLodges.isHouse (of_decide_eq_true laid).2.2.2.2.2.2.2 m f
    (h.houses X u).1.cleans (θ := γ.θ) (x := x) is cards (few_entries laid ok m (h.within.tables t m).1) (h.lodges X u)
      (fun _ a _ b _ d _ f _ g => bits _ _ _ _ ⟨List.mem_map_of_mem m, b, by simp [Placed.V.slab, Table.V.slab, is, (h.houses X u).1.sizes.1], d⟩ _ (cards ▸ a) _ g _ f)
      (fun _ a _ b _ d _ f _ g => switched ▸ ok.entry_switch (t := t.slab) ⟨List.mem_map_of_mem m, b,
        by simp [Placed.V.slab, Table.V.slab, is, (h.houses X u).1.sizes.1], d⟩ (cards ▸ a) g f) (cards ▸ ok.cards_pos) (by have := ruled t m; rwa [RulingIn, f] at this)
  refine ⟨h.within.clean (n.2 near) (e ▸ small) (e ▸ diag) fun t m => h.within.onGrams m (e ▸ ?_), fun X u => ?_⟩
  · cases f : l.houses.find? (·.toTable.id = t.toTable.id) with
    | none => have := ruled t m; rwa [RulingIn, f] at this
    | some X => exact (house t m X f).1
  · obtain ⟨t, m, is, f⟩ := h.toLodges.hasTable u
    refine (house t m X f).2.imp_left fun k => k ?_
    have : γ.θ t.slab.id = _ := switched ▸ ok.switch_mem (List.mem_map_of_mem m)
    rw [House.V.id, ← is, ← cards]; exact (congrArg _ this).trans ((KL.clip_clip ..).trans this.symm)
theorem wp_housedRootC {sheet} (fine : γ.Fine w) (h : BegunIn σ l x γ w) (bits : l.bits.isSome) (settled : l.owed = [] ∧ l.veiled = none) :
    wp (Housed.rootC.V x sheet) (l, d, w) fun y p => ∃ γ' s, let w' := p.2.2
      p.1 = { l with s, owed := l.all.map (·.toTenancy.bit) } ∧ p.2.1 = d ∧ w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧
      (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧ (γ'.Holds w' r → γ.Holds w r) ∧ RootedIn σ p.1 x γ' w' y ∧
      ∀ id z, w'.1.Has id z → w.1.Has id z ∨ (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id := by
  obtain ⟨P, debt, shows⟩ := h.print
  obtain ⟨laid, ok, cards, -⟩ := h.within.laid
  have plain t m := (h.within.tables t m).1; obtain ⟨L, sizes⟩ := bare_layout plain
  let D := x.decoded γ w; let γ₀ : Ghost := { γ with debt := True }
  have swap {γ : Ghost} {w : All} (f : γ.Fine w) (d) : Ghost.Fine { γ with debt := d } w := f.riders d _ _ f.plain
  unfold Housed.rootC.V
  refine wp_bind (wp_lift (wp_lift (wp_mono (wp_rootBare (x := x.bare) (r := r) (R := fun id => (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id) (swap fine True) h.within.bare D (L ▸ h.chain) (sizes ▸ (laid_sizes laid).2)
    (List.forall_mem_map.2 fun t m => (bare_rows (plain t m)).2.2) shows h.printed) ?_)))
  rintro y w₁ ⟨γ₁, k₁, ⟨shut, closed⟩, chained, has⟩
  rw [L] at k₁ chained
  let owed := l.all.map (·.toTenancy.bit)
  refine wp_bind (wp_get ?_)
  rw [show List.flatMap _ l.houses = owed from (List.map_flatMap ..).symm]
  refine wp_bind (wp_lift (wp_lift (wp_fromP (wp_mono (wp_newSecret k₁.fine.low.o.state.1) ?_))))
  rintro S s₂ ⟨g, shape, whole, odd, low, high⟩
  let v : Values := fun i => if InBox i S.shape then if owed.min?.get! ≤ i.getD 0 0 then σ.val (i.getD 0 0) (i.getD 1 0) else 0 else 0
  have keeps := (g.toKeeps γ₁.μ).update (fun m => m.1.not_ge low) v
  have k₂ := k₁.fine.stepP (r := r) (a := 0) (b := 0) (P := True) g keeps (fun k e => Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..)
    fun e => ⟨by rwa [g.worth, k₁.fine.low.o.state.1.worth keeps, Pi.zero_apply, add_zero] at e, trivial⟩
  rw [add_zero] at k₂
  have fixed : s₂.Fixed S.key := ⟨high, fun m => (k₁.fine.low.o.pending _ (g.pending ▸ m)).2.not_ge low⟩
  set γ₂ : Ghost := { γ₁ with μ := Function.update γ₁.μ S.key v }; set w₂ := w₁.withO w₁.2.o s₂
  let l' : Lodging.V := { l with s := S, owed }
  have box {γ γ' : Ghost} {w w' r P} (g : γ.Step w r γ' w' r P) {G : SecretV} {v} (m : w.2.s.Fixed G.key) (b : Boxed γ.μ G v) :
    w'.2.s.Fixed G.key ∧ Boxed γ'.μ G v := (g.later.low.keeps _ m).imp_right fun e l => (congrFun e l).trans (b l)
  let Is (γ : Ghost) (w : All) (G : SecretV) (n : ℕ) (v : ℕ → ℕ → F) := w.2.s.Fixed G.key ∧ G.shape = [n, n] ∧ Boxed γ.μ G fun i => v (i.getD 0 0) (i.getD 1 0)
  refine wp_bind (wp_modifyGet (wp_then (wp_mapM (fun ts ls p => p.1 = l' ∧ p.2.1 = d ∧ ∃ γ', γ₂.Step w₂ r γ' p.2.2 r (∀ t ∈ ts, RulingIn σ l x D t) ∧ p.2.2.1 = w₁.1 ∧
    List.Forall₂ (fun t => Grams σ l x t D (Is γ' p.2.2)) ts ls) ⟨rfl, rfl, _, by simpa using Ghost.Step.refl k₂.fine, rfl, .nil⟩ ?_) ?_))
  · rintro ts t _ ls ⟨_, _, u⟩ e ⟨rfl, rfl, γ', k, same, all⟩
    have m : t ∈ x.tables := by simp [e]
    have next {γ'' u' Gs} (k' : γ'.Step u r γ'' u' r (RulingIn σ l x D t)) (same' : u'.1 = u.1) (new : Grams σ l x t D (Is γ'' u') Gs) := And.intro
      (show γ₂.Step w₂ r γ'' u' r (∀ a ∈ ts ++ [t], RulingIn σ l x D a) by simpa only [List.forall_mem_append, List.forall_mem_singleton] using k.trans k')
      (And.intro (same'.trans same) (List.rel_append (all.imp fun _ _ q => q.mono fun _ _ _ b => ⟨(box k' b.1 b.2.2).1, b.2.1, (box k' b.1 b.2.2).2⟩) (.cons new .nil)))
    refine wp_bind (wp_bind (wp_get (wp_pure ?_)))
    cases f : l.houses.find? (·.toTable.id = t.toTable.id) with
    | none =>
      refine wp_bind (wp_lift (wp_lift (wp_mono (wp_ownGram (x := x) (r := r) k.fine D (plain t m)) fun G u' ⟨μ, k', same', new⟩ => wp_pure ⟨rfl, rfl, _, next
        (by rw [RulingIn, f]; exact k') same' ⟨G, [], rfl, new, by rw [f]; rfl⟩⟩)))
    | some X =>
      obtain ⟨mem, is⟩ := h.toLodges.isHouse (of_decide_eq_true laid).2.2.2.2.2.2.2 m f
      have B := (h.houses X mem).1; have o := k.fine.low.o; have own := k.later.low.keeps _ fixed
      refine wp_bind (wp_get (wp_lift (wp_lift (wp_fromP (wp_mono (wp_house (σ := σ) (L := x.layout) (D := D) (t := t) B o.state.1
        (fun k m => Nat.even_iff.1 (o.pending k m).1) ⟨whole, own.1⟩ γ'.μ (u.2.o.worth γ'.μ + γ'.rider u r) fun y n => ?_) ?_)))))
      · have b : y.toTenancy.bit ∈ owed := List.mem_map_of_mem (List.mem_flatMap.2 ⟨X, mem, n⟩)
        rw [own.2]; simp only [γ₂, Function.update_self, v, shape]
        rw [if_pos (.cons (Nat.lt_succ_of_le (le_foldl_max b 0)) (.cons (by unfold Tenancy.other; omega) .nil))]
        exact if_pos (min_le b)
      rintro _ s ⟨μ, G, more, rfl, keeps, ok, pending, definite, new, news, back⟩
      obtain ⟨a, b, d⟩ := stable o ok pending (count_le o fun i m => (keeps i m).1) fun i _ m => (keeps i m).2
      have step := k.fine.stepO (P := RulingIn σ l x D t) (r := r) (a := 0) (b := 0) (later_of fun i m => ⟨(keeps i m).1, rfl⟩) keeps a fun e =>
        (back (by linear_combination e.1 - b)).imp (fun u => ⟨by linear_combination u, d.1 e.2⟩) fun u => by rw [RulingIn, f]; exact ⟨definite, u⟩
      have rows : t.slab.rows = X.rows := congrArg Table.rows.V is
      refine ⟨rfl, rfl, _, next (add_zero r ▸ step) rfl ⟨G, more, rfl, ⟨new.1, rows ▸ new.2.1, fun i => by rw [new.2.1]; exact congrFun new.2.2 i⟩, ?_⟩⟩
      rw [f]; exact news.imp fun _ _ q => ⟨q.1, rows ▸ q.2.1, fun i => by rw [q.2.1]; exact congrFun q.2.2 i⟩
  rintro grams ⟨_, _, w₃⟩ ⟨rfl, rfl, γ₃, k₃, same, grams⟩
  have k := (k₁.trans k₂).trans k₃; have low := k.later.low
  let γ' := { γ₃ with debt := x.Near γ w ∧ ∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals D t i = x.layout.gram D t i i }
  have kept : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base := ⟨k.later.same.1, k.later.same.2.1, k.later.same.2.2.1⟩
  obtain ⟨within, decoded, near⟩ := h.within.later (γ' := γ'.inner l) { fine with onU := by have := fine.onU; rw [shut] at this ⊢; exact this } low
    ⟨kept.1, by simp only [Ghost.inner, kept], kept.2.2⟩
  rw [h.toLodges.decodes.1, h.toLodges.decodes.1] at decoded; rw [h.toLodges.decodes.2, h.toLodges.decodes.2] at near
  have keys := h.keys.keeps low.keeps; have own := k₃.later.low.keeps _ fixed
  refine wp_pure ⟨γ', S, rfl, rfl, low, kept, swap k.fine _, fun H => ?_, ⟨⟨{ h.toLodges with apart := h.apart.imp_right fun a y m => (a y m).imp_left (·.trans_le low.count) },
    k.later.riders.1 ▸ ⟨fun e => by simp [show l.bits = none from e] at bits, keys.b, fun _ => ⟨⟨Nat.odd_iff.2 odd, own.1, whole, shape⟩,
      fun i => (congrFun own.2 i).trans (congrFun (Function.update_self S.key v γ₁.μ) i)⟩, ?_, ?_⟩, kept.1 ▸ h.lodges, fun X m u => ?_⟩, within,
    ⟨same ▸ closed, settled.2⟩, h.chain.1, rfl, decoded ▸ grams, decoded ▸ ?_, fun a b _ => ⟨near.1 a, by rw [decoded] at b; exact b⟩⟩, fun id z m => has id z (same ▸ m)⟩
  · obtain ⟨old, ⟨⟨small, print⟩, -⟩, ruled⟩ := k.holds ⟨H.1, k.later.same.2.2.2.2 trivial⟩
    have clean := h.clean H.2.1 small H.2.2 ruled
    exact ⟨old.1, debt.2 ⟨clean, print clean⟩⟩
  · have := keys.veiled; rw [settled.2] at this; exact fun v m => by rw [show l'.onU = [] from this] at m; cases m
  · have := keys.veiled; rw [settled.2] at this ⊢; exact this
  · obtain ⟨a, b⟩ := h.refers X m u
    refine ⟨kept.2.1 ▸ a, fun y n => ?_⟩
    obtain ⟨p, q, z⟩ := b y n
    refine ⟨kept.2.2 ▸ p, kept.2.1 ▸ low.refers q fun e => ?_, ?_⟩ <;> split at z
    exacts [z.2.2, by simp [e] at z, (if_pos ‹_›).mpr ⟨z.1, z.2.1, (low.hashed _ z.2.2).1⟩, (if_neg ‹_›).mpr z]
  · rw [Stage.V.bare, List.forall₂_map_left_iff] at chained
    exact List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 chained).imp_right fun a t z m => by
      have := a m; rw [(bare_rows (plain t (List.of_mem_zip m).1)).2.1] at this
      exact (box (k₂.trans k₃) this.1 this.2.2).elim (⟨·, this.2.1, ·⟩))
end Readable.Direct
