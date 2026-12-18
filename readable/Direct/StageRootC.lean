-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root C: chain, fingerprint and entry constraints. -/
import Direct.StageBelow
import Direct.StageChain
import Direct.RegionGrams
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
attribute [local irreducible] prime
variable [Setting] {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V} {P : Prop}
local notation "c" => cardCount

/-- What the entry constraints give of a table. -/
def OnGrams (x : Stage.V) (X : Wide F) (t : Placed.V) : Prop := ∀ θ, BitsOf x t θ X → Ruling x t θ
/-- Small entries near the references, with T = diag G and the entry constraints on G, are clean. -/
theorem Within.clean (h : Within x γ w) (near : x.Near γ w) (small : x.layout.Entries (x.decoded γ w) (Small (16 * 2 ^ 49)))
    (diag : ∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals (x.decoded γ w) t i = x.layout.gram (x.decoded γ w) t i i)
    (ruled : ∀ t ∈ x.tables, OnGrams x (x.decoded γ w) t) : x.Clean γ.θ := by
  obtain ⟨-, ok, cards, -⟩ := h.laid
  have few := (laid_sizes h.laid.1).1
  have bits := entries_iff.1 (bits_of_totals (e := Matrix.errorsOf x.A.g) (R := 16 * 2 ^ 49) (Y := x.layout.laid γ.ref) ok
    ((congrArg (x.layout.Close _ · _) (dif_pos near)).mpr near.choose_spec.2) (fun t j1 j2 a m card hc row hr lane hl => ?_) small diag ?_)
  · replace bits t (m : t ∈ x.tables) : BitsOf x t γ.θ (x.decoded γ w) := fun j1 h1 j2 h2 a ha card hc lane hl row hr =>
      have m' : t.slab ∈ x.layout.tables := List.mem_map_of_mem m
      have e := (congrFun (h.own m) _).trans (ok.entry_switch ⟨m', h1, h2, ha⟩ (cards ▸ hc) hr hl)
      ⟨e, (congrArg Bit e).mpr (bits _ m' _ h1 _ h2 _ ha _ (cards ▸ hc) _ hl row hr)⟩
    refine (clean_iff h.laid h.lodged.1 (fun R m => ⟨h.viewed m, ?_⟩) bits).2 fun t m => ruled t m _ (bits t m)
    obtain ⟨t, a, e⟩ := List.mem_map.1 (h.lodged.1.each R m).2.1
    rw [Region.V.id, ← e, (h.own a).trans (ok.switch_mem (List.mem_map_of_mem a)), cards]; exact clip_clip ..
  · obtain ⟨t, u, rfl⟩ := List.mem_map.1 m.1
    have := (h.tables t u).2.1
    rw [ok.part_laid m, if_pos hr]
    unfold Table.V.Refers at this; split at this
    · exact (congrArg Bit (congrFun this _)).mpr (under_bit ..)
    · exact (this.2 _ m.2.1 _ m.2.2.1 _ m.2.2.2 _ (cards ▸ hc) _ hl row hr).1
  · have half : x.layout.half ≤ 8 := (Nat.le_mul_of_pos_left _ (by have := ok.sides; omega)).trans (cards.trans_le few)
    have : Matrix.errorsOf x.A.g ≤ 4973 := by unfold Matrix.errorsOf; split_ifs <;> omega
    exact (Nat.mul_le_mul this (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ half))).trans_lt (by norm_num)

def All.keep (w : All) (t : Table.V) (z : RowValues.V) : All :=
  ({ w.1 with rowValues := w.1.rowValues.alter t.id fun l => some (l.getD [] ++ [z]) }, w.2)
theorem All.has_keep {t z id y} : (w.keep t z).1.Has id y ↔ w.1.Has id y ∨ id = t.id ∧ y = z := by
  simp only [All.keep, Stages.V.Has, Assoc.get?_alter]; split
  · subst id; cases w.1.rowValues[t.id]? <;> simp
  · simp [*]
variable (fine : γ.Fine w)
include fine
theorem Ghost.Fine.keep {t z} (table : z.table = t) (ok : z.Fine γ.μ γ.θ w.2.s) (new : ∀ id y, w.1.Has id y → y.z.key ≠ z.z.key) :
    γ.Step w r γ (w.keep t z) r := by
  refine ⟨{ Ghost.Later.refl (γ := γ) (w := w) with }, { fine with rows := fun id y m => ?_ }, (⟨·, trivial⟩)⟩
  simp only [All.has_keep] at m ⊢
  rcases m with m | ⟨rfl, rfl⟩
  · exact (fine.rows id y m).imp_right (.imp_right fun h i u n e => n.elim (h i u · e) fun n => (new id y m (n.2 ▸ e)).elim)
  · exact ⟨congrArg _ table, ok, fun i u n e => n.elim (fun n => (new i u n e.symm).elim) (·.2.symm)⟩
/-- The fingerprint's claims, on new row values. -/
theorem wp_keepClaims {f : Option Fingerprint.V} (shows : WillShow f γ.θ γ.Ω w.2.b P)
    (ready : ∀ g ∈ f, g.Placed w.2.o ∧ g.Pointed γ.μ γ.Ω (g.shown γ.θ) w.2.b w.2.s) :
    wp (forIn f.toList PUnit.unit fun f _ => StateT.lift (Fingerprint.claimOnRows.V f) >>= fun out =>
      forIn out PUnit.unit (fun q _ => keep.V q.1 q.2 >>= fun _ => pure (.yield ⟨⟩)) >>= fun _ => pure (.yield ⟨⟩)) w fun _ w' => ∃ γ', γ.Step w r γ' w' r P ∧ w'.1.onU = w.1.onU ∧
      ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ g ∈ f, ∃ t ∈ g.tables, t.toTable.id = id := by
  rcases f with _ | f
  · exact wp_pure ⟨_, ⟨.refl, fine, (⟨·, shows.2 fun _ m => by cases m⟩)⟩, rfl, fun _ _ => .inl⟩
  rw [Option.toList_some, List.forIn_cons]
  refine wp_bind (wp_then (wp_stageClaims (r := r) fine shows (ready f rfl).1 (ready f rfl).2) ?_)
  rintro out w₁ ⟨μ, b, s, rfl, k, tables, apart, new⟩
  refine wp_then (wp_for (fun done w' => γ.Step w r { γ with μ } w' r P ∧ w'.2.s = s ∧ w'.1.onU = w.1.onU ∧
    ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ q ∈ done, q.1.id = id ∧ q.2 = z) ⟨k, rfl, rfl, fun _ _ => .inl⟩ ?_) ?_
  · rintro done q rest w₂ rfl ⟨k', rfl, onU, has⟩
    obtain ⟨a, d, e⟩ := new q (by simp)
    have := k'.fine.keep (r := r) a d fun id y m same => (has id y m).elim (fun m => e (same ▸ (fine.rows id y m).2.1.z.2.2.1)) fun ⟨u, m, _, v⟩ => by
      rw [List.map_append, List.nodup_append] at apart
      exact apart.2.2 _ (List.mem_map_of_mem m) _ (.head _) (v ▸ same)
    refine wp_bind (wp_modifyGet (wp_pure ⟨rfl, by simpa using! k'.trans this, rfl, onU, fun id y m => ?_⟩))
    exact (All.has_keep.1 m).elim (fun m => (has id y m).imp_right fun ⟨u, m, v⟩ => ⟨u, by simp [m], v⟩) fun m => .inr ⟨q, by simp, m.1.symm, m.2.symm⟩
  · refine fun _ w₂ ⟨k, _, onU, has⟩ => wp_pure (wp_pure ⟨_, k, onU, fun id y m => (has id y m).imp_right fun ⟨q, m, e, _⟩ => ?_⟩)
    obtain ⟨t, a, b⟩ := List.mem_map.1 (tables ▸ List.mem_map_of_mem (f := Prod.fst) m :)
    exact ⟨f, rfl, t, a, b ▸ e⟩
theorem wp_gram {γ₀ w₀} (h : Within x γ₀ w₀) (X : Wide F) {t : Placed.V} (m : t ∈ x.tables) : wp (liftO (.lift (stageGrams x t))) w fun l w' =>
    ∃ μ, γ.Step w r { γ with μ } w' r (OnGrams x X t) ∧ w'.1 = w.1 ∧ List.Forall₂ (fun g G => w'.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
      Boxed μ G fun l => x.layout.gramOf X g (l.getD 0 0) (l.getD 1 0)) (x.groups t) l := by
  have f := fine.low.o
  obtain ⟨D, On, makes, means⟩ := makes_grams h.laid h.lodged.1 m (h.tables t m).1
  refine wp_fromP (wp_mono (makes _ f.state.1 (fun k m => Nat.even_iff.1 (f.pending k m).1) (w.2.s.worth γ.μ + (w.2.o.worth γ.μ + γ.rider w r + 0)) (gramsAt x t X)) ?_)
  rintro l s ⟨d, len, apart, new, gain, δ, g, is, -, luck⟩
  obtain ⟨μ, on, off⟩ := exists_matches apart γ.μ (gramsAt x t X)
  have k : Keeps γ.μ w.2.s μ s := fun k a => ⟨g.keeps k a, off k fun u => let ⟨z, u, e⟩ := List.mem_map.1 u; (new z u).2.2.2.1 (e ▸ a)⟩
  have step := fine.stepP (P := OnGrams x X t) (r := r) (a := 0) (b := 0) g k
    (fun k a => off k fun u => let ⟨z, u, e⟩ := List.mem_map.1 u; Nat.not_even_iff.2 (new z u).2.2.1 (e ▸ a)) fun e =>
    (luck sure (by rw [g.worth, f.state.1.worth k, is μ _ on] at e; linear_combination e)).imp_right fun u θ b => (means d X θ b).1 u
  exact ⟨_, add_zero r ▸ step, rfl, (boxed_grams len new fun _ : Unit => on).imp fun _ _ u => ⟨u.1.2.2.2.2, u.1.1, u.2 ()⟩⟩
omit fine
theorem lift_grams {t} : liftO (.lift (stageGrams x t)) = (Stage.region.V x t.toTable).elim (liftO (.lift (entryConstraints.V t.toTable
    (Table.rows.V t.toTable) (Table.chunks.V t.toTable : ℤ))) >>= fun G => pure [G]) fun R => liftO (.lift (Region.entryConstraints.V R)) := by
  unfold stageGrams; cases Stage.region.V x t.toTable <;> rfl
/-- Steps of O since w, which keep the ranges that wait. -/
def SinceO (γ : Ghost) (w : All) (r : F) (w' : All) : Prop := ∃ μ o s, w' = w.withO o s ∧ γ.Step w r { γ with μ } w' r ∧ w.2.o.bounded ⊆ o.bounded
theorem SinceO.spec {β} {m : StateT Oracles.V V β} {facts : β → Oracles.V → Prop} (h : SinceO γ w r w')
    (a : ∀ μ o s, Spec m μ o s 0 0 fun b _ o' _ => o.bounded ⊆ o'.bounded ∧ facts b o') :
    wp (liftO m) w' fun b v => SinceO γ w r v ∧ w'.2.o.bounded ⊆ v.2.o.bounded ∧ facts b v.2.o := by
  obtain ⟨μ, o, s, rfl, k, sub⟩ := h
  refine wp_mono (k.fine.spec (a _ _ _) r) ?_
  rintro b _ ⟨μ', o', s', rfl, d, e⟩
  exact ⟨⟨μ', o', s', rfl, by simpa using! k.trans (by simpa using e), List.Subset.trans sub d.1⟩, d⟩
theorem SinceO.quiet {β} {m : StateT Oracles.V V β} {facts : Meanings → Oracles.V → State → _} (h : SinceO γ w r w') (a : ∀ {μ o s}, Spec m μ o s 0 0 (facts μ o s))
    (q : ∀ μ o s b μ' o' s', facts μ o s b μ' o' s' → Quiet o o') : wp (liftO m) w' fun _ v => SinceO γ w r v ∧ w'.2.o.bounded ⊆ v.2.o.bounded :=
  wp_mono (h.spec (facts := fun _ _ => True) fun _ _ _ => a.mono fun _ _ _ _ _ _ d => ⟨(q _ _ _ _ _ _ _ d).2.2.2.1 ▸ fun _ => id, trivial⟩) fun _ _ d => ⟨d.1, d.2.1⟩
include fine
/-- **Root C.** -/
theorem wp_rootMore {sheet more} (h : Begun x γ w) (rows : w.1.Open (x.Opens γ)) : wp (Stage.rootC.V x sheet more) w fun y w' =>
    List.Forall₂ (fun n z => z.entry = id ∧ Even z.key ∧ z.shape = [n.1]) more y.more ∧
    ∃ γ', w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧ (γ'.Holds w' r → γ.Holds w r) ∧
      Rooted x y γ' w' ∧ w'.1.regions = w.1.regions ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ t ∈ x.tables, t.toTable.id = id := by
  obtain ⟨P, debt, shows⟩ := h.print
  obtain ⟨S, u⟩ := w
  unfold Stage.rootC.V
  refine wp_bind (wp_get (wp_bind (wp_fromP (wp_require fun closed => wp_bind (wp_fromP (wp_pure (wp_bind (wp_get ?_))))))))
  replace closed : S.onU = none := by simpa using closed
  have swap {γ : Ghost} {w : All} (f : γ.Fine w) (e : w.1.onU = none) (d) : Ghost.Fine { γ with debt := d } w :=
    { f with onU := by have := f.onU; rw [e] at this ⊢; exact this }
  refine wp_then ((swap fine closed True).spec spec_addPool r) ?_
  rintro _ _ ⟨μ₁, o₁, s₁, rfl, -, k₁⟩
  dsimp only at k₁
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
    fun more v ⟨made, d⟩ => wp_bind (wp_fromP (wp_ghost (wp_then (d.spec (facts := fun Z o => Z.Picks ∧ Z.shape = [c, 16 * 12 / c, 12] ∧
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
  refine wp_bind (wp_fromO (wp_mono (wp_chainTest rfl h.chain.1 picks.linear (x.decoded γ (S, u)) (Ghost.rider { γ with μ := μ₃ } (S, u) r + 0) k₄.fine.low.o) ?_))
  rintro ⟨zs, onSums⟩ ⟨o₅, s₅⟩ ⟨ν, μ₅, l₅, -, keeps, f₅, bounded, chained, back⟩
  have k₅ := k₄.fine.stepO l₅ keeps f₅ back
  rw [add_zero] at k₅
  refine wp_then (wp_keepClaims (r := r) k₅.fine (shows.like rel₄) fun g m => ⟨(ready g m).1.imp_right (bounded ▸ id),
    (ready g m).2.stable (ready g m).1.1 k₄.fine.low.b.toShaped fun k _ => keeps k⟩) ?_
  rintro _ w₆ ⟨γ₆, k₆, onU, has⟩
  have box {γ γ' : Ghost} {w w' r P} (g : γ.Step w r γ' w' r P) {G : SecretV} {v} (m : w.2.s.Fixed G.key) (b : Boxed γ.μ G v) :
    w'.2.s.Fixed G.key ∧ Boxed γ'.μ G v := (g.later.low.keeps _ m).imp_right fun e l => (congrFun e l).trans (b l)
  refine wp_then (wp_mapM (fun l ls v => ∃ γ', γ₆.Step w₆ r γ' v r (∀ t ∈ l, OnGrams x (x.decoded γ (S, u)) t) ∧ v.1 = w₆.1 ∧ List.Forall₂ (fun t =>
    List.Forall₂ (fun g G => v.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
      Boxed γ'.μ G fun l => x.layout.gramOf (x.decoded γ (S, u)) g (l.getD 0 0) (l.getD 1 0)) (x.groups t)) l ls) ⟨_, by simpa using Ghost.Step.refl k₆.fine, rfl, .nil⟩ ?_) ?_
  · rintro l t _ ls ⟨S', v⟩ e ⟨γ', k, same, all⟩
    refine lift_grams ▸ wp_mono (wp_gram (r := r) k.fine h.toWithin _ (by simp [e])) fun G _ ⟨μ, k', same', new⟩ => ⟨_, ?_, same'.trans same,
      List.rel_append (all.imp fun _ _ => .imp fun _ _ ⟨b, d, e⟩ => ⟨(box k' b e).1, d, (box k' b e).2⟩) (.cons new .nil)⟩
    simpa only [List.forall_mem_append, List.forall_mem_singleton] using k.trans k'
  rintro grams w₇ ⟨γ₇, k₇, same, grams⟩
  rw [add_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at k₁
  have k := (((k₁.trans k₂).trans (k₃.trans k₄)).trans k₅).trans (k₆.trans k₇)
  have closed' : w₇.1.onU = none := same ▸ onU.trans closed
  let γ' := { γ₇ with debt := x.Near γ (S, u) ∧ ∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals (x.decoded γ (S, u)) t i = x.layout.gram (x.decoded γ (S, u)) t i i }
  have kept : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base := ⟨k.later.same.1, k.later.same.2.1, k.later.same.2.2.1⟩
  obtain ⟨within, decoded, near⟩ := h.toWithin.later (γ' := γ') fine k.later.low kept
  refine wp_pure ⟨made, γ', k.later.low, kept, swap k.fine closed' _, fun H => ?_, ⟨within, closed', h.chain.1, decoded ▸ grams, ?_, fun a b => ⟨near.1 a, decoded ▸ b⟩⟩,
    k.later.regions.1, fun id z m => (has id z (same ▸ m)).imp_right fun ⟨g, m, t, a, e⟩ => ?_⟩
  · obtain ⟨old, ⟨-, right, range⟩, print, ruled⟩ := k.holds ⟨H.1, k.later.same.2.2.2.2 trivial⟩
    have clean := h.toWithin.clean H.2.1 (chain_small h.chain.1.fits.cards h.chain.2 (Nat.size_le.2 (by have := (laid_sizes h.laid.1).2; rw [mul_assoc]; unfold cardCount at this; omega))
      shape right (range _ waits rfl)) H.2.2 ruled
    exact ⟨old.1, debt.2 ⟨clean, print clean⟩⟩
  · rw [decoded]
    exact chained.imp fun t z ⟨a, _, _, _, b, d⟩ => (box (k₆.trans k₇) b fun l => by rw [a]; exact congrFun d l).elim (⟨·, a, ·⟩)
  · cases m; cases rel₄; generalize e' : x.fingerprint = f at rel₂
    cases rel₂; rename_i p _ q; exact e ▸ h.printed _ e' t (q.1.1 ▸ p.1 ▸ a)
theorem wp_rootC {sheet more} (h : Begun x γ w) (rows : w.1.Open (x.Opens γ)) : wp (Stage.rootC.V x sheet more) w fun y w' =>
    ∃ γ', w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧ (γ'.Holds w' r → γ.Holds w r) ∧
      Rooted x y γ' w' ∧ w'.1.regions = w.1.regions ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ t ∈ x.tables, t.toTable.id = id :=
  wp_mono (wp_rootMore fine h rows) fun _ _ => And.right
end Readable.Direct
