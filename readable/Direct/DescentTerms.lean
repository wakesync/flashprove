-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms enter and leave the descent's state. -/
import Direct.Floor
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List TermOf
variable [Setting] [Walk] {I : Order} {lucky : Prop} {ts ts' : List TermV} {t : TermV} {d d' d'' : Descent.V} {w : W} {r r' : Rider} {θ : Tabs F}
theorem owed_eq : owed θ ts = (ts.map (·.val θ [] 0)).sum := sumVal_eq
@[simp] theorem owed_nil : owed θ [] = 0 := by simp [owed_eq]
@[simp] theorem owed_cons : owed θ (t :: ts) = t.val θ [] 0 + owed θ ts := by simp [owed_eq]
@[simp] theorem owed_append : owed θ (ts ++ ts') = owed θ ts + owed θ ts' := by simp [owed_eq]
theorem _root_.Readable.Parts.owed (h : Parts ts t) : owed θ ts = t.val θ [] 0 := h.2 θ 0 .zero
theorem _root_.Readable.Descent.V.Like.refl : d.Like d := ⟨_, _, _, _, rfl⟩
theorem _root_.Readable.Descent.V.Like.trans (h : d.Like d') (g : d'.Like d'') : d.Like d'' := by
  obtain ⟨_, _, _, _, rfl⟩ := h; obtain ⟨_, _, _, _, rfl⟩ := g; exact ⟨_, _, _, _, rfl⟩
/-- All but terms and vectors is as it was. -/
def _root_.Readable.Descent.V.Near (d d' : Descent.V) : Prop := d.Like { d' with vectors := d.vectors, sources := d.sources }
theorem _root_.Readable.Descent.V.Near.trans (h : d.Near d') (g : d'.Near d'') : d.Near d'' := by
  cases d'; cases d''; obtain ⟨_, _, _, _, ⟨⟩⟩ := h; obtain ⟨_, _, _, _, ⟨⟩⟩ := g; exact ⟨_, _, _, _, rfl⟩
theorem _root_.Readable.Descent.V.Like.near (h : d.Like d') : d.Near d' := by obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩
theorem _root_.Readable.Descent.V.Near.like (h : d.Near d') (g : d'.Like d'') : d.Near d'' := h.trans g.near
theorem Taking.near (h : Taking I d) (n : d.Near d') : Taking I d' := by cases d'; obtain ⟨_, _, _, _, ⟨⟩⟩ := n; exact ⟨h.1, h.2⟩
theorem Taking.insert (h : Taking I d) {n q} (a : Takes I n (takeRows.V q)) (b : ∀ T ∈ Registered.tree.V q, TakesTiled I n (Tree.claim.V T)) :
    Taking I { d with commitments := d.commitments.insert n q } := by
  constructor <;> intro c p m <;> simp only [Assoc.get?_insert] at m <;> split at m
  exacts [by cases m; subst c; exact a, h.1 c p m, by cases m; subst c; exact b, h.2 c p m]
theorem forall₂_right_mem {α β} {R : α → β → Prop} {l m b} (h : Forall₂ R l m) (k : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases k
  | cons q _ ih => obtain rfl | k := mem_cons.1 k; exacts [⟨_, by simp, q⟩, (ih k).imp fun _ => .imp_left (mem_cons_of_mem _)]
theorem _root_.Readable.Atom.V.Good.marked {a : Atom.V} (h : a.Good) {point origin e} (k : a.kind = .known e) (eq : point ≠ [] → origin.2.2 = 0 →
    ∀ n, sizes a.axes = [n] → 1 < n → ∀ j < n, e [j] = eqAtV point j) : Atom.V.Good { a with point, origin } := by
  cases a; cases k; obtain ⟨x, y, z, b⟩ := h; exact ⟨{ x with kind := eq }, y, z, b⟩
/-- The new vectors have this source, and weights of D. -/
def Sourced (D : Drawn) (d d' : Descent.V) : Prop := ∃ new : List Atom.V, d.Near d' ∧
  d'.sources = d.sources + 1 ∧ d'.vectors = d.vectors ++ new ∧ ∀ v ∈ new, v.origin.1 = d.sources ∧ ∀ n, sizes v.axes = [n] →
    ∃ u ∈ D (v.origin.2.1, n, v.origin.2.2), ∀ θ, ∀ j < n, v.val θ [j] = u j
/-- The tensors of the ring test list the entries of the wholes, and zeros. -/
structure Tested (wholes : List (Atom.V × ℕ)) (ys : List Readable.Whole) (y : Operands) : Prop where
  (bits : ys.map (·.bits) = wholes.map (·.2)) (reach : ys.map (·.reach) = wholes.map (·.1.reach)) (ne : wholes ≠ [])
  all : ∀ i a x, wholes[i]? = some a → ys[i]? = some x → ∀ θ (p : F → Prop), p 0 → ((∀ η, InRange η → p (a.1.val θ (a.1.axes.map η))) ↔
    ∀ l, InBox l [Setting.parameters.cards, x.runs, x.rows, x.columns] → p (y i θ l))
theorem same_rider {K} (h : I K w r) (e : ∀ θ, r θ = r' θ) : I K w r' := funext e ▸ h
theorem StandsOn.congr (h : StandsOn I d w r) (e : ∀ θ, r θ = r' θ) : StandsOn I d w r' := funext e ▸ h
theorem Adds.congr {m x y} (h : Adds I m x) (e : ∀ θ, x θ = y θ) : Adds I m y := funext e ▸ h
/-- A step under the descent that takes x. -/
theorem Adds.lift {m : SV Unit} {x : Rider} (h : ∀ w (r : Rider) K, I K w (fun θ => r θ + x θ) → go m w fun _ w' => I K w' r) : Adds I (StateT.lift m) x :=
  fun _ w _ s => .lift (Walk.mono (h w _ _ (same_rider s.2.2 fun _ => add_right_comm ..)) fun _ _ q => ⟨.refl, s.1, s.2.1, q⟩)
theorem Floor.make (Φ : Floor I lucky) {β} {m : V β} {P Q} (h : Makes m P) (s : StandsOn I d w r) (g : ∀ b w', P b → StandsOn I d w' r → Q b d w') :
    Goes (StateT.lift (fromP m)) d w Q := .lift (Walk.mono (Φ.quiet h s.2.2) fun _ _ q => g _ _ q.1 ⟨s.1, s.2.1, q.2⟩)
/-- A loop whose turns take these values. -/
theorem Adds.forIn {α} {l : List α} {f : α → PUnit → FV (ForInStep PUnit)} (x : α → Rider) (h : ∀ a ∈ l, ∀ d w (r : Rider), StandsOn I d w (fun θ => r θ + x a θ) →
    Goes (f a ⟨⟩) d w fun b d' w' => b = .yield ⟨⟩ ∧ d.Like d' ∧ StandsOn I d' w' r) : Adds I (forIn l ⟨⟩ f) fun θ => (l.map (x · θ)).sum := by
  induction l with
  | nil => exact fun _ _ _ s => .pure ⟨.refl, s.congr (by simp)⟩
  | cons a l ih =>
    intro d w r s; rw [forIn_cons]
    refine (h a (by simp) d w (fun θ => r θ + (l.map (x · θ)).sum) (s.congr fun θ => by simp; ring)).then ?_
    rintro _ d' w' ⟨rfl, k, s⟩
    exact (ih (fun a m => h a (by simp [m])) _ _ _ s).mono fun _ _ _ q => ⟨k.trans q.1, q.2⟩
theorem Adds.forM {α} {l : List α} {f : α → FV PUnit} (x : α → Rider) (h : ∀ a ∈ l, Adds I (f a) (x a)) : Adds I (l.forM f) fun θ => (l.map (x · θ)).sum := by
  induction l with
  | nil => exact fun _ _ _ s => .pure ⟨.refl, s.congr (by simp)⟩
  | cons a l ih =>
    exact fun d w r s => (h a (by simp) d w (fun θ => r θ + (l.map (x · θ)).sum) (s.congr fun θ => by simp; ring)).then fun _ _ _ k =>
      (ih (fun a m => h a (by simp [m])) _ _ _ k.2).mono fun _ _ _ q => ⟨k.1.trans q.1, q.2⟩
theorem StandsOn.wait (h : t.Good) (s : StandsOn I d w fun θ => r θ + t.val θ [] 0) : StandsOn I { d with waiting := t :: d.waiting } w r :=
  ⟨{ s.1 with waiting := forall_mem_cons.2 ⟨h, s.1.waiting⟩ }, { s.2.1 with }, same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩
theorem adds_addTerms (Φ : Floor I lucky) (h : ∀ t ∈ ts, t.Good) : Adds I (addTerms.V ts) (owed · ts) := fun d w r s => by
  have each t (h : t.Good) : Parts ((expanded.V t []).map fun x => canonical.V (unmasked.V x)) t := by
    rw [map_eq_flatMap]; exact (expanded_parts h).flatMap fun x _ g => (unmasked_parts g).trans canonical_parts
  unfold addTerms.V
  refine (Adds.forIn (fun t θ => t.val θ [] 0) (fun t m d w r s => ?_) d w r (s.congr fun θ => ?_)).then fun _ _ _ q => .pure q
  · have g : t.Good := by rw [map_flatMap] at m; obtain ⟨x, a, b⟩ := mem_flatMap.1 m; exact (each x (h x a)).1 t b
    goes; refine .ite (fun _ => ?_) fun _ => ?_
    · goes; exact ⟨rfl, ⟨_, _, _, _, rfl⟩, s.wait g⟩
    unfold unevaluated.V; goes
    have p : Parts (if heldBack.V d.least t.factors then unmade.V t d.least else [t]) t := by split; exacts [unmade_parts g, .refl g]
    refine (Adds.forIn (fun t θ => t.val θ [] 0) (fun x m d w r s => ?_) d w r (s.congr fun θ => by rw [← p.owed, owed_eq])).mono
      fun _ _ _ q => .pure ⟨rfl, q⟩
    have g := p.1 x m
    refine .ite (fun _ => ?_) fun _ => ?_
    · goes; exact ⟨rfl, ⟨_, _, _, _, rfl⟩, { s.1 with large := forall_mem_append.2 ⟨s.1.large, by simpa⟩ }, { s.2.1 with },
        same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩
    goes; refine .ite (fun _ => (Adds.lift (I := I) (fun _ _ _ => Φ.defer g) d w r s).then fun _ _ _ q => .pure ⟨rfl, q⟩) fun _ => .bind ?_
    refine Φ.make makes_evaluable s fun _ w k s => ?_
    have fin y w (a : Again x y) (s : StandsOn I d w _) := (Adds.lift (I := I) (fun _ _ _ => Φ.known) d w r (s.congr fun θ => congrArg _
      ((value_eq (θ := θ) (η := 0) (a.good g) (a.shown k) [] false nofun).trans (a.val .zero)).symm)).then
        (f := fun _ => pure (ForInStep.yield ())) fun _ _ _ q => .pure (Q := fun b d' w' => b = _ ∧ d.Like d' ∧ StandsOn I d' w' r) ⟨rfl, q⟩
    exact .ite (fun _ => .bind (Φ.make (makes_again g) s fin)) fun _ => .bind (.pure (fin _ _ .refl s))
  · beta_reduce; rw [map_flatMap, map_flatMap, flatMap_def, sum_flatten, map_map, owed_eq]
    exact congrArg _ (congrArg _ (map_congr_left fun x m => ((each x (h x m)).owed.symm.trans owed_eq :)))
theorem goes_takeTerms {places} (s : StandsOn I d w r) : Goes (takeTerms.V places) d w fun ts d' w' =>
    (∀ t ∈ ts, t.Good) ∧ d.Like d' ∧ StandsOn I d' w' (fun θ => r θ + owed θ ts) ∧ ts.length = places.length := by
  unfold takeTerms.V; goes; rename_i h
  simp only [decide_eq_true_eq, all_eq_true] at h
  have p : places.map (d.waiting[·]!) ++ (d.waiting.zipIdx.filter (·.2 ∉ places)).map (·.1) ~ d.waiting := by
    have : places.map (fun i => (d.waiting[i]!, i)) ~ d.waiting.zipIdx.filter (·.2 ∈ places) := by
      refine (perm_ext_iff_of_nodup (h.1.map fun _ _ => congrArg Prod.snd) (.filter _ (.of_map Prod.snd (by simp [nodup_range'])))).2 fun ⟨t, i⟩ => ?_
      simp only [mem_map, mem_filter, mem_zipIdx_iff_getElem?, decide_eq_true_eq, Prod.mk.injEq]
      exact ⟨by rintro ⟨_, m, rfl, rfl⟩; simp [m, h.2 _ m], fun ⟨e, m⟩ => ⟨i, m, by simp [e], rfl⟩⟩
    simpa [Function.comp_def] using ((this.append_right _).trans (filter_append_perm (·.2 ∈ places) d.waiting.zipIdx)).map (·.1)
  have g := forall_mem_append.1 fun t m => s.1.waiting t (p.subset m)
  refine ⟨g.1, ⟨_, _, _, _, rfl⟩, ⟨{ s.1 with waiting := g.2 }, { s.2.1 with }, same_rider s.2.2 fun θ => ?_⟩, length_map _⟩
  have := (p.map (·.val θ [] 0)).sum_eq; rw [← owed_eq, ← owed_eq, owed_append] at this
  simp only [Descent.V.owed, owed_append, ← this]; ring
end Readable.Direct
