-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16, for soundness. -/
import Floats.Mid
import Direct.BatchStages
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Bill
open List Bfloat Stand
attribute [local instance] strictWalk
variable [Setting] [Bfloat] {X : Bill} {A A' : Hashes → Prop} {rooted loose : List ℕ} {γ : Ghost} {s : Floats.V} {d : Descent.V} {w : All}
  {S : Sites.V} {r : Relation.V} {Q : Readable.Seating.V} {own : String → Own} {all : List Holder}
theorem Held.mono (h : X.Held A rooted loose γ s d w) (g : ∀ Ω, A Ω → A' Ω) : X.Held A' rooted loose γ s d w :=
  { h with holds a b c Ω e := g Ω (h.holds a b c Ω e) }
theorem Held.more [Unclassed] (h : X.Held A rooted loose γ s d w) {n links} (le : w.2.s.count ≤ n) (ok : (w.more links n).2.d.Ok)
    (sub : w.2.d.links ⊆ links) :
    X.Held A rooted loose (γ.grow (Set.Ico w.2.s.count n)) s d (w.more links n) ∧ w.2.Past γ.μ γ.Ω γ.μ γ.Ω (w.more links n).2 :=
  let ⟨a, b, c⟩ := h.rest.more le ok sub; ⟨{ h with rest := a, holds k := h.holds (c _ k) }, b.past⟩
variable (X A rooted loose γ) in
/-- **Between stages.** -/
structure Mid (p : (Sites.V × Relation.V) × Floats.V × Descent.V × All) : Prop where
  (held : X.Held A rooted loose γ p.2.1 p.2.2.1 p.2.2.2) (book : X.Book p.1.1 p.1.2 p.2.2.2) (seconds : ∀ z ∈ p.1.2.tables,
      z.id ≺ γ.base)
  last : ids p.1.1.copies ⊆ p.2.2.2.1.copies.map (·.pieces.id)
  right : ∀ k ∈ p.2.2.2.1.copies, k.source.isSome → X.Copies γ p.2.2.2 (Doubled p.1.1 p.1.2) k
theorem Mid.narrow {u n} (h : X.Mid A rooted loose γ (u, s, d, w)) : X.Mid A rooted loose γ (u, s, d, { w.1 with widest := n },
    w.2) :=
  have a := h.held.rest
  { h with held := { h.held with rest := { a with fine := { a.fine with }, between := { a.between with }, paged :=
      { a.paged with } } }
           book := { h.book with } }
theorem goes_sends (few : all.length ≤ requests.V Q * (42 + verdicts)) {l : List _} (fit : ∀ u ∈ l, Model.Output.fits.V Q u own →
    Sendable Q u) (γ w₁ d₁ A d w)
    (k : Inside γ w₁ d₁ A d w) : Goes (l.mapM (Model.Output.send.V Q · own)) d w fun cs => Inside γ w₁ d₁ (A ∧ ∀ u ∈ l,
        HeardBy Q own all cs γ.θ u) :=
  .mapM (fun l cs => Inside γ w₁ d₁ (A ∧ ∀ u ∈ l, HeardBy Q own all cs γ.θ u)) (k.mono (⟨·, nofun⟩)) fun _ u _ _ _ _ e k =>
    (goes_send few (fit u (by simp [e])) k).mono fun _ _ _ k => k.mono fun ⟨⟨a, b⟩, c⟩ => ⟨a, forall_mem_append.2
      ⟨fun v m => (b v m).mono (by simp) fun _ _ _ _ => rfl, by simpa using c.mono (by simp) fun _ _ _ _ => rfl⟩⟩
variable (X Q own all) in
def Shown (cs : List OwnCheck.V) (Ω : Hashes) (x : Plan.V) : Prop := (∀ u ∈ x.outputs, HeardBy Q own all cs (X.ref Ω) u.toP) ∧
    x.Met (X.exact Ω) false
variable (X Q own) in
def Fit (x : Plan.V) : Prop := X.Rooting x ∧ ∀ u ∈ x.outputs, Model.Output.fits.V Q u.toP own → Sendable Q u.toP
variable (R : X.Ready) (far : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts)) {p}
include R
theorem Held.take [Unclassed] (h : X.Held A rooted loose γ s d w) (book : X.Book S r w) (none : r.tables = [])
    (none' : S.copies = []) {ks closing}
    (is : ks = w.1.copies.filter (·.source.isSome)) (sources : ∀ k ∈ ks, ∀ u ∈ closing, some u.id = k.source.map (·.id) →
        X.Source γ w k u) :
    wp (takeCopies.V closing ks) ((S, r), s, d, w) fun _ p => ∃ γ' : Ghost, w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p.2.2.2.2 ∧
        X.Mid A rooted loose γ' p := by
  have B := h.rest.between
  refine wp_mono (wp_takeCopies R book (P := fun k y => ∀ Ω, Alike w Ω γ.Ω → γ.ref y.id = X.ref Ω y.id) h.rest.fine.low.d.1
      (fun k m => ?_)
    (fun done S r => (∀ z ∈ r.tables, w.2.s.count ≤ z.id) ∧ ids S.copies ⊆ w.1.copies.map (·.pieces.id) ∧ ∀ k ∈ done,
        X.Copies γ w (Doubled S r) k)
    ⟨by simp [none], by simp [none', ids], forall_mem_nil _⟩ ?_) ?_
  · obtain ⟨a, b, -, -, c, e, -⟩ := B.copies k (mem_of_mem_filter (is ▸ m)); exact ⟨a, e ▸ b, c, sources k m⟩
  · rintro done k S r n y f σ c z more S' r' m o ⟨a, b, j⟩ - le C L whole ⟨e₁, e₂, e₃⟩
    replace m := mem_of_mem_filter (is ▸ m); obtain ⟨_, -, e, -⟩ := (B.copies k m).2.1.pieces
    refine ⟨e₃ ▸ forall_mem_append.2 ⟨a, by simpa using le.1.trans le.2⟩, ?_,
        forall_mem_append.2 ⟨fun k m Ω u Θ t g v i P => j k m Ω u Θ t g v i fun η i => ?_,
      forall_mem_singleton.2 (R.copies B m o C L (by simp [e₁, e₂, e₃]))⟩⟩
    · rw [e₂, ids, map_append]; exact append_subset.2 ⟨b, by simpa using ⟨k, m, by rw [e, Ruled.V.id, whole]⟩⟩
    · have := P η i; simp only [e₁, e₂, e₃, ids, map_append, mem_append] at this
      exact ⟨fun y m => this.1 y (.inl m), fun y m c => this.2.1 y (.inr m) (.inl c), fun y m => this.2.2 y (.inl m)⟩
  rintro _ _ ⟨S₃, r₃, links, n, rfl, le, ok, sub, book₃, a, b, j⟩
  obtain ⟨held₃, past₃⟩ := h.more le ok sub
  exact ⟨γ.grow _, past₃, held₃, book₃,
    fun z m => .inr ⟨a z m, book₃.between.numbered.2 z m⟩, b, fun k m c => j k (is ▸ mem_filter.2 ⟨m, c⟩)⟩
include far few
theorem Mid.run [Unclassed] (h : X.Mid A rooted loose γ p) {x} (T : X.Staged rooted loose x) (fit : X.Fit Q own x) :
    wp (Plan.run.V (sending Q own) x) p fun cs p' => ∃ γ' : Ghost, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧
      X.Mid (fun Ω => A Ω ∧ X.Shown Q own all cs Ω x) x.stays x.loose γ' p' := by
  obtain ⟨⟨S, r⟩, s, d, w₀⟩ := p
  unfold Plan.run.V; extract_lets n₀ rest
  suffices ∀ w : All, w.2 = w₀.2 → X.Mid A rooted loose γ ((S, r), s, d, w) → wp (rest ⟨⟩) ((S, r), s, d, w) _ from
    wp_ite (fun _ => wp_bind (wp_lift (wp_lift (wp_lift (wp_modifyGet (this _ rfl h.narrow)))))) fun _ => this _ rfl h
  rintro w e ⟨held, book, seconds, last, right⟩; rw [← e]; dsimp only at *
  refine wp_then (wp_completed R book T) ?_
  rintro ⟨z, _⟩ _ ⟨S₁, r₁, n, numbers, rfl, le, C, rfl, apart, book₁, none, none', named⟩
  obtain ⟨held₁, past₁⟩ := held.more le held.rest.fine.low.d.1 (Subset.refl _)
  have out : z.outputs = x.outputs ∧ z.stays = x.stays ∧ z.loose = x.loose := by obtain ⟨_, _, -, rfl⟩ := C.same; exact ⟨rfl, rfl,
      rfl⟩
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift (wp_pure (wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift
      (wp_fromP (wp_require fun _ =>
    wp_bind (wp_lift (wp_lift (wp_lift (wp_fromP (wp_ghost (wp_bind (wp_lift (wp_map ?_))))))))))))))))))))))
  simp only [map_id', out.1]
  refine wp_mono (held₁.stage R far T fit.1 C apart (forall_mem_append.2 ⟨fun t m => ⟨book.between.tables t m, book.seconds t m,
      .inl (seconds t m)⟩,
    fun t m => let ⟨a, _, b⟩ := C.tables t m; ⟨a, book.count.trans b.1, .inr b⟩⟩) (fun a m => ?_) last right
    (fun cs θ => ∀ u ∈ x.outputs.map Model.Output.V.toP, HeardBy Q own all cs θ u) (fun _ _ _ e k u m => (k u m).mono
        (fun _ => id) fun q a i b => e i ?_)
    (goes_sends few (forall_mem_map.2 fit.2))) ?_
  · rw [mem_filter, out.2.1, out.2.2] at m; exact ⟨book₁.named a m.1, of_decide_eq_true m.2⟩
  · obtain ⟨u, n, rfl⟩ := mem_map.1 m; obtain ⟨q, c, rfl⟩ := mem_map.1 a
    exact T.due _ (mem_append_right _ (mem_flatMap.2 ⟨u, n, mem_map_of_mem c⟩)) (toP_tensorReads ▸ b)
  rintro ⟨ks, ⟨cs, _⟩, _⟩ ⟨s₂, d₂, w₂⟩ ⟨γ₂, past₂, held₂, is, sources⟩
  have l := past₂.choose_spec.1
  exact wp_then (held₂.take R (book₁.later l.count l.queries) none none' is sources) fun _ _ ⟨_, a, b⟩ => wp_pure ⟨_, past₁.trans
      (past₂.trans a),
    { b with held := b.held.mono fun Ω => .imp_right (.imp_left forall_mem_map.1) }⟩
/-- **All stages.** -/
theorem Mid.loop [Unclassed] {plans : List Plan.V} (h : X.Mid A rooted loose γ p)
    (T : AllStaged X.first X.all X.ys X.weights X.integers rooted loose plans)
    (fit : ∀ x ∈ plans, X.Fit Q own x) : wp (plans.flatMapM (Plan.run.V (sending Q own))) p fun cs p' => ∃ γ' : Ghost,
      p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧ X.Mid (fun Ω => A Ω ∧ ∀ x ∈ plans, X.Shown Q own all cs Ω x) [] [] γ' p' := by
  induction plans generalizing A rooted loose γ p with
  | nil => obtain ⟨rfl, rfl⟩ := T; exact wp_pure ⟨γ, .refl, { h with held := h.held.mono fun _ => (⟨·, nofun⟩) }⟩
  | cons x later ih =>
    have more {cs cs' Ω x} (s : cs ⊆ cs') : X.Shown Q own all cs Ω x → X.Shown Q own all cs' Ω x :=
      .imp_left fun k u m => (k u m).mono s fun _ _ _ _ => rfl
    rw [flatMapM_cons]
    exact wp_then (h.run R far few T.1 (fit x (.head _))) fun cs _ ⟨_, a, h⟩ => wp_then (ih h T.2 fun y m => fit y (.tail _ m))
      fun cs' _ ⟨_, b, h⟩ => wp_pure ⟨_, a.trans b, { h with held := h.held.mono fun _ ⟨⟨u, v⟩, t⟩ =>
        ⟨u, forall_mem_cons.2 ⟨more (by simp) v, fun y m => more (by simp) (t y m)⟩⟩ }⟩
end Readable.Direct.Dy.Bill
