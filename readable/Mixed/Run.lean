-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch with houses, for soundness. -/
import Floats.Run
import Mixed.Mid
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Ho
open List Bfloat Stand Direct.Ho Bill
attribute [local instance] strictWalk
variable [Setting] [Unclassed] [Bfloat] {X : Bill} {σ : Sides} {A A' : Hashes → Prop} {rooted loose : List ℕ} {γ : Ghost} {l : Lodging.V} {d : Descent.V} {w : All}
  {Q : Readable.Seating.V} {own : String → Own} {all : List Holder} {first : First}
theorem Lodge.more (h : Lodge X σ l γ d w) {n links} (le : w.2.s.count ≤ n) : Lodge X σ l (γ.grow (Set.Ico w.2.s.count n)) d (w.more links n) :=
  { h with lodged := lodged_more h.lodged le }
theorem Lodge.lets (h : Lodge X σ l γ d w) (tenancies) : Lodge X σ { l with tenancies } γ d w :=
  { h with lodged := { h.lodged with keys := { h.lodged.keys with } } }
variable (X σ A rooted loose γ) in
/-- **Between stages.** -/
structure Mid (p : (Sites.V × Relation.V) × (Floats.V × Lodging.V) × Descent.V × All) : Prop where
  (held : X.Held A rooted loose γ p.2.1.1 p.2.2.1 p.2.2.2) (book : X.Book p.1.1 p.1.2 p.2.2.2) (seconds : ∀ z ∈ p.1.2.tables, z.id ≺ γ.base)
  (lodge : Lodge X σ p.2.1.2 γ p.2.2.1 p.2.2.2) (unlet : Unlet p.2.1.2 p.2.1.1 p.2.2.2.2.s.count)
  last : ids p.1.1.copies ⊆ (p.2.1.2.returned p.2.2.2.1).map (·.whole.id)
  right : ∀ k ∈ p.2.1.2.returned p.2.2.2.1, Copies X γ p.2.2.2 (Doubled p.1.1 p.1.2) k
theorem Mid.narrow {u s n} (h : Mid X σ A rooted loose γ (u, s, d, w)) : Mid X σ A rooted loose γ (u, s, d, { w.1 with widest := n }, w.2) :=
  have a := h.held.rest
  { h with held := { h.held with rest := { a with fine := { a.fine with }, between := { a.between with }, paged := { a.paged with } } }
           book := { h.book with }, lodge := { h.lodge with lodged := { h.lodge.lodged with } } }
variable (R : X.Ready) (far : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts)) {p}
include R
theorem take {s S r} (h : X.Held A rooted loose γ s d w) (H : Lodge X σ l γ d w) (unlet : Unlet l s w.2.s.count) (book : X.Book S r w) (none : r.tables = []) (none' : S.copies = []) {ks closing}
    (is : ks = l.returned w.1) (sources : ∀ k ∈ ks, ∀ u ∈ closing, some u.id = k.source.map (·.id) → X.Source γ w k u) :
    wp (takeCopies.V closing ks) ((S, r), (s, l), d, w) fun _ p => ∃ γ' : Ghost, w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p.2.2.2.2 ∧ Mid X σ A rooted loose γ' p := by
  have B := h.rest.between; have F k m := returned_from (k := k) B H.lodged m
  refine wp_mono (wp_takeCopies R book (P := fun k y => ∀ Ω, Alike w Ω γ.Ω → γ.ref y.id = X.ref Ω y.id) h.rest.fine.low.d.1 (fun k m => ?_)
    (fun done S r => (∀ z ∈ r.tables, w.2.s.count ≤ z.id) ∧ ids S.copies ⊆ ks.map (·.whole.id) ∧ ∀ k ∈ done, Copies X γ w (Doubled S r) k)
    ⟨by simp [none], by simp [none', ids], forall_mem_nil _⟩ ?_) ?_
  · obtain ⟨a, b, -, -, c, -⟩ := F k (is ▸ m)
    refine ⟨a, b, fun u => ?_, c, sources k m⟩
    rw [is, returned_none (H.lodged.keys.unhoused u).1] at m
    obtain ⟨-, b, -, -, -, e, -⟩ := B.copies k (mem_of_mem_filter m); exact e ▸ b
  · rintro done k S r n y f σ c z more S' r' m o ⟨a, b, j⟩ - le C L whole ⟨e₁, e₂, e₃⟩
    refine ⟨e₃ ▸ forall_mem_append.2 ⟨a, by simpa using le.1.trans le.2⟩, ?_, forall_mem_append.2 ⟨fun k m Ω u Θ t g v i P => j k m Ω u Θ t g v i fun η i => ?_,
      forall_mem_singleton.2 (copies R (F k (is ▸ m)).2.1 o C L (by simp [e₁, e₂, e₃]))⟩⟩
    · rw [e₂, ids, map_append]; exact append_subset.2 ⟨b, by simpa using ⟨k, m, by rw [Ruled.V.id, whole]⟩⟩
    · have := P η i; simp only [e₁, e₂, e₃, ids, map_append, mem_append] at this
      exact ⟨fun y m => this.1 y (.inl m), fun y m c => this.2.1 y (.inr m) (.inl c), fun y m => this.2.2 y (.inl m)⟩
  rintro _ _ ⟨S₃, r₃, links, n, rfl, le, ok, sub, book₃, a, b, j⟩
  obtain ⟨held₃, past₃⟩ := h.more le ok sub
  exact ⟨γ.grow _, past₃, held₃, book₃,
    fun z m => .inr ⟨a z m, book₃.between.numbered.2 z m⟩, H.more le,
    fun i u => (unlet i u).imp_left (·.trans_le le), is ▸ b, fun k m => j k (is ▸ m)⟩
include far few
theorem Mid.run (h : Mid X σ A rooted loose γ p) {x} (T : X.Staged rooted loose x) (fit : X.Fit Q own x) :
    wp (run.V (sending Q own first) x) p fun cs p' => ∃ γ' : Ghost, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧
      Mid X σ (fun Ω => A Ω ∧ X.Shown Q own all cs Ω x) x.stays x.loose γ' p' := by
  obtain ⟨⟨S, r⟩, ⟨s, l⟩, d, w₀⟩ := p
  unfold run.V; extract_lets n₀ rest
  suffices ∀ w : All, w.2 = w₀.2 → Mid X σ A rooted loose γ ((S, r), (s, l), d, w) → wp (rest ⟨⟩) ((S, r), (s, l), d, w) _ from
    wp_ite (fun _ => wp_bind (wp_lift (wp_lift (wp_lift (wp_modifyGet (this _ rfl h.narrow)))))) fun _ => this _ rfl h
  rintro w e ⟨held, book, seconds, lodge, -, last, right⟩; rw [← e]; dsimp only at *
  refine wp_then (wp_completed R book T) ?_
  rintro ⟨z, _⟩ _ ⟨S₁, r₁, n, numbers, rfl, le, C, rfl, apart, book₁, none, none', named, -⟩
  obtain ⟨held₁, past₁⟩ := held.more le held.rest.fine.low.d.1 (Subset.refl _)
  have out : z.outputs = x.outputs ∧ z.stays = x.stays ∧ z.loose = x.loose := by obtain ⟨_, _, -, rfl⟩ := C.same; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨more, same, perm⟩ : ∃ more, z.closing = x.closing ++ more ∧ more.Perm (r.tables ++ numbers) := let ⟨_, _, p, e⟩ := C.same; ⟨_, congrArg (·.closing) e, p⟩
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_mono (wp_tenancies R T same (fun t m => (mem_append.1 (perm.subset m)).elim (book.seconds t)
    fun m => book.count.trans (C.tables t m).2.2.1) ((perm.map _).nodup_iff.2 apart)) ?_))))
  rintro _ _ ⟨tenancies, rfl, lets, -⟩
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift (wp_fromP (wp_require fun _ =>
    wp_bind (wp_lift (wp_lift (wp_lift (wp_fromP (wp_ghost (wp_bind (wp_lift (wp_map ?_)))))))))))))))
  simp only [map_id', out.1]
  refine wp_mono (stage R held₁ ((lodge.more le).lets tenancies) far T fit.1 C apart (forall_mem_append.2 ⟨fun t m => ⟨book.between.tables t m, book.seconds t m, .inl (seconds t m)⟩,
    fun t m => let ⟨a, _, b⟩ := C.tables t m; ⟨a, book.count.trans b.1, .inr b⟩⟩) (fun a m => ?_) last lets right
    (fun cs θ => ∀ u ∈ x.outputs.map Model.Output.V.toP, HeardBy Q own all cs θ u) (fun _ _ _ e k u m => (k u m).mono (fun _ => id) fun q a i b => e i ?_)
    (goes_sends few (forall_mem_map.2 fit.2))) ?_
  · rw [mem_filter, out.2.1, out.2.2] at m; exact ⟨book₁.named a m.1, of_decide_eq_true m.2⟩
  · obtain ⟨u, n, rfl⟩ := mem_map.1 m; obtain ⟨q, c, rfl⟩ := mem_map.1 a
    exact T.due _ (mem_append_right _ (mem_flatMap.2 ⟨u, n, mem_map_of_mem c⟩)) (toP_tensorReads ▸ b)
  rintro ⟨ks, ⟨cs, _⟩, _⟩ ⟨⟨s₂, l₂⟩, d₂, w₂⟩ ⟨γ₂, past₂, held₂, lodge₂, -, unlet, is, sources⟩
  have l := past₂.choose_spec.1
  exact wp_then (take R held₂ lodge₂ unlet (book₁.later l.count l.queries) none none' is sources) fun _ _ ⟨_, a, b⟩ => wp_pure ⟨_, past₁.trans (past₂.trans a),
    { b with held := b.held.mono fun Ω => .imp_right (.imp_left forall_mem_map.1) }⟩
/-- **All stages.** -/
theorem Mid.loop {plans : List Plan.V} (h : Mid X σ A rooted loose γ p) (T : AllStaged X.first X.all X.ys X.weights X.integers rooted loose plans)
    (fit : ∀ x ∈ plans, X.Fit Q own x) : wp (plans.flatMapM (run.V (sending Q own first))) p fun cs p' => ∃ γ' : Ghost,
      p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧ Mid X σ (fun Ω => A Ω ∧ ∀ x ∈ plans, X.Shown Q own all cs Ω x) [] [] γ' p' := by
  induction plans generalizing A rooted loose γ p with
  | nil => obtain ⟨rfl, rfl⟩ := T; exact wp_pure ⟨γ, .refl, { h with held := h.held.mono fun _ => (⟨·, nofun⟩) }⟩
  | cons x later ih =>
    have more {cs cs' Ω x} (s : cs ⊆ cs') : X.Shown Q own all cs Ω x → X.Shown Q own all cs' Ω x :=
      .imp_left fun k u m => (k u m).mono s fun _ _ _ _ => rfl
    rw [flatMapM_cons]
    exact wp_then (h.run R far few T.1 (fit x (.head _))) fun cs _ ⟨_, a, h⟩ => wp_then (ih h T.2 fun y m => fit y (.tail _ m))
      fun cs' _ ⟨_, b, h⟩ => wp_pure ⟨_, a.trans b, { h with held := h.held.mono fun _ ⟨⟨u, v⟩, t⟩ =>
        ⟨u, forall_mem_cons.2 ⟨more (by simp) v, fun y m => more (by simp) (t y m)⟩⟩ }⟩
end Readable.Direct.Dy.Ho
