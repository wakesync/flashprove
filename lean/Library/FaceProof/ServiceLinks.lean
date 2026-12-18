-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ServiceLinks.lean: the general facts on services with links.
-/
import Face.ServiceLinks
import FaceProof.OnRequestReplay

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Links
open FlashProve.Wrap
variable {I : Interface} {LinkFile AtBatch AtPart : Type}

theorem bind_congr_support {α β : Type} {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [h a m]
  · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]

/-- An invariant of the batches shown and the state holds at the end. -/
theorem steps_keep (W : World PMF I) (sch : ServiceView I → Option (Batch I.Mode)) (J : List (Shown I) → W.State → Prop)
    (hq : ∀ u σ x, J u σ → ∀ s ∈ (W.query σ x).support, J u s.2) (hp : ∀ u σ k a, J u σ → ∀ s ∈ (W.part σ k a).support, J u s.2)
    (hb : ∀ u σ, J u.batches σ → ∀ b ∈ sch u, ∀ s ∈ (W.batch σ b).support, J (u.batches ++ [s.1]) s.2) (A : Adversary I) :
    ∀ n u σ, J u.batches σ → ∀ v ∈ (W.steps sch A n u σ).support, ∃ τ, J v.batches τ := by
  have stop {u v : ServiceView I} {σ} (j : J u.batches σ) (hv : v ∈ (PMF.pure u).support) : ∃ τ, J v.batches τ :=
    ⟨σ, (PMF.mem_support_pure_iff _ _).1 hv ▸ j⟩
  induction A with
  | stop => exact fun _ _ _ j _ hv => stop j hv
  | query x next ih => exact fun n u σ j v hv => have ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; ih _ _ _ _ (by exact hq _ _ x j s m) v k
  | sample b next ih => exact fun n u σ j v hv => have ⟨_, _, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; ih _ _ _ _ (by exact j) v k
  | askPart i a next ih => exact fun n u σ j v hv => have ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; ih _ _ _ _ (by exact hp _ _ i a j s m) v k
  | nextBatch next ih =>
    intro n u σ j v hv
    cases n with
    | zero => exact stop j hv
    | succ n =>
      rw [World.steps] at hv
      cases e : sch u with
      | none => rw [e] at hv; exact stop j hv
      | some b =>
        rw [e] at hv
        obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
        exact ih _ _ _ _ (by exact hb u σ j b e s m) v k

def kindOf : Shown (I.withLinks LinkFile) → Served
  | (_, some (.inl _), _) => .batch | (_, some (.inr _), _) => .link | (_, none, _) => .refused

theorem turns_eq (view : ServiceView (I.withLinks LinkFile)) : view.turns = view.batches.map kindOf :=
  List.map_congr_left fun | (_, some (.inl _), _), _ | (_, some (.inr _), _), _ | (_, none, _), _ => rfl

variable (service : LinkingService I LinkFile) (simulator : LinkingSimulator I LinkFile AtBatch AtPart) {budget : LinkBudget}

theorem mem_run_bind {α β : Type} {h : Hash} {x : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {b} :
    b ∈ ((x.bind f).run h).support ↔ ∃ a ∈ (x.run h).support, b ∈ ((f a).run h).support := by
  rw [rb, PMF.mem_support_bind_iff]

/-- What one turn shows and leaves. -/
def Step (budget : LinkBudget) (turns : List Served) (b : Batch (Option I.Mode)) (shown : Shown (I.withLinks LinkFile)) (after : List Served) : Prop :=
  after = turns ++ [kindOf shown] ∧ shown.1 = b.mode ∧
    if budget.Allows turns b.mode then (∃ file ∈ shown.2.1, file.isLeft = b.mode.isSome) ∧ (b.mode.isSome ∨ b.members = [] → ∀ own ∈ shown.2.2, own.2.isSome)
    else shown.2.1 = none

theorem real_step (h : Hash) (σ b) : ∀ s ∈ (((service.within budget).world.at h).batch σ b).support, Step budget σ.1 b s.1 s.2.1 := by
  intro s m0
  obtain ⟨turns, state⟩ := σ
  obtain ⟨move, members⟩ := b
  obtain ⟨made, m, e⟩ := mem_run_bind.1 m0
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
  by_cases ok : budget.Allows turns move
  · replace m : made ∈ (RandomizedOracleAlgorithm.run h (if budget.Allows turns move then _ else _)).support := m
    rw [if_pos ok] at m
    cases move with
    | none =>
      obtain ⟨_, -, e⟩ := mem_run_bind.1 m
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
      exact ⟨rfl, rfl, by rw [if_pos ok]; exact ⟨⟨_, rfl, rfl⟩, fun no => by rcases no with no | no <;> cases no; simp⟩⟩
    | some mode =>
      obtain ⟨_, -, e⟩ := mem_run_bind.1 m
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
      exact ⟨rfl, rfl, by rw [if_pos ok]; exact ⟨⟨_, rfl, rfl⟩, fun _ own mem => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem; rfl⟩⟩
  · replace m : made ∈ (RandomizedOracleAlgorithm.run h (if budget.Allows turns move then _ else _)).support := m
    rw [if_neg ok] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨rfl, rfl, by rw [if_neg ok]⟩

theorem real_part (h : Hash) (σ k a) : ∀ s ∈ (((service.within budget).world.at h).part σ k a).support, s.2.1 = σ.1 := by
  intro s m
  replace m : s ∈ (RandomizedOracleAlgorithm.run h ((batchAt σ.1 k).elim _ _)).support := m
  cases e : batchAt σ.1 k <;> rw [e] at m
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl
  · obtain ⟨_, -, e⟩ := mem_run_bind.1 m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e; rfl

theorem real_query (h : Hash) (σ x) : ∀ s ∈ (((service.within budget).world.at h).query σ x).support, s.2 = σ := fun _ m => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl

theorem real_start (h : Hash) : ∀ s ∈ ((service.within budget).world.at h).start.support, s.2.2.1 = [] := fun _ m => by
  obtain ⟨_, -, e⟩ := mem_run_bind.1 m
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e; rfl

theorem served {limits : Limits I.Mode} : HoldsInEveryRun (service.within budget) limits.withLinks fun _ view => view.ServedWithin budget := by
  intro run h v hv
  rw [World.experiment_at] at hv
  obtain ⟨started, m, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain ⟨_, -, j⟩ := steps_keep ((service.within budget).world.at h) run.scheduler
    (fun u σ => σ.1 = u.map kindOf ∧ ({ commitment := started.1, published := started.2.1, batches := u } : ServiceView (I.withLinks LinkFile)).ServedWithin budget)
    (fun u σ x j s m => real_query service h σ x s m ▸ j) (fun u σ k a j s m => ⟨(real_part service h σ k a s m).trans j.1, j.2⟩)
    (fun u σ j b mem s m => by
      obtain ⟨e1, e2, e3⟩ := real_step service h σ b s m
      refine ⟨by rw [e1, j.1, List.map_append]; rfl, fun turn shown at_ => ?_⟩
      rw [turns_eq]
      dsimp only at at_ ⊢
      rcases Nat.lt_or_ge turn u.batches.length with lt | ge
      · rw [List.getElem?_append_left lt] at at_
        have := j.2 turn shown at_
        rw [turns_eq] at this
        rwa [List.map_append, List.take_append_of_le_length (by simpa using lt.le)]
      · have len : turn = u.batches.length := by
          have := (List.getElem?_eq_some_iff.1 at_).1
          simp at this; omega
        subst len
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at_
        obtain rfl := Option.some.inj at_
        rw [List.map_append, List.take_left' (by simp), ← j.1, e2]
        split
        · next ok =>
          rw [if_pos ok] at e3
          refine ⟨e3.1, e3.2 ?_⟩
          have := run.fits u b mem
          obtain ⟨_ | mode, members⟩ := b
          · exact .inr (List.map_eq_nil_iff.1 this)
          · exact .inl rfl
        · next no => rwa [if_neg no] at e3)
    _ _ _ _ ⟨real_start service h _ m, fun _ _ e => by simp at e⟩ v hv
  intro turn shown at_
  have := j turn shown at_
  rwa [turns_eq] at this ⊢

variable {leak : Batch I.Mode → PMF (AtBatch × AtPart)} {N : ℕ}

/-! ## Runs without links -/

theorem bm {α β γ : Type} {x : PMF β} {p : PMF α} {f : α → β} {k : β → PMF γ} {k' : α → PMF γ} (e : x = p.map f) (h : ∀ s, k (f s) = k' s) :
    x.bind k = p.bind k' := by
  rw [e, PMF.bind_map]; exact congrArg _ (funext h)

/-- A world whose steps are those of another, on states that a map gives. -/
theorem steps_map (W W' : World PMF I) (φ : W.State → W'.State) (draw : W'.draw = W.draw)
    (hq : ∀ σ x, W'.query (φ σ) x = (W.query σ x).map fun s => (s.1, φ s.2)) (hb : ∀ σ b, W'.batch (φ σ) b = (W.batch σ b).map fun s => (s.1, φ s.2))
    (hp : ∀ σ k a, W'.part (φ σ) k a = (W.part σ k a).map fun s => (s.1, φ s.2)) (sch) (A : Adversary I) :
    ∀ n u σ, W'.steps sch A n u (φ σ) = W.steps sch A n u σ := by
  induction A with
  | stop => exact fun _ _ _ => rfl
  | query x next ih => intro n u σ; rw [World.steps, World.steps]; exact bm (hq σ x) fun s => ih _ _ _ _
  | sample b next ih => intro n u σ; rw [World.steps, World.steps, draw]; exact congrArg _ (funext fun s => ih _ _ _ _)
  | askPart k a next ih => intro n u σ; rw [World.steps, World.steps]; exact bm (hp σ k a) fun s => ih _ _ _ _
  | nextBatch next ih =>
    intro n u σ
    cases n with
    | zero => rfl
    | succ n =>
      rw [World.steps, World.steps]
      cases sch u with
      | none => rfl
      | some b => exact bm (hb σ b) fun s => ih _ _ _ _

def upShown (LinkFile : Type) (s : Shown I) : Shown (I.withLinks LinkFile) := (some s.1, some (.inl s.2.1), s.2.2.map fun own => (own.1, some own.2))

def downShown : Shown (I.withLinks LinkFile) → Option (Shown I)
  | (some mode, some (.inl file), packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·))
  | _ => none

theorem down_up (s : Shown I) : downShown (upShown LinkFile s) = some s := by
  simp [downShown, upShown, List.filterMap_map]

end VerifiableInference.Links
