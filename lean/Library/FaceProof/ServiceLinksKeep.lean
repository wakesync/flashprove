-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ServiceLinksKeep.lean: what every step of a service with links keeps of the view without links, the links and the state holds in every run within a budget.
-/
import FaceProof.ServiceLinks

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace VerifiableInference.Links
open FlashProve.Wrap
variable {I : Interface} {LinkFile : Type}

/-- What every step keeps of the view and the state holds at the end; asks are for batches that were shown. -/
theorem viewInvariant (S : Service I) {limits : Limits I.Mode} (h : Hash) (J : ServiceView I → S.State → Prop) (run : Run I limits)
    (start : ∀ s ∈ (S.start.run h).support, J { commitment := s.1, published := s.2.1 } s.2.2)
    (logs : ∀ u σ q r, J u σ → J { u with queryLog := q, randomSamples := r } σ)
    (batch : ∀ u σ (b : Batch I.Mode), J u σ → limits.admits b.mode (b.members.map (·.1)) → ∀ x ∈ ((S.batch σ b.mode (b.members.map (·.1))).run h).support,
      J { u with batches := u.batches ++ [shownAt b x.1 x.2.1] } x.2.2)
    (part : ∀ u σ i a, J u σ → i < u.batches.length → ∀ x ∈ ((S.part σ i a).run h).support, J { u with parts := u.parts ++ [(i, a, x.1)] } x.2) :
    ∀ v ∈ ((S.world.experiment run.scheduler run.adversary run.batchCount).run h).support, ∃ σ, J v σ := by
  have steps (A : Adversary I) : ∀ n q p u σ, A.Bounded q p u.batches.length → J u σ → ∀ v ∈ ((S.world.at h).steps run.scheduler A n u σ).support, ∃ σ, J v σ := by
    have stop {u v : ServiceView I} {σ} (j : J u σ) (hv : v ∈ (PMF.pure u).support) : ∃ τ, J v τ := ⟨σ, (PMF.mem_support_pure_iff _ _).1 hv ▸ j⟩
    induction A with
    | stop => exact fun _ _ _ _ _ _ j _ hv => stop j hv
    | query x next ih =>
      intro n q p u σ b j v hv
      obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
      exact ih _ _ _ _ _ _ (by exact b.2 _) (logs u σ _ _ j) v k
    | sample d next ih =>
      intro n q p u σ b j v hv
      obtain ⟨s, -, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      exact ih _ _ _ _ _ _ (by exact b _) (logs u σ _ _ j) v k
    | askPart i a next ih =>
      intro n q p u σ b j v hv
      obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      exact ih _ _ _ _ _ _ (by exact b.2.2 _) (part u σ i a j b.2.1 s m) v k
    | nextBatch next ih =>
      intro n q p u σ b j v hv
      cases n with
      | zero => exact stop j hv
      | succ n =>
        rw [World.steps] at hv
        cases e : run.scheduler u with
        | none => rw [e] at hv; exact stop j hv
        | some c =>
          rw [e] at hv
          obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
          obtain ⟨x, m', e'⟩ := mem_run_bind.1 m
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 e'
          exact ih _ _ _ _ _ _ (by simpa using b _) (batch u σ c j (run.fits u c e) x m') v k
  intro v hv
  rw [World.experiment_at] at hv
  obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  exact steps _ _ _ _ _ _ (run.bounded _ _) (start s m) v k

theorem batchAt_append {turns more : List Served} {i : ℕ} (lt : i < turns.length) : batchAt (turns ++ more) i = batchAt turns i := by
  rw [batchAt, batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]

theorem batchAt_lt {turns : List Served} {i b : ℕ} (e : batchAt turns i = some b) : b < turns.count .batch := by
  unfold batchAt at e
  split at e
  · next at_ =>
    obtain rfl := Option.some.inj e
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.1 at_
    conv_rhs => rw [← List.take_append_drop i turns, List.drop_eq_getElem_cons lt, at_]
    simp
  · cases e

theorem withoutLinks_eq (v : ServiceView (I.withLinks LinkFile)) : v.withoutLinks =
    { v with batches := v.batches.filterMap downShown, parts := v.parts.filterMap fun (turn, asked) => (batchAt (v.batches.map kindOf) turn).map (·, asked) } := by
  rw [← turns_eq]
  refine congrArg (fun l => ({ v with batches := l, parts := _ } : ServiceView I)) (List.filterMap_congr fun s _ => ?_)
  rcases s with ⟨_ | _, _ | _ | _, _⟩ <;> rfl

theorem withoutLinks_snoc (v : ServiceView (I.withLinks LinkFile)) (low : ∀ p ∈ v.parts, p.1 < v.batches.length) (s) :
    ({ v with batches := v.batches ++ [s] } : ServiceView (I.withLinks LinkFile)).withoutLinks =
      { v.withoutLinks with batches := v.withoutLinks.batches ++ (downShown s).toList } := by
  rw [withoutLinks_eq, withoutLinks_eq]
  dsimp only
  congr 1
  · rw [List.filterMap_append]; cases e : downShown s <;> simp [e]
  · exact List.filterMap_congr fun p mem => by rw [List.map_append, batchAt_append (by simpa using low p mem)]

def linkIn (s : Shown (I.withLinks LinkFile)) : Option LinkFile := s.2.1.bind (·.getRight?)

theorem links_snoc (v : ServiceView (I.withLinks LinkFile)) (s) :
    ({ v with batches := v.batches ++ [s] } : ServiceView (I.withLinks LinkFile)).links = v.links ++ (linkIn s).toList := by
  unfold ServiceView.links
  rw [List.filterMap_append]
  cases e : linkIn s <;> simp [show s.2.1.bind (·.getRight?) = _ from e]

theorem within_keeps (service : LinkingService I LinkFile) (budget : LinkBudget) (limits : Limits I.Mode) (B : ℕ) (h : Hash)
    (K : ServiceView I → List LinkFile → service.State → Prop) (P : Commitment × I.Published → Option LinkFile → Shown I → Prop)
    (start : ∀ s ∈ (service.start.run h).support, K { commitment := s.1, published := s.2.1 } [] s.2.2)
    (logs : ∀ u l σ q r, K u l σ → K { u with queryLog := q, randomSamples := r } l σ)
    (batch : ∀ u l σ (b : Batch I.Mode), K u l σ → limits.admits b.mode (b.members.map (·.1)) → ∀ x ∈ ((service.batch σ b.mode (b.members.map (·.1))).run h).support,
      K { u with batches := u.batches ++ [shownAt b x.1 x.2.1] } l x.2.2 ∧ P (u.commitment, u.published) l.getLast? (shownAt b x.1 x.2.1))
    (part : ∀ u l σ i a, K u l σ → i < u.batches.length → ∀ x ∈ ((service.part σ i a).run h).support, K { u with parts := u.parts ++ [(i, a, x.1)] } l x.2)
    (link : ∀ u l σ, K u l σ → l.length < budget.links → ∀ x ∈ ((service.link σ (l.length + 1)).run h).support, K u (l ++ [x.1]) x.2)
    (run : Run (I.withLinks LinkFile) { limits.withLinks with batches := B }) :
    ∀ v ∈ (((service.within budget).world.experiment run.scheduler run.adversary run.batchCount).run h).support,
      (∃ σ, K v.withoutLinks v.links σ) ∧ ∀ turn shown, v.batches[turn]? = some shown →
        (∃ s, shown = upShown LinkFile s ∧ P (v.commitment, v.published) (v.linkBefore turn) s) ∨ ∀ own ∈ shown.2.2, own.2 = none := by
  intro v mem
  let J (v : ServiceView (I.withLinks LinkFile)) (σ : List Served × service.State) : Prop :=
    σ.1 = v.batches.map kindOf ∧ K v.withoutLinks v.links σ.2 ∧ σ.1.count .batch = v.withoutLinks.batches.length ∧ σ.1.count .link = v.links.length ∧
    (∀ p ∈ v.parts, p.1 < v.batches.length) ∧ ∀ turn shown, v.batches[turn]? = some shown →
      (∃ s, shown = upShown LinkFile s ∧ P (v.commitment, v.published) (v.linkBefore turn) s) ∨ ∀ own ∈ shown.2.2, own.2 = none
  have snoc {v : ServiceView (I.withLinks LinkFile)} {turns σ σ'} (j : J v (turns, σ)) (s)
      (k : K { v.withoutLinks with batches := v.withoutLinks.batches ++ (downShown s).toList } (v.links ++ (linkIn s).toList) σ')
      (c : [kindOf s].count .batch = (downShown s).toList.length ∧ [kindOf s].count .link = (linkIn s).toList.length)
      (p : (∃ t, s = upShown LinkFile t ∧ P (v.commitment, v.published) v.links.getLast? t) ∨ ∀ own ∈ s.2.2, own.2 = none) :
      J { v with batches := v.batches ++ [s] } (turns ++ [kindOf s], σ') := by
    obtain ⟨j1, -, j3, j4, j5, j6⟩ := j
    refine ⟨by rw [List.map_append, ← j1]; rfl, ?_, ?_, ?_, fun p mem => (j5 p mem).trans_le (by simp), fun turn shown at_ => ?_⟩
    · rw [withoutLinks_snoc v j5, links_snoc]; exact k
    · rw [withoutLinks_snoc v j5, List.count_append, List.length_append, j3, c.1]
    · rw [links_snoc, List.count_append, List.length_append, j4, c.2]
    · rcases Nat.lt_or_ge turn v.batches.length with lt | ge
      · have := j6 turn shown (by rwa [List.getElem?_append_left lt] at at_)
        simpa only [ServiceView.linkBefore, List.take_append_of_le_length lt.le] using this
      · have len : turn = v.batches.length := by
          have := (List.getElem?_eq_some_iff.1 at_).1
          simp at this; omega
        subst len
        rw [List.getElem?_concat_length] at at_
        obtain rfl := Option.some.inj at_
        simpa only [ServiceView.linkBefore, List.take_left'] using p
  obtain ⟨σ, j⟩ := viewInvariant (service.within budget) h J run
    (fun s m => by
      obtain ⟨x, m', e⟩ := mem_run_bind.1 m
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
      exact ⟨rfl, start x m', rfl, rfl, nofun, nofun⟩)
    (fun u σ q r j => ⟨j.1, logs _ _ _ q r j.2.1, j.2.2⟩)
    (fun u ⟨turns, σ⟩ ⟨move, members⟩ j admitted x m0 => by
      replace m0 : x ∈ (RandomizedOracleAlgorithm.run h (if budget.Allows turns move then _ else _)).support := m0
      split at m0
      · next ok =>
        cases move with
        | none =>
          obtain ⟨made, m, e⟩ := mem_run_bind.1 m0
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
          rw [show turns.count .link = _ from j.2.2.2.1] at m
          refine snoc j (shownAt (I := I.withLinks LinkFile) ⟨none, members⟩ (some (.inr made.1)) fun _ => none) ?_ ⟨rfl, rfl⟩ (.inr fun own mem => ?_)
          · simpa [downShown, shownAt, linkIn] using link _ _ _ j.2.1 (j.2.2.2.1 ▸ ok) made m
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem; rfl
        | some mode =>
          obtain ⟨made, m, e⟩ := mem_run_bind.1 m0
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
          obtain ⟨k, p⟩ := batch _ _ _ ⟨mode, members⟩ j.2.1 admitted made m
          have up : shownAt (I := I.withLinks LinkFile) ⟨some mode, members⟩ (some (.inl made.1)) (fun i => some (made.2.1 i)) =
              upShown LinkFile (shownAt ⟨mode, members⟩ made.1 made.2.1) := by simp [shownAt, upShown]
          have := snoc j (upShown LinkFile (shownAt ⟨mode, members⟩ made.1 made.2.1)) (σ' := made.2.2) (by rw [down_up]; simpa [linkIn, upShown] using k)
            (by rw [down_up]; exact ⟨rfl, rfl⟩) (.inl ⟨_, rfl, p⟩)
          rwa [← up] at this
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m0
        refine snoc j (shownAt (I := I.withLinks LinkFile) ⟨move, members⟩ none fun _ => none) ?_ (by cases move <;> exact ⟨rfl, rfl⟩) (.inr fun own mem => ?_)
        · cases move <;> simpa [downShown, shownAt, linkIn] using j.2.1
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem; rfl)
    (fun u ⟨turns, σ⟩ i a ⟨j1, j2, j3, j4, j5, j6⟩ lt x m0 => by
      replace m0 : x ∈ (RandomizedOracleAlgorithm.run h ((batchAt turns i).elim _ _)).support := m0
      have parts (p) : ({ u with parts := u.parts ++ [(i, a, p)] } : ServiceView (I.withLinks LinkFile)).withoutLinks =
          { u.withoutLinks with parts := u.withoutLinks.parts ++ ((batchAt turns i).map (·, a, p)).toList } := by
        rw [withoutLinks_eq, withoutLinks_eq, ← show turns = _ from j1]
        cases e : batchAt turns i <;> simp [List.filterMap_append, e]
      have low (p) : ∀ q ∈ u.parts ++ [(i, a, p)], q.1 < u.batches.length := fun q mem => (List.mem_append.1 mem).elim (j5 q) fun one => List.mem_singleton.1 one ▸ lt
      cases e : batchAt turns i with
      | none =>
        rw [e] at m0 parts
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 m0
        exact ⟨j1, by rw [parts, Option.map_none, Option.toList_none, List.append_nil]; exact j2, by rw [parts]; exact j3, j4, low _, j6⟩
      | some b =>
        rw [e] at m0 parts
        obtain ⟨made, m, e'⟩ := mem_run_bind.1 m0
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 e'
        exact ⟨j1, by rw [parts]; exact part _ _ _ b a j2 (j3 ▸ batchAt_lt e) made m, by rw [parts]; exact j3, j4, low _, j6⟩) v mem
  exact ⟨⟨_, j.2.1⟩, j.2.2.2.2.2⟩

end VerifiableInference.Links
