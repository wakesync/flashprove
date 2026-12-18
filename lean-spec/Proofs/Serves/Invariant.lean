-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms

/-! Induction over the runs of a service. -/

noncomputable section
namespace Proofs.Serves
open Statements
variable {I : Interface}

/-- Each step of the service keeps `Inv`, a property of the commitment, the published files, the batches and bit checks so
far, and the state. -/
structure Keeps (service : Service I) (admits : I.Mode → List ClientRequest → Prop) (hash : Hash)
    (Inv : Commitment → I.Published → List (Shown I) → List (ℕ × I.Ask × Option I.Answer) → service.State → Prop) : Prop where
  start : ∀ s ∈ (service.start.run hash).support, Inv s.1 s.2.1 [] [] s.2.2
  batch : ∀ {C published batches bitChecks state} (batch : Batch I.Mode), Inv C published batches bitChecks state →
    admits batch.mode (batch.members.map (·.1)) →
    ∀ r ∈ ((service.batch state batch.mode (batch.members.map (·.1))).run hash).support,
      Inv C published (batches ++ [(batch.mode, r.1,
        (batch.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, r.2.1 member.2))]) bitChecks r.2.2
  bitCheck : ∀ {C published batches bitChecks state} (k : ℕ) (a : I.Ask), Inv C published batches bitChecks state → k < batches.length →
    ∀ r ∈ ((service.ask state k a).run hash).support, Inv C published batches (bitChecks ++ [(k, a, r.1)]) r.2

theorem mem_bind {α β : Type} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {hash y} :
    y ∈ ((a >>= f).run hash).support ↔ ∃ x ∈ (a.run hash).support, y ∈ ((f x).run hash).support := by
  rw [RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff]

theorem mem_pure {α : Type} {x y : α} {hash} : y ∈ ((pure x : RandomizedAlgorithm α).run hash).support ↔ y = x :=
  PMF.mem_support_pure_iff ..

theorem Keeps.steps {service : Service I} {admits hash Inv} (k : Keeps service admits hash Inv)
    {scheduler : ServiceView I → Option (Batch I.Mode)}
    (fits : ∀ view, ∀ batch ∈ scheduler view, admits batch.mode (batch.members.map (·.1))) (adversary : Adversary I) :
    ∀ queries bitChecks remaining (view : ServiceView I) (state : service.State),
      adversary.Bounded queries bitChecks view.batches.length →
      Inv view.commitment view.published view.batches view.asks state →
      ∀ last ∈ ((service.world.steps scheduler adversary remaining view state).run hash).support,
        ∃ state, Inv last.commitment last.published last.batches last.asks state := by
  induction adversary with
  | stop => intro _ _ _ view state _ inv last m; obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
  | query input next ih =>
    intro q a n view state b inv last m
    obtain ⟨x, mx, m⟩ := mem_bind.1 m
    obtain rfl : x = (hash input, state) := (PMF.mem_support_pure_iff ..).1 mx
    exact ih _ _ _ n _ state (by exact b.2 _) (by exact inv) last m
  | sample bound next ih =>
    intro q a n view state b inv last m
    obtain ⟨x, -, m⟩ := mem_bind.1 m
    exact ih x _ _ n _ state (by exact b _) (by exact inv) last m
  | nextBatch next ih =>
    intro q a n view state b inv last m
    cases n with
    | zero => obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
    | succ n =>
      rw [World.steps] at m
      cases e : scheduler view with
      | none => rw [e] at m; obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
      | some batch =>
        rw [e] at m
        obtain ⟨x, mx, m⟩ := mem_bind.1 m
        obtain ⟨r, mr, mx⟩ := mem_bind.1 mx
        obtain rfl := mem_pure.1 mx
        exact ih _ q a n _ r.2.2 (by simpa using b _) (by exact k.batch batch inv (fits view batch e) r mr) last m
  | ask i what next ih =>
    intro q a n view state b inv last m
    obtain ⟨x, mx, m⟩ := mem_bind.1 m
    exact ih _ _ _ n _ x.2 (by exact b.2.2 _) (by exact k.bitCheck i what inv b.2.1 x mx) last m

theorem holds_of_keeps {service : Service I} {limits : Limits I.Mode} {property : Hash → ServiceView I → Prop} {Inv : Hash → _}
    (k : ∀ hash, Keeps service limits.admits hash (Inv hash))
    (h : ∀ hash (view : ServiceView I) state, Inv hash view.commitment view.published view.batches view.asks state →
      property hash view) : HoldsInEveryRun service limits property := by
  intro run hash view m
  obtain ⟨s, ms, m⟩ := mem_bind.1 m
  obtain ⟨state, inv⟩ := (k hash).steps run.fits _ _ _ _ { commitment := s.1, published := s.2.1 } s.2.2
    (run.bounded s.1 s.2.1) ((k hash).start s ms) view m
  exact h hash view state inv

end Proofs.Serves
