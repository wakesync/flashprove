-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Mathlib

/-! Couplings of distributions, by which the page's random steps are compared with the implementation's. -/

namespace Proofs.Prover
variable {α β γ δ : Type} {R : α → β → Prop} {μ : PMF α} {ν : PMF β}

def Coupled (R : α → β → Prop) (μ : PMF α) (ν : PMF β) : Prop :=
  ∃ γ : PMF (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ ∀ z ∈ γ.support, R z.1 z.2

theorem bind_congr_support {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases z : μ a = 0
  · simp [z]
  · rw [h a z]

namespace Coupled

theorem of_maps (ω : PMF γ) (f : γ → α) (g : γ → β) (h : ∀ z ∈ ω.support, R (f z) (g z)) :
    Coupled R (ω.map f) (ω.map g) := by
  refine ⟨ω.map fun z => (f z, g z), PMF.map_comp .., PMF.map_comp .., fun z m => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact h y hy

theorem of_map_left (f : β → α) (e : μ = ν.map f) (h : ∀ b ∈ ν.support, R (f b) b) : Coupled R μ ν := by
  simpa only [PMF.map_id, e] using of_maps (R := R) ν f id h

theorem of_map_right (f : α → β) (e : ν = μ.map f) (h : ∀ a ∈ μ.support, R a (f a)) : Coupled R μ ν := by
  simpa only [PMF.map_id, e] using of_maps (R := R) μ id f h

theorem refl {R : α → α → Prop} (h : ∀ a ∈ μ.support, R a a) : Coupled R μ μ :=
  of_map_right id (PMF.map_id μ).symm h

theorem pure {a b} (h : R a b) : Coupled R (PMF.pure a) (PMF.pure b) :=
  ⟨PMF.pure (a, b), PMF.pure_map .., PMF.pure_map .., by simpa using h⟩

theorem map {S : γ → δ → Prop} {f : α → γ} {g : β → δ} (c : Coupled R μ ν)
    (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, R a b → S (f a) (g b)) : Coupled S (μ.map f) (ν.map g) := by
  obtain ⟨ω, rfl, rfl, r⟩ := c
  rw [PMF.map_comp, PMF.map_comp]
  exact of_maps ω _ _ fun z m => h _ ((PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩) _
    ((PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩) (r z m)

theorem mono {S : α → β → Prop} (c : Coupled R μ ν)
    (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, R a b → S a b) : Coupled S μ ν := by
  simpa only [PMF.map_id] using c.map (S := S) (f := id) (g := id) h

theorem symm (c : Coupled R μ ν) : Coupled (fun b a => R a b) ν μ := by
  obtain ⟨ω, rfl, rfl, r⟩ := c
  exact of_maps ω _ _ r

theorem bind {S : γ → δ → Prop} {f : α → PMF γ} {g : β → PMF δ} (c : Coupled R μ ν)
    (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, R a b → Coupled S (f a) (g b)) : Coupled S (μ.bind f) (ν.bind g) := by
  obtain ⟨ω, rfl, rfl, r⟩ := c
  have : ∀ z : α × β, ∃ k : PMF (γ × δ), z ∈ ω.support →
      k.map Prod.fst = f z.1 ∧ k.map Prod.snd = g z.2 ∧ ∀ y ∈ k.support, S y.1 y.2 := fun z => by
    by_cases m : z ∈ ω.support
    · exact (h _ ((PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩) _
        ((PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩) (r z m)).imp fun _ k _ => k
    · exact ⟨(f z.1).bind fun c => (g z.2).map (c, ·), fun k => (m k).elim⟩
  choose k hk using this
  refine ⟨ω.bind k, ?_, ?_, fun y m => ?_⟩
  · rw [PMF.map_bind, PMF.bind_map]; exact bind_congr_support fun z m => (hk z m).1
  · rw [PMF.map_bind, PMF.bind_map]; exact bind_congr_support fun z m => (hk z m).2.1
  · obtain ⟨z, mz, my⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (hk z mz).2.2 y my

theorem bind_eq {f : α → PMF γ} {g : β → PMF γ} (c : Coupled R μ ν) (h : ∀ a b, R a b → f a = g b) :
    μ.bind f = ν.bind g := by
  obtain ⟨ω, rfl, rfl, r⟩ := c
  rw [PMF.bind_map, PMF.bind_map]
  exact bind_congr_support fun z m => h _ _ (r z m)

theorem map_eq {f : α → γ} {g : β → γ} (c : Coupled R μ ν) (h : ∀ a b, R a b → f a = g b) : μ.map f = ν.map g :=
  c.bind_eq fun a b r => congrArg PMF.pure (h a b r)

theorem eq {ν : PMF α} (c : Coupled Eq μ ν) : μ = ν := by
  simpa only [PMF.map_id] using c.map_eq (f := id) (g := id) fun _ _ => id

theorem left (c : Coupled R μ ν) {a} (m : a ∈ μ.support) : ∃ b ∈ ν.support, R a b := by
  obtain ⟨ω, rfl, rfl, r⟩ := c
  obtain ⟨z, mz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨z.2, (PMF.mem_support_map_iff ..).2 ⟨z, mz, rfl⟩, r z mz⟩

theorem right (c : Coupled R μ ν) {b} (m : b ∈ ν.support) : ∃ a ∈ μ.support, R a b := c.symm.left m

end Coupled
end Proofs.Prover
