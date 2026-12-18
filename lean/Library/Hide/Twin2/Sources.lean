-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Sources.lean: where an input takes its randomness from: one label, or two. If, given a part of the labels (the coins), the sources
of a file's inputs are known, a string met by an input costs the weight of its sources, and so do two inputs that meet.
- meet_le: values prescribed by the view are met by sources with at most the sum of the weights.
- pair_le: two sources meet with at most the sum of the weights over the pairs.
Over letters: any law beside the labels.
-/
import Hide.Twin2.Fresh

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open Prob VerifiableInference Addr FlashProve.Compiler.Twin

variable {A G : Type}

/-- One label or two. -/
inductive Src (A : Type) : Type
  | one (a : A)
  | two (a b : A)

namespace Src

def weight : Src A → ℝ≥0∞
  | one _ => 1 / 2 ^ 256
  | two _ _ => 1 / 2 ^ 512

/-- The labels of a source. -/
def at_ (ω : A → Digest) : Src A → Digest × Option Digest
  | one a => (ω a, none)
  | two a b => (ω a, some (ω b))

def addresses : Src A → List A
  | one a => [a]
  | two a b => [a, b]

/-- Its labels are drawn, outside C, and no address stands twice. -/
def Ok (S : Finset A) (C : Set A) (s : Src A) : Prop := s.addresses.Nodup ∧ ∀ a ∈ s.addresses, a ∈ S ∧ a ∉ C

/-- Its labels drawn anew. -/
def redraw : Src A → (A → Digest) → PMF (A → Digest)
  | one a => relabel a
  | two a b => fun ω => (relabel a ω).bind (relabel b)

theorem redraw_stable {S : Finset A} {C : Set A} {s : Src A} (h : s.Ok S C) : Stable (labLaw S) s.redraw := by
  cases s with
  | one a => exact labLaw_stable (h.2 a (by simp [addresses])).1
  | two a b => exact (labLaw_stable (h.2 a (by simp [addresses])).1).then (labLaw_stable (h.2 b (by simp [addresses])).1)

/-- A redraw leaves all other labels. -/
theorem redraw_off {s : Src A} {ω ω' : A → Digest} (h : s.redraw ω ω' ≠ 0) {b : A} (hb : b ∉ s.addresses) : ω' b = ω b := by
  cases s with
  | one a =>
    exact Keeps.relabel (k := fun ω => ω b) (fun ω d => Function.update_of_ne (by simpa [addresses] using hb) _ _) ω ω' h
  | two a c =>
    have hb' : b ≠ a ∧ b ≠ c := by simpa [addresses] using hb
    exact (Keeps.relabel (k := fun ω => ω b) fun ω d => Function.update_of_ne hb'.1 _ _).then
      (Keeps.relabel (k := fun ω => ω b) fun ω d => Function.update_of_ne hb'.2 _ _) ω ω' h

/-- **A fresh source has a given value** with at most its weight. -/
theorem redraw_le {s : Src A} (h : s.addresses.Nodup) (ω : A → Digest) (v : Digest × Option Digest) {E : Set (A → Digest)}
    (hE : ∀ ω' ∈ E, s.at_ ω' = v) : eventProbability (s.redraw ω) E ≤ s.weight := by
  cases s with
  | one a => exact relabel_one v.1 fun ω' m => congrArg Prod.fst (hE ω' m)
  | two a b =>
    cases hv : v.2 with
    | none =>
      have : E = ∅ := Set.eq_empty_of_forall_notMem fun ω' m => by
        have := congrArg Prod.snd (hE ω' m); rw [hv] at this; simp [at_] at this
      rw [this]; simp [eventProbability]
    | some d =>
      refine relabel_two (by simpa [addresses] using h) v.1 d fun ω' m => ⟨congrArg Prod.fst (hE ω' m), ?_⟩
      have := congrArg Prod.snd (hE ω' m)
      rw [hv] at this
      exact Option.some.inj this

end Src

/-- The part of the labels in C. -/
def coinsIn (C : Set A) (ω : A → Digest) : C → Digest := fun c => ω c

/-- A side law, and the labels. -/
theorem event_support {X : Type} (p : PMF X) {E F : Set X} (h : ∀ x, p x ≠ 0 → x ∈ E → x ∈ F) : eventProbability p E ≤ eventProbability p F := by
  rw [event_eq, event_eq]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases z : p x = 0
  · simp [z]
  · refine mul_le_mul' le_rfl ?_
    by_cases e : x ∈ E
    · simp [e, h x z e]
    · simp [e]

theorem Src.at_congr {s : Src A} {ω ω' : A → Digest} (h : ∀ a ∈ s.addresses, ω' a = ω a) : s.at_ ω' = s.at_ ω := by
  cases s with
  | one a => simp [Src.at_, h a (by simp [Src.addresses])]
  | two a b => simp [Src.at_, h a (by simp [Src.addresses]), h b (by simp [Src.addresses])]

variable {μ : PMF G} {S : Finset A} {C : Set A}

/-- The labels beside the side law, drawn anew at a source. -/
def redrawIn (s : Src A) (z : G × (A → Digest)) : PMF (G × (A → Digest)) := (s.redraw z.2).map (z.1, ·)

theorem redrawIn_stable {s : Src A} (h : s.Ok S C) : Stable (both μ (labLaw S)) (redrawIn s) := Stable.snd μ (Src.redraw_stable h)

theorem redrawIn_off {s : Src A} {z z' : G × (A → Digest)} (h : redrawIn s z z' ≠ 0) : z'.1 = z.1 ∧ ∀ b ∉ s.addresses, z'.2 b = z.2 b := by
  obtain ⟨ω, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show z' ∈ (redrawIn s z).support from h)
  exact ⟨rfl, fun b hb => Src.redraw_off m hb⟩

theorem redrawIn_view {s : Src A} (h : s.Ok S C) (o : G × (C → Digest)) : Keeps (redrawIn s) fun z => (z.1, coinsIn C z.2) = o := fun z z' k => by
  obtain ⟨e, f⟩ := redrawIn_off k
  have c : coinsIn C z'.2 = coinsIn C z.2 := funext fun c => f c fun m => (h.2 c m).2 c.2
  simp only [e, c]

theorem redrawIn_event (s : Src A) (z : G × (A → Digest)) (E : Set (G × (A → Digest))) :
    eventProbability (redrawIn s z) E = eventProbability (s.redraw z.2) {ω | (z.1, ω) ∈ E} := PMF.toOuterMeasure_map_apply ..

/-- **Strings that the view prescribes are met rarely.** -/
theorem meet_le (srcs : G → (C → Digest) → Finset (Src A)) (ok : ∀ g c, ∀ s ∈ srcs g c, s.Ok S C)
    (val : G → (C → Digest) → Src A → Digest × Option Digest) {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → ∃ s ∈ srcs z.1 (coinsIn C z.2), s.at_ z.2 = val z.1 (coinsIn C z.2) s)
    {ε : ℝ≥0∞} (sum : ∀ g c, ∑ s ∈ srcs g c, s.weight ≤ ε) : eventProbability (both μ (labLaw S)) E ≤ ε := by
  refine shut_le (K := {s : Src A // s.Ok S C}) (fun z => (z.1, coinsIn C z.2)) (res := fun κ => redrawIn κ.1) (fun κ => redrawIn_stable κ.2)
    (fun o => (srcs o.1 o.2).subtype _) (fun o κ _ => redrawIn_view κ.2 o) (At := fun o κ => {z | κ.1.at_ z.2 = val o.1 o.2 κ.1})
    (fun z m k => ?_) (δ := fun κ => κ.1.weight) (fun o κ _ z _ _ => ?_) fun o => ?_
  · obtain ⟨s, a, b⟩ := cover z m k
    exact ⟨⟨s, ok _ _ s a⟩, Finset.mem_subtype.2 a, b⟩
  · rw [redrawIn_event]
    exact Src.redraw_le κ.2.1 _ _ fun ω m => m
  · rw [Finset.sum_subtype_eq_sum_filter (p := fun s => s.Ok S C) (f := Src.weight)]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum _ _)

/-- **Two sources meet rarely**: the second of each pair is fresh and shares no address with the first. -/
theorem pair_le (pairs : G → (C → Digest) → Finset (Src A × Src A))
    (ok : ∀ g c, ∀ s ∈ pairs g c, s.2.Ok S C ∧ ∀ a ∈ s.1.addresses, a ∉ s.2.addresses) {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → ∃ s ∈ pairs z.1 (coinsIn C z.2), s.1.at_ z.2 = s.2.at_ z.2)
    {ε : ℝ≥0∞} (sum : ∀ g c, ∑ s ∈ pairs g c, s.2.weight ≤ ε) : eventProbability (both μ (labLaw S)) E ≤ ε := by
  refine shut_le (K := {s : Src A × Src A // s.2.Ok S C ∧ ∀ a ∈ s.1.addresses, a ∉ s.2.addresses}) (fun z => (z.1, coinsIn C z.2))
    (res := fun κ => redrawIn κ.1.2) (fun κ => redrawIn_stable κ.2.1)
    (fun o => (pairs o.1 o.2).subtype _) (fun o κ _ => redrawIn_view κ.2.1 o) (At := fun _ κ => {z | κ.1.1.at_ z.2 = κ.1.2.at_ z.2})
    (fun z m k => ?_) (δ := fun κ => κ.1.2.weight) (fun o κ _ z _ _ => ?_) fun o => ?_
  · obtain ⟨s, a, b⟩ := cover z m k
    exact ⟨⟨s, ok _ _ s a⟩, Finset.mem_subtype.2 a, b⟩
  · rw [redrawIn_event]
    refine (event_support (F := {ω | κ.1.2.at_ ω = κ.1.1.at_ z.2}) _ fun ω k m => ?_).trans (Src.redraw_le κ.2.1.1 _ _ fun ω m => m)
    show κ.1.2.at_ ω = κ.1.1.at_ z.2
    rw [← (show κ.1.1.at_ ω = κ.1.2.at_ ω from m)]
    exact Src.at_congr fun a ha => Src.redraw_off k (κ.2.2 a ha)
  · rw [Finset.sum_subtype_eq_sum_filter (p := fun s : Src A × Src A => s.2.Ok S C ∧ ∀ a ∈ s.1.addresses, a ∉ s.2.addresses) (f := fun s => s.2.weight)]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum _ _)

end HashCore.Hide.Twin2
