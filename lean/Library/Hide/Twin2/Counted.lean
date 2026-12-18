-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Counted.lean: Hide/Twin2/Under's and DraftedA's «step by step, so as experiments», with three freedoms: the invariant may read the number of batches
that remain; the two states are compared through maps into a third type; bit checks are compared only if the adversary may ask for one.
Generic.
-/
import Hide.Twin2.DraftedA

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β : Type} {I : Interface}

/-- One step and what follows, the results compared through two maps. -/
theorem Under.via2 {A A' M : Type} {φ : A → M} {π : A' → M} {p : PMF (Option A)} {q : PMF A'} (h : Under (p.map (Option.map φ)) (q.map π))
    {f : A → PMF (Option β)} {g : A' → PMF β} (hf : ∀ x y, p (some x) ≠ 0 → φ x = π y → Under (f x) (g y)) : Under (obind p f) (q.bind g) := fun b => by
  let H : M → ℝ≥0∞ := fun u => ⨅ y, ⨅ _ : u = π y, g y b
  rw [obind_some, PMF.bind_apply]
  calc (∑' x, p (some x) * f x (some b)) ≤ ∑' x : A, p (some x) * H (φ x) := ENNReal.tsum_le_tsum fun x => by
        by_cases h0 : p (some x) = 0
        · simp [h0]
        · exact mul_le_mul' le_rfl (le_iInf fun y => le_iInf fun e => hf x y h0 e b)
    _ = ∑' x : A, ∑' u : M, (if u = φ x then p (some x) else 0) * H u := by
        refine tsum_congr fun x => ?_
        rw [tsum_eq_single (φ x)]
        · simp
        · intro u hu; simp [hu]
    _ = ∑' u : M, (∑' x : A, if u = φ x then p (some x) else 0) * H u := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun u => ENNReal.tsum_mul_right
    _ = ∑' u : M, (p.map (Option.map φ)) (some u) * H u := by simp only [map_some]
    _ ≤ ∑' u : M, (q.map π) u * H u := ENNReal.tsum_le_tsum fun u => mul_le_mul' (h u) le_rfl
    _ = ∑' u : M, (∑' y : A', if u = π y then q y else 0) * H u := by simp only [PMF.map_apply]
    _ = ∑' y : A', ∑' u : M, (if u = π y then q y else 0) * H u := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun u => ENNReal.tsum_mul_right.symm
    _ = ∑' y : A', q y * H (π y) := by
        refine tsum_congr fun y => ?_
        rw [tsum_eq_single (π y)]
        · simp
        · intro u hu; simp [hu]
    _ ≤ ∑' y : A', q y * g y b := ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (iInf_le_of_le y (iInf_le _ rfl))

/-- A world that may abort lies under a world of laws, step by step. The number is that of the batches that remain. -/
structure StepsUnder (below : World (OptionT PMF) I) (above : World PMF I) {M : Type} (φ : below.State → M) (π : above.State → M)
    (inv : ℕ → below.State → Prop) (ok : Batch I.Mode → Prop) (live : Prop) : Prop where
  draw : ∀ bound, Under (below.draw bound).run (above.draw bound)
  query : ∀ n s t, inv n s → φ s = π t → ∀ input,
    Under ((below.query s input).run.map (Option.map fun x => (x.1, φ x.2))) ((above.query t input).map fun x => (x.1, π x.2))
  queried : ∀ n s, inv n s → ∀ input x, (below.query s input).run (some x) ≠ 0 → inv n x.2
  batch : ∀ n s t, inv (n + 1) s → φ s = π t → ∀ b, ok b →
    Under ((below.batch s b).run.map (Option.map fun x => (x.1, φ x.2))) ((above.batch t b).map fun x => (x.1, π x.2))
  batched : ∀ n s, inv (n + 1) s → ∀ b, ok b → ∀ x, (below.batch s b).run (some x) ≠ 0 → inv n x.2
  part : live → ∀ n s t, inv n s → φ s = π t → ∀ i ask,
    Under ((below.part s i ask).run.map (Option.map fun x => (x.1, φ x.2))) ((above.part t i ask).map fun x => (x.1, π x.2))
  parted : live → ∀ n s, inv n s → ∀ i ask x, (below.part s i ask).run (some x) ≠ 0 → inv n x.2

section under
variable {below : World (OptionT PMF) I} {above : World PMF I} {M : Type} {φ : below.State → M} {π : above.State → M}
  {inv : ℕ → below.State → Prop} {ok : Batch I.Mode → Prop} {live : Prop}

theorem StepsUnder.steps (h : StepsUnder below above φ π inv ok live) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : below.State) (t : above.State) (queries parts seen : ℕ),
      adversary.Bounded queries parts seen → (0 < parts → live) → inv remaining s → φ s = π t →
      Under (below.steps scheduler adversary remaining view s).run (above.steps scheduler adversary remaining view t)
  | .stop, _, view, s, t, _, _, _, _, _, _, _ => by simp only [World.steps]; exact Under.pure view
  | .query input next, remaining, view, s, t, _, _, _, bd, lv, hs, e => by
    simp only [World.steps, Twin.run_bind]
    refine Under.via2 (φ := fun x : Digest × below.State => (x.1, φ x.2)) (π := fun x : Digest × above.State => (x.1, π x.2)) (h.query _ s t hs e input) ?_
    rintro ⟨a, s'⟩ ⟨a', t'⟩ hx exy
    obtain ⟨rfl, e'⟩ := Prod.mk.inj exy
    exact h.steps fits (next a) remaining _ s' t' _ _ _ (bd.2 a) lv (h.queried _ s hs input _ hx) e'
  | .sample bound next, remaining, view, s, t, _, _, _, bd, lv, hs, e => by
    simp only [World.steps, Twin.run_bind]
    exact Under.bind (h.draw bound) fun x _ => h.steps fits (next x) remaining _ s t _ _ _ (bd x) lv hs e
  | .nextBatch _, 0, view, s, t, _, _, _, _, _, _, _ => by simp only [World.steps]; exact Under.pure view
  | .nextBatch next, remaining + 1, view, s, t, _, _, _, bd, lv, hs, e => by
    simp only [World.steps]
    cases hb : scheduler view with
    | none => exact Under.pure view
    | some b =>
      simp only [Twin.run_bind]
      refine Under.via2 (φ := fun x : Shown I × below.State => (x.1, φ x.2)) (π := fun x : Shown I × above.State => (x.1, π x.2))
        (h.batch _ s t hs e b (fits view b hb)) ?_
      rintro ⟨a, s'⟩ ⟨a', t'⟩ hx exy
      obtain ⟨rfl, e'⟩ := Prod.mk.inj exy
      exact h.steps fits (next a) remaining _ s' t' _ _ _ (bd a) lv (h.batched _ s hs b (fits view b hb) _ hx) e'
  | .askPart n ask next, remaining, view, s, t, _, _, _, bd, lv, hs, e => by
    simp only [World.steps, Twin.run_bind]
    refine Under.via2 (φ := fun x : Option I.Part × below.State => (x.1, φ x.2)) (π := fun x : Option I.Part × above.State => (x.1, π x.2))
      (h.part (lv bd.1) _ s t hs e n ask) ?_
    rintro ⟨a, s'⟩ ⟨a', t'⟩ hx exy
    obtain ⟨rfl, e'⟩ := Prod.mk.inj exy
    exact h.steps fits (next a) remaining _ s' t' _ (_ - 1) _ (bd.2.2 a) (fun _ => lv bd.1) (h.parted (lv bd.1) _ s hs n ask _ hx) e'

/-- **Step by step, so as experiments.** -/
theorem StepsUnder.experiment (h : StepsUnder below above φ π inv ok live) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Commitment → I.Published → Adversary I) (count queries parts : ℕ) (bounded : ∀ c p, (adversary c p).Bounded queries parts 0) (lv : 0 < parts → live)
    (start : Under (below.start.run.map (Option.map fun x => (x.1, x.2.1, φ x.2.2))) (above.start.map fun x => (x.1, x.2.1, π x.2.2)))
    (started : ∀ x, below.start.run (some x) ≠ 0 → inv count x.2.2) :
    Under (below.experiment scheduler adversary count).run (above.experiment scheduler adversary count) := by
  simp only [World.experiment, Twin.run_bind]
  refine Under.via2 (φ := fun x : Commitment × I.Published × below.State => (x.1, x.2.1, φ x.2.2))
    (π := fun x : Commitment × I.Published × above.State => (x.1, x.2.1, π x.2.2)) start ?_
  rintro ⟨c, p, s⟩ ⟨c', p', t⟩ hx exy
  obtain ⟨rfl, exy⟩ := Prod.mk.inj exy
  obtain ⟨rfl, e⟩ := Prod.mk.inj exy
  exact h.steps fits _ count _ s t _ _ _ (bounded c p) lv (started _ hx) e

end under

/-- A world that may abort lies under another that may abort, step by step. -/
structure StepsUnderA (below above : World (OptionT PMF) I) (φ : below.State → above.State) (inv : ℕ → below.State → Prop) (ok : Batch I.Mode → Prop)
    (live : Prop) : Prop where
  draw : ∀ bound, UnderA (below.draw bound).run (above.draw bound).run
  query : ∀ n s, inv n s → ∀ input, UnderA ((below.query s input).run.map (Option.map fun x => (x.1, φ x.2))) (above.query (φ s) input).run
  queried : ∀ n s, inv n s → ∀ input x, (below.query s input).run (some x) ≠ 0 → inv n x.2
  batch : ∀ n s, inv (n + 1) s → ∀ b, ok b → UnderA ((below.batch s b).run.map (Option.map fun x => (x.1, φ x.2))) (above.batch (φ s) b).run
  batched : ∀ n s, inv (n + 1) s → ∀ b, ok b → ∀ x, (below.batch s b).run (some x) ≠ 0 → inv n x.2
  part : live → ∀ n s, inv n s → ∀ i ask, UnderA ((below.part s i ask).run.map (Option.map fun x => (x.1, φ x.2))) (above.part (φ s) i ask).run
  parted : live → ∀ n s, inv n s → ∀ i ask x, (below.part s i ask).run (some x) ≠ 0 → inv n x.2

section underA
variable {below above : World (OptionT PMF) I} {φ : below.State → above.State} {inv : ℕ → below.State → Prop} {ok : Batch I.Mode → Prop} {live : Prop}

theorem StepsUnderA.steps (h : StepsUnderA below above φ inv ok live) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : below.State) (queries parts seen : ℕ),
      adversary.Bounded queries parts seen → (0 < parts → live) → inv remaining s →
      UnderA (below.steps scheduler adversary remaining view s).run (above.steps scheduler adversary remaining view (φ s)).run
  | .stop, _, view, s, _, _, _, _, _, _ => by simp only [World.steps]; exact UnderA.refl _
  | .query input next, remaining, view, s, _, _, _, bd, lv, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.via (h.query _ s hs input) fun x hx => h.steps fits (next x.1) remaining _ x.2 _ _ _ (bd.2 x.1) lv (h.queried _ s hs input x hx)
  | .sample bound next, remaining, view, s, _, _, _, bd, lv, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.bind (h.draw bound) fun x _ => h.steps fits (next x) remaining _ s _ _ _ (bd x) lv hs
  | .nextBatch _, 0, view, s, _, _, _, _, _, _ => by simp only [World.steps]; exact UnderA.refl _
  | .nextBatch next, remaining + 1, view, s, _, _, _, bd, lv, hs => by
    simp only [World.steps]
    cases hb : scheduler view with
    | none => exact UnderA.refl _
    | some b =>
      simp only [Twin.run_bind]
      exact UnderA.via (h.batch _ s hs b (fits view b hb)) fun x hx =>
        h.steps fits (next x.1) remaining _ x.2 _ _ _ (bd x.1) lv (h.batched _ s hs b (fits view b hb) x hx)
  | .askPart n ask next, remaining, view, s, _, _, _, bd, lv, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.via (h.part (lv bd.1) _ s hs n ask) fun x hx =>
      h.steps fits (next x.1) remaining _ x.2 _ (_ - 1) _ (bd.2.2 x.1) (fun _ => lv bd.1) (h.parted (lv bd.1) _ s hs n ask x hx)

theorem StepsUnderA.experiment (h : StepsUnderA below above φ inv ok live) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Commitment → I.Published → Adversary I) (count queries parts : ℕ) (bounded : ∀ c p, (adversary c p).Bounded queries parts 0) (lv : 0 < parts → live)
    (start : UnderA (below.start.run.map (Option.map fun x => (x.1, x.2.1, φ x.2.2))) above.start.run)
    (started : ∀ x, below.start.run (some x) ≠ 0 → inv count x.2.2) :
    UnderA (below.experiment scheduler adversary count).run (above.experiment scheduler adversary count).run := by
  simp only [World.experiment, Twin.run_bind]
  exact UnderA.via (ψ := fun x : Commitment × I.Published × below.State => (x.1, x.2.1, φ x.2.2)) start fun x hx =>
    h.steps fits (adversary x.1 x.2.1) count _ x.2.2 _ _ _ (bounded _ _) lv (started x hx)

end underA

end FlashProve.Compiler.Twin2
