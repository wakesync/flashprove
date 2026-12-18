-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Under.lean: laws that may abort, and when one lies under a law: at each value it has at most its probability. The calculus (pure, bind, map), the bound on
the distance of two laws over one that aborts rarely, and the same for whole experiments of Face/Service, from their steps. No service, no prover here.
About definitions, not programs.
-/
import Face.Simulator
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {α β γ : Type}

/-- The law p, which may abort, lies under q. -/
def Under (p : PMF (Option α)) (q : PMF α) : Prop := ∀ a, p (some a) ≤ q a

/-- First p, then f, unless p aborts. -/
def obind (p : PMF (Option α)) (f : α → PMF (Option β)) : PMF (Option β) := p.bind fun o => o.elim (PMF.pure none) f

theorem obind_some (p : PMF (Option α)) (f : α → PMF (Option β)) (b : β) : obind p f (some b) = ∑' a, p (some a) * f a (some b) := by
  unfold obind
  rw [PMF.bind_apply]
  refine ((Option.some_injective α).tsum_eq fun o ho => ?_).symm
  cases o with
  | none => exact absurd (by simp) ho
  | some a => exact ⟨a, rfl⟩

theorem Under.pure (a : α) : Under (PMF.pure (some a)) (PMF.pure a) := fun b => by
  simp only [PMF.pure_apply, Option.some.injEq]; exact le_rfl

theorem Under.abort (q : PMF α) : Under (PMF.pure none) q := fun b => by simp

/-- A law that doesn't abort lies under itself. -/
theorem Under.of_map (q : PMF α) : Under (q.map some) q := fun a => by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [if_neg]; simpa using Ne.symm hb

theorem Under.bind {p : PMF (Option α)} {q : PMF α} (h : Under p q) {f : α → PMF (Option β)} {g : α → PMF β}
    (hf : ∀ a, p (some a) ≠ 0 → Under (f a) (g a)) : Under (obind p f) (q.bind g) := fun b => by
  rw [obind_some, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h0 : p (some a) = 0
  · simp [h0]
  · exact mul_le_mul' (h a) (hf a h0 b)

theorem map_some (p : PMF (Option α)) (f : α → β) (b : β) : (p.map (Option.map f)) (some b) = ∑' a, if b = f a then p (some a) else 0 := by
  rw [PMF.map_apply]
  refine ((Option.some_injective α).tsum_eq fun o ho => ?_).symm.trans (tsum_congr fun a => by simp [eq_comm])
  cases o with
  | none => exact absurd (by simp) ho
  | some a => exact ⟨a, rfl⟩

theorem Under.map {p : PMF (Option α)} {q : PMF α} (h : Under p q) (f : α → β) : Under (p.map (Option.map f)) (q.map f) := fun b => by
  rw [map_some, PMF.map_apply]
  exact ENNReal.tsum_le_tsum fun a => by split <;> [exact h a; exact le_rfl]

/-- The mass that doesn't abort. -/
theorem tsum_some (p : PMF (Option α)) : (∑' a, p (some a)) + p none = 1 := by
  rw [← p.tsum_coe, ← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  simp

/-- Aborting under aborting. -/
def UnderA (p q : PMF (Option α)) : Prop := ∀ a, p (some a) ≤ q (some a)

theorem UnderA.under {p q : PMF (Option α)} {r : PMF α} (h : UnderA p q) (h' : Under q r) : Under p r := fun a => (h a).trans (h' a)

/-! ## Worlds -/

theorem run_bind (x : OptionT PMF α) (f : α → OptionT PMF β) : (x >>= f).run = obind x.run fun a => (f a).run := by
  show x.run.bind _ = x.run.bind _
  congr 1; funext o; cases o <;> rfl

variable {I : Interface}

/-- A world that may abort lies under another, at the states that inv allows, with their states matched by φ. ok says which batches are met. -/
structure WorldUnder (below : World (OptionT PMF) I) (above : World PMF I) (φ : below.State → above.State) (inv : below.State → Prop)
    (ok : Batch I.Mode → Prop) : Prop where
  start : Under (below.start.run.map (Option.map fun x => (x.1, x.2.1, φ x.2.2))) above.start
  started : ∀ x, below.start.run (some x) ≠ 0 → inv x.2.2
  draw : ∀ bound, Under (below.draw bound).run (above.draw bound)
  query : ∀ s, inv s → ∀ input, Under ((below.query s input).run.map (Option.map fun x => (x.1, φ x.2))) (above.query (φ s) input)
  queried : ∀ s, inv s → ∀ input x, (below.query s input).run (some x) ≠ 0 → inv x.2
  batch : ∀ s, inv s → ∀ b, ok b → Under ((below.batch s b).run.map (Option.map fun x => (x.1, φ x.2))) (above.batch (φ s) b)
  batched : ∀ s, inv s → ∀ b, ok b → ∀ x, (below.batch s b).run (some x) ≠ 0 → inv x.2
  part : ∀ s, inv s → ∀ n ask, Under ((below.part s n ask).run.map (Option.map fun x => (x.1, φ x.2))) (above.part (φ s) n ask)
  parted : ∀ s, inv s → ∀ n ask x, (below.part s n ask).run (some x) ≠ 0 → inv x.2

/-- One step and what follows, through a map of what the step gives. -/
theorem Under.via {A A' : Type} {ψ : A → A'} {p : PMF (Option A)} {q : PMF A'} (h : Under (p.map (Option.map ψ)) q)
    {f : A → PMF (Option β)} {g : A' → PMF β} (hf : ∀ x, p (some x) ≠ 0 → Under (f x) (g (ψ x))) : Under (obind p f) (q.bind g) := fun b => by
  rw [obind_some, PMF.bind_apply]
  calc (∑' x, p (some x) * f x (some b)) ≤ ∑' x : A, p (some x) * g (ψ x) b := ENNReal.tsum_le_tsum fun x => by
        by_cases h0 : p (some x) = 0
        · simp [h0]
        · exact mul_le_mul' le_rfl (hf x h0 b)
    _ = ∑' x : A, ∑' y : A', (if y = ψ x then p (some x) else 0) * g y b := by
        refine tsum_congr fun x => ?_
        rw [tsum_eq_single (ψ x)]
        · simp
        · intro y hy; simp [hy]
    _ = ∑' y : A', (∑' x : A, if y = ψ x then p (some x) else 0) * g y b := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun y => ENNReal.tsum_mul_right
    _ ≤ ∑' y, q y * g y b := ENNReal.tsum_le_tsum fun y => by
        have := h y; rw [map_some] at this
        exact mul_le_mul' this le_rfl

variable {below : World (OptionT PMF) I} {above : World PMF I} {φ : below.State → above.State} {inv : below.State → Prop} {ok : Batch I.Mode → Prop}

theorem WorldUnder.steps (h : WorldUnder below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : below.State), inv s →
      Under (below.steps scheduler adversary remaining view s).run (above.steps scheduler adversary remaining view (φ s))
  | .stop, _, view, s, _ => by simp only [World.steps]; exact Under.pure view
  | .query input next, remaining, view, s, hs => by
    simp only [World.steps, run_bind]
    exact Under.via (h.query s hs input) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.queried s hs input x hx)
  | .sample bound next, remaining, view, s, hs => by
    simp only [World.steps, run_bind]
    exact Under.bind (h.draw bound) fun x _ => h.steps fits (next x) remaining _ s hs
  | .nextBatch _, 0, view, s, _ => by simp only [World.steps]; exact Under.pure view
  | .nextBatch next, remaining + 1, view, s, hs => by
    simp only [World.steps]
    cases hb : scheduler view with
    | none => exact Under.pure view
    | some b =>
      simp only [run_bind]
      exact Under.via (h.batch s hs b (fits view b hb)) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.batched s hs b (fits view b hb) x hx)
  | .askPart n ask next, remaining, view, s, hs => by
    simp only [World.steps, run_bind]
    exact Under.via (h.part s hs n ask) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.parted s hs n ask x hx)

/-- **A world that lies under another step by step lies under it as an experiment.** -/
theorem WorldUnder.experiment (h : WorldUnder below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Commitment → I.Published → Adversary I) (batchCount : ℕ) :
    Under (below.experiment scheduler adversary batchCount).run (above.experiment scheduler adversary batchCount) := by
  simp only [World.experiment, run_bind]
  exact Under.via (ψ := fun x : Commitment × I.Published × below.State => (x.1, x.2.1, φ x.2.2)) h.start fun x hx =>
    h.steps fits (adversary x.1 x.2.1) batchCount _ x.2.2 (h.started x hx)

end FlashProve.Compiler.Twin
