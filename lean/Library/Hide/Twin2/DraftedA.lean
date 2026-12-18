-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftedA.lean: the drafted world of a maker whose drafts may abort (MakerA, tail, draftedA), worlds that may abort under
worlds that may abort (WorldUnderA: Hide/Twin2/Under's WorldUnder with an aborting upper world), and: the drafted world of a maker, read as one whose
drafts never abort, lies under the drafted world itself. Nothing here bounds a probability.
-/
import Hide.Twin2.Drafted
import Hide.Twin2.Under

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-! ## 1. Aborting under aborting -/

theorem UnderA.refl (p : PMF (Option α)) : UnderA p p := fun _ => le_rfl

theorem UnderA.trans {p q r : PMF (Option α)} (h : UnderA p q) (h' : UnderA q r) : UnderA p r := fun a => (h a).trans (h' a)

theorem UnderA.abort (q : PMF (Option α)) : UnderA (PMF.pure none) q := fun b => by simp

theorem UnderA.bind {p q : PMF (Option α)} (h : UnderA p q) {f g : α → PMF (Option β)} (hf : ∀ a, p (some a) ≠ 0 → UnderA (f a) (g a)) :
    UnderA (obind p f) (obind q g) := fun b => by
  rw [obind_some, obind_some]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h0 : p (some a) = 0
  · simp [h0]
  · exact mul_le_mul' (h a) (hf a h0 b)

/-- One step and what follows, through a map of what the step gives. -/
theorem UnderA.via {A A' : Type} {ψ : A → A'} {p : PMF (Option A)} {q : PMF (Option A')} (h : UnderA (p.map (Option.map ψ)) q)
    {f : A → PMF (Option β)} {g : A' → PMF (Option β)} (hf : ∀ x, p (some x) ≠ 0 → UnderA (f x) (g (ψ x))) : UnderA (obind p f) (obind q g) := fun b => by
  rw [obind_some, obind_some]
  calc (∑' x, p (some x) * f x (some b)) ≤ ∑' x : A, p (some x) * g (ψ x) (some b) := ENNReal.tsum_le_tsum fun x => by
        by_cases h0 : p (some x) = 0
        · simp [h0]
        · exact mul_le_mul' le_rfl (hf x h0 b)
    _ = ∑' x : A, ∑' y : A', (if y = ψ x then p (some x) else 0) * g y (some b) := by
        refine tsum_congr fun x => ?_
        rw [tsum_eq_single (ψ x)]
        · simp
        · intro y hy; simp [hy]
    _ = ∑' y : A', (∑' x : A, if y = ψ x then p (some x) else 0) * g y (some b) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun y => ENNReal.tsum_mul_right
    _ ≤ ∑' y, q (some y) * g y (some b) := ENNReal.tsum_le_tsum fun y => by
        have := h y; rw [map_some] at this
        exact mul_le_mul' this le_rfl

theorem under_maps {A B C : Type} (q : PMF A) (f : A → B) (g : B → C) (k : A → C) (e : ∀ a, g (f a) = k a) :
    Under ((q.map fun a => some (f a)).map (Option.map g)) (q.map k) := by
  have : (q.map fun a => some (f a)).map (Option.map g) = (q.map k).map some := by
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (fun u => PMF.map u q) (funext fun a => congrArg some (e a))
  rw [this]
  exact Under.of_map _

theorem Under.maps {A B C : Type} {p : PMF (Option A)} {q : PMF A} (h : Under p q) (f : A → B) (g : B → C) (k : A → C) (e : ∀ a, g (f a) = k a) :
    Under ((p.map (Option.map f)).map (Option.map g)) (q.map k) := by
  have : (p.map (Option.map f)).map (Option.map g) = p.map (Option.map k) := by
    rw [PMF.map_comp]
    refine congrArg (fun u => PMF.map u p) (funext fun o => ?_)
    cases o with
    | none => rfl
    | some a => exact congrArg some (e a)
  rw [this]
  exact h.map k

variable {I : Interface}

/-- A world that may abort lies under another that may abort, at the states that inv allows, with their states matched by φ. -/
structure WorldUnderA (below above : World (OptionT PMF) I) (φ : below.State → above.State) (inv : below.State → Prop)
    (ok : Batch I.Mode → Prop) : Prop where
  start : UnderA (below.start.run.map (Option.map fun x => (x.1, x.2.1, φ x.2.2))) above.start.run
  started : ∀ x, below.start.run (some x) ≠ 0 → inv x.2.2
  draw : ∀ bound, UnderA (below.draw bound).run (above.draw bound).run
  query : ∀ s, inv s → ∀ input, UnderA ((below.query s input).run.map (Option.map fun x => (x.1, φ x.2))) (above.query (φ s) input).run
  queried : ∀ s, inv s → ∀ input x, (below.query s input).run (some x) ≠ 0 → inv x.2
  batch : ∀ s, inv s → ∀ b, ok b → UnderA ((below.batch s b).run.map (Option.map fun x => (x.1, φ x.2))) (above.batch (φ s) b).run
  batched : ∀ s, inv s → ∀ b, ok b → ∀ x, (below.batch s b).run (some x) ≠ 0 → inv x.2
  part : ∀ s, inv s → ∀ n ask, UnderA ((below.part s n ask).run.map (Option.map fun x => (x.1, φ x.2))) (above.part (φ s) n ask).run
  parted : ∀ s, inv s → ∀ n ask x, (below.part s n ask).run (some x) ≠ 0 → inv x.2

variable {below above : World (OptionT PMF) I} {φ : below.State → above.State} {inv : below.State → Prop} {ok : Batch I.Mode → Prop}

theorem WorldUnderA.steps (h : WorldUnderA below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : below.State), inv s →
      UnderA (below.steps scheduler adversary remaining view s).run (above.steps scheduler adversary remaining view (φ s)).run
  | .stop, _, view, s, _ => by simp only [World.steps]; exact UnderA.refl _
  | .query input next, remaining, view, s, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.via (h.query s hs input) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.queried s hs input x hx)
  | .sample bound next, remaining, view, s, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.bind (h.draw bound) fun x _ => h.steps fits (next x) remaining _ s hs
  | .nextBatch _, 0, view, s, _ => by simp only [World.steps]; exact UnderA.refl _
  | .nextBatch next, remaining + 1, view, s, hs => by
    simp only [World.steps]
    cases hb : scheduler view with
    | none => exact UnderA.refl _
    | some b =>
      simp only [Twin.run_bind]
      exact UnderA.via (h.batch s hs b (fits view b hb)) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.batched s hs b (fits view b hb) x hx)
  | .askPart n ask next, remaining, view, s, hs => by
    simp only [World.steps, Twin.run_bind]
    exact UnderA.via (h.part s hs n ask) fun x hx => h.steps fits (next x.1) remaining _ x.2 (h.parted s hs n ask x hx)

/-- **Step by step, so as experiments.** -/
theorem WorldUnderA.experiment (h : WorldUnderA below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Commitment → I.Published → Adversary I) (batchCount : ℕ) :
    UnderA (below.experiment scheduler adversary batchCount).run (above.experiment scheduler adversary batchCount).run := by
  simp only [World.experiment, Twin.run_bind]
  exact UnderA.via (ψ := fun x : Commitment × I.Published × below.State => (x.1, x.2.1, φ x.2.2)) h.start fun x hx =>
    h.steps fits (adversary x.1 x.2.1) batchCount _ x.2.2 (h.started x hx)

/-! ## 2. The drafted world of a maker that may abort -/

/-- A maker whose draft may abort. -/
structure MakerA (Mode Published Outcome Report : Type) where
  Kept : Type
  start : Table → PMF ((Commitment × Published × Kept) × Table)
  draft : Kept → Batch Mode → Table → PMF (Option ((Draft Outcome × Told Report) × Table))

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- What the drafted world makes of a draft: what is shown and the next state. -/
def tail {Kept : Type} (slotsOf : Mode → ℕ) (state : DraftedState Kept Outcome Report) (batch : Batch Mode) (made : (Draft Outcome × Told Report) × Table) :
    Shown (proofsOnly Mode Published Report) × DraftedState Kept Outcome Report :=
  let draft := made.1.1
  let now := (made.1.2.1.1, inside (slotsOf batch.mode) made.1.2.1.2)
  let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft
  ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    (programAll made.2 (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft), state.1.2.1, state.1.2.2 ++ [(draft, none)]),
    state.2 ++ [made.1.2.2])

/-- The drafted world of a maker that may abort: Drafted.drafted, but for the abort. -/
def draftedA (maker : MakerA Mode Published Outcome Report) (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) :
    World (OptionT PMF) (proofsOnly Mode Published Report) where
  State := DraftedState maker.Kept Outcome Report
  start := OptionT.mk ((maker.start table).map fun made => some (made.1.1, made.1.2.1, (made.2, made.1.2.2, []), []))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query state input := OptionT.mk ((state.1.1.answer input).map fun answered => some (answered.1, (answered.2, state.1.2), state.2))
  batch state batch := OptionT.mk ((maker.draft state.1.2.1 batch state.1.1).map (Option.map (tail drafter slotsOf state batch)))
  part state batch _ := OptionT.mk
    (match state.2[batch]? with
    | none => pure (some (none, state))
    | some later => (bitCheckStep drafter slots state.1 batch later).map fun made => some (made.1, made.2, state.2))

/-- If the aborting drafts lie under a maker's, with the same start, the aborting drafted world lies under the drafted world. -/
theorem draftedA_world {Kept : Type} (start : Table → PMF ((Commitment × Published × Kept) × Table))
    (draftA : Kept → Batch Mode → Table → PMF (Option ((Draft Outcome × Told Report) × Table)))
    (draft : Kept → Batch Mode → Table → PMF ((Draft Outcome × Told Report) × Table)) (ok : Batch Mode → Prop)
    (under : ∀ kept batch table, ok batch → Under (draftA kept batch table) (draft kept batch table)) (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) :
    WorldUnder (draftedA drafter ⟨Kept, start, draftA⟩ table slotsOf slots) (drafted drafter ⟨Kept, start, draft⟩ table slotsOf slots) id (fun _ => True) ok where
  start := under_maps (start table) _ _ _ fun _ => rfl
  started _ _ := trivial
  draw bound := Under.of_map _
  query s _ input := under_maps (s.1.1.answer input) _ _ _ fun _ => rfl
  queried _ _ _ _ _ := trivial
  batch s _ b hb := Under.maps (under s.1.2.1 b s.1.1 hb) _ _ _ fun _ => rfl
  batched _ _ _ _ _ _ := trivial
  part s _ n ask := by
    show Under ((match s.2[n]? with | none => _ | some later => _ : PMF _).map _) (match s.2[n]? with | none => _ | some later => _)
    cases s.2[n]? with
    | none => exact (PMF.pure_map _ _) ▸ Under.pure _
    | some later => exact under_maps (bitCheckStep drafter slots s.1 n later) _ _ _ fun _ => rfl
  parted _ _ _ _ _ _ := trivial

end FlashProve.Compiler.Twin2
