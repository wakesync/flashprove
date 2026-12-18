-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/AverageL.lean: the average over the string for the simulator with links. Its link, too, only asks its table, so a uniform answer laid at a piece's input
before the start is not noticed; and the error with links is affine in the probability of a dropped attempt.
-/
import Hide.Twin2.Average
import Face.HidesLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

/-- The error with links is affine in the probability of a dropped attempt. -/
theorem errorWithLinks_mean (names : List Bytes) (bounds : HidingBounds) (sizes : ProverSizes) (copies : ℕ) (budget : LinkBudget) (b q : ℕ) (abort : List Bytes → ℝ≥0∞)
    (rare : mean names abort ≤ bounds.abort) :
    (mean names fun string => hidingErrorWithLinks { bounds with abort := abort string } sizes copies budget b q) ≤ hidingErrorWithLinks bounds sizes copies budget b q := by
  simp only [hidingErrorWithLinks, add_assoc]
  rw [mean_mul, mean_add, mean_mul, mean_const]
  gcongr

/-- A uniform answer laid in the table of a state with turns. -/
def fillTurns {R₀ R₁ R₂ : Type} (x : BitString) (σ : (R₀ × Table × R₁) × R₂) : PMF ((R₀ × Table × R₁) × R₂) :=
  (fill x σ.1.2.1).map fun T => ((σ.1.1, T, σ.1.2.2), σ.2)

theorem of_lazy_turns {R₀ R₁ R₂ γ : Type} {x : BitString} (op : (R₀ × Table × R₁) × R₂ → PMF (γ × ((R₀ × Table × R₁) × R₂)))
    (lazy : ∀ ρ₀ ρ₁ ρ₂, Lazy x fun T => (op ((ρ₀, T, ρ₁), ρ₂)).map fun r => ((r.1, r.2.1.1, r.2.1.2.2, r.2.2), r.2.1.2.1)) (σ : (R₀ × Table × R₁) × R₂) :
    (fillTurns x σ).bind op = (op σ).bind fun r => (fillTurns x r.2).map fun σ' => (r.1, σ') := by
  have key := congrArg (PMF.map fun r : (γ × R₀ × R₁ × R₂) × Table => (r.1.1, ((r.1.2.1, r.2, r.1.2.2.1), r.1.2.2.2))) (lazy σ.1.1 σ.1.2.2 σ.2 σ.1.2.1)
  simp only [fillTurns, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.mk.eta, PMF.bind_pure] at key ⊢
  exact key

section honest

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (budget : LinkBudget) (leak : Batch (Option T.Mode) → PMF (Option (List Bool × List ℕ) × Option (List Report))) (count : ℕ)

/-- The ideal world with links whose simulator starts from a table. -/
abbrev linkedIdeal (table : Table) : World PMF ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)) :=
  ((honest.linkingSimulator later table).within budget).world leak count

theorem linkedIdeal_query (name : Bytes) (σ : (linkedIdeal honest later budget leak count fun _ => none).State) (input : BitString) :
    (fillTurns (pieceInput name) σ).bind ((linkedIdeal honest later budget leak count fun _ => none).query · input) =
      ((linkedIdeal honest later budget leak count fun _ => none).query σ input).bind fun r => (fillTurns (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy_turns (fun σ => (linkedIdeal honest later budget leak count fun _ => none).query σ input) (fun ρ₀ ρ₁ ρ₂ => ?_) σ
  refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_answer _ input) fun d => (d, ρ₀, ρ₁, ρ₂))
  show PMF.map _ (PMF.map _ (PMF.map _ (PMF.map _ (T'.answer input)))) = _
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-- A turn of the simulator within the budget does not notice the answer. -/
theorem lazy_turn (name : Bytes) (turns : List Served) (kept) (drafts) (move : Option T.Mode) (requests : List ClientRequest) (leaked : Option (List Bool × List ℕ)) :
    Lazy (pieceInput name) fun table => (((honest.linkingSimulator later fun _ => none).within budget).batch (turns, table, kept, drafts) move requests leaked).map
      fun r => ((r.1, r.2.1, r.2.2.1, r.2.2.2.2), r.2.2.2.1) := by
  have off : ∀ use ∈ [23, 6], ∀ bytes, HashCore.Hide.Twin2.bits (tagged use bytes) ≠ pieceInput name := fun use mem bytes => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact off_piece (by norm_num) (by norm_num) _ _
  have link : Lazy (pieceInput name) fun table => (((honest.linkingSimulator later fun _ => none).link (table, kept, drafts) (turns.count .link + 1)).bind fun made =>
      (PMF.pure ((some (.inr made.1) : Option ((proofsOnly T.Mode (List ProofFiles) Report).BatchFile ⊕ List ProofFiles)),
        (fun _ : ℕ => (none : Option (proofsOnly T.Mode (List ProofFiles) Report).Package)), turns ++ [.link], made.2))).map
      fun r => ((r.1, r.2.1, r.2.2.1, r.2.2.2.2), r.2.2.2.1) := by
    refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_answeredBy (pieceInput name) ((honest.linkingDrafter later).link kept (turns.count .link + 1)))
      fun made => (some (.inr made.1), fun _ => none, turns ++ [.link], made.2, drafts))
    show PMF.map _ (PMF.bind (PMF.map _ _) _) = _
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    exact PMF.pure_map _ _
  by_cases allowed : budget.Allows turns move
  · cases move with
    | none => exact Lazy.congr (fun T' => by simp only [LinkingSimulator.within, if_pos allowed]; rfl) link
    | some mode =>
      cases leaked with
      | none => exact Lazy.congr (fun T' => by simp only [LinkingSimulator.within, if_pos allowed]; rfl) link
      | some l =>
        refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_core_batch (honest.linkingDrafter later).toDrafter off (protocol mode).slots kept drafts mode requests
          (l.1, l.2.filterMap fun slot => if inside : slot < (protocol mode).slots then some ⟨slot, inside⟩ else none))
          fun r => (some (.inl r.1), fun index => some (r.2.1 index), turns ++ [.batch], r.2.2))
        simp only [LinkingSimulator.within, if_pos allowed]
        refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        exact PMF.pure_map _ _
  · refine Lazy.congr (fun T' => ?_) (lazy_pure _ (none, fun _ => none, turns ++ [.refused], kept, drafts))
    simp only [LinkingSimulator.within, if_neg allowed]
    exact PMF.pure_map _ _

theorem linkedIdeal_batch (name : Bytes) (σ : (linkedIdeal honest later budget leak count fun _ => none).State) (b : Batch (Option T.Mode)) :
    (fillTurns (pieceInput name) σ).bind ((linkedIdeal honest later budget leak count fun _ => none).batch · b) =
      ((linkedIdeal honest later budget leak count fun _ => none).batch σ b).bind fun r => (fillTurns (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy_turns (fun σ => (linkedIdeal honest later budget leak count fun _ => none).batch σ b) (fun ρ₀ ρ₁ ρ₂ => ?_) σ
  obtain ⟨kept, drafts⟩ := ρ₁
  refine Lazy.congr (fun T' => ?_) (lazy_draw (leak b) fun l => lazy_map (lazy_turn honest later budget name ρ₀ kept drafts b.mode b.corrupted l.1)
    fun r => ((b.mode, r.1, b.corrupted.zipIdx.map fun member => (member.1, r.2.1 member.2)), r.2.2.1, r.2.2.2, ρ₂ ++ [l.2]))
  refine (PMF.map_bind _ _ _).trans ?_
  congr 1; funext l
  refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  exact PMF.pure_map _ _

theorem linkedIdeal_part (name : Bytes) (σ : (linkedIdeal honest later budget leak count fun _ => none).State) (i : ℕ) (ask : Unit) :
    (fillTurns (pieceInput name) σ).bind ((linkedIdeal honest later budget leak count fun _ => none).part · i ask) =
      ((linkedIdeal honest later budget leak count fun _ => none).part σ i ask).bind fun r => (fillTurns (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy_turns (fun σ => (linkedIdeal honest later budget leak count fun _ => none).part σ i ask) (fun ρ₀ ρ₁ ρ₂ => ?_) σ
  obtain ⟨kept, drafts⟩ := ρ₁
  cases h : ρ₂[i]? with
  | none =>
    refine Lazy.congr (fun T' => ?_) (lazy_pure _ (none, ρ₀, (kept, drafts), ρ₂))
    simp only [ServiceSimulator.world, h]
    exact PMF.pure_map _ _
  | some told =>
    have idle : (batchAt ρ₀ i = none ∨ told = none) → Lazy (pieceInput name) fun T => ((linkedIdeal honest later budget leak count fun _ => none).part ((ρ₀, T, kept, drafts), ρ₂) i ask).map
        fun r => ((r.1, r.2.1.1, r.2.1.2.2, r.2.2), r.2.1.2.1) := fun no => by
      refine Lazy.congr (fun T' => ?_) (lazy_pure _ (none, ρ₀, (kept, drafts), ρ₂))
      simp only [ServiceSimulator.world, h, LinkingSimulator.within]
      rcases no with no | rfl
      · simp only [no]
        exact (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)
      · cases batchAt ρ₀ i <;> exact (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)
    cases g : batchAt ρ₀ i with
    | none => exact idle (.inl g)
    | some batch =>
      cases told with
      | none => exact idle (.inr rfl)
      | some reports =>
        refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_core_part (honest.linkingDrafter later).toDrafter
          (fun bytes => off_piece (by norm_num) (by norm_num) bytes name) (salts_off honest name) (protocol honest.first).slots kept drafts batch ask reports)
          fun r => (r.1, ρ₀, r.2, ρ₂))
        simp only [ServiceSimulator.world, h, LinkingSimulator.within, g]
        refine (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm))
        rfl

variable (scheduler : ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)) → Option (Batch (Option T.Mode)))
  (adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)))

/-- The ideal experiment with links from a table: the drafter's start on the table, then steps that do not read the table of the start. -/
theorem linkedIdeal_experiment (n : ℕ) (table : Table) :
    (linkedIdeal honest later budget leak count table).experiment scheduler adversary n =
      ((honest.linkingDrafter later).start.answeredBy Table.answer table).bind fun r =>
        (linkedIdeal honest later budget leak count fun _ => none).steps scheduler (adversary r.1.1 r.1.2.1) n { commitment := r.1.1, published := r.1.2.1 }
          (([], r.2, r.1.2.2, []), []) := by
  show PMF.bind (PMF.map _ (PMF.map _ (PMF.bind ((honest.linkingDrafter later).start.answeredBy Table.answer table) _))) _ = _
  rw [PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  congr 1; funext r
  obtain ⟨⟨commitment, published, kept⟩, after⟩ := r
  refine (PMF.pure_bind _ _).trans ?_
  exact steps_start (linkedIdeal honest later budget leak count fun _ => none) _ scheduler _ _ _ _

theorem linkedIdeal_fill (n : ℕ) (name : Bytes) (table : Table) :
    (fill (pieceInput name) table).bind (fun table => (linkedIdeal honest later budget leak count table).experiment scheduler adversary n) =
      (linkedIdeal honest later budget leak count table).experiment scheduler adversary n := by
  simp only [linkedIdeal_experiment]
  rw [← PMF.bind_bind, lazy_answeredBy (pieceInput name) _ table, PMF.bind_bind]
  congr 1; funext r
  rw [PMF.bind_map]
  have key := steps_fill (linkedIdeal honest later budget leak count fun _ => none) (fillTurns (pieceInput name)) (linkedIdeal_query honest later budget leak count name)
    (linkedIdeal_batch honest later budget leak count name) (linkedIdeal_part honest later budget leak count name) scheduler (adversary r.1.1 r.1.2.1) n
    { commitment := r.1.1, published := r.1.2.1 } (([], r.2, r.1.2.2, []), [])
  exact (PMF.bind_map (fill (pieceInput name) r.2) (fun T' => (([], T', r.1.2.2, []), [])) _).symm.trans key

open Prob in
/-- **The simulator with links that starts from an empty table is the one that starts from a drawn string's values.** -/
theorem linkedIdeal_mean (names : List Bytes) (event : Set (ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)))) :
    eventProbability ((linkedIdeal honest later budget leak count fun _ => none).experiment scheduler adversary count) event =
      mean names fun string => eventProbability ((linkedIdeal honest later budget leak count (stringValues names string)).experiment scheduler adversary count) event := by
  refine (mean_stringValues names (fun table => eventProbability ((linkedIdeal honest later budget leak count table).experiment scheduler adversary count) event)
    fun table name => ?_).symm
  rw [← linkedIdeal_fill honest later budget leak count scheduler adversary count name table]
  show _ = pr _ event
  rw [fill, PMF.bind_map, pr_bind]
  rfl

end honest

section honest

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

/-- **The average with links.** For any service with links. -/
theorem averageL {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes} (limits : Limits T.Mode) (budget : LinkBudget)
    (hides : honest.Hides leak limits.admits bounds) (secrets : Secrets) (service : Service ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)))
    (each : ∀ string, Drawn (protocol honest.first).randomString string →
      let values := stringValues (protocol honest.first).randomString string
      ZeroKnowledgeAtValuesBy values ((honest.linkingSimulator later values).within budget) service (leakWithLinks (leak secrets)) limits.withLinks
        (hidingErrorWithLinks { bounds with abort := hides.abort string } sizes (protocol honest.first).model.copies budget limits.batches limits.queries)) :
    ZeroKnowledgeBy ((honest.linkingSimulator later fun _ => none).within budget) service (leakWithLinks (leak secrets)) limits.withLinks
      (hidingErrorWithLinks bounds sizes (protocol honest.first).model.copies budget limits.batches limits.queries) := by
  intro run
  have real := funext (prob_mean (protocol honest.first).randomString (service.world.experiment run.scheduler run.adversary run.batchCount))
  have made := funext (linkedIdeal_mean honest later budget (leakWithLinks (leak secrets)) run.batchCount run.scheduler run.adversary (protocol honest.first).randomString)
  refine ⟨?_, ?_⟩
  · rw [real, made]
    exact (distance_mean _ _ _).trans ((mean_mono_drawn fun string drawn => (each string drawn run).1).trans
      (errorWithLinks_mean _ bounds sizes _ _ _ _ hides.abort hides.rare))
  · rw [made]
    exact (mean_congr_drawn fun string drawn => (each string drawn run).2).trans (mean_const _ 0)

end honest

end FlashProve.Compiler.Twin2
