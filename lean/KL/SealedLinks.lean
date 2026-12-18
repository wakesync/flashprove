-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedLinks.lean: the compiler's zero knowledge with links, at a drawn string and any further prescribed hash values. The text of Hide/Twin2/TopL with a table in the place of the empty one. -/
import Hide.Twin2.TopL
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
section pieces
variable {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes} {opens : ℕ} {limits : Limits T.Mode} {budget : LinkBudget}
  (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
  (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links limits.admits sizes)
  (room : budget.links * opens ≤ bounds.spare)
  (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
  {secrets : Secrets} (valid : honest.Valid secrets) {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string)
  (drawn : Drawn (protocol honest.first).randomString string) (table : List (BitString × Digest)) (run : Run (Linked T Report) limits.withLinks)
local notation "values" => valuesOf honest string table
local notation "copies" => Committed.copies (Protocol.model (protocol (Honest.first honest)))
include hides form hidesLinks formLinks bitChecks valid pieces drawn in
theorem real_aboveT (event) : mass (lawIL honest later budget sizes secrets string none values run) event ≤
    ProbWithValues values (((honest.linkingService later secrets).within budget).world.experiment run.scheduler run.adversary run.batchCount) event +
      sealError limits.batches sizes.slots (table.length + (limits.queries + (budget.links + 1) * sizes.start + limits.batches * sizes.batch)) := by
  have cut := Seals.cut_le_linking honest later secrets limits budget form formLinks bitChecks valid pieces values _ (Seals.small_values _ string table) run event
  exact (Seals.massOn_mono (UnderA.trans (worldL_late honest later sizes secrets string budget values _ run.scheduler run.adversary run.batchCount)
    (real_under_cutL honest secrets later form formLinks valid pieces drawn (within_orElse _ table) run)) event).trans cut
include form formLinks pieces drawn in
theorem sim_aboveT : Under (lawIL honest later budget sizes honest.blank string (some (leak secrets)) values run)
    ((((honest.linkingSimulator later values).within budget).world (leakWithLinks (leak secrets)) run.batchCount).experiment run.scheduler run.adversary
      run.batchCount) :=
  blank_under_linking honest later (leak secrets) budget form formLinks pieces drawn (within_orElse _ table) run.batchCount run.scheduler run.adversary run.batchCount
include hides form hidesLinks formLinks room valid pieces drawn in
theorem ideal_aboveT : ∃ J : PMF (ServiceView (Linked T Report)),
    (∀ event, mass (lawIL honest later budget sizes secrets string none values run) event ≤
      eventProbability J event + (budget.links + 1) * overload copies bounds.serves (min limits.batches budget.batches)) ∧
    ∀ event, mass (lawIL honest later budget sizes honest.blank string (some (leak secrets)) values run) event ≤
      eventProbability J event + (budget.links + 1) * overload copies bounds.serves (min limits.batches budget.batches) := by
  have covers := @keysBelow_covers (2 ^ 40 + copies + sizes.oracles + 1) copies sizes.oracles (by omega) (by omega) (by omega)
  refine ⟨idealL hidesLinks string (renderL honest later budget.links unasked string (releaseBox honest sizes) (batchBox sizes) (keysBelow (2 ^ 40 + copies + sizes.oracles + 1)) sizes.oracles values)
    ((honest.lives later budget.links).drafter) (fun mode => (protocol mode).slots) (protocol honest.first).slots (leak secrets) budget run.scheduler run.adversary
    run.batchCount, fun event => ?_, fun event => ?_⟩
  · rw [lawIL, worldL_salted honest later sizes secrets string _ _ budget form.toSmall formLinks (keysBelow_nodup (2 ^ 40 + copies + sizes.oracles + 1)), ← Nat.cast_succ]
    refine makerAS_slack unasked (releaseBox honest sizes) (batchBox sizes) values form formLinks ⟨.inl valid, pieces⟩ covers (realSide (honest.lives later budget.links) secrets) (·.members) (fun _ => rfl)
      (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩) rfl hidesLinks room (leak secrets) (fun coins x mass life le b ok tosses => ?_) _ _
      (fun view b mem mode is => by have := run.fits view b mem; rw [Option.mem_def.1 is] at this; exact this) run.adversary run.few event
    exact realL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass valid ok tosses life le
  · rw [lawIL, worldL_salted honest later sizes honest.blank string _ _ budget form.toSmall formLinks (keysBelow_nodup (2 ^ 40 + copies + sizes.oracles + 1)), ← Nat.cast_succ]
    refine makerAS_slack unasked (releaseBox honest sizes) (batchBox sizes) values form formLinks ⟨.inr rfl, pieces⟩ covers (blankSide (T := livesTypes later) (protocol := protocol) (leak secrets))
      (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) rfl hidesLinks room (leak secrets) (fun coins x mass life le b _ tosses => ?_) _ _ (fun _ _ _ _ _ => trivial)
      run.adversary run.few event
    exact blankL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass (leak secrets) b tosses life le
include hides form hidesLinks formLinks room bitChecks valid pieces drawn in
theorem lost_realT : lawIL honest later budget sizes secrets string none values run none ≤
    lostLC (hides.abort string) bounds sizes copies budget limits.batches (limits.queries + table.length) := by
  rw [lawIL, worldL_salted honest later sizes secrets string _ (keysBelow (2 ^ 40 + copies + sizes.oracles + 1)) budget form.toSmall formLinks (keysBelow_nodup _)]
  exact lost_allL hides form hidesLinks formLinks ⟨.inl valid, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    (sideL honest later budget.links secrets none) (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩)
    (fun _ _ _ runs tape mem tosses kept => hides.masks _ tosses runs valid tape mem kept)
    (fun n inside b _ _ runs tape mem tosses kept => by
      have h := (hidesLinks.after n inside).masks _ tosses runs valid tape mem kept
      exact ⟨h.1, fun guarded => h.2 (by simpa only [LinkStrategies.after, Protocol.via, Option.isSome_map] using guarded)⟩)
    (fun _ => PMF.pure) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) table (fun view b mem mode e => by have := run.fits view b mem; obtain ⟨m, members⟩ := b; cases e; exact this)
    run.bounded run.few (shut_atL form hidesLinks formLinks ⟨.inl valid, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
      (sideL honest later budget.links secrets none) (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩) (leak secrets)
      (fun coins x mass life le b ok tosses => by exact realL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass valid ok tosses life le) table
      (fun view b mem mode e => by have := run.fits view b mem; obtain ⟨m, members⟩ := b; cases e; exact this) run.bounded run.few)
include hides form hidesLinks formLinks room bitChecks pieces drawn in
theorem lost_blankT : lawIL honest later budget sizes honest.blank string (some (leak secrets)) values run none ≤
    lostLC (hides.abort string) bounds sizes copies budget limits.batches (limits.queries + table.length) := by
  rw [lawIL, worldL_salted honest later sizes honest.blank string _ (keysBelow (2 ^ 40 + copies + sizes.oracles + 1)) budget form.toSmall formLinks (keysBelow_nodup _)]
  exact lost_allL hides form hidesLinks formLinks ⟨.inr rfl, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    (sideL honest later budget.links honest.blank (some (leak secrets))) (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun b _ => leak secrets b) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) table (fun _ _ _ _ _ => trivial)
    run.bounded run.few (shut_atL form hidesLinks formLinks ⟨.inr rfl, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
      (sideL honest later budget.links honest.blank (some (leak secrets))) (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) (leak secrets)
      (fun coins x mass life le b _ tosses => by exact blankL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass (leak secrets) b tosses life le) table
      (fun _ _ _ _ _ => trivial) run.bounded run.few)
omit run
include hides form hidesLinks formLinks room bitChecks valid drawn in
theorem atTableL : ZeroKnowledgeAtValuesBy values ((honest.linkingSimulator later values).within budget) ((honest.linkingService later secrets).within budget) (leakWithLinks (leak secrets)) limits.withLinks
    (hidingErrorWithLinks { bounds with abort := hides.abort string } sizes copies budget limits.batches (limits.queries + table.length)) := by
  intro run; have pieces := drawn.coins
  refine ⟨?_, consistentL honest later run _ _⟩
  obtain ⟨J, h₁, h₂⟩ := ideal_aboveT honest later hides form hidesLinks formLinks room valid pieces drawn table run
  have real := fun event => real_aboveT honest later hides form hidesLinks formLinks bitChecks valid pieces drawn table run event
  have e := real_values (service := (honest.linkingService later secrets).within budget) (scheduler := run.scheduler) (adversary := run.adversary) (n := run.batchCount) values
  rw [e] at real ⊢
  exact (distance_triangle _ (eventProbability J) _).trans (le_trans (add_le_add
    ((distance_slacks real h₁).trans (add_le_add le_rfl (lost_realT honest later hides form hidesLinks formLinks room bitChecks valid pieces drawn table run)))
    ((distance_slacks h₂ (ε₂ := 0) fun event => (mass_under (sim_aboveT honest later form formLinks pieces drawn table run) event).trans_eq (add_zero _).symm).trans
      (add_le_add le_rfl (lost_blankT honest later hides form hidesLinks formLinks room bitChecks pieces drawn table run)))) (sum_links _ _ _ _ _ _ _ _ _ (by omega) le_rfl))
end pieces
end FlashProve.Compiler.Twin2
