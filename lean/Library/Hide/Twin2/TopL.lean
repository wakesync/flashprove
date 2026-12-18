-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/TopL.lean: THE ASSEMBLY WITH LINKS. compilerHidesWithLinks from named pieces, as Hide/Twin2/Top: world I with links lies
under the linking service but for the seals, under the linking simulator, and under one ideal world but for an overload in each life.
-/
import Hide.Twin2.RealUnderL
import Hide.Twin2.SimUnderL
import Hide.Twin2.AverageL
import Hide.Twin2.ShutAtL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape)

/-- The interface with links. -/
abbrev Linked (T : ServiceTypes) (Report : Type) : Interface := (proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)

/-- The side of world I with links: the service's (told = none) or the simulator's. -/
def sideL (links : ℕ) (secrets : Secrets) (told : Option (Batch T.Mode → PMF (Told Report))) : Side (T := livesTypes later) protocol Report :=
  told.elim (realSide (honest.lives later links) secrets) fun leak => blankSide (T := livesTypes later) (protocol := protocol) leak

/-- **World I with links**, as the law of the view of a run: at the secrets on the service's side (told = none), or at the blank secrets with what is told drawn
from the given law. (MakerL, World.withLinks) -/
def lawIL (budget : LinkBudget) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (told : Option (Batch T.Mode → PMF (Told Report))) (table : Table)
    {limits : Limits T.Mode} (run : Run (Linked T Report) limits.withLinks) : PMF (Option (ServiceView (Linked T Report))) :=
  ((worldL honest later sizes secrets string budget table (sideL honest later budget.links secrets told)).experiment run.scheduler run.adversary run.batchCount).run

section pieces
variable {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes} {opens : ℕ} {limits : Limits T.Mode} {budget : LinkBudget}
  (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
  (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links limits.admits sizes)
  (room : budget.links * opens ≤ bounds.spare)
  (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
  {secrets : Secrets} (valid : honest.Valid secrets) {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string)
  (drawn : Drawn (protocol honest.first).randomString string) (run : Run (Linked T Report) limits.withLinks)

local notation "values" => stringValues (Protocol.randomString (protocol (Honest.first honest))) string
local notation "copies" => Committed.copies (Protocol.model (protocol (Honest.first honest)))

include hides form hidesLinks formLinks bitChecks valid pieces drawn in
/-- (A) Under the linking service, but for the seals. (SealsL, MakerL under the cut, KeptLinks) -/
theorem real_aboveL (event) : mass (lawIL honest later budget sizes secrets string none values run) event ≤
    ProbWithValues values (((honest.linkingService later secrets).within budget).world.experiment run.scheduler run.adversary run.batchCount) event +
      sealError limits.batches sizes.slots (limits.queries + (budget.links + 1) * sizes.start + limits.batches * sizes.batch) := by
  have cut := Seals.cut_le_linking honest later secrets limits budget form formLinks bitChecks valid pieces values 0 (Seals.small_string _ string) run event
  rw [Nat.zero_add] at cut
  exact (Seals.massOn_mono (UnderA.trans (worldL_late honest later sizes secrets string budget values _ run.scheduler run.adversary run.batchCount)
    (real_under_cutL honest secrets later form formLinks valid pieces drawn (fun _ _ h => h) run)) event).trans cut

include form formLinks pieces drawn in
/-- (B) Under the linking simulator. (LinkFile) -/
theorem sim_aboveL : Under (lawIL honest later budget sizes honest.blank string (some (leak secrets)) values run)
    ((((honest.linkingSimulator later values).within budget).world (leakWithLinks (leak secrets)) run.batchCount).experiment run.scheduler run.adversary
      run.batchCount) :=
  blank_under_linking honest later (leak secrets) budget form formLinks pieces drawn (Within.refl _) run.batchCount run.scheduler run.adversary run.batchCount

include hides form hidesLinks formLinks room valid pieces drawn in
/-- (C) One ideal world above both, but for an overload in each life. (Family, WorldsL, LinkRender, LinkValue) -/
theorem ideal_aboveL : ∃ J : PMF (ServiceView (Linked T Report)),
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
/-- (D) World I with links aborts rarely, at the secrets. (LostL) -/
theorem lost_realL : lawIL honest later budget sizes secrets string none values run none ≤
    lostLC (hides.abort string) bounds sizes copies budget limits.batches limits.queries := by
  rw [lawIL, worldL_salted honest later sizes secrets string _ (keysBelow (2 ^ 40 + copies + sizes.oracles + 1)) budget form.toSmall formLinks (keysBelow_nodup _), ← valuesOf_nil honest string]
  exact lost_allL hides form hidesLinks formLinks ⟨.inl valid, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    (sideL honest later budget.links secrets none) (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩)
    (fun _ _ _ runs tape mem tosses kept => hides.masks _ tosses runs valid tape mem kept)
    (fun n inside b _ _ runs tape mem tosses kept => by
      have h := (hidesLinks.after n inside).masks _ tosses runs valid tape mem kept
      exact ⟨h.1, fun guarded => h.2 (by simpa only [LinkStrategies.after, Protocol.via, Option.isSome_map] using guarded)⟩)
    (fun _ => PMF.pure) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) [] (fun view b mem mode e => by have := run.fits view b mem; obtain ⟨m, members⟩ := b; cases e; exact this)
    run.bounded run.few (shut_atL form hidesLinks formLinks ⟨.inl valid, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
      (sideL honest later budget.links secrets none) (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩) (leak secrets)
      (fun coins x mass life le b ok tosses => by exact realL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass valid ok tosses life le) []
      (fun view b mem mode e => by have := run.fits view b mem; obtain ⟨m, members⟩ := b; cases e; exact this) run.bounded run.few)

include hides form hidesLinks formLinks room bitChecks pieces drawn in
/-- (E) And at the blank secrets. -/
theorem lost_blankL : lawIL honest later budget sizes honest.blank string (some (leak secrets)) values run none ≤
    lostLC (hides.abort string) bounds sizes copies budget limits.batches limits.queries := by
  rw [lawIL, worldL_salted honest later sizes honest.blank string _ (keysBelow (2 ^ 40 + copies + sizes.oracles + 1)) budget form.toSmall formLinks (keysBelow_nodup _), ← valuesOf_nil honest string]
  exact lost_allL hides form hidesLinks formLinks ⟨.inr rfl, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    (sideL honest later budget.links honest.blank (some (leak secrets))) (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun b _ => leak secrets b) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) [] (fun _ _ _ _ _ => trivial)
    run.bounded run.few (shut_atL form hidesLinks formLinks ⟨.inr rfl, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
      (sideL honest later budget.links honest.blank (some (leak secrets))) (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) (leak secrets)
      (fun coins x mass life le b _ tosses => by exact blankL_under (coins := coins) (x := x) hidesLinks form.toSmall formLinks pieces mass (leak secrets) b tosses life le) []
      (fun _ _ _ _ _ => trivial) run.bounded run.few)

/-- (F) The linking simulator never changes an answer. (WithLinks, SimCons) -/
theorem consistentL (table : Table) (told : Batch T.Mode → PMF (BatchLeak Report)) :
    eventProbability ((((honest.linkingSimulator later table).within budget).world (leakWithLinks told) run.batchCount).experiment run.scheduler run.adversary
      run.batchCount) {view | ¬ view.queryLog.Consistent} = 0 :=
  linkingSimulator_log honest later table budget _ run.batchCount run.scheduler run.adversary run.batchCount
end pieces

/-- **The core with links**, at a string that can be drawn. -/
theorem atDrawnL {leak bounds sizes opens} (limits : Limits T.Mode) (budget : LinkBudget)
    (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
    (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links limits.admits sizes)
    (room : budget.links * opens ≤ bounds.spare)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (valid : honest.Valid secrets) (string : List Bytes) (pieces : Coins (protocol honest.first).randomString.length string)
    (drawn : Drawn (protocol honest.first).randomString string) :
    let values := stringValues (protocol honest.first).randomString string
    ZeroKnowledgeAtValuesBy values ((honest.linkingSimulator later values).within budget) ((honest.linkingService later secrets).within budget)
      (leakWithLinks (leak secrets)) limits.withLinks
      (hidingErrorWithLinks { bounds with abort := hides.abort string } sizes (protocol honest.first).model.copies budget limits.batches limits.queries) := by
  intro values run
  refine ⟨?_, consistentL honest later run _ _⟩
  obtain ⟨J, h₁, h₂⟩ := ideal_aboveL honest later hides form hidesLinks formLinks room valid pieces drawn run
  have real := fun event => real_aboveL honest later hides form hidesLinks formLinks bitChecks valid pieces drawn run event
  have e := real_values (service := (honest.linkingService later secrets).within budget) (scheduler := run.scheduler) (adversary := run.adversary)
    (n := run.batchCount) values
  rw [e] at real ⊢
  exact (distance_triangle _ (eventProbability J) _).trans (le_trans (add_le_add
    ((distance_slacks real h₁).trans (add_le_add le_rfl (lost_realL honest later hides form hidesLinks formLinks room bitChecks valid pieces drawn run)))
    ((distance_slacks h₂ (ε₂ := 0) fun event => (mass_under (sim_aboveL honest later form formLinks pieces drawn run) event).trans_eq (add_zero _).symm).trans
      (add_le_add le_rfl (lost_blankL honest later hides form hidesLinks formLinks room bitChecks pieces drawn run)))) (sum_links _ _ _ _ _ _ _ _ _ le_rfl le_rfl))

/-- **compilerHidesWithLinks.** (AverageL: ideal_mean for the linking simulator, the error affine in abort) -/
theorem atAllL {leak bounds sizes opens} (limits : Limits T.Mode) (budget : LinkBudget)
    (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
    (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links limits.admits sizes)
    (room : budget.links * opens ≤ bounds.spare)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (valid : honest.Valid secrets) :
    ZeroKnowledgeBy ((honest.linkingSimulator later fun _ => none).within budget) ((honest.linkingService later secrets).within budget)
      (leakWithLinks (leak secrets)) limits.withLinks
      (hidingErrorWithLinks bounds sizes (protocol honest.first).model.copies budget limits.batches limits.queries) :=
  averageL honest later limits budget hides secrets _ fun string drawn =>
    atDrawnL honest later limits budget hides form hidesLinks formLinks room bitChecks secrets valid string drawn.coins drawn

end FlashProve.Compiler.Twin2
