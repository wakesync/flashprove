-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Top.lean: THE ASSEMBLY. The compiler keeps zero knowledge for honest provers that meet Honest.Hides and Honest.Form: the three theorems of Face/Final/FurtherCompilerHides from six
named pieces. World I (aborting, at the secrets or at the blank secrets) lies under the service but for the seals, under the simulator, and under one ideal
world J but for an overload; so the distance is at most the seals, twice the overload and the two chances that I aborts.
-/
import Hide.Twin2.RealUnder
import Hide.Twin2.LostAll
import Hide.Twin2.StartClose

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

/-! ## 1. Two slacks -/

/-- The mass of a law that may abort, on an event. -/
def mass {α : Type} (p : PMF (Option α)) (event : Set α) : ℝ≥0∞ := ∑' a, event.indicator (fun a => p (some a)) a

theorem mass_under {α : Type} {p : PMF (Option α)} {q : PMF α} (h : Under p q) (event : Set α) : mass p event ≤ eventProbability q event := by
  rw [show eventProbability q event = ∑' a, event.indicator q a from PMF.toOuterMeasure_apply q event]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator (h a)

theorem prob_compl {α : Type} (q : PMF α) (event : Set α) : eventProbability q event + eventProbability q eventᶜ = 1 := by
  have e : ∀ s : Set α, eventProbability q s = ∑' a, s.indicator q a := fun s => PMF.toOuterMeasure_apply q s
  rw [e, e, ← ENNReal.tsum_add, ← q.tsum_coe]
  exact tsum_congr fun a => by by_cases h : a ∈ event <;> simp [h]

theorem mass_split {α : Type} (p : PMF (Option α)) (event : Set α) : mass p event + mass p eventᶜ + p none = 1 := by
  rw [mass, mass, ← tsum_some p, ← ENNReal.tsum_add]
  congr 1
  exact tsum_congr fun a => by by_cases h : a ∈ event <;> simp [h]

/-- Two laws above one that may abort, each but for a slack. -/
theorem distance_slacks {α : Type} {p : PMF (Option α)} {q₁ q₂ : PMF α} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : ∀ event, mass p event ≤ eventProbability q₁ event + ε₁) (h₂ : ∀ event, mass p event ≤ eventProbability q₂ event + ε₂) :
    statisticalDistance (eventProbability q₁) (eventProbability q₂) ≤ ε₁ + ε₂ + p none := by
  have key : ∀ {q q' : PMF α} {ε ε' : ℝ≥0∞}, (∀ event, mass p event ≤ eventProbability q event + ε) → (∀ event, mass p event ≤ eventProbability q' event + ε') →
      ∀ event, eventProbability q event ≤ eventProbability q' event + (ε + ε' + p none) := fun {q q' ε ε'} h h' event => by
    have fin : eventProbability q eventᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self (prob_compl q event))
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    calc eventProbability q event + eventProbability q eventᶜ = mass p event + mass p eventᶜ + p none := by rw [prob_compl, mass_split]
      _ ≤ (eventProbability q' event + ε') + (eventProbability q eventᶜ + ε) + p none := by gcongr; exacts [h' _, h _]
      _ = _ := by ring
  refine iSup_le fun event => max_le (tsub_le_iff_left.2 (key h₁ h₂ event)) (tsub_le_iff_left.2 ((key h₂ h₁ event).trans_eq (by ring)))

theorem distance_triangle {α : Type} (a b c : Set α → ℝ≥0∞) : statisticalDistance a c ≤ statisticalDistance a b + statisticalDistance b c :=
  iSup_le fun event => max_le
    ((tsub_le_tsub_add_tsub (b := b event)).trans (add_le_add ((le_max_left _ _).trans (le_iSup (fun e => max (a e - b e) (b e - a e)) event))
      ((le_max_left _ _).trans (le_iSup (fun e => max (b e - c e) (c e - b e)) event))))
    ((tsub_le_tsub_add_tsub (b := b event)).trans ((add_le_add ((le_max_right _ _).trans (le_iSup (fun e => max (b e - c e) (c e - b e)) event))
      ((le_max_right _ _).trans (le_iSup (fun e => max (a e - b e) (b e - a e)) event))).trans_eq (add_comm _ _)))

/-! ## 2. World I at both sides -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- Honest.MasksFollow, from the prover and the slots. -/
def MasksAt (secrets : Secrets) (batch : Batch T.Mode) (seated : Seated protocol batch.mode) (outcome : (protocol batch.mode).Outcome) : Prop :=
  (∀ member ∈ batch.members.zipIdx, let request := member.1.1; let slot := seated.2 member.2
    slot < (protocol batch.mode).slots ∧ (∀ other < member.2, seated.2 other ≠ slot) ∧
    (honest.relation secrets batch.mode request.prompt request.output →
      (seated.1.seat slot).prompt = request.prompt ∧ (seated.1.seat slot).output = request.output ∧
      honest.masks _ outcome slot request.prompt request.output = some ((seated.1.seat slot).masks, (seated.1.seat slot).replyMask))) ∧
  ((protocol batch.mode).safeguard.isSome → ∀ slot < (protocol batch.mode).slots,
    (seated.1.seat slot).verdictMasks = honest.verdictMasks _ outcome slot ((toldAt honest secrets batch seated.2).2[slot]?.bind honest.verdictOf))

/-- The service's side: the batch's texts, what the slots tell, and the masks follow. -/
def realSide (secrets : Secrets) : Side protocol Report :=
  ⟨fun batch => batch.members.map fun member => (member.1.prompt, member.1.output), fun batch slot => PMF.pure (toldAt honest secrets batch slot),
    MasksAt honest secrets⟩

/-- The listed addresses of a batch. -/
def batchBox (sizes : ProverSizes) : T.Mode → Finset Bd := fun _ => draftAddrs sizes

/-- The letters of world I. -/
def lettersAt (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) : Letters T :=
  startLetters honest (box (startBound sizes (protocol honest.first).model.copies)) (batchBox sizes) unasked (startOk honest) secrets string

/-- **World I**, as the law of the view of a run. -/
def lawI (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (side : Side protocol Report) (table : Table) {limits : Limits T.Mode}
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) : PMF (Option (ServiceView (proofsOnly T.Mode (List ProofFiles) Report))) :=
  ((draftedI honest.drafter (HasUse [6, 23, 24, 26]) (honest.makerI (lettersAt honest sizes secrets string) secrets string side)
    table (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment run.scheduler run.adversary run.batchCount).run

/-- The prescribed values: the string, then the table. -/
def valuesOf (string : List Bytes) (table : List (BitString × Digest)) : Table := fun input =>
  (stringValues (protocol honest.first).randomString string input).orElse fun _ => table.lookup input

/-- What world I loses on one side, but for the overload: dropped attempts, inputs that aren't new or apart, failed searches, hits. -/
def lostBound (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies b q : ℕ) : ℝ≥0∞ := lostAll abort bounds sizes copies b q

/-! ## 3. The pieces -/

section pieces
variable {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes} {limits : Limits T.Mode}
  (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
  (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
  {secrets : Secrets} (valid : honest.Valid secrets) {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string)
  (drawn : Drawn (protocol honest.first).randomString string) (table : List (BitString × Digest))
  (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits)

include hides form bitChecks valid pieces drawn in
/-- (A) World I at the secrets lies under the service, but for the seals. -/
theorem real_above (event) : mass (lawI honest sizes secrets string (realSide honest secrets) (valuesOf honest string table) run) event ≤
    ProbWithValues (valuesOf honest string table) ((honest.service secrets).world.experiment run.scheduler run.adversary run.batchCount) event +
      sealError limits.batches sizes.slots (table.length + limits.queries + sizes.start + limits.batches * sizes.batch) :=
  (Seals.massOn_mono (real_under_cut honest secrets form.toSmall valid pieces drawn (batchBox sizes) (within_orElse _ table) run) event).trans
    (Seals.cut_le_service honest limits form bitChecks valid pieces table run event)

include form pieces drawn in
/-- (B) World I at the blank secrets lies under the simulator. -/
theorem sim_above : Under (lawI honest sizes honest.blank string (blankSide (leak secrets)) (valuesOf honest string table) run)
    (((honest.simulator (valuesOf honest string table)).world (leak secrets) run.batchCount).experiment run.scheduler run.adversary run.batchCount) := by
  obtain ⟨known, same⟩ := string_known drawn (t := valuesOf honest string table) (within_orElse _ table) unasked_quiet
  have e : stringAt honest (lettersAt honest sizes honest.blank string).values (valuesOf honest string table) = string := same
  have h := blank_under_simulator honest form.toSmall (lettersAt honest sizes honest.blank string) rfl (leak secrets) known
    (by rw [e]; exact cleanStart honest form.toSmall ⟨Or.inr rfl, pieces⟩ drawn.evaluate unasked_quiet fun _ _ h => h) run.scheduler run.adversary run.batchCount
  rwa [e] at h

include hides form valid pieces drawn in
/-- (C) One ideal world J above both, but for an overload. -/
theorem ideal_above : ∃ J : PMF (ServiceView (proofsOnly T.Mode (List ProofFiles) Report)),
    (∀ event, mass (lawI honest sizes secrets string (realSide honest secrets) (valuesOf honest string table) run) event ≤
      eventProbability J event + overload (protocol honest.first).model.copies bounds.serves limits.batches) ∧
    ∀ event, mass (lawI honest sizes honest.blank string (blankSide (leak secrets)) (valuesOf honest string table) run) event ≤
      eventProbability J event + overload (protocol honest.first).model.copies bounds.serves limits.batches := by
  have covers := keysBelow_covers (n := 2 ^ 40 + (protocol honest.first).model.copies + sizes.oracles + 1) (copies := (protocol honest.first).model.copies) (oracles := sizes.oracles)
    (by omega) (by omega) (by omega)
  refine ⟨_, makerI_slack _ _ _ _ form ⟨.inl valid, pieces⟩ covers _ (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩)
      hides (keysBelow_nodup _) (leak secrets) (fun coins randomness drawn kept b ok tosses => ?_) _ _ run.fits _ run.few,
    makerI_slack _ _ _ _ form ⟨.inr rfl, pieces⟩ covers _ (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩)
      hides (keysBelow_nodup _) (leak secrets) (fun coins randomness drawn kept b _ tosses => ?_) _ _ (fun _ _ _ => trivial) _ run.few⟩
  · have := realSeen_under hides form.toSmall pieces (.inl ⟨valid, ok⟩) drawn kept tosses
    rwa [realSeen_eq] at this
  · have := blankSeen_under hides (leak secrets) form.toSmall b pieces drawn kept tosses
    rwa [blankSeen_eq] at this

include hides form bitChecks valid pieces drawn in
/-- (D) World I aborts rarely, at the secrets. -/
theorem lost_real : lawI honest sizes secrets string (realSide honest secrets) (valuesOf honest string table) run none ≤
    lostBound (hides.abort string) bounds sizes (protocol honest.first).model.copies limits.batches (limits.queries + table.length) := 
  lost_all hides form ⟨.inl valid, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + (protocol honest.first).model.copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    _ (·.members) (fun _ => rfl) (fun b => limits.admits b.mode (b.members.map (·.1))) (fun _ ok => .inl ⟨valid, ok⟩) (fun _ => PMF.pure) (fun _ _ _ _ => rfl)
    (fun _ _ _ runs tape mem tosses kept => hides.masks _ tosses runs valid tape mem kept) (leak secrets)
    (fun coins randomness drawn kept b ok tosses => by
      have := realSeen_under hides form.toSmall pieces (.inl ⟨valid, ok⟩) drawn kept tosses
      rwa [realSeen_eq] at this) table run.fits run.bounded run.few le_rfl
    (start_small form ⟨.inl valid, pieces⟩ _ hides (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + (protocol honest.first).model.copies + sizes.oracles + 1) (by omega) (by omega) (by omega)) drawn.evaluate table)

include hides form bitChecks pieces drawn in
/-- (E) And at the blank secrets. -/
theorem lost_blank : lawI honest sizes honest.blank string (blankSide (leak secrets)) (valuesOf honest string table) run none ≤
    lostBound (hides.abort string) bounds sizes (protocol honest.first).model.copies limits.batches (limits.queries + table.length) := 
  lost_all hides form ⟨.inr rfl, pieces⟩ drawn.evaluate (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + (protocol honest.first).model.copies + sizes.oracles + 1) (by omega) (by omega) (by omega))
    _ (fun _ => []) (fun _ => rfl) (fun _ => True) (fun _ _ => .inr ⟨rfl, rfl⟩) (fun b _ => leak secrets b) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => trivial) (leak secrets)
    (fun coins randomness drawn kept b _ tosses => by
      have := blankSeen_under hides (leak secrets) form.toSmall b pieces drawn kept tosses
      rwa [blankSeen_eq] at this) table (fun _ _ _ => trivial) run.bounded run.few le_rfl
    (start_small form ⟨.inr rfl, pieces⟩ _ hides (keysBelow_nodup _) (keysBelow_covers (n := 2 ^ 40 + (protocol honest.first).model.copies + sizes.oracles + 1) (by omega) (by omega) (by omega)) drawn.evaluate table)
end pieces

/-- The sum's text is hidingError's. -/
theorem newError_eq (bounds sizes copies b q) : newError bounds sizes copies b q = hidingError bounds sizes copies b q := rfl

/-- (F) The sum. -/
theorem sum_le (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies b q n : ℕ) :
    sealError b sizes.slots (n + q + sizes.start + b * sizes.batch) + overload copies bounds.serves b + lostBound abort bounds sizes copies b (q + n) +
      (overload copies bounds.serves b + 0 + lostBound abort bounds sizes copies b (q + n)) ≤
      hidingError { bounds with abort } sizes copies b (q + n) :=
  (sum_new abort bounds sizes copies b q n).trans_eq (newError_eq ..)

/-! ## 4. The theorems -/

/-- **The core**, at a string that can be drawn. -/
theorem atDrawn {leak bounds sizes} (limits : Limits T.Mode) (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (valid : honest.Valid secrets) (string : List Bytes) (pieces : Coins (protocol honest.first).randomString.length string)
    (drawn : Drawn (protocol honest.first).randomString string) (table : List (BitString × Digest)) :
    ZeroKnowledgeAtValuesBy (valuesOf honest string table) (honest.simulator (valuesOf honest string table)) (honest.service secrets) (leak secrets) limits
      (hidingError { bounds with abort := hides.abort string } sizes (protocol honest.first).model.copies limits.batches (limits.queries + table.length)) := by
  intro run
  refine ⟨?_, simulatorAt_log honest.drafter _ (fun mode => (protocol mode).slots) _ (leak secrets) _ _ _ _⟩
  obtain ⟨J, h₁, h₂⟩ := ideal_above honest hides form valid pieces drawn table run
  have real := fun event => real_above honest hides form bitChecks valid pieces drawn table run event
  have e := real_values (service := honest.service secrets) (scheduler := run.scheduler) (adversary := run.adversary) (n := run.batchCount)
    (valuesOf honest string table)
  rw [e] at real ⊢
  exact (distance_triangle _ (eventProbability J) _).trans (le_trans (add_le_add
    ((distance_slacks real h₁).trans (add_le_add le_rfl (lost_real honest hides form bitChecks valid pieces drawn table run)))
    ((distance_slacks h₂ (ε₂ := 0) fun event => (mass_under (sim_above honest form pieces drawn table run) event).trans_eq (add_zero _).symm).trans
      (add_le_add le_rfl (lost_blank honest hides form bitChecks pieces drawn table run)))) (sum_le ..))

theorem valuesOf_nil (string : List Bytes) : valuesOf honest string [] = stringValues (protocol honest.first).randomString string := by
  funext input
  simp only [valuesOf, List.lookup_nil]
  cases stringValues (protocol honest.first).randomString string input <;> rfl

/-- **compilerHides.** -/
theorem atAll {leak bounds sizes} (limits : Limits T.Mode) (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (valid : honest.Valid secrets) :
    ZeroKnowledgeBy honest.simulator (honest.service secrets) (leak secrets) limits
      (hidingError bounds sizes (protocol honest.first).model.copies limits.batches limits.queries) :=
  average honest limits hides secrets (honest.service secrets) fun string drawn => by
    have := atDrawn honest limits hides form bitChecks secrets valid string drawn.coins drawn []
    rwa [valuesOf_nil] at this

end FlashProve.Compiler.Twin2
