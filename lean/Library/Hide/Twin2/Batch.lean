-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Batch.lean: a piece of the twin. The service's side as a drafted world that may abort (Hide/Twin2/Cut: drawn seals, first attempt only, cut unless the program
of that attempt is small, its options have two bytes, it is kept and the masks follow) has, on every event, at most the probability of the real world at the prescribed
hash values (ProbWithValues) plus sealError. Road: the real service keeps its release (Kept), its four seals a slot are salted commitments (SealedBatch), the library's hop
turns them into labels that are programmed at the opening (Sealed, SealedWorld, SealedWf), and both ends are met step by step (SealedLabelSide, SealedReal).
It says nothing on how often the cut aborts: a maker that always aborts meets it. About definitions, not programs.
-/
import Hide.Twin2.SealedWf
import Hide.Twin2.SealedLabelSide
import Hide.Twin2.SealedReal

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- b batches of at most s slots; "asked" bounds the salts in the prescribed values and the questions that may hold one. -/
def _root_.FlashProve.Compiler.Twin2.sealError (b s asked : ℕ) : ℝ≥0∞ := ((asked + 4 * b * s : ℕ) : ℝ≥0∞) * ((4 * b * s : ℕ) : ℝ≥0∞) / 2 ^ 256

theorem massOn_mono {α : Type} {p q : PMF (Option α)} (h : UnderA p q) (event : Set α) : massOn p event ≤ massOn q event :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases m : a ∈ event
    · simpa [m] using h a
    · simp [m]

theorem card_error (b s n q : ℕ) : ((n : ℝ≥0∞) + q + Fintype.card (Ix b s)) * ((Fintype.card (Ix b s) : ℝ≥0∞) / Fintype.card Salt) = sealError b s (n + q) := by
  have ci : Fintype.card (Ix b s) = 4 * b * s := by simp [Ix, Fintype.card_prod]; ring
  have cs : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
    rw [Fintype.card_fin]; norm_num
  rw [ci, cs, sealError, mul_div_assoc]
  push_cast
  ring

/-- All modes have the first's safeguard, or none has one. -/
theorem safeguard_first {admits sizes} (small : honest.Small admits sizes) (secrets : Secrets) (randomness : T.Randomness) (mode : T.Mode) :
    (protocol mode).safeguard.isSome = (protocol honest.first).safeguard.isSome :=
  congrArg (fun both : Σ protocol : Protocol T.Weights Safeguard Verdict, protocol.Committers => both.1.safeguard.isSome)
    (small.oneRelease mode secrets randomness)

/-- Prescribed values, a string and then a table, hold at most as many salts as the table has rows. -/
theorem small_values (names string : List Bytes) (table : List (BitString × Digest)) :
    HashCore.ZK.Small sealKey (fun input => (stringValues names string input).orElse fun _ => table.lookup input) table.length := by
  refine ⟨(table.filterMap fun row => sealKey row.1).toFinset, (List.toFinset_card_le _).trans (List.length_filterMap_le _ _), fun y c known key => ?_⟩
  cases e : stringValues names string y with
  | some d =>
    exfalso
    unfold stringValues at e
    obtain ⟨piece, found, -⟩ := Option.map_eq_some_iff.1 e
    have mem : y ∈ stringInputs names := by
      have : ∀ (l : List (BitString × Bytes)), l.lookup y = some piece → y ∈ l.map (·.1) := fun l h => by
        induction l with
        | nil => simp at h
        | cons a l ih =>
          obtain ⟨k, v⟩ := a
          by_cases same : y = k
          · simp [same]
          · have ne : (y == k) = false := by simpa using same
            rw [List.lookup_cons, ne] at h
            exact List.mem_cons_of_mem _ (ih h)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (this _ found)
      exact (List.of_mem_zip (show (z.1, z.2) ∈ _ from hz)).1
    obtain ⟨name, -, rfl⟩ := List.mem_map.1 mem
    have none := sealKey_other (use := 11) (by decide) (by decide) name
    exact absurd (none.symm.trans key) (by simp)
  | none =>
    simp only [e, Option.orElse_none] at known
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 known
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨(y, d), mem_of_lookup table y d hd, key⟩)

/-- **The hop on seals.** The service's side, drafted over drawn seals and cut, has at most the real probabilities, but for sealError. Premises: Honest.Form (used of it: fresh salts of batches, draws, one
release, the slots); a bound on the questions of the release; bit checks are asked only if there is a safeguard; the prescribed values hold at most n salts.
No premise on what the moves show. The start's and the first attempts' questions are counted as if each held a salt. -/
theorem cut_le_real {sizes : ProverSizes} (limits : Limits T.Mode) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (starts : ℕ) (start : ∀ randomness ∈ (lawOf honest.sample).support, (honest.release honest.first secrets randomness).asExperimentStep.QueryBound starts)
    (values : Table) (n : ℕ) (few : HashCore.ZK.Small sealKey values n)
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) (event : Set (ServiceView (proofsOnly T.Mode (List ProofFiles) Report))) :
    massOn ((draftedA (tailer honest) (serviceCut honest secrets sizes.batch) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment
        run.scheduler run.adversary run.batchCount).run event ≤
      ProbWithValues values ((honest.service secrets).world.experiment run.scheduler run.adversary run.batchCount) event +
        sealError limits.batches sizes.slots (n + (limits.queries + starts + limits.batches * sizes.batch)) := by
  obtain ⟨randomness, -⟩ := (lawOf honest.sample).support_nonempty
  obtain ⟨live, aud, dead⟩ : ∃ live : Bool, (live = true → ∀ mode, (protocol mode).safeguard.isSome) ∧
      (live = false → limits.parts = 0) := by
    rcases bitChecks with none | guard
    · exact ⟨false, fun h => absurd h (by simp), fun _ => none⟩
    · exact ⟨true, fun _ mode => (safeguard_first honest form.toSmall secrets randomness mode).trans guard, fun h => absurd h (by simp)⟩
  have lv : 0 < limits.parts → live = true := fun pos => by
    cases live with
    | true => rfl
    | false => have := dead rfl; omega
  have label := massOn_mono (label_side honest sizes.batch secrets limits.batches form live values run.scheduler run.adversary run.batchCount limits.queries limits.parts run.few run.bounded lv) event
  have hop := label_le_real (sealedWorld honest sizes.batch live secrets limits.batches sizes.slots) (fun _ => rfl) run.scheduler run.adversary run.batchCount
    (wfp_experiment honest limits form live secrets starts start aud dead run) few event
  have real := real_le honest (asks := sizes.batch) (live := live) (secrets := secrets) (batches := limits.batches) (slots := sizes.slots) (values := values) limits form le_rfl le_rfl aud lv run event
  rw [card_error] at hop
  exact label.trans (hop.trans (add_le_add real le_rfl))

/-- **The same at the letters of the compiler's theorem**: valid secrets, the values of a string and of a table. -/
theorem cut_le_service {sizes : ProverSizes} (limits : Limits T.Mode) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    {secrets : Secrets} (valid : honest.Valid secrets) {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string) (table : List (BitString × Digest))
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) (event : Set (ServiceView (proofsOnly T.Mode (List ProofFiles) Report))) :
    let values : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => table.lookup input
    massOn ((draftedA (tailer honest) (serviceCut honest secrets sizes.batch) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment
        run.scheduler run.adversary run.batchCount).run event ≤
      ProbWithValues values ((honest.service secrets).world.experiment run.scheduler run.adversary run.batchCount) event +
        sealError limits.batches sizes.slots (table.length + limits.queries + sizes.start + limits.batches * sizes.batch) := by
  intro values
  have h := cut_le_real honest limits form bitChecks secrets sizes.start
    (fun randomness mem => (form.offline secrets string (fun _ => ⟨default, default, default⟩) ⟨.inl valid, pieces⟩ randomness mem).1) values table.length
    (small_values _ string table) run event
  rwa [← Nat.add_assoc, ← Nat.add_assoc] at h

end FlashProve.Compiler.Twin2.Seals
