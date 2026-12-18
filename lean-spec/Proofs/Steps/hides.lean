-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.Count
import Proofs.Blind.Services
import Proofs.Goals.Steps
import Proofs.Own.Extend
import Proofs.Serves.Slot
import Proofs.Steps.FirstSlot
import Proofs.Steps.hidesService

/-! The error of one request a proof, and the theorem. -/

set_option exponentiation.threshold 400
open scoped ENNReal
namespace Proofs.Steps
open Statements

open Proofs.Prover Proofs.Witnesses Proofs.Blind Proofs.Framing Proofs.Under Proofs.Blind.Sharp Proofs.Blind.Services

/-- The error with that for the seals that stay shut. -/
noncomputable def firstBound (k q most : ℕ) : ℝ≥0∞ := KL.Klv.linkBound 0 k (q + k * (5 * 2 ^ 47 + 4) + 2 ^ 54) most +
  (q + k * (5 * 2 ^ 47 + 4) + 2 ^ 54 : ℕ) * ((k * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250

theorem firstBound_le (n : ℕ) {k b : ℕ} (few : k ≤ 2 ^ 15) (most : b ≤ 2 ^ 51) : firstBound k (n + k + 3 * 2 ^ 52) b ≤ zeroKnowledgeErrorAt n k := by
  refine le_trans (b := firstBound k (n + k + 3 * 2 ^ 52) (2 ^ 51)) (by simp only [firstBound, KL.Klv.linkBound]; gcongr) ?_
  simp only [firstBound, KL.Klv.linkBound, zeroKnowledgeErrorAt]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  have room : (0 : ℝ) ≤ 2 ^ 15 - k := sub_nonneg.2 (by exact_mod_cast few)
  have a : (0 : ℝ) ≤ n := n.cast_nonneg
  have b : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith [mul_nonneg room a, mul_nonneg room b, mul_nonneg a b, mul_nonneg b b]

section
open VerifiableInference FlashProve.Compiler
attribute [local irreducible] VerifiableInference.ZeroKnowledgeBy
variable {T : ServiceTypes} {G V Z M Y V' : Type} {W' G' : Y → Type} {Tape : T.Mode → Type} {protocol : Y → T.Mode → Protocol T.Weights G V} (honest : ∀ y, Honest (protocol y) Z Tape ℕ)
  (later : ∀ y, LinkStrategies (protocol y) Z Tape) {modes : ∀ y, Modes (M × KL.Tag) (W' y) (G' y) V'} (X : ∀ y, KL.Paths.Sealing (modes y)) (N : Y → KL.Paths.Indexing M KL.Tag) (named : T.Mode ≃ M × KL.Tag)
  (more : Y → Keyed.More) (one : Y) (first : RandomizedOracleAlgorithm Y)

noncomputable def belowFirst := (eachAdds named X N more one).simulator (.after first fun y => firstSimulator (honest y) 1)

include later in
theorem first_keyed (small : ∀ y m, (protocol y m).slots ≤ 2 ^ 24) {first'} (short : Begins first first' (0 + 2 ^ 44))
    (few : ∀ y, ((X y).recast (N y) named ℕ).Asks (2 ^ 53) (5 * 2 ^ 47 + 4)) (cheap : ∀ y c l, (more y c l).asExperimentStep.QueryBound (2 ^ 49)) {s : Y → _}
    {leak} {told : VerifiableInference.Batch M → _} {admits'} {admits : M → List VerifiableInference.ClientRequest → Prop} {k q parts most} (keeps : ∀ m tag l, admits m l → admits' (named.symm (m, tag)) l)
    (blind : ∀ m tag l, trimmedLeak (·.take 1) leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩)
    (z : ∀ y, Both ((honest y).simulator ·) (s y) leak ⟨admits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), parts⟩ (KL.Klv.linkBound 0 k · most)) :
    VerifiableInference.ZeroKnowledgeBy (I := (shownProofs M).also Y) (belowFirst honest X N named more one first)
      (.after (I := shownProofs M) first' fun y => (((s y).trimming (firstSlots 1)).recast (adds (X y) (N y) named (more y))).underRule endRule) told ⟨admits, k, q, parts⟩ (firstBound k q most) := by
  unfold firstBound
  refine recastFrom short _ one _ (fun _ => rfl) (fun y => asks_showing (few y) fun _ _ => cheap ..) (fun _ _ _ _ => keeps _ _ _) (fun _ _ _ => blind ..) fun y =>
    (first_hides (honest y) (later y) 1 (small y) ((z y).2 _)).mono (add_le_add (linkBound_mono ?_) ?_)
  · show q + _ + _ + _ ≤ _; omega
  · exact mul_le_mul_left (Nat.cast_le.2 (show q + _ + _ ≤ _ by omega)) _
end

section
open Proofs.Wrapper (Couples)
open FlashProve.Compiler (endRule firstSlots)
variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets} {Good : P.BatchLayout → Texts → Prop} {h : Hash}
section
variable {setup : KL.Final.Setup} {provider : KL.Final.Provider setup} {E : Step KL.Final.Seal} {y : E.Y} {μ : P.BatchLayout → setup.Places} {x : setup.kernel.Secrets}
noncomputable abbrev oneFirst (provider : KL.Final.Provider setup) (E : Step KL.Final.Seal) (x : setup.kernel.Secrets) (y : E.Y) : VerifiableInference.Service (shownProofs setup.Places) :=
  ((((namedProvers provider (E.bytes y)).service x).trimming (firstSlots 1)).recast (oneAdds setup E y)).underRule endRule
theorem one_first {limits} (k : Keyed.RealizesAt (T := oneTypes provider) H secrets Good x (oneAt E y μ h) (namedProvers provider (E.bytes y)).toStrategies (namedProvers provider (E.bytes y)).sample h)
    (suits : ∀ p l, limits.admits p l → Suits H secrets Good (setup.kernel.relation x.1 (μ p)) setup.kernel.slots p l) :
    ∃ R, Couples (firstService H secrets) ((also (plainWrapper μ) (Made P)).service (((oneFirst provider E x y).recast (publishing P _)).grading (scoring H secrets.1))) limits h R :=
  couples_first (T := oneTypes provider) (honest := namedProvers provider (E.bytes y)) (named := .refl _) (fun _ _ _ => rfl) k fun p l a _ => suits p l a
end
variable {kinds : ℕ → Bool} {rooms : KL.Final.Rooms kinds} {staff : rooms.Staff} {E : Step rooms.Seal} {y : E.Y} {μ : P.BatchLayout → rooms.Places} {x : staff.troupe.Secrets}
noncomputable abbrev roomsFirst (staff : rooms.Staff) (E : Step rooms.Seal) (x : staff.troupe.Secrets) (y : E.Y) : VerifiableInference.Service (shownProofs rooms.Places) :=
  ((((roomsSide staff (E.bytes y)).service x).trimming (firstSlots 1)).recast (roomsAdds E y)).underRule endRule
theorem rooms_first {limits} (k : Keyed.RealizesLinksAt (T := staff.tagged.best.dressedTypes) H secrets Good x (roomsAt E y μ h) (roomsSide staff (E.bytes y)).toStrategies (roomsSide staff (E.bytes y)).sample
      (roomsLater staff (E.bytes y)) h) (suits : ∀ p l, limits.admits p l → Suits H secrets Good (staff.provers.relation x (μ p)) (staff.troupe.best.firstAt (μ p)).slots p l) :
    ∃ R, Couples (firstService H secrets) ((also (plainWrapper μ) (Made P)).service (((roomsFirst staff E x y).recast (publishing P _)).grading (scoring H secrets.1))) limits h R :=
  couples_first (T := staff.tagged.best.dressedTypes) (honest := roomsSide staff (E.bytes y)) (named := rooms.named) (fun _ _ _ => rfl) k.realizes
    fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩
end

noncomputable def staffSim {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (other : files.rooms.Staff) := let E := ownSteps files
  firstSim (P := files.iop) files.placementEquiv E.one (belowFirst (T := other.tagged.best.dressedTypes) (roomsSides other E)
    (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·) files.rooms.named E.more E.one E.first)

attribute [local irreducible] VerifiableInference.ZeroKnowledgeBy firstBound KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem staff_first {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} [files.Faithful] {contents} {T : Tables files} {batches} {staff other : files.rooms.Staff}
    (of : OfStaff contents T batches staff) (same : staff.plans = other.plans) (places : staff.somePlaces = other.somePlaces)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) (alone classes secrets) {admits : files.iop.BatchLayout → List ClientRequest → Prop}
    (taken : ∀ p l, admits p l → files.iop.Admitted p l) (good : ∀ p l, admits p l → batches secrets p ((T.provers contents alone classes).scored secrets.1 l))
    (short : (withWorkFallback files.iop.indexer).QueryBound (3 * 2 ^ 52)) (n bitChecks k) (few : k ≤ (T.provers contents alone classes).onlineRunsPerCopy) :
    ZeroKnowledgeBy (staffSim other) (firstService (T.provers contents alone classes) secrets) (firstLeak (T.provers contents alone classes) secrets) ⟨admits, k, n, bitChecks⟩ (firstBound k (n + k + 3 * 2 ^ 52) (most files)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  have few : k ≤ staff.serves := by rw [KL.Final.Rooms.Staff.serves, of.plans]; exact few.trans_eq (Counts.serves_eq ..)
  let E := ownSteps files; have brief := rooms_short files.roomsFormedOnce files.rooms.own
  have z := first_keyed (T := other.tagged.best.dressedTypes) (roomsSides other E) (roomsLaters other E) (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·)
    files.rooms.named E.more E.one E.first (fun _ m => (((KL.Final.Rooms.Proof.steady other).1.1.1 [] other.blank).small.2 m.1).1.1.2) brief.1
    (fun _ => KL.Final.Rooms.Keyed.Proof.addsAll _ files.roomsFormed) brief.2 (leak := staff.tagged.best.tells (src secrets)) (admits' := staff.tagged.Fits (src secrets)) (admits := staff.troupe.Fits (src secrets)) (q := n + k + 3 * 2 ^ 52)
    (told := tellsOf (staff.provers.relation (src secrets)) fun m l => (staff.troupe.best.reports (src secrets) m l).take 1) (fun _ _ _ y => (KL.Final.Keyed.Proof.fits files.roomsFormed staff ..).2 y)
    (fun m _ l => (congrArg (PMF.map _) (KL.Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l)).trans (PMF.pure_map ..))
    (s := fun y => (roomsSide staff (E.bytes y)).service (src secrets)) (parts := bitChecks) (most := most files) (k := k)
    fun y => kernel% ((staff_plain files.roomsFormed other staff same places most_bounds few (n + k + 3 * 2 ^ 52 + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) bitChecks (src secrets)).2 (files.rooms.namesTagged (E.bytes y)))
  have suits := staff_suits (H := T.provers contents alone classes) (secrets := secrets) (Good := batches secrets) O staff taken good
  exact hides_first (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets)) (admits' := staff.troupe.Fits (src secrets))
    (fun p l a => (suits p l a).relation) (fun p l a => staff_fits_scored of _ secrets p l (good p l a)) (fun p l a => verdicts_at V (taken p l a) (Verdicts.fillerFits_of_rooms staff.accepted)) (widest _) short own_law
    (s := roomsFirst staff E (src secrets)) (fun h => rooms_first (own_staff of admitted alone classes secrets h) suits) (kernel% z)

attribute [local irreducible] VerifiableInference.ZeroKnowledgeBy firstBound KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem first_service {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (contents) : ∃ S, ∀ (plans : ProverSetup files) secrets, plans.description = contents → ∀ n bitChecks, ∀ k ≤ plans.provers.onlineRunsPerCopy,
    ZeroKnowledgeBy S (firstService plans.provers secrets) (firstLeak plans.provers secrets) ⟨files.iop.Admitted, k, n, bitChecks⟩ (firstBound k (n + k + 3 * 2 ^ 52) (most files)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, -, each⟩ := Services.any_plans contents (U := fun _ => True)
    (Late.some_simulator (I := files.iop.interface.also (Made files.iop)) (.empty, fun _ => {}) ({}, []) .empty)
    (fun one other => let E := ownStep files; firstSim (P := files.iop) (onlyPlaces one) E.one (belowFirst (T := oneTypes other) (namedProvers other <| E.bytes ·)
      ((files.rooms.setup 0).sealingUnder <| E.bytes ·) ((files.rooms.setup 0).indexingUnder <| E.bytes ·) (.refl _) E.more E.one E.first))
    staffSim (fun _ _ => trivial) fun _ => trivial
  refine ⟨S, fun plans secrets e n bitChecks k few => ?_⟩
  have := plans.faithful
  have short := (Keys.cheap_plans plans).indexer.bound
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
    have few : k ≤ provider.plans.serves (files.contents 0).schedules.pair := by rw [of.plans]; exact few.trans_eq (Counts.serves_eq ..)
    obtain ⟨-, -, -, -, v, -⟩ := KL.Klv.honest_plain (S := (files.rooms.setup 0).kernel) (KL.Final.Proof.planned other) rfl rfl rfl
    let E := ownStep files; have brief := one_short (files.roomsFormedOnce.2 0).1 (files.rooms.own.at 0)
    have z := first_keyed (T := oneTypes other) (namedProvers other <| E.bytes ·) (namedRenewals other <| E.bytes ·) ((files.rooms.setup 0).sealingUnder <| E.bytes ·) ((files.rooms.setup 0).indexingUnder <| E.bytes ·)
      (.refl _) E.more E.one E.first (fun _ _ => v) brief.1 (fun _ => adds_under (files.roomsFormed 0).1 _) brief.2
      (admits := provider.tables.admits) (q := n + k + 3 * 2 ^ 52) (told := tellsOf ((files.rooms.setup 0).kernel.relation (src secrets).1)
        fun m l => ((files.rooms.setup 0).kernel.reports provider.tables (src secrets) m l).take 1) (fun _ _ _ => id)
      (leak := fun b => (files.rooms.setup 0).kernel.tells provider.tables (src secrets) ⟨b.mode.1, b.members⟩) (fun _ _ _ => PMF.pure_map ..)
      fun y => (provider_plain (files.roomsFormed 0).1 other provider same places few _ bitChecks (src secrets)).2 _
    have suits := provider_suits (H := plans.provers) (secrets := secrets) (μ := onlyPlaces one) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one (fun _ => rfl) scored_good
    exact hides_first (relation := (files.rooms.setup 0).kernel.relation (src secrets).1) (reports := (files.rooms.setup 0).kernel.reports provider.tables (src secrets)) (admits' := provider.tables.admits)
      (fun p l a => (suits p l a).relation) (provider_admits provider one fun _ => rfl) (provider_verdicts V provider one fun _ => rfl) (widest _) short (plain_law _ _ _ _)
      (s := oneFirst provider E (src secrets)) (fun h => one_first (own_provider_realizes O V of plans.alone plans.scoresToTry secrets h).1 suits) (kernel% z)
  · exact staff_first of same places (fun _ _ _ => id) _ _ _ (fun _ _ => id) scored_good short _ _ _ few

theorem firstService_eq {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} {s} (plans : ProverSetup files {s}) [files.Faithful] :
    firstService plans.provers s = firstService (Own.total plans).provers s ∧ firstLeak plans.provers s = firstLeak (Own.total plans).provers s :=
  ⟨congrArg (fun Z : Service files.iop.interface => ({ Z with
      start := do let made ← withWorkFallback files.iop.indexer; let s ← Z.start; pure (s.1, (s.2.1, made), s.2.2)
      ask s i a := do let e ← Z.ask s i a; pure (e.1.map (Prod.map id (·.take 1)), e.2) } : Service (files.iop.interface.also (Made files.iop)))) (Own.service_eq plans), rfl⟩

theorem first_verdict {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope) [files.Faithful] (w g p c x y) (a : files.iop.Admitted p [⟨x, y, 0⟩]) (ok : files.iop.ValidOutput w (c :: x) y) :
    files.iop.bits p w g (c :: x) y = files.iop.bitsAt p w g [(c :: x, y)] 0 :=
  (Serves.slot_verdict files (texts := [(c :: x, y)]) (s := 0) a rfl ok).2.symm

theorem admitted_nonce {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope) (p x y n) (a : files.iop.Admitted p [⟨x, y, 0⟩]) : files.iop.Admitted p [⟨x, y, n⟩] := by
  refine ⟨⟨a.1.1, fun i r m => ?_⟩, fun r m => ?_⟩
  · rcases i with _ | i
    · obtain ⟨⟩ := m; exact a.1.2 0 ⟨x, y, 0⟩ rfl
    · cases m
  · obtain rfl := List.mem_singleton.1 m; exact a.2 ⟨x, y, 0⟩ (List.mem_singleton_self _)

end Proofs.Steps
