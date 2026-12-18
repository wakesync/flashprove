-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Goals.SetupError
import Proofs.Iop.ForMany
import Proofs.Long.Verdicts

/-! Soundness at given random strings, without the error of the setup. -/

noncomputable section
open scoped ENNReal Classical Proofs.Conditions
open Statements Proofs.Iop Proofs.Games
namespace Proofs.Iop

theorem evaluate_given {α : Type} (s h : Hash) (a : DeterministicAlgorithm α) :
    (a.underOverride (givenStrings s)).evaluate h = a.evaluate (VerifiableInference.hashWithValues (KL.shown s) h) := by
  rw [DeterministicAlgorithm.evaluate_underRule]
  refine congrArg (a.evaluate ·) (funext fun x => ?_)
  have e : (∃ name, digestOf (tagged 11 name) = .query x .done) ↔ KL.Public x := exists_congr fun name =>
    ⟨fun k => (DeterministicAlgorithm.query.inj k).1.symm, fun k => k ▸ rfl⟩
  unfold givenStrings
  split
  · next k => exact (KL.shown_on s h (e.1 k)).symm
  · next k => exact (KL.shown_off s h fun p q => k (e.2 ⟨p, q⟩)).symm

theorem hard_iff_rare {G : Game} {ε} {bad : G.Commitments → Trace → G.Message → G.Reply → Prop} (wins : ∀ c Q run, G.Wins c Q run ↔ ∃ x ∈ run, bad c Q x.1 x.2) :
    G.Hard ε ↔ RareMany (fun h c m => (G.replyTo c m).evaluate h) (fun h c Q m => bad c Q m ((G.replyTo c m).evaluate h)) ε := by
  refine page_form_many fun _ _ _ => ?_
  simp only [prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, wins]
  refine chance_congr fun h x l => ⟨?_, ?_⟩
  · rintro ⟨_, mem, b⟩
    obtain ⟨m, i, rfl⟩ := List.mem_map.1 mem
    exact ⟨m, i, b⟩
  · rintro ⟨m, i, b⟩
    exact ⟨_, List.mem_map_of_mem i, b⟩

open FlashProve.Compiler (endRule) in
open VerifiableInference (BitCheck VerdictsSoundAdaptiveAtEach hashWithValues) in
theorem given_of_lifts {P : HolographicProtocol} {W G : Type} {B₀ : BitCheck} {f ev tag} (A : BitCheckAgrees P (B₀.underRule endRule) f ev tag false) (e' : P.Safeguard ≃ G)
    {E : Commitment → Trace → Option W} {E' : Commitment → Trace → Option G} {F u δ} {IsRight : W → G → List Token → List Token → B₀.Reading → Prop} (lifts : Lifts F u E) (s : Hash)
    (right : ∀ p x y, Acceptable P p x y → ∀ w g v, IsRight w (e' g) x y (tag p v) → P.ValidOutput (u w) x y ∧ v = P.bits p (u w) g x y)
    (src : VerdictsSoundAdaptiveAtEach ((B₀.withValues (KL.shown s)).underRule endRule) anyPrompts E E' IsRight δ) :
    RareMany (fun h (c : Commitment × Commitment) (m : ProofRequest × P.Proof × Bytes) => ((decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride (givenStrings s)).evaluate h)
      (fun h c Q m => ((decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride (givenStrings s)).evaluate h = true ∧
        ¬ ∃ w ∈ F c.1 Q, ∃ g ∈ pull e' E' c.2 Q, P.Holds m.2.1.1 w g m.1) δ := by
  let B := B₀.underRule endRule
  have check h c x y π : (((B₀.withValues (KL.shown s)).underRule endRule).check c x y π).evaluate h =
      (B.check c x y π).evaluate (hashWithValues (KL.shown s) h) := (KL.ruled_shown s h true _ false).symm.trans (FlashProve.Compiler.Proof.evaluate_withValues ..)
  have read h c π e : (((B₀.withValues (KL.shown s)).underRule endRule).read c π e).evaluate h =
      (B.read c π e).evaluate (hashWithValues (KL.shown s) h) := (KL.ruled_shown s h true _ fun _ => none).symm.trans (FlashProve.Compiler.Proof.evaluate_withValues ..)
  let x (r : ProofRequest) := r.score :: r.prompt
  let code (r : ProofRequest) : Submission := ⟨[x r], by simp, r.output⟩
  have passes h (c : Commitment × Commitment) r π opening : (decides (P.checkAll c.1 c.2 r π opening)).evaluate h = true ↔ P.Allows π.1 (x r) ∧
      (B.check c (x r) r.output (f π)).evaluate h = true ∧ (B.read c (B.shared (f π)) (ev [opening])).evaluate h (B.slot (f π)) = some (tag π.1 r.bits) := by
    rw [checkAll_iff, checkWithoutTexts_iff, A.check, A.slot, A.read]
    have := (Option.map_injective (A.injective π.1)).eq_iff (a := (P.readOpenings c π [opening] false).evaluate h (slotNumber π.2.2.slotString)) (b := some r.bits)
    exact ⟨fun ⟨a, b, d, e⟩ => ⟨a, ⟨d, b⟩, this.2 e⟩, fun ⟨a, ⟨d, b⟩, e⟩ => ⟨a, b, d, this.1 e⟩⟩
  refine (src_verdictsAdaptive_iff_rare.1 src).mono (fun m => (promptCode (code m.1), m.1.output, f m.2.1, ev [m.2.2]))
    (fun m r => decide (P.Allows m.2.1.1 (x m.1) ∧ (x m.1, true) ∈ r.1 ∧ r.2 (B.slot (f m.2.1)) = some (tag m.2.1.1 m.1.bits))) (fun h c m => ?_) ?_
  · refine (evaluate_given ..).trans (Bool.eq_iff_iff.2 ((passes ..).trans ?_))
    simp only [anyPrompts_code, code, check, read, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq, true_and, decide_eq_true_iff, eq_comm (a := true)]
    rfl
  · rintro h c log ⟨r, π, o⟩ ⟨yes, no⟩
    obtain ⟨a, b, d⟩ := (passes ..).1 ((evaluate_given ..).symm.trans yes)
    exact ⟨x r, by simp [code], (check ..).trans b, _, (congrFun (read ..) _).trans d,
      mt (lifts.of fun w => pull_of fun g k => ⟨a, right _ _ _ ⟨_, _, _, ((A.check ..).1 b).1⟩ _ _ _ k⟩) no⟩

def givenGame (P : HolographicProtocol) (E : Commitment → Trace → Option P.Weights) (E' : Commitment → Trace → Option P.Safeguard) (s : Hash) : Game :=
  { Commitments := Commitment × Commitment
    Message := ProofRequest × P.Proof × Bytes
    Reply := Bool
    replyTo := fun (C, C') (r, proof, opening) => (decides (P.checkAll C C' r proof opening)).underOverride (givenStrings s)
    Wins := fun (C, C') Q run => ∃ r proof opening, ((r, proof, opening), true) ∈ run ∧ ¬ ∃ w ∈ E C Q, ∃ g ∈ E' C' Q, P.Holds proof.1 w g r }

theorem givenGame_hard {P E E' s ε} (k : RareMany (fun h (c : Commitment × Commitment) (m : ProofRequest × P.Proof × Bytes) => ((decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride (givenStrings s)).evaluate h)
      (fun h c Q m => ((decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride (givenStrings s)).evaluate h = true ∧ ¬ ∃ w ∈ E c.1 Q, ∃ g ∈ E' c.2 Q, P.Holds m.2.1.1 w g m.1) ε) :
    (givenGame P E E' s).Hard ε :=
  (hard_iff_rare (G := givenGame P E E' s) (bad := fun (c : Commitment × Commitment) Q (m : ProofRequest × P.Proof × Bytes) (yes : Bool) => yes = true ∧ ¬ ∃ w ∈ E c.1 Q, ∃ g ∈ E' c.2 Q, P.Holds m.2.1.1 w g m.1) fun c Q run =>
    ⟨fun ⟨_, _, _, m, k⟩ => ⟨_, m, rfl, k⟩, fun ⟨⟨⟨r, π, o⟩, _⟩, m, rfl, k⟩ => ⟨r, π, o, m, k⟩⟩).2 k

attribute [local irreducible] KL.Final.Rooms.outer in
theorem given_hard (files : ParsedVerifierDescription) (O : files.OutputsAgree) (V : files.VerdictsAgree) {s} (good : KL.Listed.Good s) :
    (givenGame files.iop files.extractor files.safeguardExtractor s).Hard fun n k => soundnessErrorForMany n k - setupError := by
  have src := KL.Final.Proof.ruled (KL.Final.OnRequests.Proof.roomsAtString anyPrompts_length _ files.roomsFormedOnce good)
  have k := given_of_lifts (B₀ := files.rooms.outer.bitCheckSome false) (IsRight := KL.Final.OnRequests.Proof.BothIn files.rooms) files.bitCheckSomeAgrees files.safeguardEquiv files.lifts s
    (fun p x y yes w g v k => ⟨(files.valid_of O w x y).2 k.1, (files.isReading_of_accepted V p x y yes w g v).1 k.2⟩) src
  refine givenGame_hard (k.weaken fun n k => ?_)
  rw [soundnessErrorForMany_eq]
  exact ENNReal.le_sub_of_add_le_right (by unfold setupError; finiteness) ((add_right_comm ..).trans_le KL.Final.Keyed.Proof.wider)
end Proofs.Iop

