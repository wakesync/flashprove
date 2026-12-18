-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestByName
import Proofs.Catalog.Like
import Proofs.Formats.FormatTheorems
import Proofs.Goals.BatchNames
import Proofs.Iop.ForMany
import Proofs.Keyed.Requests
import Proofs.Long.Verdicts
import Proofs.Names.State

open scoped Proofs.Conditions

/-! Soundness by name. The implementation's theorem doesn't say that the request is well formed in the room of the bits, where the
page's bits are the implementation's. Its proof gives this too. -/

noncomputable section
open scoped ENNReal Classical
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer
namespace Proofs.Names
open Statements Proofs.Games Proofs.Iop Proofs.Among

open KL KL.Final FlashProve FlashProve.Compiler VerifiableInference in
theorem source {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (rooms.outer.verifierByName.underRule endRule).Always variants (ByName.PairsHold rooms.extractor rooms.safeguardExtractor fun places weights safeguard request =>
      (rooms.setup places.1).WellFormed request.prompt request.reply ∧ rooms.ValidOutput weights request.prompt request.reply ∧
      (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1) request.prompt request.reply request.bits) keyedErrorForMany :=
  Final.OnRequests.Proof.byName (Rooms.Once.Proof.kin rooms formed) (Final.Keyed.Proof.tested (Rooms.Proof.apart rooms)) few rooms.outer (Final.OnRequests.Proof.pick rooms) (fun _ => rfl)
    (fun h c π => ⟨congrArg (fun x : Compiler.Check _ => (x.run >>= _).evaluate h) (Rooms.Once.Proof.ended_eq rooms formed ..), fun _ _ => congrArg (Compiler.Check.at h <| · >>= _) (Rooms.Once.Proof.batch_eq rooms formed ..),
      fun _ => congrArg (Compiler.Check.at h <| · >>= _) (Rooms.Once.Proof.batch_eq rooms formed ..)⟩)
    fun c c' log π r w a g b u v => by
      obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms π.1.1.1 c log).1.symm.trans a)
      obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms π.1.1.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', u.1, Rooms.Proof.valid u, v⟩

theorem hard_of_always {A} {U : KL.OnRequest.Verifier A} {variants Good ε} (k : U.Always variants Good ε) :
    SrcHard (U.answer variants) (fun c log (l : U.Log) => ¬Good c log l.Accepts) ε := k

section
variable {M W G : Type} {P : HolographicProtocol} {p} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes} (k : P.Outers p m modes Y)
  (h : Hash) (C C' : Commitment) (key : IndexKey) (files : ProofStrings) (name : Bytes)
include k

theorem texts_eq (r : Submission) : marked (((Y.verifierByName.underRule FlashProve.Compiler.endRule).answer anyPrompts (C, C') (⟨promptCode r, r.output, 0⟩, (name, P.outerProof m (p, key, files)), none)).evaluate h) =
    if (P.batchDigest (C, files.safeguardCommitment) (p, key, files)).evaluate h = some name then promptsAt P h C r (p, key, files) else [] := by
  simp only [KL.OnRequest.Verifier.answer, KL.OnRequest.Verifier.underRule, KL.Paths.Outer.verifierByName, evaluate_checkEach, anyPrompts_code,
    Src.evaluate_endRuled, Src.evaluate_bind, Src.evaluate_pure, marked_map, ← name_outers k]
  split
  · next e => exact List.filter_congr fun x _ => by rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq]; exact congrArg (· && _) (decide_eq_true e)
  · next e => exact List.filter_eq_nil_iff.2 fun x _ y => e (of_decide_eq_true (Bool.and_eq_true_iff.1 y).1)

omit k in
def noTexts : Submission := ⟨[[]], by simp, []⟩

theorem bits_iff (b : SlotRequest) : ([], true) ∈ ((Y.verifierByName.underRule FlashProve.Compiler.endRule).answer anyPrompts (C, C') (⟨promptCode noTexts, [], b.bits⟩, (name, P.outerProof m (p, key, files)), some (b.slot, b.opening))).evaluate h ↔
    (P.batchDigest (C, C') (p, key, files)).evaluate h = some name ∧ (decides (P.checkWithoutMessages C C' b (p, key, files))).evaluate h = true := by
  simp only [KL.OnRequest.Verifier.answer, KL.OnRequest.Verifier.underRule, KL.Paths.Outer.verifierByName, evaluate_checkEach, anyPrompts_code,
    Src.evaluate_endRuled, Src.evaluate_bind, Src.evaluate_pure, ← name_outers k]
  simp only [noTexts, List.map_singleton, List.mem_singleton, Prod.mk.injEq, true_and, Bool.and_eq_true, decide_eq_true_eq, k.withoutTexts_iff, eq_comm (a := true), Option.isSome_iff_exists]
  exact and_congr_right' ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
end

variable (V : ParsedVerifierDescription)
abbrev Message := V.iop.Proof × Bytes × (Submission ⊕ SlotRequest)
abbrev verifier := V.rooms.outer.verifierByName.underRule FlashProve.Compiler.endRule
def sent : Message V → KL.OnRequest.Request × (verifier V).Proof
  | (π, name, .inl r) => (⟨promptCode r, r.output, 0⟩, (name, V.srcProof π), none)
  | (π, name, .inr b) => (⟨promptCode noTexts, [], b.bits⟩, (name, V.srcProof π), some (b.slot, b.opening))
def seen : Message V → List (List Token × Bool) → List (List Token) ⊕ Bool
  | (_, _, .inl _), s => .inl (marked s)
  | (_, _, .inr _), s => .inr (decide (([], true) ∈ s))

theorem same {E E'} (h) (c : Commitment × Commitment) (x : Message V) : ((V.gameByName E E').replyTo c x).evaluate h = seen V x (((verifier V).answer anyPrompts c (sent V x)).evaluate h) := by
  obtain ⟨C, C'⟩ := c
  obtain ⟨⟨p, key, files⟩, name, r | b⟩ := x <;> refine (DeterministicAlgorithm.evaluate_bind ..).trans ((DeterministicAlgorithm.evaluate_bind ..).trans ?_)
  · rw [evaluate_acceptedPrompts]; exact congrArg Sum.inl (texts_eq (V.outers p) h C C' key files name r).symm
  · exact congrArg Sum.inr (Bool.eq_iff_iff.2 (Bool.and_eq_true_iff.trans ((and_congr_left' decide_eq_true_iff).trans ((bits_iff (V.outers p) h C C' key files name b).symm.trans decide_eq_true_iff.symm))))

theorem right_of (p : V.iop.BatchLayout) {w g x y v} (well : (V.rooms.setup p.1).WellFormed x y)
    (right : (V.rooms.setup p.1).IsVerdict (KL.Final.Rooms.Weights.at w p.1) ((V.safeguardEquiv g).at p.1) x y v) : v = V.iop.bits p (V.weightsOf w) g x y :=
  (V.full_verdictsAgree.isVerdict p _ g _ _ (V.arrayOf_weightsOf w).symm rfl x y (well.2.2.more (KL.Final.Proof.facts _).2.2.2.1.2.1) v).1 right

theorem hard : (V.gameByName V.extractor V.safeguardExtractor).Hard soundnessErrorForMany := by
  rw [soundnessErrorForMany_eq]
  refine @Like.src (V.gameByName V.extractor V.safeguardExtractor) _ _ ((verifier V).answer anyPrompts) _ _ ⟨sent V, seen V, same V, ?_⟩ (hard_of_always (source V.rooms V.roomsFormedOnce _ anyPrompts_length))
  rintro h ⟨C, C'⟩ log l ⟨name, π, r, prompts, π', b, m, m', slot, x, yes, no⟩ all
  obtain ⟨_, mem, e⟩ := List.mem_map.1 m; obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain ⟨_, mem', e'⟩ := List.mem_map.1 m'; obtain ⟨rfl, e'⟩ := Prod.mk.inj e'
  replace e := (same V h (C, C') _).symm.trans e; replace e' := (same V h (C, C') _).symm.trans e'
  obtain rfl := Sum.inl.inj e
  obtain ⟨w, a, s, d, well, valid, right⟩ := all (name, b.slot) (V.placementEquiv π'.1) ⟨x, r.output, 0⟩ ⟨[], [], b.bits⟩
    ⟨_, _, _, List.mem_map_of_mem mem, mem_marked.1 yes, by rw [slot, slotNumber, number_eq_old]; rfl⟩ ⟨_, _, _, List.mem_map_of_mem mem', of_decide_eq_true (Sum.inr.inj e'), rfl⟩
  obtain ⟨s, rfl⟩ := V.safeguardEquiv.surjective s
  exact no ⟨(V.full_outputsAgree.wellFormed_room _ x _).2 well, _, V.lifts _ _ _ a, s, pull_eq_some.2 d, (V.valid_of V.full_outputsAgree w x _).2 valid, right_of V π'.1 well right⟩

theorem _root_.Proved.soundByName : delta% Statements.Goal.soundByName := fun files =>
  ⟨files.extractor, files.safeguardExtractor, hard files, soundWithBits files files.full_outputsAgree files.full_verdictsAgree⟩

end Proofs.Names
