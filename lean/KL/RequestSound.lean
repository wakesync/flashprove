-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestSound.lean: soundness on requests with bits, for one setup, rooms and kits. -/
import KL.RequestSystem
import KL.RequestMove
import KL.FinalSpecKeyed
import KL.FinalOnceMore
import KL.FinalOnceBare
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference OnRequest
open scoped Classical
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool)
theorem slot_lt {W S V} {P : Protocol W S V} {h b file r} (yes : Check.at h (P.slotRead b file) = some r) : 0 < P.slots := by
  have run := Check.does_of_at yes
  unfold Protocol.slotRead at run
  rw [Reading.does_whole] at run
  iterate 4 rw [Reading.read_bind] at run; obtain ⟨_, _, -, -, run⟩ := run
  iterate 2 rw [Reading.lift_bind] at run; obtain ⟨_, run, -⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, paths, -⟩ := run
  rw [checkPaths, Reading.guard_bind] at paths
  exact (Nat.zero_le _).trans_lt (paths.1 _ List.mem_cons_self)
theorem batch_shared (c) (π : Y.Proof) : Y.batch c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) = Y.batch c π := by
  simp only [batch, front, resolve, bind_assoc, pure_bind]; rfl
theorem readSome_shared (c) (π : Y.Proof) (y) : Y.readSome c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) y = Y.readSome c π y := congrArg (· >>= _) (Y.batch_shared c π)
theorem committed_iff (h c slot bits π y) : Check.at h (Y.verifyCommitted c slot bits π y) = some () ↔ (Check.at h (Y.readSome c π [y])).bind (·.lookup slot) = some bits := by
  simp only [verifyCommitted, readSome, Check.at_bind, Check.at_guard, List.mapM_cons, List.mapM_nil, Check.at_pure]
  cases Check.at h (Y.batch c π); · simp
  rename_i b; simp only [Option.bind_some]
  cases e : Check.at h ((modes.at π.1).slotRead b y); · simp
  rename_i r; have := slot_lt e
  obtain ⟨s, v⟩ := r
  by_cases k : slot = s; · simp [k, Nat.succ_le_iff, this]
  have : (slot == s) = false := by simpa using k
  simp [List.lookup, *, Nat.succ_le_iff, Ne.symm k]
/-- **A request given in full passes just if it passes as committed, and its file opens the slot.** -/
theorem verify_iff (h told request proof opening) : Check.at h (Y.verifyRequest allows told request proof opening) = some () ↔ (allows proof.1.1 request.prompt ∧ proof.2.2.1.safeguardCommitment = told.2) ∧
    Check.at h (Y.check false told.1 request.prompt request.reply proof) = some () ∧ Check.at h (Y.verifyCommitted told (Y.slot proof) request.bits proof opening) = some () := by
  simp only [verifyRequest, verifyCommitted, check, Check.at_bind, Check.at_guard]
  split; swap; · rename_i k; simp only [Option.bind_none, reduceCtorEq, false_iff]; exact fun z => k z.1
  rename_i k; rw [k.2]
  cases Check.at h (Y.batch told proof); · simp
  simp only [Option.bind_some, k.1, true_and]
  cases Check.at h (asClient ..) <;> simp
theorem verifier_iff (h c r) (π : Y.Proof × Bytes) : ((Y.verifier allows).verify c r π).evaluate h = true ↔ Check.at h (Y.verifyRequest allows c r π.1 π.2) = some () :=
  (iff_of_eq (congrArg (· = true) (evaluate_bind ..))).trans (by show Option.isSome (Check.at h _) = true ↔ _; cases Check.at h _ <;> simp)
def follows : OnRequest.Follows (Y.verifier allows) (Y.bitCheckSome false) := ⟨fun π => (π.1, [π.2]), allows, Prod.mk, fun h c r π => by
  rw [verifier_iff, verify_iff, committed_iff]
  have a : ((Y.bitCheckSome false).check c r.prompt r.reply π.1).evaluate h = decide ((Check.at h (Y.check false c.1 r.prompt r.reply π.1)).isSome ∧ π.1.2.2.1.safeguardCommitment = c.2) := evaluate_bind ..
  have b : ((Y.bitCheckSome false).read c ((Y.bitCheckSome false).shared π.1) [π.2]).evaluate h ((Y.bitCheckSome false).slot π.1) = ((Check.at h (Y.readSome c π.1 [π.2])).bind (·.lookup (Y.slot π.1))).map (π.1.1.1, ·) :=
    (congrFun (evaluate_bind ..) _).trans (congrArg (fun x : Check (List (ℕ × ℕ)) => ((Check.at h x).bind (·.lookup (Y.slot π.1))).map (π.1.1.1, ·)) (Y.readSome_shared c π.1 _))
  rw [a, b, decide_eq_true_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨u, v⟩, w, z⟩ => ⟨u, ⟨⟨_, w⟩, v⟩, congrArg _ z⟩, fun ⟨u, ⟨⟨_, w⟩, v⟩, z⟩ => ⟨⟨u, v⟩, w, Option.map_injective (fun _ _ e => congrArg (·.2) e) z⟩⟩⟩
end KL.Paths.Outer
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest
open Keyed.Proof (Brought weightsAt Right all_kept wider errorAt atCount counted_le plainly_ruled kept bareAt_le)
open scoped ENNReal NNRat Classical
attribute [local irreducible] PublicFiles.outer Rooms.outer
def PublicFiles.follows (s : PublicFiles) : OnRequest.Follows s.requestVerifier s.onceBitCheckSome := (s.outer.follows fun _ => s.allows).underRule endRule
def Rooms.follows {kinds} (s : Rooms kinds) : OnRequest.Follows s.requestVerifier s.onceBitCheckSome := (s.outer.follows fun m => (s.setup m.1).allows).underRule endRule
/-- **The verifier in parts**: the test of the prompt, the check of the texts, and the bits at the slot. -/
theorem verifies_iff (files : PublicFiles) (c request) (proof : files.KeyedProof) (opening) : verifies files c request proof opening ↔ files.allows request.prompt ∧
    (onceVerifier files c.1 request.prompt request.reply proof ∧ proof.2.2.1.safeguardCommitment = c.2) ∧
    (files.onceBitCheckSome.read c (files.onceBitCheckSome.shared proof) [opening]).evaluate blake2b (files.outer.slot proof) = some (proof.1.1, request.bits) :=
  (files.follows.same blake2b c request (proof, opening)).trans (and_congr_right' (and_congr_left' (by
    rw [show onceVerifier files c.1 request.prompt request.reply proof = _ from (evaluate_underRule ..).trans (evaluate_bind ..)]
    exact (iff_of_eq (congrArg (· = true) ((evaluate_underRule ..).trans (evaluate_bind ..)))).trans decide_eq_true_iff)))
theorem verifiesCommitted_iff (files : PublicFiles) (c slot bits) (proof : files.KeyedProof) (opening) : verifiesCommitted files c slot bits proof opening ↔
    (files.onceBitCheckSome.read c (files.onceBitCheckSome.shared proof) [opening]).evaluate blake2b slot = some (proof.1.1, bits) := by
  have b : (files.onceBitCheckSome.read c (files.onceBitCheckSome.shared proof) [opening]).evaluate blake2b slot = ((Check.at (endRule.on blake2b) (files.outer.readSome c proof [opening])).bind (·.lookup slot)).map (proof.1.1, ·) :=
    (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) _).trans (congrArg (fun x : Check (List (ℕ × ℕ)) => ((Check.at _ x).bind (·.lookup slot)).map (proof.1.1, ·)) (files.outer.readSome_shared c proof _))
  rw [b, verifiesCommitted, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, k⟩ => congrArg _ ((Paths.Outer.committed_iff ..).1 k), fun z => ⟨_, (Paths.Outer.committed_iff ..).2 (Option.map_injective (fun _ _ e => congrArg (·.2) e) z)⟩⟩
/-- **A request that is given by its slot.** The verifier accepts a request in full just if it accepts slot and bits without the texts, and the request's file opens this slot. So bits that pass without the texts are right for all texts whose own check passes at this slot of the same proof, and say nothing if there are none (committedBits). -/
theorem verifies_iff_committed (files : PublicFiles) (c request) (proof : files.KeyedProof) (opening) : verifies files c request proof opening ↔ files.allows request.prompt ∧
    (onceVerifier files c.1 request.prompt request.reply proof ∧ proof.2.2.1.safeguardCommitment = c.2) ∧ verifiesCommitted files c (files.outer.slot proof) request.bits proof opening := by
  rw [verifies_iff, verifiesCommitted_iff]
namespace OnRequests
open Once.Proof
namespace Proof
abbrev Both (s : PublicFiles) (w : s.Weights) (g : s.Safeguard) (p o : List Token) (r : s.Places × ℕ) : Prop := s.ValidOutput w p o ∧ s.IsOnceReading w g p o r
abbrev BothIn {kinds} (s : Rooms kinds) (w : s.Weights) (g : s.Safeguard) (p o : List Token) (r : s.Places × ℕ) : Prop := s.ValidOutput w p o ∧ s.IsOnceReading w g p o r
theorem holds_eq (s : PublicFiles) : s.follows.Holds (Both s) = fun _ => s.Holds := rfl
theorem holds_eqIn {kinds} (s : Rooms kinds) : s.follows.Holds (BothIn s) = s.Holds := rfl
variable {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
section
variable (s : Setup) (formed : s.FormedOnce)
include formed few
theorem within {total} (count : s.kernel.bounded (1 / 2 ^ 128) total) : VerdictsSoundAdaptiveAtEach s.onceBitCheckSome variants s.extractor s.safeguardExtractor (Both s) fun q n => errorAt total q n + setupError + 1 / 2 ^ 250 :=
  have k := spread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (watched (alone formed) (fun _ => count) (fun c _ => c) id few)
  Final.Proof.ruled (k.2 (s.outer.bitCheckSome false) (⟨(), ·⟩) id (fun _ _ => true) (fun m x => (m.2, x)) (fun _ _ _ => ⟨fun _ _ => rfl, rfl, fun _ => (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (all_kept _))⟩) _ _ _ fun _ _ _ _ _ _ _ w a g b u v => ⟨w, a, g, b, u, v⟩)
theorem many : VerdictsSoundAdaptiveAtEach s.onceBitCheckSome variants s.extractor s.safeguardExtractor (Both s) keyedErrorForMany := (within few s formed (Final.Proof.checked s.accepted).1.count.1).fromOne fun _ _ _ => wider
theorem atString {g} (good : Listed.Good g) : VerdictsSoundAdaptiveAtEach ((s.outer.bitCheckSome false).withValues (shown g)) variants s.extractor s.safeguardExtractor (Both s) (errorAt perCheck) :=
  have k := spread (hashWithValues (shown g)) (fun _ => ⟨fun _ _ _ _ => Compiler.Proof.evaluate_withValues .., fun _ _ _ => Compiler.Proof.evaluate_withValues ..⟩) (watchedAt (alone formed) (fun _ => (Final.Proof.checked s.accepted).1.count.1) (fun c _ => c) id few good)
  k.2 ((s.outer.bitCheckSome false).withValues (shown g)) (⟨(), ·⟩) id (fun _ _ => true) (fun m x => (m.2, x)) (fun _ _ _ => ⟨fun _ _ => Compiler.Proof.evaluate_withValues .., rfl, fun _ => (Compiler.Proof.evaluate_withValues ..).trans
      ((evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (all_kept _)))⟩) _ _ _ fun _ _ _ _ _ _ _ w a g b u v => ⟨w, a, g, b, u, v⟩
end
theorem picked {B : Published → BitCheck} {W S : Published → Type} {d : ∀ v, _ → _ → Option (W v)} {d' : ∀ v, _ → _ → Option (S v)} {right}
    (k : ∀ g, Listed.Good g → VerdictsSoundAdaptiveAtEach ((B (shown g)).withValues (shown g)) variants (d _) (d' _) (right _) (errorAt perCheck)) : ManyVerdictsPicked variants (fun v => (B v).underRule endRule) d d' right keyedErrorForMany :=
  fun t u v w x y z a => (manyVerdictsPicked (A := B) (e := d) (e' := d') (right := right) (fun g good => ⟨((B _).withValues (shown g)).check, ((B _).withValues (shown g)).read, fun _ =>
    ⟨fun _ _ _ _ => (Compiler.Proof.evaluate_withValues ..).symm, fun _ _ _ => (Compiler.Proof.evaluate_withValues ..).symm⟩, k g good⟩) t u v w x y z a).trans ((add_right_comm ..).trans_le wider)
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
def pick (π : rooms.KeyedProof) : Brought rooms.setup := ⟨π.1.1.1, (π.1.1.2, π.1.2), π.2⟩
include formed
theorem atRoom (h c) (π : rooms.KeyedProof) : let B := rooms.outer.bitCheckSome false; let f := rooms.setup; let own := (f _).outer.bitCheck false
    (∀ p o, (B.check c p o π).evaluate h = (own.check c p o (pick rooms π).2).evaluate h) ∧ ∀ y, (B.read c (B.shared π) y).evaluate h =
      fun slot => (((Check.at h ((f _).outer.readSome c (((f _).sealing.bitCheck false).shared (pick rooms π).2) y)).filter fun _ => true).bind (·.lookup slot)).map (π.1.1, ·) := by
  have check c p o (π : rooms.KeyedProof) : rooms.outer.check false c p o π = (rooms.setup _).outer.check false c p o (pick rooms π).2 := congrArg (· >>= _) (Rooms.Once.Proof.batch_eq rooms formed ..)
  have some c (π : rooms.KeyedProof) y : rooms.outer.readSome c π y = (rooms.setup _).outer.readSome c (pick rooms π).2 y := congrArg (· >>= _) (Rooms.Once.Proof.batch_eq rooms formed ..)
  exact ⟨fun p o => (evaluate_bind ..).trans (.trans (by rw [check]; rfl) (evaluate_bind ..).symm), fun y => (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ((congrArg (Check.at _) (some ..)).trans (all_kept _)))⟩
omit formed in
theorem found (c c' log) (m : rooms.Places) (p o x) : ∀ w ∈ (rooms.setup m.1).extractor c log, ∀ s ∈ (rooms.setup m.1).safeguardExtractor c' log, (rooms.setup m.1).ValidOutput w p o → (rooms.setup m.1).IsVerdict w s p o x →
    ∃ v ∈ rooms.extractor c log, ∃ t ∈ rooms.safeguardExtractor c' log, BothIn rooms v t p o (m, x) := fun w a g b u v => by
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms m.1 c log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms m.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', Rooms.Proof.valid u, v⟩
include few
theorem withinRooms {total} (count : ∀ j, (rooms.setup j).kernel.bounded (1 / 2 ^ 128) total) :
    VerdictsSoundAdaptiveAtEach rooms.onceBitCheckSome variants rooms.extractor rooms.safeguardExtractor (BothIn rooms) fun q n => errorAt total q n + setupError + 1 / 2 ^ 250 :=
  have k := spread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (watched (Rooms.Once.Proof.kin rooms formed) count (fun c _ => c) id few)
  Final.Proof.ruled (k.2 (rooms.outer.bitCheckSome false) (pick rooms) id (fun _ _ => true) (fun m x => (m, x)) (fun h c π => let a := atRoom rooms formed h c π; ⟨a.1, rfl, a.2⟩) _ _ _ (found rooms))
theorem manyRooms : VerdictsSoundAdaptiveAtEach rooms.onceBitCheckSome variants rooms.extractor rooms.safeguardExtractor (BothIn rooms) keyedErrorForMany :=
  (withinRooms few rooms formed fun j => (Final.Proof.checked (rooms.accepted j)).1.count.1).fromOne fun _ _ _ => wider
theorem roomsAtString {g} (good : Listed.Good g) : VerdictsSoundAdaptiveAtEach ((rooms.outer.bitCheckSome false).withValues (shown g)) variants rooms.extractor rooms.safeguardExtractor (BothIn rooms) (errorAt perCheck) :=
  have k := spread (hashWithValues (shown g)) (fun _ => ⟨fun _ _ _ _ => Compiler.Proof.evaluate_withValues .., fun _ _ _ => Compiler.Proof.evaluate_withValues ..⟩)
    (watchedAt (Rooms.Once.Proof.kin rooms formed) (fun j => (Final.Proof.checked (rooms.accepted j)).1.count.1) (fun c _ => c) id few good)
  k.2 ((rooms.outer.bitCheckSome false).withValues (shown g)) (pick rooms) id (fun _ _ => true) (fun m x => (m, x)) (fun h c π => let a := atRoom rooms formed (hashWithValues (shown g) h) c π
    ⟨fun p o => (Compiler.Proof.evaluate_withValues ..).trans (a.1 p o), rfl, fun y => (Compiler.Proof.evaluate_withValues ..).trans (a.2 y)⟩) _ _ _ (found rooms)
end Proof
end OnRequests
end KL.Final
