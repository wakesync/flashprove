-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysOnce.lean: KL/FinalAnyKeysKeyed under keys for batch and one-time files. -/
import KL.FinalOnce
import KL.FinalAnyKeysKeyed
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
namespace Keys
variable {Name : Type} (keys : Keys Name)
/-- Each key has its batch's index; the one-time programs and their indexes are those of the base. -/
def outer : Paths.Outer keys.tagged := let first := keys.setup keys.base; let own (places : keys.Places) := (keys.setup places.1).kernel.ownLength
  { inner := keys.sealing, own m sealed := sealed.take (own m), once m := first.kernel.onceAtPacked (own m), take m := first.kernel.takePacked first.onceFrame (own m)
    make := first.outer.make, pack _ sealed made := sealed ++ first.kernel.stampsOf made false ++ first.kernel.stampsOf made true, keys := first.outer.keys, direct := first.outer.direct }
def FormedOnce : Prop := keys.Formed ∧ ∀ room, (keys.setup room).FormedOnce ∧ (keys.setup room).onceFrame = (keys.setup keys.base).onceFrame
def onceSystem (prover : keys.KeyedProver) : ArgumentSystem := (keys.outer.system (fun _ _ => none) prover.1 prover.2).underRule endRule
def onceSystemAtClass (prover : keys.KeyedProver) (scoreClass : ℕ) : ArgumentSystem := behind (keys.onceSystem prover) [scoreClass] keys.nextToken
def onceBitCheck : BitCheck := (keys.outer.bitCheck false).underRule endRule
def onceBitCheckSome : BitCheck := (keys.outer.bitCheckSome false).underRule endRule
def IsOnceReading (weights : keys.Weights) (safeguard : keys.Safeguard) (prompt output : List Token) (reading : keys.Places × ℕ) : Prop :=
  (keys.setup reading.1.1).IsVerdict (weights.at reading.1.1) (safeguard.at reading.1.1) prompt output reading.2
end Keys
namespace Keys.Once
open Final.Once.Proof
open Final.Keyed.Proof (Brought weightsAt Right all_kept wider)
variable {Name : Type} (keys : Keys Name) (formed : keys.FormedOnce) (apart : keys.Apart)
namespace Proof
theorem shared (i j b y) : ((keys.setup i).kernel.halfAt b y).SameOnce ((keys.setup j).kernel.halfAt b y) := by
  have a := (keys.alike i).programs; have a' := (keys.alike j).programs; have k := (keys.alike i).matrices; have k' := (keys.alike j).matrices
  have s : Guarded.Shares (keys.setup i).kernel (keys.setup j).kernel := Papers.shares ⟨a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, a.2.2.trans a'.2.2.symm⟩ ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
    (Keys.Proof.kernel_is _) (Keys.Proof.kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
  have unfed j : CommitKey.Unfed (keys.files j).schedules := fun x m => List.lookup_eq_none_iff.2 fun q u => by
    simpa using fun e : x = q.1 => grants_unfed _ (Final.Keyed.Proof.granting _ (keys.accepted j)) x m (e ▸ List.mem_map_of_mem u)
  have h : Tie.halfAt (keys.files i).schedules b = Tie.halfAt (keys.files j).schedules b := by cases b; exacts [a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm]
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
  have draws l y : Draws (keys.setup i).kernel.toGround (keys.setup j).kernel.toGround (((Tie.halfAt (keys.files i).schedules b).tries l).at y).moves := by
    have := s.draws b l y; rw [h]; cases b <;> cases l <;> exact fun {_ _ _ _} a => this.1 a
  cases b
  · exact ⟨sizes, texts, Eq.refl Word.point, congrArg (fun h : Half => h.data.leaves h.part) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (unfed _) (unfed _) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
include formed
theorem batch_eq (cs) (π : keys.KeyedProof) : keys.outer.batch cs π = (keys.setup π.1.1.1).outer.batch cs ((π.1.1.2, π.1.2), π.2) := by
  let A := keys.setup π.1.1.1; let S := A.kernel.tagged (keys.files π.1.1.1).schedules.describe.length; let m : S.Mode := (π.1.1.2, π.1.2); let K := A.sealing.key m (π.2.1.take A.kernel.ownLength)
  have e := Guarded.packed_same (Final.Proof.checked (keys.accepted keys.base)).1 (Final.Proof.checked (keys.accepted π.1.1.1)).1 (formed.2 keys.base).1.2.1 (formed.2 π.1.1.1).1.2.1 (shared keys keys.base π.1.1.1) A.kernel.ownLength (keys.setup keys.base).onceFrame
  have := Keys.Proof.once keys (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (Paths.resolve P.toProtocol P.links (A.kernel.onceAtPacked A.kernel.ownLength π.2.1) cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check (Bytes × System.Outcome p128))) π.1.1.1
  simp only [Paths.Outer.batch, Paths.Outer.front, bind_assoc, Keys.outer]
  erw [e.1, e.2, ← (formed.2 π.1.1.1).2]
  exact congrArg (fun x => _ >>= fun _ => _ >>= fun _ => x) this.symm
theorem sameOnce (i j b) : let A := (keys.setup i).kernel.stack b; let B := (keys.setup j).kernel.stack b; A.once.near = B.once.near ∧ A.bound = B.bound ∧ (A.once.near.isSome → A.onceRows = B.onceRows) :=
  (Guarded.keys_same (Final.Proof.checked (keys.accepted i)).1 (Final.Proof.checked (keys.accepted j)).1 (formed.2 i).1.2.1 (formed.2 j).1.2.1 (shared keys i j) b).1
attribute [local irreducible] PublicFiles.outer Keys.outer
include apart in
theorem kin : Kin keys.setup := by
  have k := Keys.Keyed.Proof.kin keys formed.1 apart
  exact sharing k (formed.2 · |>.1) (fun i j => (formed.2 i).2.trans (formed.2 j).2.symm) fun i j b => sameOnce keys formed i j b
omit formed in
abbrev unruled (p : keys.KeyedProver) := keys.outer.system (fun _ _ => none) p.1 p.2
theorem all {variants ε} (t : Hash → Hash) {check read} (via : ∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((marked keys.setup fun c _ => c).check c p o π).evaluate (t h)) ∧
      ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) = ((marked keys.setup fun c _ => c).read c π y).evaluate (t h))
    (k : VerdictsSoundAdaptiveAtEach { marked keys.setup fun c _ => c with check, read } variants (weightsAt keys.setup) (fun c log => some (c, fun j => (keys.setup j).safeguardExtractor c log)) (fun w g p o r => g.1 = g.1 → Right w g.2 p o r) ε) :
    (∀ p sampleCommitmentRandomness commit prove verify, (∀ h c x o π, DeterministicOracleAlgorithm.evaluate h (verify c x o π) = ((unruled keys p).verify c x o π).evaluate (t h)) →
      SoundAdaptiveAtEachWith { unruled keys p with sampleCommitmentRandomness, commit, prove, verify } keys.extractor keys.ValidOutput variants ε) ∧
    ∀ (every : Bool) check read, (∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((keys.outer.bitCheck false).check c p o π).evaluate (t h)) ∧ ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) =
        (bif every then (keys.outer.bitCheck false).read c π y else (keys.outer.bitCheckSome false).read c π y).evaluate (t h)) →
      VerdictsSoundAdaptiveAtEach { keys.outer.bitCheck false with check, read } variants keys.extractor keys.safeguardExtractor keys.IsOnceReading ε := by
  have k := spread t via k
  let pick (π : keys.KeyedProof) : Brought keys.setup := ⟨π.1.1.1, (π.1.1.2, π.1.2), π.2⟩
  have check c p o (π : keys.KeyedProof) : keys.outer.check false c p o π = (keys.setup _).outer.check false c p o (pick π).2 := congrArg (· >>= _) (batch_eq keys formed ..)
  have some c (π : keys.KeyedProof) y : keys.outer.readSome c π y = (keys.setup _).outer.readSome c (pick π).2 y := congrArg (· >>= _) (batch_eq keys formed ..)
  refine ⟨fun p _ _ _ v same => k.1 _ pick (fun h c x o π => (same ..).trans ((evaluate_bind ..).trans (congrArg (Option.isSome <| Check.at _ ·) (check ..)))) _ _ fun c log j p o w a b => ?_, fun every x y same =>
    k.2 { keys.outer.bitCheck false with check := x, read := y } pick id (fun j l => !every || (l.map (·.1)).Perm (List.range (keys.files j).schedules.slots)) (fun m x => (m, x))
      (fun h c π => ⟨fun p o => ((same h).1 ..).trans ((evaluate_bind ..).trans (.trans (by rw [check]) (evaluate_bind ..).symm)), rfl, fun y => ((same h).2 ..).trans ?_⟩) _ _ _ fun c c' log m p o x w a g b _ v => ?_⟩
  · obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys j c log).1.symm.trans a); exact ⟨w, a', Keys.Proof.valid b⟩
  · cases every <;> refine (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ?_)
    · exact (congrArg (Check.at _) (some ..)).trans (all_kept _)
    · exact (whole ..).trans (congrArg (Option.filter _ <| Check.at _ ·) (some ..))
  · obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys m.1 c log).1.symm.trans a)
    obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys m.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', v⟩
include apart in
theorem many {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) : (∀ prover, SoundAdaptiveAtEachWith (keys.onceSystem prover) keys.extractor keys.ValidOutput variants keyedErrorForMany) ∧
    VerdictsSoundAdaptiveAtEach keys.onceBitCheck variants keys.extractor keys.safeguardExtractor keys.IsOnceReading keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach keys.onceBitCheckSome variants keys.extractor keys.safeguardExtractor keys.IsOnceReading keyedErrorForMany :=
  have k := all keys formed id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (watched (kin keys formed apart) (fun j => (Final.Proof.checked (keys.accepted j)).1.count.1) (fun c _ => c) id few)
  ⟨fun prover => (many_ruled (A := unruled keys prover) endRule_rare (k.1 prover _ _ _ _ fun _ _ _ _ _ => rfl)).fromOne fun _ _ _ => wider, (Final.Proof.ruled (A := keys.outer.bitCheck false) (k.2 true _ _ fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩)).fromOne fun _ _ _ => wider,
    (Final.Proof.ruled (A := keys.outer.bitCheckSome false) (k.2 false _ _ fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩)).fromOne fun _ _ _ => wider⟩
end Proof
include formed apart
/-- **Many proofs**, each with its key, places and seals. The keys' errors don't add up. -/
theorem soundnessForManyProofs (prover : keys.KeyedProver) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    SoundAdaptiveAtEachWith (keys.onceSystem prover) keys.extractor keys.ValidOutput variants keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach keys.onceBitCheck variants keys.extractor keys.safeguardExtractor keys.IsOnceReading keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach keys.onceBitCheckSome variants keys.extractor keys.safeguardExtractor keys.IsOnceReading keyedErrorForMany :=
  (Proof.many keys formed apart few).imp_left (· prover)
/-- **1. Soundness.** -/
theorem soundness (prover : keys.KeyedProver) : SoundForWith (keys.onceSystem prover) keys.extractor keys.ValidOutput keyedError ∧ BindsWith (keys.onceSystem prover) keys.extractor keyedError :=
  ⟨soundFor_of_each (soundnessForManyProofs keys formed apart prover _ (by simp)).1.oneProof, (Final.Keyed.Proof.binds (keys.setup keys.base)).1 prover.1⟩
/-- **2. Soundness and binding.** -/
theorem soundAndBinding (prover : keys.KeyedProver) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) : SoundAndBinding (keys.onceSystemAtClass prover scoreClass) keyedError :=
  have k := soundness keys formed apart prover
  (behind_sound (A := keys.onceSystem prover) (words := [scoreClass]) (model := keys.nextToken) k.1 fun w p o ⟨⟨j, fit⟩, v⟩ i hi => (congrFun (Keys.Proof.agree keys.base j w).1 _).trans ((validOutput_atExactClass _ _ _ exact p o).1 (v j fit) i hi)).2 k.2
end Keys.Once
end KL.Final
