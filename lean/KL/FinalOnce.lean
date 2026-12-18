-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnce.lean: soundness and binding for the verifier under keys for batch and one-time files, for one setup and for rooms. After KL/FinalKeyed. -/
import KL.FinalOnceMany
import KL.FinalOnceShared
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
namespace Once.Proof
open Keyed.Proof (errorAt all_kept wider atCount)
/-- Setups with one pair of one-time programs. -/
theorem sharing {J : Type} {f : J → Setup} (k : Keyed.Proof.Kin f) (formed : ∀ j, (f j).FormedOnce) (frames : ∀ i j, (f i).onceFrame = (f j).onceFrame)
    (same : ∀ i j b, let A := (f i).kernel.stack b; let B := (f j).kernel.stack b; A.once.near = B.once.near ∧ A.bound = B.bound ∧ (A.once.near.isSome → A.onceRows = B.onceRows)) : Kin f := by
  have has i j b : (f i).kernel.hasIndex b = (f j).kernel.hasIndex b := congrArg Option.isSome (same i j b).1
  refine ⟨k, fun b => ⨆ j, ((f j).kernel.stack b).bound.length, fun j => (formed j).2.1, has, fun j b _ => ?_, fun i j b b' u v e => ?_, fun i j b u => frames i j ▸ (formed j).2.2.2 b (has i j b ▸ u)⟩
  · have : Nonempty J := ⟨j⟩; exact ((iSup_congr fun i => congrArg List.length (same i j b).2.1).trans ciSup_const).symm
  obtain rfl | ne := eq_or_ne b b'; · exact ⟨congrArg (·, Word.point) (same i j b).1, (same i j b).2.2 u⟩
  rw [← has i j] at v; rw [← frames i j] at e
  refine absurd ?_ ((formed i).2.2.1 fun g => by cases g <;> cases b <;> cases b' <;> first | exact u | exact v | exact (ne rfl).elim)
  cases b <;> cases b' <;> first | exact e | exact e.symm | exact (ne rfl).elim
theorem alone {s : Setup} (formed : s.FormedOnce) : Kin fun _ : Unit => s := sharing (Keyed.Proof.alone formed.1) (fun _ => formed) (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩
attribute [local irreducible] PublicFiles.outer
theorem whole {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Paths.Outer modes) (h c π y) :
    Check.at h (X.read c π y) = (Check.at h (X.readSome c π y)).filter fun l => (l.map (·.1)).Perm (List.range (modes.at π.1).slots) := by
  rw [Paths.Outer.read, Paths.Outer.readSome, Check.at_bind, Check.at_bind]
  cases Check.at h (X.batch c π); · rfl
  show Check.at h (Protocol.bitCheckRest ..) = _
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Check.at_mapM, Option.bind_some]
  cases e : List.mapM (m := Option) _ y; · split <;> rfl
  rename_i l
  by_cases k : (l.map (·.1)).Perm (List.range (modes.at π.1).slots)
  · rw [if_pos (by rw [← (mem_of_mapM e).1]; simpa using k.length_eq.le)]; simp [k, Option.filter]
  · split <;> simp [k, Option.filter]
variable (s : Setup) (formed : s.FormedOnce) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
abbrev unruled (p : s.KeyedProver) := s.outer.system (fun weights prompt => s.nextToken weights prompt.tail) p.1 p.2
include formed few
theorem within {total} (count : s.kernel.bounded (1 / 2 ^ 128) total) : let ε q n := errorAt total q n + setupError + 1 / 2 ^ 250
    (∀ p, SoundAdaptiveAtEachWith (s.onceSystem p) s.extractor s.ValidOutput variants ε) ∧ VerdictsSoundAdaptiveAtEach s.onceBitCheck variants s.extractor s.safeguardExtractor s.IsOnceReading ε ∧
    VerdictsSoundAdaptiveAtEach s.onceBitCheckSome variants s.extractor s.safeguardExtractor s.IsOnceReading ε :=
  have k := spread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (watched (alone formed) (fun _ => count) (fun c _ => c) id few)
  ⟨fun p => many_ruled endRule_rare (k.1 (unruled s p) (⟨(), ·⟩) (fun _ _ _ _ _ => evaluate_bind ..) _ _ fun _ _ _ _ _ w a b => ⟨w, a, b⟩),
    Final.Proof.ruled (k.2 (s.outer.bitCheck false) (⟨(), ·⟩) id (fun _ l => (l.map Prod.fst).Perm (List.range s.schedules.slots)) (fun m x => (m.2, x)) (fun h c π => ⟨fun _ _ => rfl, rfl, fun y => (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (whole ..))⟩) _ _ _ fun _ _ _ _ _ _ _ w a g b _ v => ⟨w, a, g, b, v⟩),
    Final.Proof.ruled (k.2 (s.outer.bitCheckSome false) (⟨(), ·⟩) id (fun _ _ => true) (fun m x => (m.2, x)) (fun h c π => ⟨fun _ _ => rfl, rfl, fun y => (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (all_kept _))⟩) _ _ _ fun _ _ _ _ _ _ _ w a g b _ v => ⟨w, a, g, b, v⟩)⟩
end Once.Proof
namespace Once
variable (setup : Setup) (formed : setup.FormedOnce)
include formed
/-- **Many proofs**, each with its places, its seal, and links or none. The bit check opens all slots, or some. -/
theorem soundnessForManyProofs (prover : setup.KeyedProver) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    SoundAdaptiveAtEachWith (setup.onceSystem prover) setup.extractor setup.ValidOutput variants keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach setup.onceBitCheck variants setup.extractor setup.safeguardExtractor setup.IsOnceReading keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach setup.onceBitCheckSome variants setup.extractor setup.safeguardExtractor setup.IsOnceReading keyedErrorForMany :=
  have k := Proof.within setup formed few (Final.Proof.checked setup.accepted).1.count.1
  ⟨(k.1 prover).fromOne fun _ _ _ => Keyed.Proof.wider, k.2.1.fromOne fun _ _ _ => Keyed.Proof.wider, k.2.2.fromOne fun _ _ _ => Keyed.Proof.wider⟩
/-- **1.** An accepted output is valid for the weights that the commitment fixes, whatever seal comes with the proof. -/
theorem soundness (prover : setup.KeyedProver) :
    SoundForWith (setup.onceSystem prover) setup.extractor setup.ValidOutput keyedError ∧ BindsWith (setup.onceSystem prover) setup.extractor keyedError :=
  ⟨soundFor_of_each (soundnessForManyProofs setup formed prover _ (by simp)).1.oneProof, (Keyed.Proof.binds setup).1 prover.1⟩
/-- **2.** -/
theorem soundAndBinding (prover : setup.KeyedProver) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) : SoundAndBinding (setup.onceSystemAtClass prover scoreClass) keyedError :=
  have k := soundness setup formed prover
  (behind_sound (A := setup.onceSystem prover) (words := [scoreClass]) (model := setup.nextToken) k.1 fun w p o v i hi => (validOutput_atExactClass _ _ _ exact p o).1 v i hi).2 k.2
end Once

/-! ## Rooms -/

namespace Rooms.Once
open Final.Once.Proof
open Final.Keyed.Proof (Brought weightsAt Right all_kept wider)
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
namespace Proof
include formed
theorem kin : Kin rooms.setup := by
  have k := Rooms.Keyed.Proof.kin rooms formed.1
  exact sharing k (formed.2 · |>.1) (fun i j => (formed.2 i).2.trans (formed.2 j).2.symm) fun i j b => sameOnce rooms formed i j b
attribute [local irreducible] Rooms.outer
omit formed in
abbrev unruled (p : rooms.KeyedProver) := rooms.outer.system (fun _ _ => none) p.1 p.2
theorem all {variants ε} (t : Hash → Hash) {check read} (via : ∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((marked rooms.setup fun c _ => c).check c p o π).evaluate (t h)) ∧
      ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) = ((marked rooms.setup fun c _ => c).read c π y).evaluate (t h))
    (k : VerdictsSoundAdaptiveAtEach { marked rooms.setup fun c _ => c with check, read } variants (weightsAt rooms.setup) (fun c log => some (c, fun j => (rooms.setup j).safeguardExtractor c log)) (fun w g p o r => g.1 = g.1 → Right w g.2 p o r) ε) :
    (∀ p sampleCommitmentRandomness commit prove verify, (∀ h c x o π, DeterministicOracleAlgorithm.evaluate h (verify c x o π) = ((unruled rooms p).verify c x o π).evaluate (t h)) →
      SoundAdaptiveAtEachWith { unruled rooms p with sampleCommitmentRandomness, commit, prove, verify } rooms.extractor rooms.ValidOutput variants ε) ∧
    ∀ (every : Bool) check read, (∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((rooms.outer.bitCheck false).check c p o π).evaluate (t h)) ∧ ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) =
        (bif every then (rooms.outer.bitCheck false).read c π y else (rooms.outer.bitCheckSome false).read c π y).evaluate (t h)) →
      VerdictsSoundAdaptiveAtEach { rooms.outer.bitCheck false with check, read } variants rooms.extractor rooms.safeguardExtractor rooms.IsOnceReading ε := by
  have k := spread t via k
  let pick (π : rooms.KeyedProof) : Brought rooms.setup := ⟨π.1.1.1, (π.1.1.2, π.1.2), π.2⟩
  have check c p o (π : rooms.KeyedProof) : rooms.outer.check false c p o π = (rooms.setup _).outer.check false c p o (pick π).2 := congrArg (· >>= _) (batch_eq rooms formed ..)
  have some c (π : rooms.KeyedProof) y : rooms.outer.readSome c π y = (rooms.setup _).outer.readSome c (pick π).2 y := congrArg (· >>= _) (batch_eq rooms formed ..)
  refine ⟨fun p _ _ _ v same => k.1 _ pick (fun h c x o π => (same ..).trans ((evaluate_bind ..).trans (congrArg (Option.isSome <| Check.at _ ·) (check ..)))) _ _ fun c log j p o w a b => ?_, fun every x y same =>
    k.2 { rooms.outer.bitCheck false with check := x, read := y } pick id (fun j l => !every || (l.map (·.1)).Perm (List.range (rooms.files j).schedules.slots)) (fun m x => (m, x))
      (fun h c π => ⟨fun p o => ((same h).1 ..).trans ((evaluate_bind ..).trans (.trans (by rw [check]) (evaluate_bind ..).symm)), rfl, fun y => ((same h).2 ..).trans ?_⟩) _ _ _ fun c c' log m p o x w a g b _ v => ?_⟩
  · obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms j c log).1.symm.trans a); exact ⟨w, a', Rooms.Proof.valid b⟩
  · cases every <;> refine (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ?_)
    · exact (congrArg (Check.at _) (some ..)).trans (all_kept _)
    · exact (whole ..).trans (congrArg (Option.filter _ <| Check.at _ ·) (some ..))
  · obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms m.1 c log).1.symm.trans a)
    obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms m.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', v⟩
theorem many {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) : (∀ prover, SoundAdaptiveAtEachWith (rooms.onceSystem prover) rooms.extractor rooms.ValidOutput variants keyedErrorForMany) ∧
    VerdictsSoundAdaptiveAtEach rooms.onceBitCheck variants rooms.extractor rooms.safeguardExtractor rooms.IsOnceReading keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach rooms.onceBitCheckSome variants rooms.extractor rooms.safeguardExtractor rooms.IsOnceReading keyedErrorForMany :=
  have k := all rooms formed id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (watched (kin rooms formed) (fun j => (Final.Proof.checked (rooms.accepted j)).1.count.1) (fun c _ => c) id few)
  ⟨fun prover => (many_ruled (A := unruled rooms prover) endRule_rare (k.1 prover _ _ _ _ fun _ _ _ _ _ => rfl)).fromOne fun _ _ _ => wider, (Final.Proof.ruled (A := rooms.outer.bitCheck false) (k.2 true _ _ fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩)).fromOne fun _ _ _ => wider,
    (Final.Proof.ruled (A := rooms.outer.bitCheckSome false) (k.2 false _ _ fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩)).fromOne fun _ _ _ => wider⟩
end Proof
include formed
/-- **Many proofs**, each with its room, places and seal. The rooms' errors don't add up. -/
theorem soundnessForManyProofs (prover : rooms.KeyedProver) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    SoundAdaptiveAtEachWith (rooms.onceSystem prover) rooms.extractor rooms.ValidOutput variants keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach rooms.onceBitCheck variants rooms.extractor rooms.safeguardExtractor rooms.IsOnceReading keyedErrorForMany ∧
    VerdictsSoundAdaptiveAtEach rooms.onceBitCheckSome variants rooms.extractor rooms.safeguardExtractor rooms.IsOnceReading keyedErrorForMany :=
  (Proof.many rooms formed few).imp_left (· prover)
/-- **1.** -/
theorem soundness (prover : rooms.KeyedProver) : SoundForWith (rooms.onceSystem prover) rooms.extractor rooms.ValidOutput keyedError ∧ BindsWith (rooms.onceSystem prover) rooms.extractor keyedError :=
  ⟨soundFor_of_each (soundnessForManyProofs rooms formed prover _ (by simp)).1.oneProof, (Final.Keyed.Proof.binds (rooms.setup 0)).1 prover.1⟩
/-- **2.** -/
theorem soundAndBinding (prover : rooms.KeyedProver) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) : SoundAndBinding (rooms.onceSystemAtClass prover scoreClass) keyedError :=
  have k := soundness rooms formed prover
  (behind_sound (A := rooms.onceSystem prover) (words := [scoreClass]) (model := rooms.nextToken) k.1 fun w p o ⟨⟨j, fit⟩, v⟩ i hi => (congrFun (Rooms.Proof.agree 0 j w).1 _).trans ((validOutput_atExactClass _ _ _ exact p o).1 (v j fit) i hi)).2 k.2
end Rooms.Once
end KL.Final
