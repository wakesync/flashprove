-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSetsSealed.lean: a sealer for kits under keys for batches and one-time files, soundness for kits whose files are sealed under the hash function of the game, and binding for brought files. -/
import KL.FinalKeyedSetsSealed
import KL.FinalOnceSets
import KL.FinalOnceSealedSix
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
variable (read : rooms.Read)
theorem onceSealing_frames (hash) : (read.onceSealing.evaluate hash).frame = (read.sealing.evaluate hash).frame ∧ (read.onceSealing.evaluate hash).safeguardFrame = (read.sealing.evaluate hash).safeguardFrame := by
  simp only [Read.onceSealing, Read.sealing, evaluate_bind, evaluate_pure, and_self]
end Rooms
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (sealer : DeterministicOracleAlgorithm (Seal sets))
/-- The bytes give each room files among those of statement 22 under keys, which pass their tie at every hash function. -/
def OnceTies : Prop := ∃ pick : Seal sets → ∀ kit, (sets kit).Room → Picked, ∀ hash kit room, let bytes := sealer.evaluate hash; let picked := pick bytes kit room
  picked.setup = (sets kit).setup room ∧ picked.seal = (bytes kit).at room ∧ (Final.Once.tie picked).evaluate hash = true ∧ (((sets kit).setup room).FormedOnce → picked.files.FormedOnce)
omit sealer in
/-- **Binding**: weights that open the commitment under the tied files of any room of any kit are the extracted ones. -/
theorem Once.broughtFiles_bind (one : OneFrame sets) : BindsAtTied (fun brought : Brought sets => Final.Once.tie brought.toPicked) (fun brought (weights : Weights sets) => brought.files.commit (weights.under brought)) (fun _ => sealedExtractor sets)
    fun queries => 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250 := fun m n St a ha b hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (Final.Once.anyFiles_bind.1 m n St a ha (fun s => (b s).bind fun y => .done ⟨y.1.toPicked, y.2.1.under y.1, y.2.2⟩) fun s => queryBound_map _ _ _ (hb s))
  simp only [bind, pure, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, Ride.event_bind]
  refine Prob.expect_mono _ fun ⟨⟨c, s⟩, log⟩ => Prob.expect_mono _ fun ⟨x, w, r⟩ => ?_
  simp only [eventProbability, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i bad; refine (if_pos ?_).ge
  refine And.imp_right (And.imp_right (mt fun u => ?_)) bad
  obtain ⟨v, k, e, -⟩ := Sets.Proof.picks one x.isRoom u
  exact k.trans (congrArg some (Weights.ext (Subtype.ext (e.symm.trans (Sets.Proof.under ..)))))
end Sets
namespace Beside
variable {J : Beside} (read : ∀ kit, (J.sets kit).Read)
/-- Each kit is sealed as alone, and takes the frames of its masters. -/
def onceSealing : DeterministicOracleAlgorithm J.Seal := do
  let bytes ← Sets.inTurn fun kit => (read kit).onceSealing
  pure ⟨fun kit => { bytes kit with frame := (bytes 0).frame, safeguardFrame := (bytes (J.keeper (J.guardOf kit))).safeguardFrame }, fun kit => ⟨rfl, by dsimp only; rw [J.keeps]⟩⟩
/-- **There is a sealer for kept kits under keys**, if kits on one master have one part of the statement on it: 2,218 queries a kit. -/
theorem onceSealing_ties (one : Sets.OneFrame J.sets) (text : Sets.OneText read) (kept : Sets.Kept J.sets) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted)
    (parts : ∀ kit, let other := J.keeper (J.guardOf kit); ((J.sets kit).setup 0).part ((read kit).statement 0) = ((J.sets other).setup 0).part ((read other).statement 0)) :
    (onceSealing read).asExperimentStep.QueryBound ((J.last + 1) * 2218) ∧ Sets.OnceTies (bare (onceSealing read)) := by
  choose pick k using fun kit => (Rooms.Once.sealing_ties (read kit) (unlisted kit)).2
  refine ⟨?_, fun x kit => pick kit (x kit), fun h kit => ?_⟩
  · rw [onceSealing, Sets.Proof.step_bind]; exact queryBound_map _ _ _ (Sets.Proof.inTurn_few fun kit => (Rooms.Once.sealing_ties (read kit) (unlisted kit)).1)
  rw [show (bare (onceSealing read)).evaluate h = fun kit => (read kit).onceSealing.evaluate h from ?_]; · exact k kit h
  obtain ⟨_, -, apart⟩ := kept
  have c := (Sets.sealing_ties read).2.2 one text h; simp only [Sets.sealing, Sets.Proof.inTurn_eq, ← (Rooms.onceSealing_frames ..).1] at c
  have same kit : ((read (J.keeper (J.guardOf kit))).onceSealing.evaluate h).safeguardFrame = ((read kit).onceSealing.evaluate h).safeguardFrame := by
    have e := apart ⟨kit, 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩ ⟨J.keeper (J.guardOf kit), 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩
      (Bridge.tied_eq (Final.Proof.tie ((J.sets kit).setup 0)) (Final.Proof.tie ((J.sets _).setup 0)) true (congrArg (·.2.2.2) (J.alike kit).2.1))
    simp only [Rooms.Read.onceSealing, guardFraming, evaluate_bind, evaluate_pure, ← parts kit, ← e]
  simp only [bare, onceSealing, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq]
  exact funext fun kit => by rw [same kit, ← c kit]
end Beside
end KL.Final
