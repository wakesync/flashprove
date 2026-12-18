-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsAnySeal.lean: kits on one commitment to the weights whose files are sealed under the hash function of the game. After KL/FinalSealedRoomsArgument. -/
import KL.FinalSetsSound
import KL.FinalSealedRoomsArgument
import ThirdParty.Mathlib.Each
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference PublicFiles
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The bytes that hold digests, for each kit. -/
abbrev Seal : Type := ∀ kit, (sets kit).Seal
/-- **One extractor**: the weights that 22 extracts under some bytes for some room of some kit. -/
def sealedExtractor (commitment : Commitment) (log : QueryLog) : Option (Weights sets) :=
  if found : ∃ weights : Weights sets, ∃ picked : Picked, (∃ kit room, picked.setup = (sets kit).setup room) ∧ (weights.1 0).1 ∈ (picked.weights commitment log).map (·.1) then some found.choose else none
variable {sets} (sealer : DeterministicOracleAlgorithm (Seal sets))
/-- The bytes give each room files among those of 22, which pass their tie at every hash function. -/
def Ties : Prop := ∃ pick : Seal sets → ∀ kit, (sets kit).Room → Picked, ∀ hash kit room, let bytes := sealer.evaluate hash; let picked := pick bytes kit room
  picked.setup = (sets kit).setup room ∧ picked.seal = (bytes kit).at room ∧ picked.tie.evaluate hash = true
/-- Each kit is sealed as alone. -/
def sealing (read : ∀ kit, (sets kit).Read) : DeterministicOracleAlgorithm (Seal sets) := inTurn fun kit => (read kit).sealing
namespace Proof
theorem inTurn_eq (h) : ∀ {n} {α : Fin n → Type} (f : ∀ i, DeterministicOracleAlgorithm (α i)), (inTurn f).evaluate h = fun i => (f i).evaluate h
  | 0, _, _ => funext finZeroElim
  | _ + 1, _, f => by simp only [inTurn, evaluate_bind, evaluate_pure, inTurn_eq h fun i => f (Fin.succ i)]; exact funext (Fin.cases rfl fun _ => rfl)
theorem step_bind {α β} (k : α → DeterministicOracleAlgorithm β) : ∀ a : DeterministicOracleAlgorithm α, (a >>= k).asExperimentStep = a.asExperimentStep.bind fun x => (k x).asExperimentStep
  | .done _ => rfl
  | .query x n => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => step_bind k (n d))
theorem inTurn_few {c} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicOracleAlgorithm (α i)}, (∀ i, (f i).asExperimentStep.QueryBound c) → (inTurn f).asExperimentStep.QueryBound (n * c)
  | 0, _, _, _ => by rw [Nat.zero_mul]; trivial
  | n + 1, _, f, b => by
    simp only [inTurn, step_bind]
    exact ManyProofsKit.qb_mono (by rw [Nat.succ_mul]; omega) (ManyProofsKit.qb_bind (b 0) fun _ => queryBound_map _ _ _ (inTurn_few fun i => b i.succ))
/-- What 22 extracts at a room is what the one extractor finds. -/
theorem picks (one : OneFrame sets) {x : Picked} {kit room} (e : x.setup = (sets kit).setup room) {c log w} (m : w ∈ x.weights c log) :
    ∃ v, sealedExtractor sets c log = .some v ∧ w.1 = (v.1 kit).1 ∧ ∀ p o, x.files.ValidOutput w p o → ValidAs sets kit v p o := by
  obtain ⟨_, _⟩ := x; cases e
  have e := ((sets kit).alike room).secrets ((sets kit).settings room) false false
  obtain ⟨all, z⟩ := spread one kit ⟨w.1, (congrArg (clip · _) e.1.1).symm.trans w.2.1, (congrFun e.2.1 _).mp w.2.2⟩
  have found : ∃ weights : Weights sets, ∃ y : Picked, (∃ kit room, y.setup = (sets kit).setup room) ∧ (weights.1 0).1 ∈ (y.weights c log).map (·.1) :=
    ⟨all, _, ⟨kit, room, rfl⟩, (congrArg _ m).trans (congrArg Option.some ((congrArg (·.1) z).symm.trans (all.2 kit)))⟩
  obtain ⟨y, -, u⟩ := found.choose_spec; obtain ⟨w', u, z⟩ := Option.map_eq_some_iff.1 u
  have same := ((anyFiles_oneClaim _ y w m w' u).2.1.trans z).trans (found.choose.2 kit).symm
  exact ⟨_, dif_pos found, same, fun p o v => validAs one rfl (Rooms.Proof.valid (i := room) ((Subtype.ext same : w = (found.choose.1 kit).at room) ▸ v))⟩
end Proof
/-- The kits' statements have one part on the model. -/
def OneText (read : ∀ kit, (sets kit).Read) : Prop := ∀ kit, ((sets kit).setup 0).modelPart ((read kit).statement 0) = ((sets 0).setup 0).modelPart ((read 0).statement 0)
/-- **The kits' sealing** asks little, passes all ties and, under one frame and text, gives the weights one frame. -/
theorem sealing_ties (read : ∀ kit, (sets kit).Read) : (sealing read).asExperimentStep.QueryBound ((last + 1) * 1160) ∧ Ties (sealing read) ∧
    (OneFrame sets → OneText read → ∀ hash kit, ((sealing read).evaluate hash kit).frame = ((sealing read).evaluate hash 0).frame) := by
  choose pick k using fun kit => (Rooms.sealing_ties (read kit)).2
  refine ⟨Proof.inTurn_few fun kit => (Rooms.sealing_ties (read kit)).1, ⟨fun x kit => pick kit (x kit), fun h kit room => ?_⟩, fun one text h kit => ?_⟩ <;> rw [sealing, Proof.inTurn_eq]
  · exact k kit h room
  have e := Proof.reading one.frame one.noCollision kit 0
  simp only [Rooms.Read.sealing, modelFraming, evaluate_bind, evaluate_pure, e, text kit]
end KL.Final.Sets
