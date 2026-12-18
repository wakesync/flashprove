-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysSystem.lean: the definitions under KL/FinalKeysMany: one copy of the weights under the safeguards of several kits. -/
import KL.KeysLend
import KL.KeysServe
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- **The holder** of one copy: a provider for each kit, whose second word follows from the safeguard alone. The one-time tables of the weights are those of kit 0. -/
structure Keeper where
  one : OneCopy sets
  provider : ∀ kit, (sets kit).Provider
  deaf : ∀ kit, (provider kit).Deaf
abbrev Safeguards : Type := ∀ kit, (sets kit).Safeguard
/-- The ID and two files of the weights' commitment, and of each safeguard's. -/
abbrev Posts : Type := Star.Posted × (Fin (last + 1) → Star.Posted)
abbrev interfaceAsRun : Interface := proofsOnly (Places sets) (Posts (last := last)) ℕ
variable {sets}
namespace Keeper
variable (keeper : Keeper sets)
abbrev staff (kit) : (sets kit).Staff := (keeper.provider kit).toStaff
/-- Weights at which every program of every kit proves the empty batch; the simulator runs the provers there. -/
def blank : Weights sets := (keeper.one.one.idle keeper.staff).choose
abbrev band : Band p128 := Sets.band keeper.staff keeper.blank fun kit => (keeper.staff kit).tables.blank
/-- The most places at which a batch reads a copy. -/
def opens : ℕ := Finset.univ.sup fun kit => ((keeper.staff kit).planned 0).opens
/-- Every copy has room for so many batches, of all kits together. -/
def Serves (batches : ℕ) : Prop := last < 16 ∧ batches ≤ 2 ^ 16 ∧ ∀ kit, let H := (keeper.staff kit).planned 0; keeper.opens * batches ≤ H.opens * H.serves
def limits (batches : ℕ) : Limits (Places sets) := ⟨fun asked => (keeper.staff asked.1).Admitted asked.2, batches, 2 ^ 64, 2 ^ 64⟩
def standsFor (places : Places sets) : Places sets := ⟨places.1, (keeper.provider places.1).standsFor places.2⟩
omit keeper in
abbrev carrier : Carrier (Places sets) (Option ℕ) := { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
variable (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
def route (asked : Places sets) (requests : List ClientRequest) : Places sets := ⟨asked.1, (keeper.provider asked.1).pick (weights.1 asked.1) (safeguards asked.1) asked.2 requests⟩
def scores : Labels (Places sets) (Option ℕ) := { carrier with label places := (keeper.staff places.1).score (weights.1 places.1) places.2.1 }
/-- **The leak**: kit, room and places of the batch, the scores and numbers of the corrupted requests, and, for the ask of all openings, the revealed bits of the room's slots. -/
def leak (batch : VerifiableInference.Batch (Places sets)) : PMF ((Places sets × List (Option ℕ) × List Bool × List ℕ) × List ℕ) :=
  let picked := keeper.route safeguards weights batch.mode (batch.members.map (·.1)); let kit := picked.1; let room := picked.2.1; let score := (keeper.staff kit).score (weights.1 kit) room; let own := (sets kit).setup room
  let scores := batch.corrupted.map score; let texts := batch.members.map fun member => ((score member.1).getD 0 :: member.1.prompt, member.1.output)
  PMF.pure ((picked, scores, scores.map (·.isSome), Final.Provider.numbers batch),
    (List.range ((sets kit).files room).schedules.slots).map fun slot => own.shownAt slot (own.wholeVerdict picked.2.2 ((weights.1 kit).at room) ((safeguards kit).at room) texts slot))
end Keeper
end KL.Final.Sets
