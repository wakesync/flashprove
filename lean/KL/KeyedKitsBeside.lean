-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsBeside.lean: the kits of KL/FinalKits in the terms of KL/KeyedKitsSystem. Definitions. -/
import KL.KeyedKitsSystem
import KL.KeyedKitsSlot
import KL.KeyedRooms
import KL.FinalShared
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
/-- A provider for each kit, on a common draw. -/
def Kits.Provider.ofEach {K : Kits} (own : ∀ kit, Keyed.Provider (K.Mode kit) K.Model K.Safeguards (K.modes kit).model.Randomness (K.part kit).Randomness)
    (sample : RandomizedOracleAlgorithm (∀ kit, (own kit).Randomness)) : K.Provider where
  service model safeguards kit := (own kit).service model safeguards
  Randomness := ∀ kit, (own kit).Randomness
  sample := sample
  releaseModel model drawn kit := (own kit).releaseModel model (drawn kit)
  releaseSafeguard model safeguards drawn kit := (own kit).releaseSafeguard model safeguards (drawn kit)
  begin model safeguards drawn kit := (own kit).begin model safeguards (drawn kit)
  modelCoins model drawn := (own 0).modelCoins model (drawn 0)
  safeguardCoins model safeguards drawn _ := (own _).safeguardCoins model safeguards (drawn _)
namespace Beside
variable (J : Final.Beside)
/-- One vector for each master, as the safeguard of each kit on it. -/
def Safeguards : Type := {safeguards : J.Safeguards // ∀ kit, (safeguards kit).1 = (safeguards (J.keeper (J.guardOf kit))).1}
def kits : Kits where
  last := J.last
  guards := J.guards
  guardOf := J.guardOf
  keeper := J.keeper
  Mode kit := (J.sets kit).Places
  Weights kit := (J.sets kit).Weights
  Safeguard kit := (J.sets kit).Safeguard
  modes kit := (J.sets kit).protocols
  part kit := ((J.sets kit).setup 0).safeguardPart
  Fits kit places := ((J.sets kit).setup places.1).WellFormed
  Model := J.Weights
  Safeguards := Safeguards J
  weights := (·.1)
  safeguard := (·.1)
/-- The extractor of the masters' owners, if their vectors are safeguards of all kits on their masters. -/
def safeguardsExtractor (digest : Fin J.guards → Commitment) (log : QueryLog) : Option (Safeguards J) :=
  if all : ∃ safeguards : Safeguards J, ∀ master, (J.sets (J.keeper master)).safeguardExtractor (digest master) log = some (safeguards.1 _) then some all.choose else none
/-- Each key has the function of its room. -/
def Valid (place : (kits J).Place) (weights : J.Weights) := ((J.sets place.1).setup place.2.1).ValidOutput ((weights.1 place.1).at place.2.1)
def IsVerdict (place : (kits J).Place) (weights : J.Weights) (safeguards : Safeguards J) := ((J.sets place.1).setup place.2.1).IsVerdict ((weights.1 place.1).at place.2.1) ((safeguards.1 place.1).at place.2.1)
/-- No request is asked in a first room, whose program may have no proof. -/
def Admits (place : (kits J).Place) (requests : List ClientRequest) : Prop := ¬(J.site place.1).provider.first place.2.1 ∧ ((J.sets place.1).setup place.2.1).Admitted place.2.2 requests
def relation {Key : Type} (key : Key → (kits J).Place × ℕ) : Relation Key J.Weights (Safeguards J) Request Unit := Keyed.relation key (Valid J) (IsVerdict J) (Admits J)
/-- **A rule**: routines for each pair of secrets. Kits on one master fill its further rows alike, and the tables of the model's one-time proofs follow the weights alone. -/
structure Rule where
  model : J.Weights → ∀ kit, Witness ((J.sets kit).setup 0).kernel.model
  routines : ∀ weights (safeguards : Safeguards J), Final.Beside.Routines (Final.Beside.secrets safeguards.1 weights)
  fit : ∀ weights safeguards, (routines weights safeguards).Fit
  weightsAlone : ∀ weights safeguards kit, (routines weights safeguards kit).tables.model = model weights kit
end Beside
end KL.Keyed
