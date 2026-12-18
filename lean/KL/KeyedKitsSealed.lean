-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsSealed.lean: the single theorem for kits, with an indexer that commits to the index of each room. Inputs, planner, rules and relation are those of KL/KeyedKits. -/
import KL.KeyedKits
import KL.KeyedKitsSealedSound
import KL.FinalKeptFormed
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open scoped ENNReal
variable [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (seals J).Place × ℕ) (rule : Rule J) (standIn : J.StandIn)
abbrev roomOf (name : Key) : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
end KL.Keyed.Beside
