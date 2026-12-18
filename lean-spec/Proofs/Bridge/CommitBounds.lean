-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Published
import Proofs.Core.Queries
import Proofs.Core.Labels
/-! Commitments of the published protocols are computed with few queries. -/
noncomputable section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
open Statements Proofs Proofs.Keys Proofs.Core Proofs.Front Proofs.Core.Honest
def Statements.Bridge.Commits (P : HolographicProtocol) : Prop := (∀ w ρ, (P.commit w ρ).toRandomized.QueryBound (2 ^ 50)) ∧ ∀ g ρ, (P.commitSafeguard g ρ).toRandomized.QueryBound (2 ^ 50)
theorem Statements.Bridge.commits_of (V : ParsedVerifierDescription) : Bridge.Commits V.iop := by
  have s := string_short V
  have a : V.iop.weights.word.symbols ≤ 2 ^ 35 := (side_format (V.kernel_passes 0) false _ (V.weightsSide 0)).word.1
  have b : V.iop.safeguard.word.symbols ≤ 2 ^ 35 := (side_format (V.kernel_passes 0) true _ (V.safeguardSide 0)).word.1
  exact ⟨fun _ _ => bound_mono (Costs.bound (n := 2 ^ 48 + 2 ^ 39) ((costs_string V.iop).step (by omega) fun _ _ _ _ => (costs_commit ⟨⟨_, rfl⟩, _, rfl⟩).mono (by omega))) (by norm_num),
    fun _ _ => bound_mono (Costs.bound (n := 2 ^ 48 + 2 ^ 39) ((costs_string V.iop).step (by omega) fun _ _ _ _ => (costs_commit ⟨⟨_, rfl⟩, _, rfl⟩).mono (by omega))) (by norm_num)⟩
theorem Statements.Bridge.commits (files n) : Bridge.Commits ((publishedProtocols files).protocol n).iop := by
  letI : Aux := ⟨files⟩
  refine realized.net (φ := fun P => Bridge.Commits P.iop) n ⟨nofun, nofun⟩ ?_
  intro _; let c := realized.closed n
  rw [realized.protocol, show (c.explicit _ _).iop = c.V.iop from (congrArg (·.iop) c.separated_eq).trans (own_iop c.V)]
  exact Bridge.commits_of c.V
