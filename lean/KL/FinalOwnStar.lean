-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnStar.lean: setups under common roots, and bonds alone, by one simulator for all tables. -/
import KL.FinalOwnCircle
import KL.FinalOwnRide
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Joint
variable (J : Joint)
abbrev wheel : Wheel := ⟨J.n, J.m, J.k, J.setup, (J.provider · |>.plans), (J.setup · |>.Places), J.budget, J.setupOf, J.rootOf, J.guard, (J.tie · |>.bound), J.maker⟩
/-- **All that is secret**: each setup's weights, safeguard, end tokens and routine; for each bond the root's rows and any tables that meet its rules. -/
structure Holding where
  own : ∀ i, (J.setup i).Weights × (J.setup i).Safeguard
  endTokens : Fin J.n → ClientRequest → List Token
  routine : ∀ i, Routine (J.setup i) (J.provider i).plans (own i).2 (own i).1
  hand : ∀ e, (J.tie e).bound.Hand ((routine (J.setupOf e)).tables, own _)
  rows : ∀ e, (hand e).rows = (hand (J.maker (J.rootOf e))).rows
variable {J}
namespace Holding
variable (x : J.Holding)
abbrev staff (i) : Provider (J.setup i) := { J.provider i with endTokens := x.endTokens i }
abbrev held (e) : (J.tie e).bound.Hands := ⟨_, x.hand e⟩
def leak := leakOfAll (M := fun i => Option (J.setup i).Places) fun i => (x.staff i).leakWithLinks (x.own i).2 (x.own i).1
end Holding
/-- The secrets with the providers' rules, at these tables. -/
def Secrets.holding (x : J.Secrets) (tables : ∀ i, (J.provider i).Tables) : J.Holding := let t := (J.taking tables).tie
  ⟨x.own, (J.provider · |>.endTokens), fun i => ((J.provider i).taking (tables i)).routine .., fun e => ((t e).under ((t e).secret (x.tied e)).1).hand (x.own _), fun e => (if_pos rfl).trans (.trans (by rw [J.makes]) (if_pos rfl).symm)⟩
end Joint
end KL.Final
