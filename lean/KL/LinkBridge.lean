-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkBridge.lean: a service with links that is zero knowledge, read as an argument of the primitive whose committer draws the randomness of all links ahead.
After KL/SharedBatchBridge (realSteps, idealSteps, privacyFor). -/
import KL.LinkKit

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open CommitAndProve

namespace VerifiableInference.WithLinks
variable {Ix X W PP IVK ISK Pf : Type}

/-- **Order and quota.** After these sessions an instance may name the copy of the last session (at the start the first copy, 0) or the next one;
there are budget.links copies beside the first, and each serves budget.batches sessions. -/
def InTurn (copy : X → ℕ) (budget : LinkBudget) (sessions : List (X × Pf)) (x : X) : Prop :=
  let last := (sessions.getLast?.map (copy ·.1)).getD 0
  (copy x = last ∨ copy x = last + 1) ∧ copy x ≤ budget.links ∧ sessions.countP (copy ·.1 = copy x) < budget.batches

/-- So many draws from one law. -/
def draws {α : Type} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => μ.bind fun a => (draws μ n).map (a :: ·)

variable {J : Interface} {Now Later Fresh : Type} (isLink : J.Mode → Bool) (link : J.Mode) (seen : J.Published → ℕ → Shown J → X × Pf) (batchOf : X → W → Batch J.Mode) (copy : X → ℕ)

def adversaryOf (pub : J.Published) : AdvVerifier 256 X Pf → ℕ → ℕ → Adversary J
  | .halt, _, _ => .stop
  | .query input next, n, j => .query input fun answer => adversaryOf pub (next answer) n j
  | .sample bound next, n, j => .sample bound fun draw => adversaryOf pub (next draw) n j
  | .request _, 0, _ => .stop
  | .request next, n + 1, j => .nextBatch fun shown => if isLink shown.1 then .nextBatch fun shown => adversaryOf pub (next (seen pub (j + 1) shown).1 (seen pub (j + 1) shown).2) n (j + 1)
      else adversaryOf pub (next (seen pub j shown).1 (seen pub j shown).2) n j
def tally (view : ServiceView J) : ℕ × List (X × Pf) :=
  view.batches.foldl (fun sum shown => if isLink shown.1 then (sum.1 + 1, sum.2) else (sum.1, sum.2 ++ [seen view.published sum.1 shown])) (0, [])
def viewOf (view : ServiceView J) : CommitAndProve.View 256 Commitment X Pf := ⟨view.commitment, (tally isLink seen view).2, view.queryLog, view.randomSamples⟩
def schedulerOf (Z : ViewEnv 256 Commitment X W Pf) (view : ServiceView J) : Option (Batch J.Mode) :=
  (Z (viewOf isLink seen view)).map fun xw => if (tally isLink seen view).1 < copy xw.1 then ⟨link, []⟩ else batchOf xw.1 xw.2

variable {isLink seen}

variable (isLink seen) in
/-- Where a run stands between two sessions: j links are made, b batches are served since the last, n sessions and "left" turns remain. -/
structure Stands (budget : LinkBudget) (N : ℕ) (pub : J.Published) (view : ServiceView J) (j b n left : ℕ) : Prop where
  pub : view.published = pub
  links : (tally isLink seen view).1 = j
  last : ((tally isLink seen view).2.getLast?.map (copy ·.1)).getD 0 = j
  count : b ≤ (tally isLink seen view).2.countP (copy ·.1 = j)
  length : (tally isLink seen view).2.length + n = N
  few : j ≤ budget.links
  left : n + (budget.links - j) ≤ left
end VerifiableInference.WithLinks
