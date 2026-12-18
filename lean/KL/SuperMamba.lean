-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperMamba.lean: the Mamba block's rules force x, B, C and the walk's words. -/
import KL.SuperCut
import KL.SuperState
import KL.SuperMambaSizes
import KL.MambaSums
namespace KL.Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (look look_ok keys_val row_lt data_val inside_val previous_val map_look map_update known)
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Site} {r : ℕ → Row} {L : Starts} {finer : Bool}

/-- What the proofs of a block share. -/
structure Base (W : World) (B : Batch) (L : Starts) (i a s n : ℕ) (S : Site) (r : ℕ → Row) : Prop where
  (slots : B.wide) (has : Has B a s n) (based : Based (data B) W) (lays : Lays B L W) (kept : Kept weights (W.weights i)) (extra : Extra (W.weights i)) (carries : Carries S B W a s n r) (main : S.main)
/-- The block's rules, stage by stage. -/
structure Inputs (W B L i a s n S r) (finer : Bool) : Prop extends Base W B L i a s n S r where
  (x : (xTab B i finer S).own.Hold W) (bc : (bcTab B i S).own.Hold W) (choices : (choiceRules B i).Hold W)
structure Steps (W B L i a s n S r finer) : Prop extends Inputs W B L i a s n S r finer where
  (step : (stepTab B i S).own.Hold W) (weigh : (weightTab B i).own.Hold W) (gain : (gainTab B i).own.Hold W) (state : (stateRules B i).Hold W)
/-- The state's planes at row t. -/
def stateOf (W : World) (i a s g h t k : ℕ) : ℤ := W (cell i "mamba/steps/state") [k, a, s, t, g, h]
end KL.Super.MambaRules
