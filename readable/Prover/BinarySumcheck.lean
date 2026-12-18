-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the sum-check over E. summandE r is the sum over the variables behind r; operand 0 0 has the masks' words. -/
import Prover.Mind
import Direct.Field
import Direct.BinaryRootSumcheckMath
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Three
namespace Mind
variable (m : Mind)
def sayE (n : ℕ) (v : Hid → ℕ → E) : Mind := m.say fun h => Bin.store [n - 1, 1] (v h <| ·.headD 0)
def masksE (h : Hid) (t : ℕ) : E := Bin.ext (m.operand 0 0 h) [t]
def coefficients (S : List E → E) : ℕ → E := if h : Small (S [·, ·, ·]) then h.choose else 0
def muE : Mind := m.sayE 1 fun h _ => cubeSum (m.masksE h)
def roundE (q : ℕ × ℕ × E) : Mind := m.sayE 26 fun h i =>
  q.2.2 * coefficients (m.summandE h) (skip i) + mask (m.masksE h) q.1 q.2.1 i
def boundE (r : List E) : Mind := { m with summandE h r' := m.summandE h (r ++ r') }
end Mind
variable [Setting] {ω : World}
@[den] theorem den_muE : den ω (hint "mu in E" ()) (V.ghost Mind.muE) := den_hint
at_hint "round in E" b : ℕ × ℕ × CoinE => (·.roundE b)
at_hint "bound in E" b : List CoinE => (·.boundE b)
end Readable.Direct
