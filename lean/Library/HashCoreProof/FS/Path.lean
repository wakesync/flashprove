-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Path.lean: the table under a root, and the queries of a work. A pair (h, c) of a work has two answers,
the test H(44, h, c) and the state absorb("c", c).
-/
import HashCoreProof.FS.Log
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game

/-! ## Tables -/

/-- Entry i of a level of m entries that lies k levels below the root r, by the logged queries. -/
def down (L : Log) (r : Dig) : ℕ → ℕ → ℕ → Option Dig
  | 0, _, _ => some r
  | k + 1, m, i => (down L r k (halfUp m) (i / 2)).bind fun v =>
      if 2 * (i / 2) + 1 < m then (pre v L).map fun x => digAt x (32 * (i % 2)) else some v

/-- The argument of H in an input of odd length. -/
def unH (y : Bytes) : Bytes := y.take (y.length - if (y.getLastD 0).toNat < 128 then 1 else 2)

variable (g : Fn) (h : Dig)

/-- The input of the newest query. -/
def site (τ : Log) : Bytes := (τ.headD default).1
/-- The answer to the newest query. -/
def out (τ : Log) : Dig := (τ.headD default).2

/-- The absorb of the number c at the state h. -/
def workAbsorb (h : Dig) (c : ℕ) : Bytes := absorbInput h (lbl "c") (le 8 c)
/-- The test that goes with an absorb. -/
def testOf (x : Bytes) : Bytes := workInput (name x) (ofLE ((x.drop 37).take 8))
/-- The absorb that goes with a test. -/
def absorbOf (y : Bytes) : Bytes := workAbsorb (name y) (ofLE ((y.drop 32).take 8))

end HashCore.Game
