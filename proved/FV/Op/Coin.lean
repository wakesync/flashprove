-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What is made from a draw's seed: the meaning of the instructions of op_coin.rs. -/
import FV.Op.Step
import FV.Op.View
namespace FV.Op.Coin
open HashCore.F128 (p128)

/-- The number of string i of a draw. -/
def num (seed : FlashProve.Compiler.Bytes) (i : ℕ) : ℕ := KL.Hash.coin true seed.toByteArray (i + 1) i
/-- The coin in E of a string's number. -/
noncomputable def binary (n : ℕ) : KL.E := KL.Ef.of fun h => .ofNat (KL.extWord n h)
def digits (packed : Bool) (s : ℕ → ℕ) (n : ℕ) : Val := .ofBytes ((List.range n).map fun b => .ofNat (KL.digitAt packed (KL.byteOf s) b))

/-- What is made from the n strings with the numbers s. -/
noncomputable def made (code : ℕ) (s : ℕ → ℕ) (n a b : ℕ) : Val := match code with
  | 1 => .table .F n fun j => KL.coinOf p128 (s j)
  | 2 => .table .F n fun j => (a * KL.coinOf p128 (s j) ^ 2 : Z)
  | 3 => .table .E n fun j => binary (s j)
  | 4 => digits false s (32 * n)
  | 5 => digits true s (128 * (n / 3))
  | 6 => .numbers ((List.range n).map (s · % a))
  | 7 => .numbers ((List.range n).map (KL.cellPlace a b s))
  | 8 => .table .F n fun j => (KL.lateCoin (s j) : Z)
  | 9 => .table .F 1 fun _ => (KL.primeFrom s (n / 209) 0 : Z)
  | 10 => .table .G n fun j => KL.Gf.ofNat (KL.coinG (s j))
  | 11 => .table .G n fun j => KL.Gf.ofNat (KL.expoOf (s j))
  | _ => .none

/-- n elements of a message, or a seed's first n coins and k late coins. -/
noncomputable def piece (b : FlashProve.Compiler.Bytes) (x n k : ℕ) : List Z :=
  if x % 2 = 0 then (List.range n).map fun j => (View.entry b 16 j : Z)
  else (List.range n).map (fun j => KL.coinOf p128 (num (b.take 32) j)) ++ (List.range k).map fun j => (KL.lateCoin (num (b.take 32) j) : Z)
/-- The same for all that Step.turns gave. -/
noncomputable def heard (b : FlashProve.Compiler.Bytes) : List ℕ → List Z
  | x :: n :: k :: l => piece b x n k ++ heard (b.drop (Step.size x)) l
  | _ => []

/-- Code 0 inverts entry w j of each argument j. The others but 12 take a seed, and as words the first string, the number of strings, a and b. -/
noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val :=
  if code = 0 then .table .F w.length fun j => (((x.getD j .none).f (w.getD j 0))⁻¹ : Z)
  else if code = 12 then .prime (heard (x.getD 0 .none).bytes w)
  else made code (fun j => num (x.getD 0 .none).bytes (w.getD 0 0 + j)) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)
end FV.Op.Coin
