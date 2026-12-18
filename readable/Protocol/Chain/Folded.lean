-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Folded trees: short commitments to a round's table, which one binary root later repeats (spec/LONG.md, sections 1 and 5). -/
import Protocol.Chain.Blocks
import KL.FoldCode
namespace Readable.Chain
open KL List

/-- A message is a polynomial over GF(2 ^ 64): 352 random words, a pad of 32, and then two words for each element, card by card.
Leaf a has its values at x ^ j v_a, j < 16. Answers at seven points of E leave out the first 352 words. -/
structure Tree where
  (word : Codeword) (points answers : LeafE)
/-- Trees for tables of so many elements on each card. t leaves are opened. -/
structure Trees extends FoldCode where
  (size t : ℕ) (made : List Tree := [])
/-- The author picks the code, with the degree and multiplicity that bound its list (Guruswami and Rudra 2008, section 4). -/
def Trees.new (size : ℕ) : P Trees := do
  let [bits, t, D, r] ← choice "folded" | throw "folded code"
  let code : FoldCode := ⟨2 ^ bits, 384 + 2 * (← cards) * size, D / (12 * r) + 1, D, r, 352⟩
  require (bits ≤ 29 ∧ 16 * (t + 2) ≤ 352 ∧ 16 ∣ code.len ∧ code.ok ∧ code.list ^ 2 * code.len ^ 7 ≤ 2 ^ (127 * 7 - 200))
    "folded code"
  pure { code with size, t }
def xPower (j : Ix) : ExE := (LeafE.mk 5).power j
def powerAt (x : LeafE) (e p q : Ix) : ExE := Ex.factor (.power x.id) [e, p, q]
namespace Trees
variable (x : Trees)
/-- Commits the next table, without salts, and hears the answers. -/
def commit : P Trees := do
  hint "tree" x.size
  let word ← Readable.commit "folded tree" x.n 16 ⟨x.len / 16, 24, 22, 1, (0, 0)⟩ (narrow := true)
  toss 0
  let points ← drawE "outside points" 7 (1 / 2 ^ 200)
  pure { x with made := x.made ++ [⟨word, points.asElements, ← sendE "answers" 7 (.answers word points)⟩] }
/-- For each 32 trees, the pieces that repeat the three parts of their messages. Pair s of a column is tree s's. -/
def pieces : P (List (List Table)) := do
  let c ← cards; require (32 ∣ x.made.length ∧ c ∣ 16) "groups of trees"
  (range (x.made.length / 32)).mapM fun _ => [176 / c, 16 / c, x.size].mapM (piece "piece" <| 32 * ·)
/-- All trees open at the same positions, in distinct cells. Returns the points and each tree's values. -/
def «open» : P (LeafE × List LeafE) := do
  let M ← drawPositions (← rawStrings x.t (errSpots x.n (x.n - x.agree) x.t)) x.n x.t (some (2 ^ Nat.log2 (x.n / x.t)))
  let points ← defineE "points" <| arrE q < x.t, j < 16;
    sumE a < x.n; M.asParities [q, a] * xPower j * basisAt 1 (↑(2 ^ 31 : ℕ) + a)
  pure (points, ← x.made.mapM fun y => return (← query y.word M).asWords)
/-- Word h of pair s in column i weighs w(s, v) v ^ (first + 2 (A card + i) + h), added over m x n points v.
Under eq the powers split by the digits of i. -/
def weighPowers (t : Hashed) (first : ℕ) (terms : List (LeafE × ℕ × ℕ × (Ix → Ix → Ix → ExE))) : B Unit := do
 let c ← cards
 weighBlocks t fun b factor r => do
  let onWord ← eqE (r.take 6); let low ← eqE ((r.drop 6).take b.size)
  let values ← terms.mapM fun (points, m, n, w) => do
    let v := powerAt points
    let parts ← mapM (defineE "powers under eq") [
      arrE p < m, q < n; sumE card < c, k < b.many; factor card 0 0 k * v (first + 2 * (t.A * card + b.a + 2 ^ b.size * k)) p q,
      arrE p < m, q < n; sumE i < 2 ^ b.size; low [i] * v (2 * i) p q,
      arrE p < m, q < n; sumE s < 32, h < 2; onWord [2 * s + h] * w s p q * v h p q]
    pure (sumE p < m, q < n; productE (parts.map (· [p, q])))
  pure ((← defineE "value of powers" (arrE ; totalE values)) [])
/-- Batches in that the repeated messages have the opened values and the answers. Returns the public term. -/
def weigh (pieces : List (List Table)) (points : LeafE) (values : List LeafE) : B ExE := do
  let onLeaf ← laterCoinsE "coins of folds" (16 * x.t); let onPoint ← laterCoinsE "coins of folds" 7
  totalE <$> pieces.zipIdx.mapM fun (pieces, group) => do
    let alpha ← laterCoinsE "coins of folds" 32
    let stacked (name : String) (shape : List ℕ) (all : List LeafE) := defineE name ⟨32 :: shape, fun is =>
      totalE (((all.drop (32 * group)).take 32).mapIdx fun k a => sameE is.head! k * a is.tail)⟩
    let z ← stacked "outside points" [7] (x.made.map (·.points))
    let values ← stacked "said" [x.t, 16] values; let answers ← stacked "said" [7] (x.made.map (·.answers))
    for (t, first) in pieces.zip [0, 352, 384] do
      weighPowers t.asHashed first <| (points, x.t, 16, fun s q j => -(alpha s * onLeaf (16 * q + j))) ::
        if first = 0 then [] else [(z, 32, 7, fun s tree p => -(sameE s tree * alpha s * onPoint p))]
    pure (sumE s < 32; alpha s *
      ((sumE q < x.t, j < 16; onLeaf (16 * q + j) * values [s, q, j]) + sumE p < 7; onPoint p * answers [s, p]))
end Trees
/-- The pieces are held to the trees. -/
def testTrees (all : List (Trees × List (List Table))) : B Unit := do
  work 28
  let opened ← all.mapM (·.1.open)
  toss (← parameters).work
  discard (absorbE (totalE (← (all.zip opened).mapM fun ((x, own), points, values) => x.weigh own points values)))
/-- **Step 5**, up to the sums: one root repeats all messages. Element i of a card lies in column i of a last piece. -/
def repeatTrees (all : List Trees) : B (List (List (List Table))) := do
  let pieces ← all.mapM (m := P) (·.pieces)
  hint "pieces" (all.zip pieces); hashTables pieces.flatten.flatten; testTrees (all.zip pieces); pure pieces
end Readable.Chain
