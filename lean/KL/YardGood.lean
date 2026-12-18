-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardGood.lean: what hiding asks of words with tails, and of sites that join on the way. After KL/Kits and KL/Keys. Definitions. -/
import KL.Yard
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
variable {V Report Tail : Type}
namespace Lode
variable (A : Lode Tail) (trees leaves : ℕ)
abbrev held (link : Bool) (x : A.Root) (t : Tail) (d : A.Drawn) (z : SetupCoins) : Held ℕ := (A.prover link x t d).held [] z
def seen (link : Bool) (x : A.Root) (t : Tail) (τ : Tosses) (place : ℕ) : Bytes := if place ∈ (A.asked link τ).flatten then A.word x t place else []
/-- Labels of batches, of the compiler, and of the word that holds nothing. -/
def taken : List String := "batch" :: "void" :: "void2" :: innerLabels
/-- As Covers, toward the word z. -/
def CoversBy (x z : A.Root) (firsts links : ℕ) : Prop := Covers { A with blank := z } x firsts links
/-- **One side of Kits.Life.Good**, for first proofs and for links. -/
structure Good (room : ℕ) (abort : ℝ≥0∞) (once : ProverSizes) (moves : ℕ) where
  store : ∀ link, (A.store link).Good trees leaves room abort once
  same : ∀ link x t d z, KL.markHeld ((A.committer link x (A.put t d)).held [] z) = KL.markHeld (A.held link x t d z)
  kept : ∀ t d, d ∈ (lawOf A.draw).support → A.put t d ∈ (lawOf A.draw).support
  /-- All copies have one name, shape and length of index. -/
  copied : ∀ link, ((A.whole link).copy = (A.part false).copy ∧ (A.part link).copy = (A.part false).copy ∧ (A.whole link).indexLength = (A.part false).indexLength ∧ (A.part link).indexLength = (A.part false).indexLength) ∧
    ∀ x d, (A.committer link x d).copy [] 1 = fun place => ([], A.copy x d place)
  fits : ∀ link x t d z second, (A.tries link x t d z second).2.Always fun r => A.Fit x d (r.1.1, r.1.2 1) ∧ r.1.1.length = (A.part link).indexLength ∧ (r.1.2 1).length = (A.part link).valuesLength
  plain : ∀ link, let P := A.part link; Plain P ∧ P.sealTree = 0 ∧ P.anchor.1 ≠ P.sealName ∧ ∀ shape ∈ [P.anchor.2, P.copy.2], Off shape ∧ ¬shape.InFours ∧ ∀ leaves, Few (shape.build leaves) once.start Any
  /-- First proofs and links read one master. -/
  anchor : let P := A.part true; let P' := A.part false; P.anchor.2 = P'.anchor.2 ∧ P.sampleLabel = P'.sampleLabel ∧ P.sampleFrame = P'.sampleFrame ∧ P.answerLength = P'.answerLength
  labels : ∀ link, let P := A.part link; (Ride.Fit P.label ∧ Ride.Fit P.sampleLabel) ∧ (P.label ∉ taken ∧ P.sampleLabel ∉ taken) ∧ P.label ≠ P.sampleLabel
  neat : ∀ link x t d, ∃ shapes, FitTable shapes trees leaves ∧ ∀ z, let P := A.part link; let a := A.tries link x t d z
    Neat (a false).2 none [P.anchor, (P.sealName, P.sealShape)] shapes moves once.start ∧ ∀ second, (a second).1.length = 2 ∧ Aside (a second).2 ∧ ∀ t trees file, Few ((a second).2.run t trees file) once.start Any
  long : ∀ link x t d z, let y := A.held link x t d z; Salted y.anchor ∧ Salted y.sealed ∧ Salted (y.copy 1)
  inner : ∀ link τ, ∀ place ∈ (A.asked link τ).flatten, place < (A.part link).anchor.2.leaves
  opened : ∀ link x t d z, let play := (A.held link x t d z).play z.tosses; (∀ position, play.part position = none) ∧ (play.result.2 → play.result.1.1.length = (A.part link).indexLength ∧ toil play.moves ≤ once.start ∧
    ∀ move ∈ play.moves, match move with
    | .answer names places _ _ => (A.part link).anchor.1 ∈ names → places ∈ A.asked link z.tosses
    | .work bits => bits ≤ 32
    | _ => True)
  law : Bool → SetupCoins → (ℕ → Bytes) → Bytes → PMF (Offline ℕ)
  /-- **Whatever the tail is**, the proof, with the copy at few places, has a law that knows the master at the places asked and its answer. -/
  beside : ∀ link x t z (places : Finset ℕ), places.card ≤ room → Dominated (lawOf A.draw) (fun d => ((A.held link x t d z).play z.tosses).result.2) (fun d => ((A.held link x t d z).offline z.tosses).at (Rider.only places))
    ((law link z (A.seen link x t z.tosses) (A.answer x t (digestBytes z.point))).map (·.at (Rider.only places)))
  drops : ∀ [Fintype Tail] [Nonempty Tail] link x (z : Digest), ∑' t, PMF.uniformOfFintype Tail t * ∑' d, lawOf A.draw d * (A.tries link x t d (digestBytes z) false).2.dropped ≤ abort
end Lode
/-- **What hiding asks of a yard** at the secrets x. -/
structure Yard.Good (Y : Yard V Report Tail) (x : Y.Secrets) (bounds : HidingBounds) (sizes once : ProverSizes) (moves asks : ℕ) where
  model : Y.model.Good Y.trees Y.leaves (bounds.opens * bounds.serves) bounds.abort once moves
  guard : ∀ g, (Y.guard g).Good Y.trees Y.leaves (bounds.opens * bounds.serves) bounds.abort once moves
  names : Y.second ≠ (Y.model.part false).copy.1 ∧ ∀ g, ((Y.guard g).part false).copy.1 = Y.second
  desk : ∀ i, (Y.desk i).Good Y.verdictOf ((Y.keys i).copies 0) ((Y.keys i).Runs (Y.at' x i) 0) bounds.opens bounds.abort bounds.guess sizes Y.trees Y.leaves asks
  formed : ∀ i, (Y.desk i).Formed ((Y.keys i).copies 0) asks
  /-- Batches don't read the tails. -/
  blind : ∀ i m y d t, (Y.desk i).attempts m y (Y.model.put t d.1, d.2) = (Y.desk i).attempts m y d ∧ (Y.desk i).attempts m y (d.1, (Y.guard _).put t d.2) = (Y.desk i).attempts m y d
  pieces : ∀ i, (Y.pieces i).length ≤ once.start
  some : Nonempty Y.Site ∧ ∀ i, Nonempty (Y.desk i).Mode
  serves : ∀ i, (Y.budget i).batches ≤ bounds.serves
  room : ∀ side, 0 < Y.firsts side
  covers : Y.model.Covers x.1 (Y.firsts none) (Y.links none) ∧ ∀ g, (Y.guard g).Covers (x.2 g) (Y.firsts (.some g)) (Y.links (.some g))
end FlashProve.Compiler
