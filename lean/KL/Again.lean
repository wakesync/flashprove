-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Again.lean: further seals of one tree, and further tries on one copy: what is shown and what is asked. -/
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Again
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail]
/-- The salts of masters and copies from the first table, those of proofs from the second. -/
def grafted (a b : Salts) : Salts := fun i => if i.1 % 4 < 2 then a i else b i
/-- **What m further tries on one copy ask.** A graft keeps the copies of the first draw. -/
structure Retry (A : Life Report Tail) (graft : A.T.Randomness → A.T.Randomness → A.T.Randomness) (bounds : HidingBounds) (m : ℕ) where
  few : Countable A.T.Randomness
  keeps : ∀ a, graft a a = a ∧ ∀ b c x, A.copy c x (graft a b) = A.copy c x a
  even : ((lawOf A.bare.sample).bind fun a => (lawOf A.bare.sample).map (graft a)) = lawOf A.bare.sample
  /-- All tries begin alike, and part at the root of a salted tree. -/
  first : m ≠ 0 → ∀ c, ∃ options, ∀ x t o s z, (A.tries c x t o s (digestBytes z.point) false).1 = options ∧ let play := (A.held c x t o s z).play z.tosses
    play.result.2 → ∃ names places found name shape rest, play.moves = .answer names places false found :: .oracle name shape :: rest ∧ (shape.rule.saltLength ≠ 0 ∧ 0 < shape.leaves) ∧ ¬shape.InFours
  law : List Bytes → (Fin (m + 1) → Bool → SetupCoins) → (Fin (m + 1) → Bool → ℕ → Bytes) → (Fin (m + 1) → Bool → Bytes) → PMF (Fin (m + 1) → Bool → Offline ℕ)
  /-- Life.Good.beside, for all tries at once. -/
  beside : ∀ x (t : Bool → Tail) s (z : Fin (m + 1) → Bool → SetupCoins) (places : Bool → Finset ℕ), A.bare.Starts x s → (∀ c, (places c).card ≤ bounds.opens * bounds.serves) →
    let cut (f : Fin (m + 1) → Bool → Offline ℕ) i c := (f i c).at (Rider.only (places c)); let held (o : Fin (m + 1) → A.T.Randomness) i c := A.held c x (t c) (graft (o 0) (o i)) s (z i c)
    Dominated (lawOf (each fun _ => A.bare.sample)) (fun o => ∀ i c, ((held o i c).play (z i c).tosses).result.2) (fun o => cut fun i c => (held o i c).offline (z i c).tosses)
      ((law s z (fun i c => A.seen c x (t c) s (z i c).tosses) fun i c => A.answer c x (t c) s (digestBytes (z i c).point)).map cut)
/-- A master of K is a seal, on the tree of another; a copy is tried again so often. -/
structure Plan (K : Kits Report Tail) where
  tree : Fin K.k → Fin K.k
  tries : Fin K.n → ℕ
  graft : ∀ e, (K.life e).T.Randomness → (K.life e).T.Randomness → (K.life e).T.Randomness
namespace Plan
variable {K : Kits Report Tail} (D : Plan K)
/-- Tail and salts are those of the tree. -/
abbrev kits : Kits Report Tail := { K with of e c := D.tree (K.of e c) }
def join {e} (a b : (K.life e).T.Randomness × Salts) : (K.life e).T.Randomness × Salts := (D.graft e a.1 b.1, grafted a.2 b.2)
abbrev Files : Type := ∀ e, Fin (D.tries e) → List ProofFiles
/-- **The further tries**, on the same masters and copies with new draws. -/
def further (x : K.Secrets) (w : Joint.Begun D.kits) : RA D.Files := each fun e => each fun _ => (K.life e).honest.sample.bind fun r =>
  ((K.life e).made (x e) (w.1 ∘ D.kits.of e) (D.join (w.2 e).1 r)).asExperimentStep.bind fun y => .done y.files
/-- All ties; number 0 serves. -/
abbrev Tie : Type := (Σ e, Fin (D.tries e + 1)) × Bool
def ties : ℕ := ∑ e, (D.tries e + 1)
/-- All lists at which a tree is opened. -/
def lists (τ : D.Tie → Tosses) (j : Fin K.k) : List (List ℕ) := Finset.univ.toList.flatMap fun p : D.Tie => if D.tree (K.of p.1.1 p.2) = j then (K.life p.1.1).asked p.2 (τ p) else []
/-- Seals on one tree hold one word. -/
def Tied (x : K.Secrets) : Prop := K.Tied x ∧ ∀ j t (g : Bytes → Bytes), let u := K.maker j; let v := K.maker (D.tree j); let A := K.life u.1; let B := K.life v.1
  A.word u.2 (x u.1) t (A.pieces.map g) = B.word v.2 (x v.1) t (B.pieces.map g)
/-- The tails cover all that is opened, and the answers under all seals. -/
def Matched (x : K.Secrets) : Prop := ∀ τ (z : Fin K.k → Digest), ∃ π : Fin K.k → List Bytes → Equiv.Perm Tail, ∀ e c, let j := D.tree (K.of e c); let A := K.life e; let point := digestBytes (z (K.of e c))
  (∀ g : Bytes → Bytes, π j (A.pieces.map g) = π j ((K.life (K.maker j).1).pieces.map g)) ∧ ∀ s t, (∀ place ∈ (D.lists τ j).flatten, A.word c (x e) t s place = A.word c A.bare.blank (π j s t) s place) ∧
    A.answer c (x e) t s point = A.answer c A.bare.blank (π j s t) s point
structure Good (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks : ℕ) where
  kits : K.Good bounds sizes moves once asks
  retry : ∀ e, Retry (K.life e) (D.graft e) (bounds e) (D.tries e)
  trees : ∀ j, D.tree (D.tree j) = D.tree j ∧ (K.first j).anchor.2 = (K.first (D.tree j)).anchor.2
  frames : ∀ i j, D.tree i = D.tree j → (K.first i).sampleFrame = (K.first j).sampleFrame → i = j
  tied : D.Tied K.blank
end Plan
end FlashProve.Compiler.Again
/-- The tails of master and copy from the first tape, all else from the second. -/
def KL.graft {p slots size : ℕ} (a b : KL.Tape p slots size) : KL.Tape p slots size := fun s => if s.1 < 2 then a s else b s
/-- **Room for m further tries**: the proof begins with a tree of its own and opens no column of the copy, whose pad covers the answers of all tries. -/
def KL.Programs.Tries (S : KL.Programs) (view : KL.View) (m : ℕ) : Prop := let moves := (S.offline false).moves
  (∃ id n rows, moves.find? (!·.silent) = some (.commit id n rows) ∧ 0 < n) ∧ KL.asked moves KL.copy = 0 ∧ 0 < S.code.skip ∧
    (m + 1) * (view.weight KL.copy * (view.answers.filter (·.2.1 = KL.copy)).length) + S.code.skip ≤ S.tail
