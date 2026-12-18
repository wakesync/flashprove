-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Joint.lean: roots and bonds after any start; copies on common masters with more files at the start. -/
import KL.KitsFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report Tail X : Type} {I : Interface}
abbrev also (c : Star.Layer I) (X : Type) : Star.Layer (I.also X) := ⟨c.State, c.laid, c.batch, c.part⟩
/-- The same steps, under answers for the adversary alone. -/
abbrev laid (c : Star.Layer I) (X : Type) : Star.Layer (I.also X) := also (topped c) X

/-! ## Roots and bonds after any start -/
section
variable (S : Star Report)
abbrev Draws : Type := ∀ i, (S.node i).T.Randomness
/-- Star.files, from the sides on. -/
def filesFrom (z : S.Secrets) (r : Draws S) (sides : S.Sides) : RA S.Files := (each fun j => (S.stock j).make (z.y j)).bind fun roots =>
  (each fun e => let B := S.bond e; let a := sides (S.nodeOf e); let b := roots (S.stockOf e)
    B.own.bind fun o => (B.make (z.data e (r _) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
theorem files_eq (z r) : S.files z r = (each fun i => ((S.node i).sides (z.x i) (r i)).asExperimentStep).bind (filesFrom S z r) := rfl
abbrev Pre (c : Star.Layer I) : Type := (Commitment × I.Published × c.State) × Draws S × S.Sides
variable {S} {c : Star.Layer I} (pre : RA (Pre S c))
def served (z : S.Secrets) : World RA (I.also S.Files) := (also c _).world (pre.bind fun w => (filesFrom S z w.2.1 w.2.2).bind fun f => .done (w.1.1, (w.1.2.1, f), w.1.2.2))
def last (M : ℕ) (L : S.Key → Digest) : World RA (I.also S.Files) := (laid c _).world (pre.bind fun w => (S.more M L (cut L w.2.2)).bind fun y => .done (w.1.1, (w.1.2.1, y.1), y.2, w.1.2.2))
variable (S) in
/-- Star.Good without the services; first holds of all inputs that begin their transcripts. -/
structure Good (first : BitString → Prop) (room : Fin S.m → ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (moves asks : ℕ) where
  stock : ∀ j, (S.stock j).Good (room j) abort once
  bond : ∀ e, (S.bond e).Good guess moves asks
  shapes : ∀ e c, ((S.bond e).copy c).2 = (S.bond e).order (S.stock (S.stockOf e)).part.copy.2 (S.node (S.nodeOf e)).shape c
  few : ∀ τ j, (S.atStock τ j).flatten.toFinset.card ≤ room j
  apart : ∀ e y, (S.bond e).Begins y → ¬ first y ∧ ∀ j, ¬ Begins (S.stock j).part y
  form : ∀ y, first y → ∃ label d, y = chainInput zeros label d
/-- Start and steps ask few inputs, none of a bond, and lay seals only. -/
structure Tame (first : BitString → Prop) (start turn : ℕ) : Prop where
  few : pre.QueryBound start ∧ ∀ σ, (∀ b, (c.batch σ b).QueryBound turn) ∧ ∀ i a, (c.part σ i a).QueryBound 0
  avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ y, first y → ok y) → Avoids h ok pre ∧ ∀ σ b, Avoids h ok (c.batch σ b)
  begun : ∀ h, ∀ w ∈ (pre.run h).support, (∀ y, c.laid w.1.2.2 y = none) ∧ ∀ i g, ((w.2.2 i).2 g).statement.length = 96
  seals : let Sealed σ := ∀ y, c.laid σ y ≠ none → Seal y
    ∀ h σ, Sealed σ → (∀ b, ∀ y ∈ ((c.batch σ b).run h).support, Sealed y.2) ∧ ∀ i a, ∀ y ∈ ((c.part σ i a).run h).support, Sealed y.2
/-- As Star.Ready. -/
def Ready (z : S.Secrets) (abort : ℝ≥0∞) : Prop := ∀ e h, ∀ w ∈ (pre.run h).support, ∀ b ∈ (((S.stock (S.stockOf e)).make (z.y _)).run h).support,
    let B := S.bond e; let a := w.2.2 (S.nodeOf e); let side := B.order b.2.2 a.2; let D := z.data e (w.2.1 _) b.1
    (∀ τ, B.Fits τ a.1 side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t a.1 (side false).data (side true).data false).2.dropped ≤ abort
variable (S) in
/-- As Star.bondError. -/
def bondError (M : ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (asks start turn b q : ℕ) : ℝ≥0∞ :=
  let Q := start + S.m * (once.start + 2) + (S.k * (asks + (M * 2 ^ 41 + 6)) + (q + b * turn)) + (M * 2 ^ 41 + 5); let N := S.k * (2 * M + 1); let C := start + S.m * (once.start + 2) + S.k * 5
  S.m * rootError abort once Q + S.k * swapError guess M asks Q + (S.k * (2 * abort) + 1 / 2 ^ 250) + (N * (2 * Q + N) + S.k * S.k + C * C : ℕ) * (1 / 2 ^ 256)
end

/-! ## Copies on common masters -/
variable [Fintype Tail] [Nonempty Tail]
/-- The string and both copies. -/
def sides (l : ℕ × ℕ) (y : Life.Kept) : DA Seen := do
  let one n (a : Release ℕ) := sideOf { a with statement k := statementOf n a.commitment a.weightsFile (a.namesFile k) }
  let a ← one l.1 y.2.1
  let b ← one l.2 y.2.2
  pure (y.1, fun second => bif second then b else a)
section
variable {K : Kits Report Tail}
abbrev Begun (K : Kits Report Tail) : Type := (Fin K.k → Master Tail) × ∀ e, (K.life e).Begun
def begun (x : K.Secrets) : RA (Begun K) := K.masters.bind fun μ => (each fun e => (K.life e).begin (x e) (μ ∘ K.of e)).bind fun y => .done (μ, y)
def shown (w : Begun K) : K.face.Published := fun e => ((w.2 e).2.2.1.commitment, (w.2 e).2.files)
variable {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (x : K.Secrets)
/-- More files, from all that was drawn. -/
def extended (more : Begun K → RA X) : World RA (K.face.also X) := (also c X).world ((begun x).bind fun w => (more w).bind fun f => .done (default, (shown w, f), φ w.2))
/-- More files and answers, from openings at given lists. -/
def above (shows : Fin K.n → ℕ) (lists : Fin K.n → Bool → List (List ℕ)) (more : (Fin K.n → Seen) → RA (X × Entries)) : World RA (K.face.also X) := (laid c X).world ((begun x).bind fun w =>
  (each fun e => (sides (K.life e).lengths (w.2 e).2).asExperimentStep).bind fun s => (more fun e => if shows e = 0 then default else ((s e).1, fun g => ((s e).2 g).cut (lists e g))).bind fun y => .done (default, (shown w, y.1), y.2, φ w.2))
/-- Kits.program with more files. -/
def copies (more : Begun K → RA X) : Program (K.face.also X) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  { K.program with start := (begun K.blank).bind fun w => (more w).bind fun f => .done (default, (shown w, f), (feigned K.blank w.2).1) }
end
variable (S : Sites Report Tail) (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness)
/-- The draws of each service's start. -/
def draws (w : Begun S.toKits) (i : Fin S.m) : (S.node i).T.Randomness := S.write i w.1 ((S.find i 0).2 ▸ first _ (w.2 (S.find i 0)).1)
/-- Sites.turns, with more files. -/
def turns (X : Type) : Wrap (S.face.also X) (Σ i, Option (S.node i).T.Mode) ((Fin S.m → Commitment × List ProofFiles) × X) :=
  { S.turns with start := fun _ p _ => .done ((fun i => p.1 (S.find i 0), p.2), p.1, fun _ => [], []) }
variable (more : (∀ i, (S.node i).T.Randomness) → RA X)
def service (x : ∀ i, (S.node i).Secrets) : Service ((nodes S.node).also X) := (S.service x).also fun σ => more fun i => (σ.1 i).2.2.1
/-- Sites.program, which makes more files as the service does. -/
def program : Program ((nodes S.node).also X) (Option (List Bool × List ℕ)) (Option (List Report)) := before (turns S X) (copies (more ∘ draws S first))
end FlashProve.Compiler.Joint
