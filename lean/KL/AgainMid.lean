-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainMid.lean: all tries at coins that are fixed ahead, under seals of nothing. After KL/KitsMid. -/
import KL.Again
import KL.Sealed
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
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} (D : Plan K)
namespace Plan
abbrev Own : Type := ∀ e, Fin (D.tries e + 1) → (K.life e).T.Randomness × Salts
def own : RA D.Own := each fun e => each fun _ => (K.life e).honest.sample
abbrev count : ℕ := Fintype.card D.Tie
def spot : Fin D.count ≃ D.Tie := (Fintype.equivFin _).symm
/-- Strings, heads and moves. -/
abbrev Told : Type := (Fin K.n → List Bytes) × (D.Tie → Bytes × List Step)
variable {D}
def tried (r : D.Own) (p : D.Tie) := D.join (r p.1.1 0) (r p.1.1 p.1.2)
abbrev under (p : D.Tie) := K.of p.1.1 p.2
end Plan
open Plan
variable {D} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits)
def rest (r : D.Own) (S : Fin K.n → List Bytes) (y : D.Tie → Release ℕ) (es : Entries) : RA (ServiceView (K.face.also X)) :=
  let kept e i : Life.Kept := (S e, y (⟨e, i⟩, false), y (⟨e, i⟩, true)); let files := f fun e i => (kept e i.succ).files
  (Kits.rest φ (Sealed.given run files) (fun e => (r e 0, kept e 0)) es).bind fun v => .done (Sealed.beside files v)
variable (x : K.Secrets) (tails : Fin K.k → List Bytes → Tail) (z : Fin K.k → Digest) (τ : D.Tie → Tosses) (more : D.Told → RA (Option ((D.Tie → Bytes) × Entries)))
def after (r : D.Own) (sealed : Fin K.k → Bytes) : RA (Option (ServiceView (K.face.also X))) := (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S =>
  (each fun v => let p := D.spot v; ((K.life p.1.1).thin p.2 (x _) (tails (under p) (S p.1.1)) (tried r p) (S p.1.1) (z (under p)) (τ p) (sealed (under p))).asExperimentStep).bind fun y =>
  if all : ∀ p, (y (D.spot.symm p)).isSome then (more (S, fun p => ((y _).get (all p)).1)).bind fun w => w.elim (.done none) fun w =>
    (rest φ f run r S (fun p => ((y _).get (all p)).2 (w.1 p)) w.2).bind fun v => .done (some v)
  else .done none
def middle : RA (Option (ServiceView (K.face.also X))) := D.own.bind fun r =>
  (each fun _ => (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => ((nothing a).bind fun y => hash (Kits.sealInput b y)).asExperimentStep).bind (after φ f run x tails z τ more r)
/-- The chance that some try on this copy is dropped at these coins. -/
def lost (e : Fin K.n) : ℝ≥0∞ := let A := K.life e; mean A.pieces fun s => eventProbability (lawOf (each fun _ : Fin (D.tries e + 1) => A.bare.sample))
  {o | ¬ ∀ i c, (A.result c (x e) (tails (K.of e c) s) s (z (K.of e c)) (τ (⟨e, i⟩, c)) (D.graft e (o 0) (o i))).2}
end FlashProve.Compiler.Again
