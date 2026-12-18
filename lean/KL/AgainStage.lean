-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainStage.lean: points, seals and all tries in turn. After KL/KitsStage. -/
import KL.AgainMid
import KL.AgainLay
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Twice
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
open HashCore.Hide.Twin2.Addr (labLaw)
local notation "Bytes" => Compiler.Bytes
open Again (Plan)
open Again.Plan (tried under)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits)
abbrev side (p : D.Tie) := K.at' (p.1.1, p.2)
abbrev lead (p : D.Tie) : D.Tie := (⟨p.1.1, 0⟩, p.2)
variable (D) in
def leads (v : Fin D.count) := D.spot.symm (lead (D.spot v))
abbrev tosses (L : Key D.count → Digest) (p : D.Tie) : Tosses := coins L (D.spot.symm p)
section
variable (once : ℕ) (x : K.Secrets) (u : Fin K.k → List Bytes → Tail) (S : Fin K.n → List Bytes) (L : Key K.k → Digest) (L' : Key D.count → Digest) (trees : Fin K.k → Tree) (b : Fin K.k → Bytes) (z : Fin K.k → Digest)
def begins (told : D.Told) (p : D.Tie) : BitString := chainInput zeros (side p).label ((side p).configuration ++ (told.2 p).1)
def Sound (told : D.Told) : Prop := (fun j => (sampling trees j).first).Injective ∧ Apart lead (begins told) (told.2 · |>.2) ∧ (sealing x u told.1 trees b z).Injective ∧ ∀ p, price (told.2 p).2 ≤ once
def piece (told : D.Told) (v : Fin D.count) := let p := D.spot v; let j := under p
  laid (leads D) L' v (fun c => (bif c then sealTree (b j) (content x u told.1 trees (points L) j) [] else trees j).opening) (told.2 p).2
def packed (extra : Entries) (told : D.Told) (y : Fin D.count → Option (Bytes × Entries)) : Option ((D.Tie → Bytes) × Entries) := if ∀ v, (y v).isSome then
  some (fun p => ((y (D.spot.symm p)).getD default).1, sampled L trees ++ (flat (fun v => ((y v).getD default).2) ++ heads (leads D) L' fun v => begins told (D.spot v)) ++ extra) else none
def finish (extra : Entries) (told : D.Told) : RA (Option ((D.Tie → Bytes) × Entries)) :=
  if Sound once x u trees b (points L) told then (each fun v => (piece x u L L' trees b told v).asExperimentStep).bind fun y => .done (packed L L' trees extra told y) else .done none
def closing (told : D.Told) := (each fun _ => drawBytes 32).bind fun b => let trees := trees ∘ D.tree; let b := b ∘ D.tree
  finish once x u L L' trees b (flat fun j => [(sealing x u told.1 trees b (points L) j, digestIn (told.2 (⟨(K.maker j).1, 0⟩, (K.maker j).2)).1 2)]) told
def more (told : D.Told) := (each fun j => shownTree (K.first j).anchor.2 (D.lists (tosses L') j) (wordOf x u told.1 j)).bind fun trees => closing once x u L L' trees told
variable (h : Hash) (τ : D.Tie → Tosses) (r : D.Own) (ρ : Fin K.k → Bytes)
def result (p : D.Tie) := (K.life p.1.1).result p.2 (x _) (u (under p) (S p.1.1)) (S p.1.1) (z (under p)) (τ p) (tried r p).1
def attempt (p : D.Tie) := (K.life p.1.1).attempts p.2 (x _) (u (under p) (S p.1.1)) (tried r p) (S p.1.1) (z (under p)) false
def copied (p : D.Tie) : DA ((Tree × Bytes) × Commitment) := do pure (← (K.life p.1.1).copied p.2 (x _) (tried r p) (S p.1.1), ← (side p).commitment (ρ (under p)))
variable (d : D.Tie → (Tree × Bytes) × Commitment)
def head (p : D.Tie) : Bytes := (attempt x u S z r p).1 ++ ρ (under p) ++ (d p).1.2
def made (y : D.Tie → Bytes × (Bytes × (ℕ → Bytes))) (p : D.Tie) : Release ℕ := released (side p) (d p).2 (d p).1.1 (head x u S z r ρ d p) (y p).2 (y p).1
def moved (p : D.Tie) := steps (τ p) (side p).anchor.1 (side p).sealName (attempt x u S z r p).2 0 []
def told : D.Told := (S, fun p => (head x u S z r ρ d p, (moved x u S z τ r p).evaluate h))
def proving (p : D.Tie) : Job ((Bytes × (ℕ → Bytes)) × Bool) := let j := under p; let P := side p
  ⟨P.label, P.configuration ++ head x u S z r ρ d p, (attempt x u S z r p).2, (P.anchor.1, trees j), (P.sealName, sealTree (b j) (content x u S trees z j) (ρ j))⟩
theorem after_run (more) : let S := K.strings h; let d p := (copied x S r ρ p).evaluate h
    (Again.after φ f run x u z τ more r ρ).run h = if ∀ p, (result x u S z τ r p).2 then ((more (told x u S z h τ r ρ d)).run h).bind fun w => w.elim (PMF.pure none) fun w =>
      ((Again.rest φ f run r S (made x u S z r ρ d fun p => (w.1 p, (result x u S z τ r p).1)) w.2).run h).map some else PMF.pure none := by
  intro S d
  let g p := if (result x u S z τ r p).2 then some ((told x u S z h τ r ρ d).2 p, released (side p) (d p).2 (d p).1.1 (head x u S z r ρ d p) (result x u S z τ r p).1) else none
  rw [Again.after, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_bind, each_sure, PMF.pure_bind]
  generalize y : (fun i => DeterministicOracleAlgorithm.evaluate h (Life.thin ..)) = w
  obtain rfl : w = fun v => g (D.spot v) := y.symm.trans (funext fun i => by simp only [g, Life.thin, d, told, head, copied, evaluate_bind, evaluate_pure]; rfl)
  split <;> rename_i all
  · replace all p : (result x u S z τ r p).2 = true := by simpa [g] using all p
    simp only [g, all, if_true, Option.get_some, implies_true, Ride.run_bind, Equiv.apply_symm_apply]
    exact congrArg _ (funext fun w => by cases w; exacts [rfl, Ride.run_map ..])
  · exact (if_neg fun k => all fun _ => by simp [g, k]).symm
theorem finish_run (extra told) : (finish once x u L L' trees b extra told).run h = PMF.pure (if Sound once x u trees b (points L) told then packed L L' trees extra told fun v => (piece x u L L' trees b told v).evaluate h else none) := by
  unfold finish; split; exacts [by rw [Ride.run_bind, each_sure, PMF.pure_bind]; rfl, rfl]
variable (D)
def draws : RA (D.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) := D.own.bind fun r =>
  (each fun j => drawList (K.first j).anchor.2.leaves 32).bind fun a => (each fun _ => drawBytes 32).bind fun b => .done (r, a, b)
abbrev Grown : Type := (D.Own × (Fin K.k → Bytes)) × (Fin K.n → List Bytes) × (Fin K.k → Tree)
def grown : RA (Grown D) := (draws D).bind fun ω => (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S => (each fun j => (build x u S ω.2.1 j).asExperimentStep).bind fun trees => .done ((ω.1, ω.2.2 ∘ D.tree), S, trees ∘ D.tree)
variable {D}
theorem grown_run : (grown D x u).run h = ((draws D).run h).map fun ω => ((ω.1, ω.2.2 ∘ D.tree), K.strings h, fun j => (build x u (K.strings h) ω.2.1 (D.tree j)).evaluate h) := by
  simp only [grown, Ride.run_bind, each_sure, PMF.pure_bind]; rfl
def closed (w : Grown D) : RA ((Fin K.k → Bytes) × (D.Tie → (Tree × Bytes) × Commitment)) := (each fun j => .query (sealing x u w.2.1 w.2.2 w.1.2 z j) .done).bind fun ρ =>
  (each fun v => (copied x w.2.1 w.1.1 (digestBytes ∘ ρ) (D.spot v)).asExperimentStep).bind fun d => .done (digestBytes ∘ ρ, d ∘ D.spot.symm)
theorem closed_run (w : Grown D) : let ρ := digestBytes ∘ h ∘ sealing x u w.2.1 w.2.2 w.1.2 z; (closed x u z w).run h = PMF.pure (ρ, fun p => (copied x w.2.1 w.1.1 ρ p).evaluate h) := by
  simp only [closed, Ride.run_bind, asked_run, each_sure, PMF.pure_bind, Function.comp_def, Equiv.apply_symm_apply]; rfl
def ending (w : Grown D) (es : Entries) (fine : Prop) (y : Fin D.count → Bytes × (Bytes × (ℕ → Bytes)) × Bool) : RA (Option (ServiceView (K.face.also X))) :=
  if fine ∧ ∀ v, (y v).2.2 then (Again.rest φ f run w.1.1 w.2.1 (made x u w.2.1 z w.1.1 ρ d fun p => let a := y (D.spot.symm p); (a.1, a.2.1)) es).bind fun v => .done (some v) else .done none
def later (w : Grown D) (es : Entries) (fine : Prop) := (closed x u z w).bind fun a =>
  (each fun v => (proving x u w.2.1 w.2.2 w.1.2 z w.1.1 a.1 a.2 (D.spot v)).made.asExperimentStep).bind (ending φ f run x u z a.1 a.2 w es fine)
end
end FlashProve.Compiler.Kits.Twice
