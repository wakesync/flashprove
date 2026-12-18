-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsStage.lean: points, seals and proofs in turn: from the service to the world at fixed coins. -/
import KL.KitsTame
import KL.KitsHop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {limits : Limits K.face.Mode} (run : Run K.face limits)
def spot {n} : Fin (n * 2) ≃ Fin n × Bool := finProdFinEquiv.symm.trans (.prodCongr (.refl _) finTwoEquiv)
variable (K) in
abbrev Own : Type := ∀ e, (K.life e).T.Randomness × Salts
variable (K) in
abbrev at' (p : Fin K.n × Bool) := (K.life p.1).part p.2
def price (l : List Star.Step) : ℕ := (l.map fun | .work bits => 2 ^ (bits + 9) | _ => 0).sum
def sealTree (salt content root : Bytes) : Tree := ⟨root, fun places => places.flatMap fun _ => salt.take 32 ++ content⟩
def cut (lists : List (List ℕ)) (tree : Tree) : Tree := ⟨tree.root, fun l => if l ∈ lists then tree.opening l else []⟩
abbrev points {k} (L : Key k → Digest) (j : Fin k) : Digest := L (j, .inr (0, 0))
abbrev tosses {n} (L : Key (n * 2) → Digest) (e : Fin n) (c : Bool) : Tosses := coins L (spot.symm (e, c))
section
variable (once : ℕ) (x : K.Secrets) (u : Fin K.k → List Bytes → Tail) (S : Fin K.n → List Bytes) (L : Key K.k → Digest) (L' : Key (K.n * 2) → Digest) (trees : Fin K.k → Tree) (b : Fin K.k → Bytes) (z : Fin K.k → Digest)
/-- The word of a master, and what its seal holds. -/
def wordOf (j : Fin K.k) : ℕ → Bytes := let m := K.maker j; (K.life m.1).word m.2 (x m.1) (u j (S m.1)) (S m.1)
def content (j : Fin K.k) : Bytes := let m := K.maker j; (trees j).root ++ digestBytes (z j) ++ (K.life m.1).answer m.2 (x m.1) (u j (S m.1)) (S m.1) (digestBytes (z j))
def sealing (j : Fin K.k) : BitString := bitsOfBytes (sealInput (b j) (content x u S trees z j))
def sampling (j : Fin K.k) : Job Digest := ⟨(K.first j).sampleLabel, (trees j).root ++ (K.first j).sampleFrame, .coins 1 fun v => .done (digestIn (v.headD []) 0), default, default⟩
def sampled : Entries := flat fun j => [(cellInput (digestBytes (L (j, .inl 0))) (.coin 0), points L j), ((sampling trees j).first, L (j, .inl 0))]
def begins (told : K.Told) (p : Fin K.n × Bool) : BitString := chainInput zeros (K.at' p).label ((K.at' p).configuration ++ ((told p.1).2 p.2).1)
def Sound (told : K.Told) : Prop := (fun j => (sampling trees j).first).Injective ∧ (begins told).Injective ∧ (sealing x u (told · |>.1) trees b z).Injective ∧ ∀ e c, price ((told e).2 c).2 ≤ once
def piece (told : K.Told) (v : Fin (K.n * 2)) := let p := spot v; let j := K.of p.1 p.2
  laid L' v (fun c => (bif c then sealTree (b j) (content x u (told · |>.1) trees (points L) j) [] else trees j).opening) (begins told p) ((told p.1).2 p.2).2
def packed (extra : Entries) (y : Fin (K.n * 2) → Option (Bytes × Entries)) : Option ((Fin K.n → Bool → Bytes) × Entries) :=
  if ∀ v, (y v).isSome then some (fun e c => ((y (spot.symm (e, c))).getD default).1, sampled L trees ++ flat (fun v => ((y v).getD default).2) ++ extra) else none
/-- The bytes of the proofs, and the answers for points, proofs and more. -/
def finish (extra : Entries) (told : K.Told) : RA (Option ((Fin K.n → Bool → Bytes) × Entries)) :=
  if Sound once x u trees b (points L) told then (each fun v => (piece x u L L' trees b told v).asExperimentStep).bind fun y => .done (packed L trees extra y) else .done none
def more (told : K.Told) := (each fun j => shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (wordOf x u (told · |>.1) j)).bind fun trees => (each fun _ => drawBytes 32).bind fun b =>
  finish once x u L L' trees b (flat fun j => [(sealing x u (told · |>.1) trees b (points L) j, digestIn ((told (K.maker j).1).2 (K.maker j).2).1 2)]) told
variable (h : Hash) (τ : Fin K.n → Bool → Tosses) (r : K.Own) (ρ : Fin K.k → Bytes)
variable (K) in
def strings (e : Fin K.n) : List Bytes := (drawString (K.life e).pieces).evaluate h
def result (p : Fin K.n × Bool) := let j := K.of p.1 p.2; (K.life p.1).result p.2 (x p.1) (u j (S p.1)) (S p.1) (z j) (τ p.1 p.2) (r p.1).1
def attempt (p : Fin K.n × Bool) := let j := K.of p.1 p.2; (K.life p.1).attempts p.2 (x p.1) (u j (S p.1)) (r p.1) (S p.1) (z j) false
def copied (p : Fin K.n × Bool) : DA ((Tree × Bytes) × Commitment) := do pure (← (K.life p.1).copied p.2 (x p.1) (r p.1) (S p.1), ← (K.at' p).commitment (ρ (K.of p.1 p.2)))
variable (d : Fin K.n × Bool → (Tree × Bytes) × Commitment)
def head (p : Fin K.n × Bool) : Bytes := (attempt x u S z r p).1 ++ ρ (K.of p.1 p.2) ++ (d p).1.2
def begun (y : Fin K.n × Bool → Bytes × (Bytes × (ℕ → Bytes))) (e : Fin K.n) : (K.life e).Begun := let one c := released (K.at' (e, c)) (d (e, c)).2 (d (e, c)).1.1 (head x u S z r ρ d (e, c)) (y (e, c)).2 (y (e, c)).1
  (r e, S e, one false, one true)
def moved (p : Fin K.n × Bool) := steps (τ p.1 p.2) (K.at' p).anchor.1 (K.at' p).sealName (attempt x u S z r p).2 0 []
def told : K.Told := fun e => (S e, fun c => (head x u S z r ρ d (e, c), (moved x u S z τ r (e, c)).evaluate h))
def proving (p : Fin K.n × Bool) : Job ((Bytes × (ℕ → Bytes)) × Bool) := let j := K.of p.1 p.2; let P := K.at' p
  ⟨P.label, P.configuration ++ head x u S z r ρ d p, (attempt x u S z r p).2, (P.anchor.1, trees j), (P.sealName, sealTree (b j) (content x u S trees z j) (ρ j))⟩
theorem after_run (more) : let S := K.strings h; let d p := (copied x S r ρ p).evaluate h
    (after φ run x u z τ more r ρ).run h = if ∀ p, (result x u S z τ r p).2 then ((more (told x u S z h τ r ρ d)).run h).bind fun w => w.elim (PMF.pure none) fun w =>
      ((rest φ run (begun x u S z r ρ d fun p => (w.1 p.1 p.2, (result x u S z τ r p).1)) w.2).run h).map some else PMF.pure none := by
  intro S d
  let g e c := if (result x u S z τ r (e, c)).2 then some ((told x u S z h τ r ρ d e).2 c, released (K.at' (e, c)) (d (e, c)).2 (d (e, c)).1.1 (head x u S z r ρ d (e, c)) (result x u S z τ r (e, c)).1) else none
  have e e c : ((K.life e).thin c (x e) (u (K.of e c) (S e)) (r e) (S e) (z (K.of e c)) (τ e c) (ρ (K.of e c))).evaluate h = g e c := by
    simp only [g, Life.thin, d, told, head, copied, evaluate_bind, evaluate_pure]; rfl
  rw [after, Ride.run_bind, each_sure, PMF.pure_bind]
  generalize y : (fun i => DeterministicOracleAlgorithm.evaluate h _) = w
  obtain rfl : w = fun e => (S e, g e) := y.symm.trans (funext fun i => by
    simp only [evaluate_bind, evaluate_pure]; exact Prod.ext rfl (funext fun c => by cases c <;> exact e i _))
  split <;> rename_i all
  · replace all p : (result x u S z τ r p).2 = true := by simpa [g] using all p.1 p.2
    simp only [g, all, if_true, Option.get_some, implies_true, Ride.run_bind]
    exact congrArg _ (funext fun w => by cases w; exacts [rfl, Ride.run_map ..])
  · exact (if_neg fun k => all fun _ _ => by simp [g, k]).symm
theorem finish_run (extra told) : (finish once x u L L' trees b extra told).run h = PMF.pure (if Sound once x u trees b (points L) told then packed L trees extra fun v => (piece x u L L' trees b told v).evaluate h else none) := by
  unfold finish; split; exacts [by rw [Ride.run_bind, each_sure, PMF.pure_bind]; rfl, rfl]
variable (K) in
/-- The copies' draws, and the salts of anchors and seals. -/
def draws : RA (K.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) := (each fun e => (K.life e).honest.sample).bind fun r =>
  (each fun j => drawList (K.first j).anchor.2.leaves 32).bind fun a => (each fun _ => drawBytes 32).bind fun b => .done (r, a, b)
def build (a : Fin K.k → ℕ → Bytes) (j : Fin K.k) : DA Tree := (K.first j).anchor.2.build fun place => (a j place, wordOf x u S j place)
variable (K) in
abbrev Grown : Type := (K.Own × (Fin K.k → Bytes)) × (Fin K.n → List Bytes) × (Fin K.k → Tree)
def grown : RA K.Grown := K.draws.bind fun ω => (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S => (each fun j => (build x u S ω.2.1 j).asExperimentStep).bind fun trees => .done ((ω.1, ω.2.2), S, trees)
theorem grown_run : (grown x u).run h = (K.draws.run h).map fun ω => ((ω.1, ω.2.2), K.strings h, fun j => (build x u (K.strings h) ω.2.1 j).evaluate h) := by
  simp only [grown, Ride.run_bind, each_sure, PMF.pure_bind]; rfl
/-- Seals and copies. -/
def closed (w : K.Grown) : RA ((Fin K.k → Bytes) × (Fin K.n × Bool → (Tree × Bytes) × Commitment)) := (each fun j => .query (sealing x u w.2.1 w.2.2 w.1.2 z j) .done).bind fun ρ =>
  (each fun v => (copied x w.2.1 w.1.1 (digestBytes ∘ ρ) (spot v)).asExperimentStep).bind fun d => .done (digestBytes ∘ ρ, d ∘ spot.symm)
theorem asked_run {k} (y : Fin k → BitString) : (each fun j => RandomizedOracleAlgorithm.query (y j) .done).run h = PMF.pure (h ∘ y) := each_sure h fun j => .query (y j) .done
theorem closed_run (w) : let ρ := digestBytes ∘ h ∘ sealing x u w.2.1 w.2.2 w.1.2 z; (closed x u z w).run h = PMF.pure (ρ, fun p => (copied x w.2.1 w.1.1 ρ p).evaluate h) := by
  simp only [closed, Ride.run_bind, asked_run, each_sure, PMF.pure_bind, Function.comp_def, Equiv.apply_symm_apply]; rfl
def ending (w : K.Grown) (es : Entries) (fine : Prop) (y : Fin (K.n * 2) → Bytes × (Bytes × (ℕ → Bytes)) × Bool) : RA (Option (ServiceView K.face)) :=
  if fine ∧ ∀ v, (y v).2.2 then (rest φ run (begun x u w.2.1 z w.1.1 ρ d fun p => let a := y (spot.symm p); (a.1, a.2.1)) es).bind fun v => .done (some v) else .done none
/-- From the points on, with first attempts only. -/
def later (w : K.Grown) (es : Entries) (fine : Prop) := (closed x u z w).bind fun a =>
  (each fun v => (proving x u w.2.1 w.2.2 w.1.2 z w.1.1 a.1 a.2 (spot v)).made.asExperimentStep).bind (ending φ run x u z a.1 a.2 w es fine)
end
end FlashProve.Compiler.Kits
