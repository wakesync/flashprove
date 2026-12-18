-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.RecastAfter
import Proofs.Blind.Sharp
import Proofs.Prover.Hides

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Sharp
open KL KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Proofs.Prover
open VerifiableInference.Sealed (FromTables)
attribute [local irreducible] FromTables

/-! With the openings of the index added, and under the rule for work. -/

section
open KL.Paths
variable {I : Interface} {M P F Y A B : Type} [Inhabited I.Package] {leak : Batch I.Mode → PMF (A × B)} {told : Batch M → PMF (A × B)}
  {admits' : I.Mode → List ClientRequest → Prop} {admits : M → List ClientRequest → Prop} {k q parts links most : ℕ}

omit [Inhabited I.Package] in
theorem bound_mono {α : Type} : ∀ (x : RandomizedOracleAlgorithm α) {m n : ℕ}, m ≤ n → x.QueryBound m → x.QueryBound n
  | .done _, _, _, _, _ => trivial
  | .query .., 0, _, _, h => h.elim
  | .query .., _ + 1, 0, le, _ => nomatch le
  | .query _ next, _ + 1, _ + 1, le, h => fun d => bound_mono (next d) (Nat.le_of_succ_le_succ le) (h d)
  | .sample _ next, _, _, le, h => fun d => bound_mono (next d) le (h d)

theorem asks_mono {R : Recast I M P F} {a b a'} (few : R.Asks a b) (le : a ≤ a') : R.Asks a' b := ⟨fun c p => bound_mono _ le (few.1 c p), few.2⟩

omit [Inhabited I.Package] in
theorem asks_showing {S} {R : Recast I M P F} {more : Commitment → I.Published → DeterministicOracleAlgorithm S} {a b c} (few : R.Asks a b) (cheap : ∀ x p, (more x p).asExperimentStep.QueryBound c) :
    (showing R more).Asks (a + c) b := ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (cheap ..)) _ _ (few.1 ..), fun _ => few.2 _⟩

attribute [local irreducible] ZeroKnowledgeBy linkBound
omit [Inhabited I.Package] in
/-- The first step may run under the rule, wholly or in part. -/
theorem ruledFirst {first first' : RandomizedOracleAlgorithm Y} (near : ∀ h, endRule.on h = h → first'.run h = first.run h) {s : Y → Service I} {ε limits} {sim : ServiceSimulator (I.also Y) A B}
    (zk : ZeroKnowledgeBy sim (Service.after first s) leak limits ε) : ZeroKnowledgeBy sim (Service.after first' fun x => (s x).underRule endRule) leak limits (ε + 1 / 2 ^ 250) := by
  open Sealed in
  refine Extending.nearServiceHides (fun run => ?_) (by unfold ZeroKnowledgeBy at zk; exact (zk · |>.1)) (by unfold ZeroKnowledgeBy at zk; exact (zk · |>.2))
  have same h (e : endRule.on h = h) : (real (Service.after first' fun x => (s x).underRule endRule) run).run h = (real (Service.after first s) run).run h := by
    rw [real_eq, real_eq]; simp only [Ride.run_bind, real, World.experiment, bind, steps_same _ e, near h e]
    exact congrArg _ (funext fun x => by rw [show ((s x).underRule endRule).world.start.run h = (s x).world.start.run h from (run_underRule ..).trans (by rw [e]; rfl)]; rfl)
  exact iSup_le fun E => max_le (tsub_le_iff_left.2 (endRule_rare.prob same E)) (tsub_le_iff_left.2 (endRule_rare.prob (fun h e => (same h e).symm) E))

/-- A first step of so many queries, and the same under the rule. -/
def Begins (first first' : RandomizedOracleAlgorithm Y) (n : ℕ) : Prop := first.QueryBound n ∧ ∀ h, endRule.on h = h → first'.run h = first.run h

/-- From tables, behind the first step. -/
theorem recastFrom {first first' : RandomizedOracleAlgorithm Y} {n} (short : Begins first first' n) {sim : Y → _ → ServiceSimulator I A B} {s : Y → Service I}
    (R : Y → Recast I M P F) (one same) (parts' : ∀ y, (R y).part = (R one).part) {u v} (few : ∀ y, (R y).Asks u v)
    (keeps : ∀ y k m l, admits m l → admits' ((R y).mode k m) l) (blind : ∀ y k (b : Batch M), leak ⟨(R y).mode k b.mode, b.members⟩ = told b) {ε}
    (z : ∀ y, FromTables n (sim y) (s y) leak ⟨admits', k, q + k * v + u, parts⟩ ε) :
    ZeroKnowledgeBy (I := (I.as M P F).also Y) ((Recast.each R one same).simulator (.after first sim)) (.after first' fun y => ((s y).recast (R y)).underRule endRule) told
      ⟨admits, k, q, parts⟩ (ε + 1 / 2 ^ 250) :=
  ruledFirst (I := I.as M P F) short.2 (Recast.hidesAfter (R := R) (one := one) (same := same) (limits := ⟨admits', k, q, parts⟩) (admits := admits) parts' keeps blind few (Sealed.hides short.1 z))

theorem Both.recastAfter {first first' : RandomizedOracleAlgorithm Y} {n} (short : Begins first first' (n + 2 ^ 44)) {sim : Y → _ → ServiceSimulator I A B} {s : Y → Service I}
    (R : Y → Recast I M P F) (one same) (parts' : ∀ y, (R y).part = (R one).part) (few : ∀ y, (R y).Asks (2 ^ 53 + 2 ^ 49) (5 * 2 ^ 47 + 4))
    (keeps : ∀ y k m l, admits m l → admits' ((R y).mode k m) l) (blind : ∀ y k (b : Batch M), leak ⟨(R y).mode k b.mode, b.members⟩ = told b)
    (z : ∀ y, Both (sim y) (s y) leak ⟨admits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), parts⟩ (linkBound links k · most)) :
    ZeroKnowledgeBy (I := (I.as M P F).also Y) ((Recast.each R one same).simulator (.after first sim)) (.after first' fun y => ((s y).recast (R y)).underRule endRule) told
      ⟨admits, k, q, parts⟩ (keyedBound links k (q + n) most) :=
  recastFrom short R one same parts' few keeps blind fun y => ((z y).2 _).mono (linkBound_mono (by dsimp only; omega))

variable {M T : Type} {W G : Y → Type} {V : Type} {named : T ≃ M × Tag} {leak : Batch T → PMF (A × B)} {told : Batch M → PMF (A × B)} {admits' : T → List ClientRequest → Prop} {admits : M → List ClientRequest → Prop}
  {modes : ∀ y, Modes (M × Tag) (W y) (G y) V} (X : ∀ y, Sealing (modes y)) (N : Y → Indexing M Tag) (more : Y → Proofs.Keyed.More) (one : Y)

variable (named) in
def eachAdds := Recast.each (fun y => adds (X y) (N y) named (more y)) one fun _ => rfl
variable (named) in
def eachLinked := Recast.each (fun y => addsLinked (X y) (N y) named (more y)) one fun _ => rfl

variable (keeps : ∀ m tag l, admits m l → admits' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩)
  {first first' : RandomizedOracleAlgorithm Y} {n : ℕ} (short : Begins first first' (n + 2 ^ 44)) (few : ∀ y, ((X y).recast (N y) named ℕ).Asks (2 ^ 53) (5 * 2 ^ 47 + 4))
  (cheap : ∀ y c l, (more y c l).asExperimentStep.QueryBound (2 ^ 49))
include keeps blind short few cheap

theorem Both.addsAfter {sim : Y → _ → ServiceSimulator (proofsOnly T (List ProofFiles) ℕ) A B} {s : Y → _}
    (z : ∀ y, Both (sim y) (s y) leak ⟨admits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), parts⟩ (linkBound links k · most)) :
    ZeroKnowledgeBy (I := (shownProofs M).also Y) ((eachAdds named X N more one).simulator (.after first sim))
      (.after (I := shownProofs M) first' fun y => ((s y).recast (adds (X y) (N y) named (more y))).underRule endRule) told ⟨admits, k, q, parts⟩ (keyedBound links k (q + n) most) :=
  Both.recastAfter short _ one _ (fun _ => rfl) (fun y => asks_showing (few y) fun _ _ => cheap ..) (fun _ _ _ _ => keeps _ _ _) (fun _ _ _ => blind ..) z

theorem Both.linkedAfter {sim : Y → _ → ServiceSimulator (turnsAt T) (Option A) (Option B)} {s : Y → _}
    (z : ∀ y, Both (sim y) (s y) (leakWithLinks leak) (Limits.withLinks ⟨admits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), parts⟩) (linkBound links k · most)) :
    ZeroKnowledgeBy (I := (shownTurns M).also Y) ((eachLinked named X N more one).simulator (.after first sim))
      (.after (I := shownTurns M) first' fun y => ((s y).recast (addsLinked (X y) (N y) named (more y))).underRule endRule) (leakWithLinks told)
      (Limits.withLinks ⟨admits, k, q, parts⟩) (keyedBound links k (q + n) most) :=
  Both.recastAfter (admits := (Limits.withLinks ⟨admits, k, q, parts⟩).admits) (admits' := (Limits.withLinks ⟨admits', k, q, parts⟩).admits) short _ one _ (fun _ => rfl)
    (fun y => asks_showing ((few y).withLinks _) fun _ _ => cheap ..) (fun | _, _, none, _, y => y | _, _, some _, _, y => keeps _ _ _ y)
    (fun | _, _, ⟨none, _⟩ => rfl | _, _, ⟨some _, _⟩ => congrArg (PMF.map _) (blind ..)) z
end

end Proofs.Blind.Sharp
