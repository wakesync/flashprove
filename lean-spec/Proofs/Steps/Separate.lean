-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Serves.Runs
import Proofs.Steps.Fixed
import Proofs.Writer.Salts

/-! Commitments with coins of their own are as commitments on one draw of coins. -/

noncomputable section
namespace Statements
/-- The provider that draws all coins when it commits to the weights. -/
def HonestProvers.oneDraw {P : HolographicProtocol} (H : HonestProvers P) : P.compiled.Provider :=
  { H.provider fun ρ _ => ρ with
    commitSafeguard := fun (w, ρ, salts, made) g => do
      let later : Salts := fun (group, index) => salts (4 + group, index)
      let made' ← withWorkFallback do
        P.safeguard.commitOutput true false (← P.drawString) g (H.safeguardCommitter (w, g) ρ none) later later
      pure (P.safeguard.split made'.commitment made'.proof, (w, g), ρ, later, made, made') }
end Statements

namespace Proofs.Steps
open Statements Proofs.Prover Proofs.Serves Proofs.Writer DeterministicAlgorithm

def mixed (a b : Salts) : Salts := fun i => if i.1 < 4 then a i else b i

theorem table_mixed (first l) : ((table first l).bind fun a => (table first l).map (mixed a)) = table first l := by
  induction l with
  | nil => rw [table, PMF.pure_bind, PMF.pure_map]; exact congrArg _ (funext fun _ => ite_self _)
  | cons i l ih =>
    have one (a b : Salts) (u v) : mixed (Function.update a i u) (Function.update b i v) = Function.update (mixed a b) i (if i.1 < 4 then u else v) := by
      funext j; by_cases e : j = i
      · subst e; simp only [mixed, Function.update_self]
      · simp only [mixed, Function.update_of_ne e]
    conv_rhs => rw [table, ← ih]
    simp only [table, PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, one]
    refine congrArg _ (funext fun a => ?_)
    by_cases c : i.1 < 4
    · simp only [c, if_true, PMF.bind_const]; exact PMF.bind_comm ..
    · simp only [c, if_false, PMF.bind_const]

variable {P : HolographicProtocol} {H : HonestProvers P} {join : H.Tape → H.Tape → H.Tape} {w g}

variable (H join) in
structure Joins : Prop where
  law : ∀ h, ((H.sampleTape.run h).bind fun a => (H.sampleTape.run h).map (join a)) = H.sampleTape.run h
  model : ∀ w a b, H.modelCommitter w (join a b) none = H.modelCommitter w a none

theorem release_mixed {Secret} (S : Encoding Secret) (string secret c) (a b : Salts) :
    S.commitOutput false false string secret c (mixed a b) (mixed a b) = S.commitOutput false false string secret c a a := by
  have (second : Bool) : 2 + second.toNat < 4 := by cases second <;> decide
  simp only [Encoding.commitOutput, mixed, this, if_true, Nat.zero_lt_succ, Nat.one_lt_ofNat]

attribute [local irreducible] drawSalts in
/-- Both commitments, followed by anything that reads the weights' opening only at its first group of salts. -/
theorem Joins.commits (k : Joins H join) {α} (h : Hash) (f : _ → _ → PMF α) (near : ∀ x ρ ρ' a b m, f (x, w, ρ, a, m) = f (x, w, join ρ ρ', mixed a b, m)) :
    ((((H.provider join).commitModel w).run h).bind fun s => (((H.provider join).commitSafeguard s.2 g).run h).bind (f s)) =
      ((H.oneDraw.commitModel w).run h).bind fun s => ((H.oneDraw.commitSafeguard s.2 g).run h).bind (f s) := by
  have ruled' {β} (a : DeterministicAlgorithm β) : (withWorkFallback a).run h = PMF.pure (a.evaluate (ruledHash h)) := by rw [withWorkFallback, run_toRandomized, evaluate_workRuled]
  simp only [HonestProvers.oneDraw, HonestProvers.provider, RandomizedAlgorithm.run_bind, ruled', RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, run_drawSalts]
  generalize indices _ _ = l
  conv_rhs => rw [← k.law h, ← table_mixed 32 l]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, k.model, release_mixed]
  refine congrArg _ (funext fun ρ => (PMF.bind_comm ..).trans (congrArg _ (funext fun ρ' => congrArg _ (funext fun a => congrArg _ (funext fun b => ?_)))))
  simp only [show ∀ x : ℕ × ℕ × ℕ, mixed a b (4 + x.1, x.2) = b (4 + x.1, x.2) from fun _ => if_neg (Nat.not_lt.2 (Nat.le_add_right ..))]
  exact congrFun (near ..) _

theorem Joins.real (k : Joins H join) (session : Session P.compiled w g) (n h) : (session.real (H.provider join) n).run h = (session.real H.oneDraw n).run h := by
  simp only [Session.real, RandomizedAlgorithm.run_bind]
  exact congrArg _ (funext fun _ => k.commits h _ fun _ _ _ _ _ _ => rfl)

theorem Joins.complete (k : Joins H join) {N} (c : H.oneDraw.Complete w g N) : (H.provider join).Complete w g N := fun h => by
  refine ⟨fun C π s m C' π' s' m' => ?_, fun session => k.real session N h ▸ (c h).2 session⟩
  let f (s : (P.compiled.Commitment × P.compiled.CommitProof) × H.oneDraw.ModelState) (s' : (P.compiled.Commitment × P.compiled.CommitProof) × H.oneDraw.State) :=
    PMF.pure [P.compiled.model.opens (P.compiled.index.evaluate h).1.1 s.1.1 w (H.oneDraw.modelOpening s.2), P.compiled.safeguard.opens (P.compiled.index.evaluate h).1.2 s'.1.1 g (H.oneDraw.safeguardOpening s'.2),
      P.compiled.model.verify (P.compiled.index.evaluate h).1.1 s.1.1 s.1.2, P.compiled.safeguard.verify (P.compiled.index.evaluate h).1.2 s'.1.1 s'.1.2]
  have e := k.commits (w := w) (g := g) h f fun x ρ ρ' a b made => by
    simp only [f, HonestProvers.oneDraw, HonestProvers.provider, k.model, HolographicProtocol.compiled, Encoding.scheme, Encoding.commit, mixed, if_true, Nat.zero_lt_succ]
  obtain ⟨⟨⟨_, _⟩, _⟩, a, x⟩ := (PMF.mem_support_bind_iff ..).1 (e ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_bind_iff _ (f ((C, π), s)) _).2 ⟨_, m', (PMF.mem_support_pure_iff ..).2 rfl⟩⟩)
  obtain ⟨⟨⟨_, _⟩, _⟩, b, x⟩ := (PMF.mem_support_bind_iff ..).1 x
  exact (congrArg (fun l : List (DeterministicAlgorithm Bool) => ∀ check ∈ l, check.evaluate h = true) ((PMF.mem_support_pure_iff ..).1 x)).mpr ((c h).1 _ _ _ a _ _ _ b)

theorem joins {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {secrets} (plans : ProverSetup files secrets) : Joins plans.provers fun ρ ρ' b => if b then ρ' b else ρ b := by
  refine ⟨fun h => ?_, fun _ _ _ => ?_⟩
  · have (x y : PMF RandomTape) : let z := x.bind fun a => y.bind fun b => PMF.pure fun g : Bool => if g then b else a
        (z.bind fun ρ => z.map fun ρ' b => if b then ρ' b else ρ b) = z := by
      simp +contextual only [PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, if_true, Bool.false_eq_true, if_false, PMF.bind_const]
    simp only [ProverSetup.provers, Tables.provers, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
    exact this ..
  · simp only [ProverSetup.provers, Tables.provers, Option.getD_none, ite_self]; rfl

end Proofs.Steps
