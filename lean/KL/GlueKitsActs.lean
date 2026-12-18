-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueKitsActs.lean: kits at given secrets follow from what their provers do there. -/
import KL.GlueAdopt
import KL.FinalBegun
import KL.WholeTroupe
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
noncomputable section
namespace FlashProve.Compiler.Whole
open VerifiableInference Star
variable {R N Pf : Type} {m : ℕ} (node : Fin (m + 1) → Node R) (x : ∀ i, (node i).Secrets) (draw : RandomizedOracleAlgorithm N) (write : ∀ i, N → (node i).T.Randomness → (node i).T.Randomness)
abbrev pinned (i : Fin (m + 1)) : Node R := let h := (node i).honest; let l := (node i).later
  { node i with honest := { h with committers m _ := h.committers m (x i), strategy m _ := h.strategy m (x i), blank := x i }, later := { l with provers m _ := l.provers m (x i), strategy m _ := l.strategy m (x i) } }
def begun (route : (Σ i, Option (node i).T.Mode) → List ClientRequest → Σ i, Option (node i).T.Mode) (L : ∀ i, Labels (Option (node i).T.Mode) (Option ℕ)) : Service ((Ride.Linked Unit R).begun fun i => Option (node i).T.Mode) :=
  .begun route draw (fun i => ((node i).service (x i)).grading (L i)) fun i ν => Kits.outset (node i) (x i) (write i ν)
theorem atPinned : beside node draw write x = beside (pinned node x) draw write x ∧ (∀ r L, begun node x draw write r L = begun (pinned node x) x draw write r L) ∧ commitAll node draw write x = commitAll (pinned node x) draw write x ∧
    ∀ seat (wrap : _ → _ → Pf) (k : ∀ i, (node i).T.Randomness × _), proveAt node seat wrap (fun i => (x i, k i)) = proveAt (pinned node x) seat wrap (fun i => (x i, k i)) :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ _ => funext₂ fun _ _ => congrArg (RandomizedOracleAlgorithm.bind · _) (congrFun₃ ((KL.atOne ..).2.2.2 ..) ..)⟩
end FlashProve.Compiler.Whole
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p] {m : ℕ} {I : Fin (m + 1) → Type} {N Pf : Type} (C : ∀ i, Troupe p (I i)) (x : ∀ i, (C i).Secrets) (L : Fin (m + 1) → PairLinks) (first : ∀ i, (C i).Mode) (budget : Fin (m + 1) → LinkBudget)
  (draw : RandomizedOracleAlgorithm N) (write : ∀ i, N → (C i).S.Both (C i).H × Salts → (C i).S.Both (C i).H × Salts) (route : (Σ i, Option (C i).Mode) → List ClientRequest → Σ i, Option (C i).Mode)
  (marks : ∀ i, Labels (Option (C i).Mode) (Option ℕ)) (wrap : (Σ i, (C i).Mode) → ProofFiles × LinkFiles → Pf)
abbrev Sides (i : Fin (m + 1)) : Type 1 := Honest (T := (C i).dressedTypes) (C i).firstAt (C i).Secrets (fun _ => (C i).S.Reel (C i).H × Salts) ℕ ×
  (∀ m, (C i).Secrets → (C i).S.Both (C i).H × Salts → ℕ → (C i).S.Both (C i).H × Salts → LinkProver ((C i).firstAt m).Name × LinkProver ((C i).firstAt m).Name) ×
  ∀ m, (C i).Secrets → (C i).S.Both (C i).H × Salts → (C i).S.Both (C i).H × Salts → (C i).S.Reel (C i).H × Salts → Texts → ((C i).firstAt m).Prover
abbrev manned (s : ∀ i, Sides C i) (i : Fin (m + 1)) : Star.Node ℕ := ⟨(C i).dressedTypes, _, _, (C i).Secrets, _, (C i).firstAt, (s i).1,
  { links mode := ((C i).strings.at (T := (C i).kinds ((C i).S.Both (C i).H)) mode).links ((C i).laidAll mode), Fresh := (C i).S.Both (C i).H × Salts, draw := withSalts (CodeToy.uniform ((C i).S.Both (C i).H)) (2 ^ 26) (2 ^ 35) 32
    provers := (s i).2.1, strategy := (s i).2.2 }, budget i, fun _ _ => default, fun _ _ => True⟩
abbrev Keys : Type := ∀ i, let D := (C i).S.Both (C i).H × Salts; (C i).Secrets × D × List D
/-- All that is read of the provers. -/
def doings (s : ∀ i, Sides C i) : Service ((Ride.Linked Unit ℕ).all fun i => Option (C i).Mode) × Service ((Ride.Linked Unit ℕ).begun fun i => Option (C i).Mode) × RandomizedOracleAlgorithm (Commitment × Keys C) ×
    ((ClientRequest → Σ i, (C i).Mode) → Keys C → ClientRequest → ℕ → RandomizedOracleAlgorithm Pf) := let A := manned C budget s
  (Whole.beside A draw write x, Whole.begun A x draw write route marks, Whole.commitAll A draw write x, fun seat key => Whole.proveAt A seat wrap fun i => (x i, (key i).2))
theorem doings_pinned (s : ∀ i, Sides C i) : doings C x budget draw write route marks wrap s = doings C x budget draw write route marks wrap fun i => let A := Whole.pinned (manned C budget s) x i; (A.honest, A.later.provers, A.later.strategy) :=
  have k := Whole.atPinned (Pf := Pf) (manned C budget s) x draw write
  Prod.ext k.1 (Prod.ext (k.2.1 _ _) (Prod.ext k.2.2.1 (funext₂ fun a key => k.2.2.2 a wrap fun i => (key i).2)))
def sides (W : ∀ i, Spun.Witnesses (C i).S) (t : ∀ i, List Bytes → (C i).Mode → (C i).Secrets → Texts → Leaves (ZMod p)) (blank : ∀ i, (C i).Secrets) (i) : Sides C i :=
  let D := (C i).taking (W i) (t i) (C i).verdict; let l := D.later (L i) (first i) (blank i) (fun _ => True) (2 ^ 26); (D.dressed (first i) (blank i) (fun _ => True) (2 ^ 26), l.provers, l.strategy)
def sidesBy (z : ∀ i, (C i).Acts) (i) : Sides C i := let l := (C i).actingLater (x i) (L i) (first i) (2 ^ 26) (z i); ((C i).acting (x i) (first i) (2 ^ 26) (z i), l.provers, l.strategy)
theorem doings_acts (W t blank) : doings C x budget draw write route marks wrap (sides C L first W t blank) =
    doings C x budget draw write route marks wrap (sidesBy C x L first fun i => ((C i).taking (W i) (t i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26)) :=
  (doings_pinned ..).trans (congrArg _ (funext fun _ => rfl))
theorem doings_eq {W W' : ∀ i, _} {t t' : ∀ i, _} (blank blank') (e : ∀ i, ((C i).taking (W i) (t i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26) = ((C i).taking (W' i) (t' i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26)) :
    doings C x budget draw write route marks wrap (sides C L first W t blank) = doings C x budget draw write route marks wrap (sides C L first W' t' blank') :=
  (doings_acts ..).trans ((congrArg (fun z => doings C x budget draw write route marks wrap (sidesBy C x L first z)) (funext e)).trans (doings_acts ..).symm)
end KL.Troupe
