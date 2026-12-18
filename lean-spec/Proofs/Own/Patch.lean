-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Own.Total

/-! Tables that are witnesses for some secrets, completed by any witnesses for all secrets. A service reads tables at its own secrets alone. -/

noncomputable section
open scoped Classical
namespace Proofs.Own
open Statements
attribute [local irreducible] drawSalts withWorkFallback

abbrev Parts (I : Interface) (State : Type) := RandomizedAlgorithm (Commitment × I.Published × State) ×
  (State → I.Mode → List ClientRequest → RandomizedAlgorithm (I.BatchString × (ℕ → I.Package) × State)) × (State → ℕ → I.Ask → RandomizedAlgorithm (Option I.Answer × State))
abbrev parts {I} (Z : Service I) : Parts I Z.State := (Z.start, Z.batch, Z.ask)
abbrev ofParts {I State} (x : Parts I State) : Service I := ⟨State, x.1, x.2.1, x.2.2⟩
abbrev Kept := List Turn × ServiceState (Bool → RandomTape) (Bool → RandomTape)

section
variable {P : HolographicProtocol} (H : HonestProvers P)

abbrev _root_.Statements.HonestProvers.both := (H.modelCommitter, H.safeguardCommitter)

abbrev swap (c : (P.Weights → H.Tape → Option H.LinkTape → Committer P.weights) × (P.Secrets → H.Tape → Option H.LinkTape → Committer P.safeguard))
    (o : P.BatchLayout → P.Secrets → H.Tape → Option H.LinkTape → H.BatchTape → List (List Token × List Token) → OnlineProver) : HonestProvers P :=
  { H with modelCommitter := c.1, safeguardCommitter := c.2, onlineProver := o }

/-- What is equal for provers that differ at other secrets only. -/
structure Same (c o) (s : P.Secrets) : Prop where
  service : (swap H c o).service s = H.service s
  renewing : ∀ b, @Eq (Parts P.interface.withRenewals (List Turn × H.State)) (parts ((swap H c o).renewingService b s)) (parts (H.renewingService b s))
  startWith : (swap H c o).startWith s = H.startWith s
  committers : (swap H c o).committers s = H.committers s
  online : (o · s) = (H.onlineProver · s)

variable {H}
theorem same {c o s} (ec : (swap H c o).committers s = H.committers s) (eo : (o · s) = (H.onlineProver · s)) : Same H c o s := by
  have ec₁ : c.1 s.1 = H.modelCommitter s.1 := funext₂ fun ρ ρ' => congrArg (·.1) (congrFun₂ ec ρ ρ')
  have ec₂ : c.2 s = H.safeguardCommitter s := funext₂ fun ρ ρ' => congrArg (·.2) (congrFun₂ ec ρ ρ')
  refine ⟨?_, fun b => ?_, ?_, ec, eo⟩ <;> have eo p := congrFun eo p
  · simp only [HonestProvers.service, HonestProvers.commitOutputs, HonestProvers.scored, HonestProvers.score, HonestProvers.committers, ec₁, ec₂, eo]
  · simp only [parts, HonestProvers.renewingService, HonestProvers.serviceWithEnvelopes, Service.withRenewals, HonestProvers.service, HonestProvers.commitOutputs, HonestProvers.scored, HonestProvers.score, HonestProvers.committers, ec₁, ec₂, eo]
  · funext f
    simp only [HonestProvers.startWith, HonestProvers.commitOutputs, HonestProvers.committers, ec₁, ec₂]

theorem Same.renews {c o s} (k : Same H c o s) (b) : (swap H c o).renewingService b s = H.renewingService b s :=
  congrArg (ofParts (State := List Turn × H.State)) (k.renewing b)
end

section
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (X : Fin (files.last + 1) → KL.Klv.Scrolls) (Good : files.iop.Secrets → Prop) (T T₀ : Tables files)

def patched : Tables files where
  oneTime g known M := if T.oneTime g known M 5 = M ∧ (oneTimeProgramOf (files.variant 0) (X 0) g false).Rules known (T.oneTime g known M)
    then T.oneTime g known M else T₀.oneTime g known M
  batch p x := (if Good x then T else T₀).batch p x
  spareRows x := (if Good x then T else T₀).spareRows x

variable {X Good T T₀}

theorem patched_all {B} (own : ∀ x, Good x → T.AreWitnesses X x (B x)) (rest : ∀ x, ¬ Good x → T₀.AreWitnesses X x (B x)) :
    (patched X Good T T₀).AllWitnesses X B := by
  intro x string
  have m : (patched X Good T T₀).matrix x = (if Good x then T else T₀).matrix x := rfl
  rw [m]
  by_cases e : Good x
  · simp only [patched, if_pos e]
    exact ⟨fun g => by rw [if_pos ((own x e string).1 g)]; exact (own x e string).1 g, (own x e string).2⟩
  · simp only [patched, if_neg e]
    exact ⟨fun g => by split_ifs with h; exacts [h, (rest x e string).1 g], (rest x e string).2⟩

variable (X T T₀) in
theorem patched_matrix {s} (good : Good s) : (patched X Good T T₀).matrix s = T.matrix s :=
  (congrArg (Tables.matrix · s) (if_pos good : (if Good s then T else T₀) = T) :)

variable (T₀) in
theorem patched_at {s B} (good : Good s) (own : T.AreWitnesses X s B) (alone classes) :
    let H := T.provers X alone classes; let H' := (patched X Good T T₀).provers X alone classes
    H'.committers s = H.committers s ∧ (H'.onlineProver · s) = (H.onlineProver · s) := by
  have m := patched_matrix X T T₀ good
  have b (p) : (patched X Good T T₀).batch p s = T.batch p s := (congrArg (Tables.batch · p s) (if_pos good : (if Good s then T else T₀) = T) :)
  have once (g string) : (patched X Good T T₀).oneTime g ((files.format g).arrays string) (T.matrix s g string) = _ := if_pos ((own string).1 g)
  have once₀ (string) : (patched X Good T T₀).oneTime false ((files.format false).arrays string) (arrayOf s.1.1) = T.oneTime false ((files.format false).arrays string) (arrayOf s.1.1) := once false string
  exact ⟨by funext ρ r; simp only [HonestProvers.committers, Tables.provers, m, once, once₀], by funext p ρ r τ texts; simp only [Tables.provers, m, b]⟩

variable (T₀) in
theorem patched_same {s B} (good : Good s) (own : T.AreWitnesses X s B) (alone classes) :
    let H' := (patched X Good T T₀).provers X alone classes; Same (T.provers X alone classes) H'.both H'.onlineProver s :=
  same (patched_at T₀ good own alone classes).1 (patched_at T₀ good own alone classes).2

variable (T₀) in
theorem patched_framed {s B} (good : Good s) (own : T.AreWitnesses X s B) (alone classes x) :
    let H' := ((patched X Good T T₀).provers X alone classes).labelled x; Same ((T.provers X alone classes).labelled x) H'.both H'.onlineProver s :=
  same (by
    funext ρ ρ'
    have k := congrFun₂ (patched_at T₀ good own alone classes).1 ρ ρ'
    simp only [HonestProvers.committers, Prod.mk.injEq] at k
    simp only [HonestProvers.committers, HonestProvers.labelled, k.1, k.2]) (patched_at T₀ good own alone classes).2
end

section
variable {J : Judge} (T T₀ : JudgeProverSetup J)

def patchedJudge : JudgeProverSetup J where
  description := T.description
  accepted := T.accepted
  oneTime g known M := if T.oneTime g known M 5 = M ∧ (oneTimeProgramOf ⟨J.contents, none, false⟩ T.description g false).Rules known (T.oneTime g known M)
    then T.oneTime g known M else T₀.oneTime g known M
  batch x := (if T.HaveWitnesses x then T else T₀).batch x
  spareRows x := (if T.HaveWitnesses x then T else T₀).spareRows x

variable {T₀} in
theorem patchedJudge_all (e₀ : T₀.description = T.description) (rest : T₀.AllWitnesses) : (patchedJudge T T₀).AllWitnesses := by
  intro x string
  have m : (patchedJudge T T₀).matrix x = (if T.HaveWitnesses x then T else T₀).matrix x := rfl
  rw [m]
  by_cases e : T.HaveWitnesses x
  · simp only [patchedJudge, if_pos e]
    exact ⟨fun g => by rw [if_pos ((e string).1 g)]; exact (e string).1 g, (e string).2⟩
  · simp only [patchedJudge, if_neg e, ← e₀]
    exact ⟨fun g => by split_ifs with h; exacts [h, (rest x string).1 g], (rest x string).2⟩

variable {T}
theorem patchedJudge_matrix {s} (own : T.HaveWitnesses s) : (patchedJudge T T₀).matrix s = T.matrix s :=
  (congrArg (JudgeProverSetup.matrix · s) (if_pos own : (if T.HaveWitnesses s then T else T₀) = T) :)

theorem patchedJudge_same {s} (own : T.HaveWitnesses s) (place) :
    let H' := (patchedJudge T T₀).provers place; Same (T.provers place) H'.both H'.onlineProver s := by
  have m := patchedJudge_matrix T₀ own
  have c : (patchedJudge T T₀).description = T.description := rfl
  have b : (patchedJudge T T₀).batch s = T.batch s := (congrArg (JudgeProverSetup.batch · s) (if_pos own : (if T.HaveWitnesses s then T else T₀) = T) :)
  have once (g string) : (patchedJudge T T₀).oneTime g ((J.format g).arrays string) (T.matrix s g string) = _ := if_pos ((own string).1 g)
  have once₀ (string) : (patchedJudge T T₀).oneTime false ((J.format false).arrays string) (arrayOf s.1.1) = T.oneTime false ((J.format false).arrays string) (arrayOf s.1.1) := once false string
  exact same (by funext ρ r; simp only [HonestProvers.committers, JudgeProverSetup.provers, m, once, once₀, c]) (by funext p ρ r τ texts; simp only [JudgeProverSetup.provers, m, b, c])
end

end Proofs.Own
