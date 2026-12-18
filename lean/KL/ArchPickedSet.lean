-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. KL/ArchPickedSet.lean: zero knowledge as in KL/ArchPicked, with a simulator that reads no query of the adversary; after Chiesa and Yogev (2024), 32.4.7, as KL/PickedSet. Definitions only.
The simulator asks the oracle and sets some answers; the adversary's oracle is the oracle with these answers in place, also where it asked before. The set answers are a table with no stated size, and no running time is stated. -/
import KL.ArchPicked
noncomputable section
set_option autoImplicit false
open scoped ENNReal
namespace CommitAndProve.Architecture
section
variable {lam blocks : ℕ} {Key Request Shown : Type} {Data : Part blocks → Type} (A : Argument lam Key Data Request)
/-- It gets neither model nor constraints, and no query of the adversary. Its keys aren't read. -/
structure Setter (Shown : Type) where
  State : Type
  start : OracleAlgorithm lam (Option ((A.Keys × A.Published) × State))
  /-- The answers that it has set so far. -/
  set : State → RandomOracleDomain → Option (Digest lam)
  prove : State → Key × Request → Shown → OracleAlgorithm lam (Option A.Proof × State)
variable {A} (S : Setter A Shown)
def Setter.loop (shown : Key × Request → Shown) (Z : A.Environment) : AdvVerifier lam (Key × Request) (Option A.Proof) → A.View → S.State → OracleAlgorithm lam A.View
  | .halt, v, _ => .pure v
  | .query q k, v, st => ((S.set st q).elim (OracleAlgorithm.query q .pure) .pure).bind fun r => loop shown Z (k r) { v with trace := v.trace ++ [(q, r)] } st
  | .sample m k, v, st => .sample m fun r => loop shown Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => .pure v
      | some x => (S.prove st x (shown x)).bind fun out => loop shown Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2
variable {R : Relation Key Data Request Shown} {queries : ℕ}
/-- The simulated world under honest keys. -/
def Choice.simulated (choice : Choice R A queries) (keys : A.Keys) : OracleAlgorithm lam (Option A.View) := S.start.bind fun
  | none => .pure none
  | some ((_, published), st) => (S.loop (fun x => R.shown x.1 choice.data x.2) choice.environment (choice.watcher (keys, published)) ⟨(keys, published), [], [], []⟩ st).bind fun v => .pure (some v)
end
/-- **Zero knowledge**: the test passes as often in both worlds, up to ζ at the number of all the adversary's queries. -/
def Family.ZeroKnowledgeBySetting {lam : ℕ} {Input : Type} {blocks : Input → ℕ} {Key Request Shown : Input → Type} {Data : ∀ input, Part (blocks input) → Type} (F : Family lam Key Data Request)
    (R : ∀ input, Relation (Key input) (Data input) (Request input) (Shown input)) (S : ∀ input digests, Setter (F.argument input digests) (Shown input)) (ζ : ℕ → ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R tI tW tV),
  let real := Family.mean picker fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)
  let ideal := Family.mean picker fun input digests keys choice _ f => PrCoins f (choice.simulated (S input digests) keys) (some '' choice.test)
  real ≤ ideal + ζ (tI + tW + tV) ∧ ideal ≤ real + ζ (tI + tW + tV)
/-- **The same for a scheme**, without links and with them. -/
def Hashed.HidesBySetting {lam : ℕ} {C : Claims} (X : Hashed lam C) (S : ∀ pp digests, Setter (X.argument pp digests) (C.Shown pp)) (S' : ∀ pp digests, Setter ((X.links pp digests).argument (X.group pp)) (Option (C.Shown pp))) (ζ : ℕ → ℝ≥0∞) : Prop :=
  let R input := C.relation (X.at' input)
  X.onInputs.ZeroKnowledgeBySetting R (S <| X.at' ·) ζ ∧ X.linked.ZeroKnowledgeBySetting (R · |>.withLinks) (S' <| X.at' ·) ζ
end CommitAndProve.Architecture
