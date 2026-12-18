-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. KL/PickedSet.lean: zero knowledge as in KL/PickedHides, with a simulator that reads no query of the adversary; after Chiesa and Yogev (2024), 32.4.7. Definitions only.
The simulator asks the oracle and sets some answers; the adversary's oracle is the oracle with these answers in place, also where it asked before.
Differs from 32.4.7: many proofs with one state, the set answers are a table with no stated size, and no running time is stated. -/
import KL.PickedByKey
noncomputable section
set_option autoImplicit false
open scoped ENNReal
namespace CommitAndProve.Preprocessing
section
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type} (A : Argument lam Key Model Safeguards Request)
/-- It gets neither model nor safeguards, and no query of the adversary. Its keys aren't read. -/
structure Setter (Shown : Type) where
  State : Type
  start : OracleAlgorithm lam (Option ((A.Keys × A.Published) × State))
  /-- The answers that it has set so far. -/
  set : State → RandomOracleDomain → Option (Digest lam)
  prove : State → Key × Request → Shown → OracleAlgorithm lam (A.Proof × State)
variable {A} (S : Setter A Shown)
def Setter.loop (shown : Key × Request → Shown) (Z : A.Environment) : AdvVerifier lam (Key × Request) A.Proof → A.View → S.State → OracleAlgorithm lam A.View
  | .halt, v, _ => .pure v
  | .query q k, v, st => ((S.set st q).elim (OracleAlgorithm.query q .pure) .pure).bind fun r => loop shown Z (k r) { v with trace := v.trace ++ [(q, r)] } st
  | .sample m k, v, st => .sample m fun r => loop shown Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => .pure v
      | some x => (S.prove st x (shown x)).bind fun out => loop shown Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2
variable {R : Relation Key Model Safeguards Request Shown} {budget : Budget Key Request} {queries : ℕ}
/-- The simulated world under honest keys. -/
def Choice.simulated (choice : Choice R A budget queries) (keys : A.Keys) : OracleAlgorithm lam (Option A.View) := S.start.bind fun
  | none => .pure none
  | some ((_, published), st) => (S.loop (fun x => R.shown x.1 choice.model choice.safeguards x.2) choice.environment (choice.watcher (keys, published)) ⟨(keys, published), [], [], []⟩ st).bind fun v => .pure (some v)
/-- The same simulator, which counts as the provider does. -/
def Setter.counting (budget : Budget Key Request) : Setter (A.counting budget) Shown where
  State := List (Key × Request) × S.State
  start := S.start.bind fun o => .pure (o.map fun started => ((started.1.1.withNames, started.1.2), [], started.2))
  set st := S.set st.2
  prove st x shown := open Classical in if budget st.1 x then (S.prove st.2 x shown).bind fun out => .pure (some out.1, st.1 ++ [x], out.2) else .pure (none, st)
structure Linking.Setter (L : Linking A) (Shown : Type) extends Preprocessing.Setter A Shown where
  renew : State → OracleAlgorithm lam ((L.Link × L.LinkProof) × State)
def Linking.Setter.linked {L : Linking A} (S : L.Setter Shown) : Preprocessing.Setter L.argument (Option Shown) where
  State := Option (L.Link × L.LinkProof) × S.State
  start := S.start.bind fun o => .pure (o.map fun started => ((started.1.1.withCommitKeys, started.1.2), none, started.2))
  set st := S.set st.2
  prove st := fun
    | (key, some request), some shown => (S.prove st.2 (key, request) shown).bind fun out => .pure (.inr (st.1, out.1), st.1, out.2)
    | _, _ => (S.renew st.2).bind fun out => .pure (.inl out.1, some out.1, out.2)
variable {Group : Type}
structure LinkingByKey.Setter (L : LinkingByKey A Group) (Shown : Type) extends Preprocessing.Setter A Shown where
  renew : Group → State → OracleAlgorithm lam ((L.Link × L.LinkProof) × State)
def LinkingByKey.Setter.linked {L : LinkingByKey A Group} (S : L.Setter Shown) (group : Key → Group) : Preprocessing.Setter (L.argument group) (Option Shown) where
  State := (Group → List (L.Link × L.LinkProof)) × S.State
  start := S.start.bind fun o => .pure (o.map fun started => ((started.1.1.withGroups group, started.1.2), fun _ => [], started.2))
  set st := S.set st.2
  prove st := open Classical in fun
    | (key, some request), some shown => (S.prove st.2 (key, request) shown).bind fun out => .pure (.inr ((st.1 (group key)).head?, out.1), st.1, out.2)
    | (key, _), _ => (S.renew (group key) st.2).bind fun out => .pure (.inl out.1, Function.update st.1 (group key) (out.1 :: st.1 (group key)), out.2)
end
namespace Family
variable {lam : ℕ} {Input : Type} {Key Model Safeguards Request Shown : Input → Type} (F : Family lam Key Model Safeguards Request)
  (R : ∀ input, Relation (Key input) (Model input) (Safeguards input) (Request input) (Shown input)) (budget : ∀ input, Budget (Key input) (Request input))
abbrev Setter (Shown : Input → Type) : Type 1 := ∀ input digests, Preprocessing.Setter (F.argument input digests) (Shown input)
/-- **Zero knowledge**: the test passes as often in both worlds, up to ζ at the number of all the adversary's queries. -/
def ZeroKnowledgeBySetting (S : F.Setter Shown) (ζ : ℕ → ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R budget tI tW tV),
  let real := mean picker fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)
  let ideal := mean picker fun input digests keys choice _ f => PrCoins f (choice.simulated (S input digests) keys) (some '' choice.test)
  real ≤ ideal + ζ (tI + tW + tV) ∧ ideal ≤ real + ζ (tI + tW + tV)
/-- The same, where the asker keeps the count and where the provider does. -/
def HidesBySetting (S : F.Setter Shown) (ζ : ℕ → ℝ≥0∞) : Prop :=
  F.ZeroKnowledgeBySetting R budget S ζ ∧ (F.counting budget).ZeroKnowledgeBySetting R (fun _ => anyNumber) (fun input digests => (S input digests).counting (budget input)) ζ
end Family
variable {lam : ℕ} {C : Claims}
/-- **Zero knowledge with inputs and secrets picked after queries**, for the seven steps and with links. -/
def HashedScheme.HidesBySetting (X : HashedScheme lam C) (S : ∀ pp digests, (X.linking pp digests).Setter (C.Shown pp)) (ζ : ℕ → ℝ≥0∞) : Prop :=
  let R (input : C.Spec × C.Par) := C.relation (X.derive input.1 input.2)
  X.onInputs.ZeroKnowledgeBySetting R (fun input => upTo (X.requests input.2)) (fun _ digests => (S _ digests).toSetter) ζ ∧
  (X.onInputs.linked fun input => X.linking (X.derive input.1 input.2)).ZeroKnowledgeBySetting (R · |>.withLinks) (fun input => renewing (X.links input.2) (X.requests input.2) (X.turns input.2)) (fun _ digests => (S _ digests).linked) ζ
/-- The same with links by key. -/
def HashedByKey.HidesBySetting (X : HashedByKey lam C) (S : ∀ pp digests, (X.linking pp digests).Setter (C.Shown pp)) (ζ : ℕ → ℝ≥0∞) : Prop :=
  let R input := C.relation (X.at' input); let group input := X.group (X.at' input)
  X.onInputs.HidesBySetting R (fun input => byGroup (group input) (X.turns input.2) fun g => upTo (X.requests _ g)) (fun _ digests => (S _ digests).toSetter) ζ ∧
  (X.onInputs.byKey group (X.linking <| X.at' ·)).HidesBySetting (R · |>.withLinks) (fun input => byGroup (group input) (X.turns input.2) fun g => renewing (X.links _ g) (X.requests _ g) (X.turns input.2))
    (fun input digests => (S _ digests).linked (group input)) ζ
end CommitAndProve.Preprocessing
