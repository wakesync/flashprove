-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGByKey.lean: links by key. The keys fall into groups on one pair of commitments. Each group has its own working copy, its own N and its own links, and a link renews the group of the key that it names. Beside KL/KeyedNotion.
Limits. Those of KL/KeyedNotion. The groups and their counts are public and fixed before the oracle, and all begin together. Turns count requests and links of all groups, each once.
With one group this is the notion's form with links (byKey_iff), for links that don't read their number. -/
import KL.KeyedGCount
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown Group : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request)

/-- A link is meant to be a fresh working copy of both commitments for the keys of one group. -/
structure LinkingByKey (Group : Type) where
  (Link LinkProof : Type)
  /-- It is given the number of the group's earlier links. -/
  renew : A.ModelKey × A.SafeguardsKey → Group → ℕ → A.State → OracleAlgorithm lam (Link × LinkProof × A.State)
  /-- It takes the group and no name of a key, so one check serves all keys of the group. -/
  verifyLink : A.ModelKey × A.SafeguardsKey → Group → A.Commitment → A.Commitment → Link → LinkProof → OracleAlgorithm lam Bool
  /-- Step 7 on a link. -/
  verifyOn : A.VerifierKey → A.Commitment → A.Commitment → Link → Request → A.Proof → OracleAlgorithm lam Bool
variable {A} (group : Key → Group)
def Argument.Keys.withGroups (keys : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (Key → (((A.ModelKey × A.SafeguardsKey) × Group) × A.ProverKey) × ((A.ModelKey × A.SafeguardsKey) × Group) × A.VerifierKey) :=
  (keys.1, fun key => (((keys.1, group key), (keys.2 key).1), (keys.1, group key), (keys.2 key).2))
namespace LinkingByKey
variable (L : LinkingByKey A Group)
/-- As Linking.argument. The state holds each group's links, the latest first, and a proof comes with the latest link of its key's group, if there is one. All keys also hold the commit keys and their group. -/
def argument : Argument lam Key Model Safeguards (Option Request) :=
  { A with
    ProverKey := ((A.ModelKey × A.SafeguardsKey) × Group) × A.ProverKey
    VerifierKey := ((A.ModelKey × A.SafeguardsKey) × Group) × A.VerifierKey
    Proof := (L.Link × L.LinkProof) ⊕ (Option (L.Link × L.LinkProof) × A.Proof)
    State := (Group → List (L.Link × L.LinkProof)) × A.State
    index := A.index.bind fun keys => .pure (keys.map (Argument.Keys.withGroups group))
    commitSafeguards := fun ck st safeguards => (A.commitSafeguards ck st safeguards).bind fun out => .pure (out.1, out.2.1, fun _ => [], out.2.2)
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st => fun
      | none => (L.renew pk.1.1 pk.1.2 (st.1 pk.1.2).length st.2).bind fun out => .pure (.inl (out.1, out.2.1), Function.update st.1 pk.1.2 ((out.1, out.2.1) :: st.1 pk.1.2), out.2.2)
      | some request => (A.prove pk.2 st.2 request).bind fun out => .pure (.inr ((st.1 pk.1.2).head?, out.1), st.1, out.2)
    verify := fun vk cm cm' => fun
      | none, .inl link => L.verifyLink vk.1.1 vk.1.2 cm cm' link.1 link.2
      | some request, .inr (none, π) => A.verify vk.2 cm cm' request π
      | some request, .inr (some link, π) => (L.verifyLink vk.1.1 vk.1.2 cm cm' link.1 link.2).bind fun a =>
          (L.verifyOn vk.2 cm cm' link.1 request π).bind fun b => .pure (a && b)
      | _, _ => .pure false }
/-- The same extractor: it reads the first commitments alone. -/
def extractor (E : Extractor A) : Extractor (L.argument group) := ⟨E.model, E.safeguards⟩
/-- A simulator with one more move: it makes a link, and is told the group alone. -/
structure Simulator (Shown : Type) extends Preprocessing.Simulator A Shown where
  renew : Group → State → PMF ((L.Link × L.LinkProof) × State)
variable {L} in
def Simulator.linked (S : L.Simulator Shown) : Preprocessing.Simulator (L.argument group) (Option Shown) where
  State := (Group → List (L.Link × L.LinkProof)) × S.State
  start := S.start.map (Option.map fun started => ((started.1.1.withGroups group, started.1.2), fun _ => [], started.2))
  answer st q := (S.answer st.2 q).map fun out => (out.1, st.1, out.2)
  prove st := fun
    | (key, some request), some shown => (S.prove st.2 (key, request) shown).map fun out => (.inr ((st.1 (group key)).head?, out.1), st.1, out.2)
    | (key, _), _ => (S.renew (group key) st.2).map fun out => (.inl out.1, Function.update st.1 (group key) (out.1 :: st.1 (group key)), out.2)
end LinkingByKey
/-- Each group has its own budget, which reads what was served under the group's keys; `turns` in all. -/
def byGroup (turns : ℕ) (budget : Group → Budget Key Request) : Budget Key Request := fun served x =>
  served.length < turns ∧ budget (group x.1) (served.filter (group ·.1 = group x.1)) x
variable (A) in
/-- **The primitive with links by key**: the seven steps up to N requests for each group, and with links up to N requests between a group's links; in both, `turns` in all, which may be fewer than a group's N. -/
structure IsArgumentWithLinksByKey (L : LinkingByKey A Group) (N links : Group → ℕ) (turns : ℕ) (E : Extractor A) (S : L.Simulator Shown) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  core : IsArgument R A (byGroup group turns fun g => upTo (N g)) E S.toSimulator α β ε ζ
  linked : IsArgument R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (L.extractor group E) (S.linked group) α β ε ζ

/-! ## One group -/

/-- Links that serve all keys, as links of the one group. -/
def Linking.byKey (L : Linking A) : LinkingByKey A Unit := ⟨L.Link, L.LinkProof, fun keys _ _ => L.renew keys, fun keys _ => L.verifyLink keys, L.verifyOn⟩
def Linking.Simulator.byKey {L : Linking A} (S : L.Simulator Shown) : L.byKey.Simulator Shown := ⟨S.toSimulator, fun _ => S.renew⟩

/-! ## Steps 1 and 2 -/

structure Scheme.WithLinksByKey (lam : ℕ) (C : Claims) where
  derive : C.Spec → C.Par → C.PublicParameters
  argument : ∀ pp, Argument lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp)
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  linking : ∀ pp, LinkingByKey (argument pp) (Group pp)
  (requests links : ∀ pp, Group pp → ℕ)
  turns : C.Par → ℕ
variable {C : Claims} (X : Scheme.WithLinksByKey lam C) (Admits : C.Spec → C.Par → Prop) (E : ∀ pp, Extractor (X.argument pp)) (S : ∀ pp, (X.linking pp).Simulator (C.Shown pp))
  (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞)
/-- There is a key, each group has one, and each group may serve a request. -/
def Scheme.WithLinksByKey.CanServe (pp : C.PublicParameters) (par : C.Par) : Prop := (Nonempty (C.Key pp) ∧ (X.group pp).Surjective) ∧ 0 < X.turns par ∧ ∀ g, 0 < X.requests pp g
/-- **For all inputs** the properties hold, and for the admitted ones there are keys. -/
def Scheme.WithLinksByKey.IsSecure : Prop := ∀ spec par, let pp := X.derive spec par
  IsArgumentWithLinksByKey (C.relation pp) (X.argument pp) (X.group pp) (X.linking pp) (X.requests pp) (X.links pp) (X.turns par) (E pp) (S pp) α β ε ζ ∧
  (Admits spec par → (X.argument pp).GivesKeys ∧ X.CanServe pp par)
/-- The same with a provider that counts: it declines past a group's N or links, and past the turns of all. -/
def Scheme.WithLinksByKey.IsSecureCounting : Prop := ∀ spec par, let pp := X.derive spec par; let L := X.linking pp; let group := X.group pp
  let core := byGroup group (X.turns par) fun g => upTo (X.requests pp g); let linked := byGroup group (X.turns par) fun g => renewing (X.links pp g) (X.requests pp g) (X.turns par)
  (IsCountingArgument (C.relation pp) (X.argument pp) core (E pp) (S pp).toSimulator α β ε ζ ∧
    IsCountingArgument (C.relation pp).withLinks (L.argument group) linked (L.extractor group (E pp)) ((S pp).linked group) α β ε ζ) ∧
  (Admits spec par → (((X.argument pp).counting core).GivesKeys ∧ ((L.argument group).counting linked).GivesKeys) ∧ X.CanServe pp par)
/-- An argument with its links by key, extractor and simulator. -/
structure NamedByKey (lam : ℕ) (Key Model Safeguards Request Shown Group : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : LinkingByKey argument Group
  extractor : Extractor argument
  simulator : linking.Simulator Shown
/-- The indexer gives no keys. -/
def NamedByKey.refusing : NamedByKey lam Key Model Safeguards Request Shown Group := let X : Named lam Key Model Safeguards Request Shown := .refusing
  ⟨X.argument, ⟨Empty, Empty, nofun, nofun, nofun⟩, X.extractor, ⟨X.simulator.toSimulator, fun _ => nofun⟩⟩
/-- **The indexer's check**: keys only if it passes. -/
def NamedByKey.ifPasses (Passes : Prop) (keyed : Passes → NamedByKey lam Key Model Safeguards Request Shown Group) : NamedByKey lam Key Model Safeguards Request Shown Group :=
  if passes : Passes then keyed passes else .refusing
def NamedByKey.Secure (X : NamedByKey lam Key Model Safeguards Request Shown Group) (R : Relation Key Model Safeguards Request Shown) (group : Key → Group) (N links : Group → ℕ) (turns : ℕ) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  IsArgumentWithLinksByKey R X.argument group X.linking N links turns X.extractor X.simulator α β ε ζ
end CommitAndProve.Preprocessing
