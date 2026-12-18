-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedByKeySound.lean: binding and soundness at picked inputs (KL/PickedNotion) with links by key, and the step to them from games on digests. A provider that counts has the same keys, checks and extractor (Argument.counting_acceptsAll), so nothing is stated apart for it. -/
import KL.PickedByKey
import KL.PickedCheats
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ}
namespace HashedByKey
variable {C : Claims} (X : HashedByKey lam C)
/-- **Binding and soundness with spec and parameters picked after queries**, for the seven steps and with links by key. -/
structure IsSound (E : X.toFamily.Extractor) (β ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  binding : X.onInputs.Binding (E <| X.at' ·) β
  soundness : X.onInputs.Soundness (C.relation <| X.at' ·) (E <| X.at' ·) ε
  linked : (X.onInputs.byKey (X.group <| X.at' ·) (X.linking <| X.at' ·)).Soundness (fun input => (C.relation (X.at' input)).withLinks) (fun _ digests => (X.linking _ digests).extractor (X.group _) (E _ digests)) ε
/-- Step 2 draws no coins. The admitted inputs get keys, each group has one, and each group may serve a request. -/
def GivesKeys (Admits : C.Spec → C.Par → Prop) : Prop := ∀ spec par f, let pp := X.derive spec par
  ∃ digests, (X.digests pp).run f = .pure digests ∧ (Admits spec par → PrCoins f (X.argument pp digests).index {none} = 0 ∧ (Nonempty (C.Key pp) ∧ (X.group pp).Surjective) ∧ 0 < X.turns par ∧ ∀ g, 0 < X.requests pp g)
/-- **The primitive with links by key**, with all picks after queries. -/
structure IsSecure (S : ∀ pp digests, Trace lam → (X.linking pp digests).Simulator (C.Shown pp)) (Admits : C.Spec → C.Par → Prop) (E : X.toFamily.Extractor) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  givesKeys : X.GivesKeys Admits
  isSound : X.IsSound E β ε
  servesAndHides : X.ServesAndHides S α ζ
end HashedByKey
variable {Key Model Safeguards Request Shown Group : Type}
/-- NamedAfter, with links by key. -/
structure ByKeyAfter (lam : ℕ) (Key Model Safeguards Request Shown Group : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : LinkingByKey argument Group
  extractor : Extractor argument
  simulator : Trace lam → linking.Simulator Shown
/-- **The indexer's check**: keys only if it passes. -/
def ByKeyAfter.ifPasses (Passes : Prop) (keyed : Passes → ByKeyAfter lam Key Model Safeguards Request Shown Group) : ByKeyAfter lam Key Model Safeguards Request Shown Group :=
  if passes : Passes then keyed passes else let none : NamedByKey lam Key Model Safeguards Request Shown Group := .refusing; ⟨none.argument, none.linking, none.extractor, fun _ => none.simulator⟩
theorem ByKeyAfter.ifPasses_pos {Passes : Prop} {keyed : Passes → ByKeyAfter lam Key Model Safeguards Request Shown Group} (passes : Passes) : ifPasses Passes keyed = keyed passes := dif_pos passes
/-- The scheme that has such an argument at all public parameters and digests. -/
def ByKeyAfter.scheme {C : Claims} (derive : C.Spec → C.Par → C.PublicParameters) {Digests Group : C.PublicParameters → Type} (digests : ∀ pp, OracleAlgorithm lam (Digests pp)) (group : ∀ pp, C.Key pp → Group pp)
    (made : ∀ pp, Digests pp → ByKeyAfter lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp) (Group pp)) (requests links : ∀ pp, Group pp → ℕ) (turns : C.Par → ℕ) : HashedByKey lam C :=
  { derive, Digests, digests, Group, group, requests, links, turns, argument pp d := (made pp d).argument, linking pp d := (made pp d).linking }
end CommitAndProve.Preprocessing
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve CommitAndProve.Preprocessing
section
variable {Key Model Safeguards Request Shown Group U V W X : Type} (M : ByKeyAfter 256 Key Model Safeguards Request Shown Group) (R : Relation Key Model Safeguards Request Shown) (group : Key → Group)
/-- Falls, with links by key: commit proofs lose one game, openings two others, proofs a fourth. -/
def FallsByKey (most loud all : ℕ) (Ok : Hash → Prop) (Alone : Hash → List Commitment → QueryLog → U → Prop) (Other : Hash → List Commitment → QueryLog → V → Prop) (Other' : Hash → List Commitment → QueryLog → W → Prop)
    (Bad : Hash → List Commitment → QueryLog → X → Prop) : Prop := let A := M.argument
  ∃ (Held : Type) (step : OracleAlgorithm 256 Held) (keysOf : Held → Option A.Keys), (A.index = step.bind fun made => .pure (keysOf made)) ∧ Pays step loud all ∧
    ∃ name : A.Commitment → A.Commitment → List Commitment, (∀ c c', (name c c').length ≤ most) ∧
      let Loses {Answer W : Type} (judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool) (Wrong : Option Model → Option Safeguards → Answer → Prop) (Bad : Hash → List Commitment → QueryLog → W → Prop) :=
        ∃ sent : Held → A.Commitment → A.Commitment → QueryLog → Answer → Option W, ∀ hash, Ok hash → ∀ made ∈ (step.run hash).support, ∀ keys ∈ keysOf made, ∀ cm cm' log x, true ∈ ((judge keys cm cm' x).run hash).support →
          Wrong (M.extractor.model keys.1.1 cm log) (M.extractor.safeguards keys.1.2 cm' log) x → ∃ y ∈ sent made cm cm' log x, Bad hash (name cm cm') log y
      (Loses (fun keys cm _ π => A.verifyModel keys.1.1 cm π) (fun model _ _ => model = none) Alone ∧ Loses (fun keys _ cm' π => A.verifySafeguards keys.1.2 cm' π) (fun _ safeguards _ => safeguards = none) Alone) ∧
      (Loses (fun keys cm _ (x : _ × _) => A.opensModel keys.1.1 cm x.1 x.2) (fun model _ x => model ≠ some x.1) Other ∧ Loses (fun keys _ cm' (x : _ × _) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ safeguards x => safeguards ≠ some x.1) Other') ∧
      Loses (fun keys => (M.linking.argument group).acceptsAll (keys.withGroups group)) (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.withLinks.holds x.1 m s x.2.2.1) Bad
variable {R group}
theorem FallsByKey.ifPasses {Passes keyed most loud all Ok Alone Other Other' Bad} (k : ∀ passes : Passes, FallsByKey (U := U) (V := V) (W := W) (X := X) (keyed passes) R group most loud all Ok Alone Other Other' Bad) :
    FallsByKey (.ifPasses Passes keyed) R group most loud all Ok Alone Other Other' Bad := by
  unfold ByKeyAfter.ifPasses; split; · exact k _
  exact ⟨Unit, .pure (), fun _ => none, rfl, Asks.mono (Asks.done _) (Nat.zero_le _) (Nat.zero_le _), nofun, nofun, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩
end
/-- **Binding and soundness at picked inputs, with links by key**, from four games on digests. -/
theorem soundByKey {Input : Type} {Key Model Safeguards Request Shown Group Digests : Input → Type} {digests : ∀ i, OracleAlgorithm 256 (Digests i)} {made : ∀ i, Digests i → ByKeyAfter 256 (Key i) (Model i) (Safeguards i) (Request i) (Shown i) (Group i)}
    {R : ∀ i, Relation (Key i) (Model i) (Safeguards i) (Request i) (Shown i)} {group : ∀ i, Key i → Group i} {U V W X most Alone Other Other' Bad a b c d s s' loud all} {β ε : ℕ → ℝ≥0∞}
    (alone : Game most (X := U) Alone a) (opens : Game most (X := V) Other b) (opens' : Game most (X := W) Other' c) (game : Game most (X := X) Bad d) (first : ∀ i, Pays (digests i) s s')
    (each : ∀ i x, FallsByKey (made i x) (R i) (group i) most loud all (fun hash => x ∈ ((digests i).run hash).support) Alone Other Other' Bad)
    (le : ∀ q, let l := q + (s + loud); let n := q + (s' + all); (a l n ≤ β q ∧ b l n ≤ β q ∧ c l n ≤ β q) ∧ d l n ≤ ε q) :
    let F : Family 256 Key Model Safeguards Request := ⟨Digests, digests, fun i d => (made i d).argument⟩; let E i d := (made i d).extractor
    F.Binding E (fun a b => β (a + b)) ∧ F.Soundness R E (fun a b => ε (a + b)) ∧
      (F.byKey group fun i d => (made i d).linking).Soundness (R · |>.withLinks) (fun i d => (made i d).linking.extractor (group i) (E i d)) fun a b => ε (a + b) := by
  refine ⟨⟨cheats alone first (fun i d => ?_) (le · |>.1.1), cheats alone first (fun i d => ?_) (le · |>.1.1), cheats opens first (fun i d => ?_) (le · |>.1.2.1), cheats opens' first (fun i d => ?_) (le · |>.1.2.2)⟩,
    cheats game first (fun i d => ?_) (le · |>.2), cheats game first (fun i d => ?_) (le · |>.2)⟩ <;>
    obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := each i d
  exacts [⟨_, step, keysOf, index, pays, name, a, few, ka⟩, ⟨_, step, keysOf, index, pays, name, b, few, kb⟩, ⟨_, step, keysOf, index, pays, name, c, few, kc⟩, ⟨_, step, keysOf, index, pays, name, e, few, ke⟩,
    ⟨_, step, keysOf, index, pays, name, fun made cm cm' log x => f made cm cm' log (x.1, x.2.1, some x.2.2.1, .inr (none, x.2.2.2)), few, fun hash ok made m keys n cm cm' log x yes no =>
      kf hash ok made m keys n cm cm' log _ yes fun ⟨m, u, s, v, right⟩ => no ⟨m, u, s, v, right _ rfl⟩⟩,
    ⟨_, step, fun made => (keysOf made).map (·.withGroups (group i)), (congrArg (OracleAlgorithm.bind · _) index).trans (Preprocessing.Proof.bind_assoc ..), pays, name, f, few, fun hash ok made m keys n => by
      obtain ⟨own, e, rfl⟩ := Option.map_eq_some_iff.1 n; exact kf hash ok made m own e⟩]
end KL.Picked
