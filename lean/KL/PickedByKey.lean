-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedByKey.lean: KL/PickedHides with links by key (KL/KeyedGByKey) and with a provider that counts (KL/KeyedGCount). Definitions only; the limits of these files hold. -/
import KL.PickedHides
import KL.KeyedGByKey
noncomputable section
set_option autoImplicit false
open scoped ENNReal
namespace CommitAndProve.Preprocessing
namespace Family
variable {lam : ℕ} {Input : Type} {Key Model Safeguards Request Shown Group : Input → Type} (F : Family lam Key Model Safeguards Request)
  (R : ∀ input, Relation (Key input) (Model input) (Safeguards input) (Request input) (Shown input)) (budget : ∀ input, Budget (Key input) (Request input))
/-- The same family with links by key. -/
def byKey (group : ∀ input, Key input → Group input) (L : ∀ input digests, LinkingByKey (F.argument input digests) (Group input)) : Family lam Key Model Safeguards fun input => Option (Request input) :=
  ⟨F.Digests, F.digests, fun input digests => (L input digests).argument (group input)⟩
/-- The same family with providers that count. -/
def counting : Family lam Key Model Safeguards Request := ⟨F.Digests, F.digests, fun input digests => (F.argument input digests).counting (budget input)⟩
/-- **Completeness where the provider counts**: any number of requests, each served or declined as the budget says. -/
def CompletenessCounting (α : ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : (F.counting budget).Picker R (fun _ => anyNumber) tI tW tV),
  mean picker (fun _ _ keys choice _ f => PrCoins f (openExp (.under keys) choice.model choice.safeguards) {some false}) ≤ α ∧
  mean picker (fun input digests keys choice _ f => PrCoins f (choice.real keys) {out | ∃ v ∈ out, ¬ServedOrDeclined (F.argument input digests) (budget input) f v}) ≤ α
/-- Completeness and zero knowledge, where the asker keeps the count and where the provider does. -/
structure ServesAndHides (S : F.Simulator Shown) (α : ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  completeness : F.Completeness R budget α
  zeroKnowledge : F.ZeroKnowledge R budget S ζ
  completenessCounting : F.CompletenessCounting R budget α
  zeroKnowledgeCounting : (F.counting budget).ZeroKnowledge R (fun _ => anyNumber) (fun input digests asked => (S input digests asked).counting (budget input)) ζ
end Family

/-- HashedScheme, with links by key. -/
structure HashedByKey (lam : ℕ) (C : Claims) extends Family lam C.Key C.Model C.Safeguards C.Request where
  derive : C.Spec → C.Par → C.PublicParameters
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  linking : ∀ pp digests, LinkingByKey (argument pp digests) (Group pp)
  (requests links : ∀ pp, Group pp → ℕ)
  turns : C.Par → ℕ
namespace HashedByKey
variable {lam : ℕ} {C : Claims} (X : HashedByKey lam C)
abbrev at' (input : C.Spec × C.Par) : C.PublicParameters := X.derive input.1 input.2
/-- The family over the two inputs. -/
def onInputs : Family lam (C.Key <| X.at' ·) (C.Model <| X.at' ·) (C.Safeguards <| X.at' ·) (C.Request <| X.at' ·) :=
  ⟨(X.Digests <| X.at' ·), (X.digests <| X.at' ·), (X.argument <| X.at' ·)⟩
/-- **Completeness and zero knowledge with inputs and secrets picked after queries**, for the seven steps and with links by key. -/
def ServesAndHides (S : ∀ pp digests, Trace lam → (X.linking pp digests).Simulator (C.Shown pp)) (α : ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  let R input := C.relation (X.at' input); let group input := X.group (X.at' input)
  X.onInputs.ServesAndHides R (fun input => byGroup (group input) (X.turns input.2) fun g => upTo (X.requests _ g)) (fun _ digests asked => (S _ digests asked).toSimulator) α ζ ∧
  (X.onInputs.byKey group (X.linking <| X.at' ·)).ServesAndHides (R · |>.withLinks) (fun input => byGroup (group input) (X.turns input.2) fun g => renewing (X.links _ g) (X.requests _ g) (X.turns input.2))
    (fun input digests asked => (S _ digests asked).linked (group input)) α ζ
end HashedByKey
/-- A scheme of KL/KeyedGByKey hashes nothing in step 2. -/
def Scheme.WithLinksByKey.hashed {lam : ℕ} {C : Claims} (X : Scheme.WithLinksByKey lam C) : HashedByKey lam C :=
  { X with Digests _ := Unit, digests _ := .pure (), argument pp _ := X.argument pp, linking pp _ := X.linking pp }
end CommitAndProve.Preprocessing
