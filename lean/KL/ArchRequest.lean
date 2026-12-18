-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequest.lean: parts of a key's name leave it. One part comes with the request, another with the proof, and one key serves all names of a room. Over any argument of KL/KeyedNotion, with links and with links by key. Definitions.
Limits. The law of the place is public and follows room and request alone. The place shows in each proof. No size is stated. -/
import KL.KeyedGByKey
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown Room Asked Group : Type}

/-- **What the keys of a room hold**: a part for each room, from which the name gives back each key. -/
structure RoomKeys (A : Argument lam Key Model Safeguards Request) (room : Key → Room) where
  (Prover Verifier : Room → Type)
  made : A.Keys → ∀ ρ, Prover ρ × Verifier ρ
  prover : ∀ name, Prover (room name) → A.ProverKey
  verifier : ∀ name, Verifier (room name) → A.VerifierKey
/-- The indexer's keys are those that the parts give back. -/
def RoomKeys.Faithful {A : Argument lam Key Model Safeguards Request} {room : Key → Room} (P : RoomKeys A room) : Prop :=
  ∀ f keys, some keys ∈ (A.index.run f).support → ∀ name, (P.prover name (P.made keys (room name)).1, P.verifier name (P.made keys (room name)).2) = keys.2 name

/-- **How a request names a key below**: by its own words and a place. -/
structure Moves (Key Request Room Asked : Type) where
  Place : Type
  room : Key → Room
  key : Place → Asked → Key
  request : Asked → Request
  /-- The verifier's own test of the request. -/
  allows : Room → Asked → Prop
  /-- The law of the place: a number up to a bound is drawn, and names a place in the room. With bound 0 it is a rule. -/
  draws : Room → Asked → ℕ
  place : Room → Asked → ℕ → Place
  stays : ∀ ρ x r, room (key (place ρ x r) x) = ρ
namespace Moves
variable (X : Moves Key Request Room Asked) {A : Argument lam Key Model Safeguards Request} (P : RoomKeys A X.room)
/-- One pair of keys for each room. -/
def keys (below : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (Room → (Σ ρ, P.Prover ρ) × Σ ρ, P.Verifier ρ) := (below.1, fun ρ => (⟨ρ, (P.made below ρ).1⟩, ⟨ρ, (P.made below ρ).2⟩))
/-- The place lies in the key's room and the request is allowed; then the check below runs, under the key that place and request name. -/
def check (vk : Σ ρ, P.Verifier ρ) (x : Asked) (place : X.Place) (below : A.VerifierKey → OracleAlgorithm lam Bool) : OracleAlgorithm lam Bool :=
  if fits : X.room (X.key place x) = vk.1 ∧ X.allows vk.1 x then below (P.verifier _ (fits.1 ▸ vk.2)) else .pure false
/-- **The argument.** Commit keys, commitments, openings and step 5 stay. The prover draws the place, and the proof names it. -/
def argument : Argument lam Room Model Safeguards Asked :=
  { A with
    ProverKey := Σ ρ, P.Prover ρ
    VerifierKey := Σ ρ, P.Verifier ρ
    Proof := X.Place × A.Proof
    index := A.index.bind fun below => .pure (below.map (X.keys P))
    prove := fun pk st x => .sample (X.draws pk.1 x) fun r => let place := X.place pk.1 x r
      (A.prove (P.prover (X.key place x) ((X.stays ..).symm ▸ pk.2)) st (X.request x)).bind fun out => .pure ((place, out.1), out.2)
    verify := fun vk cm cm' x π => X.check P vk x π.1 fun key => A.verify key cm cm' (X.request x) π.2 }
def extractor (E : Extractor A) : Extractor (X.argument P) := ⟨E.model, E.safeguards⟩
/-- **The simulator** draws the place by the public law. -/
def simulator (S : Simulator A Shown) : Simulator (X.argument P) Shown :=
  { S with
    start := S.start.map (Option.map fun started => ((X.keys P started.1.1, started.1.2), started.2))
    prove := fun st x shown => (PMF.uniformOfFintype (Fin (X.draws x.1 x.2 + 1))).bind fun r => let place := X.place x.1 x.2 r
      (S.prove st (X.key place x.2, X.request x.2) shown).map fun out => ((place, out.1), out.2) }
/-- Links stay. -/
def linking (L : Linking A) : Linking (X.argument P) :=
  { L with verifyOn := fun vk cm cm' link x π => X.check P vk x π.1 fun key => L.verifyOn key cm cm' link (X.request x) π.2 }
def byKey (L : LinkingByKey A Group) : LinkingByKey (X.argument P) Group :=
  { L with verifyOn := fun vk cm cm' link x π => X.check P vk x π.1 fun key => L.verifyOn key cm cm' link (X.request x) π.2 }
/-- **The new relation beside the old.** What is right below at any place is right in the room. What is right and taken in a room is allowed, and is right and taken at each place that may be drawn, where it shows the same. -/
structure Carries (R : Relation Key Model Safeguards Request Shown) (R' : Relation Room Model Safeguards Asked Shown) : Prop where
  sound : ∀ place x model safeguards, let name := X.key place x; X.allows (X.room name) x → R.holds name model safeguards (X.request x) → R'.holds (X.room name) model safeguards x
  served : ∀ ρ x model safeguards, R'.holds ρ model safeguards x → R'.takes ρ x → X.allows ρ x ∧ ∀ r ≤ X.draws ρ x, let name := X.key (X.place ρ x r) x
    R.holds name model safeguards (X.request x) ∧ R.takes name (X.request x) ∧ R.shown name model safeguards (X.request x) = R'.shown ρ model safeguards x
end Moves
def Named.moved (N : Named lam Key Model Safeguards Request Shown) (X : Moves Key Request Room Asked) (P : RoomKeys N.argument X.room) : Named lam Room Model Safeguards Asked Shown :=
  ⟨X.argument P, X.linking P N.linking, X.extractor P N.extractor, ⟨X.simulator P N.simulator.toSimulator, N.simulator.renew⟩⟩
def NamedByKey.moved (N : NamedByKey lam Key Model Safeguards Request Shown Group) (X : Moves Key Request Room Asked) (P : RoomKeys N.argument X.room) : NamedByKey lam Room Model Safeguards Asked Shown Group :=
  ⟨X.argument P, X.byKey P N.linking, X.extractor P N.extractor, ⟨X.simulator P N.simulator.toSimulator, N.simulator.renew⟩⟩
end CommitAndProve.Preprocessing
