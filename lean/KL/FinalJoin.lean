-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoin.lean: sites that join on the way, on one commitment to the weights and under all keys. Definitions. -/
import KL.YardOf
import KL.YardFront
import KL.KeysOnce
import KL.FinalOnceKits
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
/-- **Sites and safeguards by name**, of any number. The weights take the one-time program and tables of the first, a safeguard those of its keeper. A master (none: that of the weights) has room for so many first copies and links. -/
structure Joining where
  (Name Ward : Type)
  site : Name → Site
  ward : Name → Ward
  first : Name
  keeper : Ward → Name
  keeps : ∀ g, ward (keeper g) = g
  (firsts links : Option Ward → ℕ)
  /-- The most safeguards that begin, and the most copies that their masters have room for in all. -/
  (masters copies : ℕ)
  size : ℕ
namespace Joining
variable (J : Joining)
abbrev sets (i) := (J.site i).rooms
abbrev member (i) := (J.site i).member
abbrev Others : Type := ∀ i, (J.site i).Other
abbrev runBy (others : J.Others) : Joining := { J with site i := (J.site i).runBy (others i) }
/-- One vector of weights, and one for each safeguard. -/
def Weights : Type := {weights : ∀ i, (J.sets i).Weights // ∀ i, (weights i).1 = (weights J.first).1}
def Safeguard (g : J.Ward) : Type := {safeguard : ∀ i, J.ward i = g → (J.sets i).Safeguard // ∀ i e, (safeguard i e).1 = (safeguard _ (J.keeps g)).1}
abbrev Secrets : Type := J.Weights × ∀ g, J.Safeguard g
/-- **Counts by shares**: the sites that have joined fit the room of each master. -/
def Fits (l : List J.Name) : Prop := l.Nodup ∧ (∀ side, let own := l.filter fun i => ∀ g ∈ side, J.ward i = g; own.length ≤ J.firsts side ∧ (own.map (J.site · |>.budget.links)).sum ≤ J.links side) ∧
  let born := (l.map J.ward).dedup; born.length ≤ J.masters ∧ (born.map fun g => J.firsts (some g) + J.links (some g)).sum ≤ J.copies
abbrev Mode : Type := (Σ i, Option (J.member i).Places) ⊕ J.Name
omit J in
abbrev File : Type := (keyedTurns Unit).BatchFile ⊕ Option (Commitment × List ProofFiles)
/-- Nothing is shown at the start. A turn names a site: a batch, a link, or that it joins. -/
abbrev interfaceAsRun : Interface := (keyedTurns Unit).as J.Mode Unit File
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.Mode := ⟨Sum.elim (fun m => (J.member m.1).admits m.2) fun _ => (· = []), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
variable {J} (x : J.Secrets)
def Secrets.at (i) : (J.member i).Secrets := (x.1.1 i, (x.2 _).1 i rfl)

/-! ## The provers, at the tags of the one-time indexes -/
/-- A site's bytes with these tags. -/
def bytes (i) (model guard : Bytes) : (J.sets i).Seal := (J.sets i).own.stamped fun c => bif c then guard else model
/-- A site and a safeguard are named with the tag of the safeguard's index; the blank secrets are given. -/
abbrev campAt (blank : J.Secrets) (tag : Bytes) : Camp p128 := Camp.of (Site := J.Name × Bytes) (Guard := J.Ward × Bytes) (Safe := fun g => J.Safeguard g.1)
  (fun i => (J.site i.1).provider.toStaff.tagged.best.named ((J.sets i.1).namesTagged (bytes i.1 tag i.2))) (fun i => (J.site i.1).provider.links) (Prod.map J.ward id) (J.first, []) (Prod.map J.keeper id)
  (fun i (w : J.Weights) => w.1 i.1) blank.1 (fun i s => s.1 i.1 rfl) (fun g s => s.1 _ (J.keeps g.1)) (fun g => blank.2 g.1) (fun i => (J.site i.1).budget) (J.firsts ∘ Option.map (·.1)) (J.links ∘ Option.map (·.1)) J.masters J.copies J.size
variable (J) in
abbrev taggedFace : Interface := { Ride.Linked Unit ℕ with
  Mode := (Σ i : J.Name × Bytes, Option (Σ room, ((J.sets i.1).setup room).Places × Tag)) ⊕ J.Name × Bytes, Published := Unit, BatchFile := (Ride.Linked Unit ℕ).BatchFile ⊕ Option (Commitment × List ProofFiles) }
def provers (tag : Bytes) : Service J.taggedFace := ((campAt x tag).real fun _ _ _ => True).service (x.1, fun g => x.2 g.1)
def simulatorAt (tag : Bytes) : ServiceSimulator J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := let Y := (campAt x tag).shade fun _ _ _ => True
  ServiceSimulator.extend (I := J.taggedFace) (Y.program Y.blank).simulator (Star.same _).remembering

/-! ## What the indexes add -/
variable (J)
abbrev makeOne (i) := Guarded.makeOne ((J.sets i).setup 0).kernel ((J.sets i).setup 0).onceFrame
def indexes : Indexes p128 Unit := ⟨[()], fun _ => Guarded.stack ((J.sets J.first).setup 0).kernel false, fun _ => ((J.sets J.first).setup 0).onceFrame false⟩
/-- **The first step** makes the index of the weights' one-time program. -/
def making : DeterministicOracleAlgorithm (Unit → Indexed Tag) := do let model ← J.makeOne J.first false; pure fun _ => model
variable {J}
def tagOf (i : J.Name) (made : Indexed Tag) : Bytes := ((J.sets i).setup 0).kernel.tagsOf (fun _ => made) true
abbrev adder (model : Unit → Indexed Tag) (i : J.Name) (guard : Indexed Tag) := let b := bytes i (J.indexes.tags model ()) (tagOf i guard)
  (((J.sets i).sealingUnder b).stamped ((J.sets i).indexingUnder b) (J.sets i).named ℕ ((J.sets i).outer.stamp fun c => bif c then guard else model ())).withLinks (List ProofFiles)
variable (J)
/-- **Public programs**: a site that joins makes the indexes of its safeguard's one-time program and of its batches; its files get the openings and the packed seals. -/
def front : Front (J.taggedFace.also (Unit → Indexed Tag)) J.Mode Unit File where
  State := Σ model : Unit → Indexed Tag, (∀ i : J.Name, Option (Σ guard, (adder model i guard).Known)) × Indexed Tag
  fresh _ p := ((), ⟨p.2, fun _ => none, p.2 ()⟩)
  call σ
    | .inr i => do let made ← (J.sets i).outer.make; pure (.inr (i, tagOf i (made true)), ⟨σ.1, σ.2.1, made true⟩)
    | .inl ⟨i, move⟩ => pure ((σ.2.1 i).elim (.inl ⟨(i, []), move.map fun m => ⟨m.1, m.2, someTag⟩⟩) fun k => .inl ⟨(i, tagOf i k.1), (adder σ.1 i k.1).mode k.2 move⟩, σ)
  file σ
    | .inr i, .inr (some y) => do let A := adder σ.1 i.1 σ.2.2; let k ← A.start y.1 y.2; pure (.inr (some (y.1, A.shows y.2 k)), id, ⟨σ.1, update σ.2.1 i.1 (some ⟨σ.2.2, k⟩), σ.2.2⟩)
    | .inl ⟨i, move⟩, .inl f => (σ.2.1 i.1).elim (pure (.inl none, id, σ)) fun k => do let z ← (adder σ.1 i.1 k.1).file k.2 move f; pure (.inl z.1, z.2, σ)
    | _, _ => pure (.inr none, id, σ)
  part f := f.elim Beside.keyedPart fun _ => id
variable {J}
def route : J.Mode → List ClientRequest → J.Mode
  | .inl ⟨i, move⟩, requests => .inl ⟨i, (J.member i).route (x.at i) move requests⟩
  | .inr i, _ => .inr i
def scores : Labels J.Mode (Option ℕ) := { Member.classes with label := Sum.elim (fun m => (J.member m.1).score (x.at _) m.2) fun _ _ => none }
def unruled : Service J.interface := routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun)
  (Service.fronted J.front (.after J.making.asExperimentStep fun model => provers x (J.indexes.tags model ())) :) (scores x))
/-- **The simulator** knows no secret but its own, and no name ahead. -/
def simulator : ServiceSimulator J.interface (J.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := J.interfaceAsRun) (ServiceSimulator.grading (I := J.interfaceAsRun) (J.front.simulator (J.indexes.simulator id fun tags => simulatorAt x (tags ())) :) Member.classes)
/-- **The leak**: that of the site. To join tells nothing but the name. -/
def leak : VerifiableInference.Batch J.Mode → PMF ((J.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | ⟨.inl m, members⟩ => ((J.member m.1).leak (x.at _) ⟨m.2, members⟩).map fun told => ((.inl ⟨m.1, told.1.1⟩, told.1.2), told.2)
  | batch@⟨.inr i, _⟩ => PMF.pure ((.inr i, batch.corrupted.map fun _ => none, none), none)
/-- The sites that joined in these turns, with their first files. -/
def joined (l : List (VerifiableInference.Shown J.interfaceAsRun)) : List (J.Name × Commitment × List ProofFiles) := l.filterMap fun | (.inr i, .inr (some y), _) => some (i, y) | _ => none
def ownTurn (i : J.Name) : VerifiableInference.Shown J.interfaceAsRun → Option (VerifiableInference.Shown (keyedTurns (J.sets i).Places))
  | (.inl ⟨j, move⟩, .inl file, packages) => if e : j = i then some (e ▸ move, file, packages) else none | _ => none
def ownTurns (l : List (VerifiableInference.Shown J.interfaceAsRun)) (i : J.Name) := l.mapIdx fun t b => if i ∈ (joined (l.take t)).map (·.1) then ownTurn i b else none
/-- The turns of a site from its first on. -/
def own (view : ServiceView J.interfaceAsRun) (i) (first : Commitment × List ProofFiles) : ServiceView (keyedTurns (J.sets i).Places) := let turns := ownTurns view.batches i
  { commitment := first.1, published := first.2, batches := turns.filterMap id
    parts := view.parts.filterMap fun a => if turns[a.1]?.join.isSome then some ((turns.take a.1).countP (·.isSome), a.2) else none }
/-- A site is taken just if it fits; before that its turns are refused. From then on it serves as alone, on the one commitment to the weights and on that of its safeguard. -/
def Served (hash : Hash) (asked : ServiceView J.interface) : Prop := let view := asRun asked
  (∀ t i f p, view.batches[t]? = some (.inr i, f, p) → ∃ y, f = .inr y ∧ (y.isSome ↔ J.Fits ((joined (view.batches.take t)).map (·.1) ++ [i]))) ∧
  (∀ t m f p, view.batches[t]? = some (.inl m, f, p) → f.isLeft ∧ (m.1 ∉ (joined (view.batches.take t)).map (·.1) → f = .inl none)) ∧
  (∀ y ∈ joined view.batches, (J.site y.1).provider.AsRunBy (J.site y.1).budget (x.at y.1).2 (x.at y.1).1 hash (J.sets y.1).outer (Final.Provider.Opens (setup := (J.sets y.1).setup 0) (x.at y.1).2 (x.at y.1).1 hash) (own view y.1 y.2) ∧
    ∀ z ∈ joined view.batches, y.2.1 = z.2.1 ∧ (J.ward y.1 = J.ward z.1 → y.2.2.map (·.safeguardCommitment) = z.2.2.map (·.safeguardCommitment))) ∧
  ∀ shown ∈ asked.batches, shown.2.1.1.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = shown.1
end Joining
end KL.Final
