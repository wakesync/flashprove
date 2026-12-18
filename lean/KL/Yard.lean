-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Yard.lean: sites that join on the way, each with copies of its own on the master of the weights and on the master of its safeguard; the simulator's program. Definitions. -/
import KL.KeysLinked
import KL.KitsTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
/-- One side of Kits.Life: a word with a tail, and copies that a first proof or a link ties to it. It reads no string. -/
structure Lode (Tail : Type) where
  (Root Drawn : Type)
  blank : Root
  draw : RA Drawn
  Secret : Bool → Type
  whole : ∀ link, Committed ℕ (Secret link)
  committer : ∀ link, Root → Drawn → (whole link).Prover
  Fit : Root → Drawn → Data → Prop
  part : Bool → Committed ℕ Unit
  put : Tail → Drawn → Drawn
  word : Root → Tail → ℕ → Bytes
  answer : Root → Tail → Bytes → Bytes
  copy : Root → Drawn → ℕ → Bytes
  tries : Bool → Root → Tail → Drawn → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes))
  asked : Bool → Tosses → List (List ℕ)
variable {V Report Tail : Type}
namespace Lode
variable (A : Lode Tail) (trees leaves : ℕ)
abbrev store (link : Bool) : Store := ⟨A.Secret link, A.Root, A.Drawn, A.whole link, A.draw, A.committer link, A.blank, A.Fit⟩
def prover (link : Bool) (x : A.Root) (t : Tail) (d : A.Drawn) : (filled (A.part link)).Prover := ⟨(), (A.word x t, A.answer x t), fun _ _ place => ([], A.copy x d place), fun _ _ => A.tries link x t d⟩
/-- A fresh copy on this master. -/
def make (link : Bool) (x : A.Root) (μ : Master Tail) : RA (A.store false).Made := (withSalts A.draw trees leaves 32).bind fun d =>
  ((filled (A.part link)).salted.release [] ((A.prover link x μ.1 d.1).salted (μ.onto d.2))).asExperimentStep.bind fun a => .done (d, a)
/-- The tail covers all that so many first proofs and links open. -/
def Covers (x : A.Root) (firsts links : ℕ) : Prop := ∀ (τ : Fin firsts → Tosses) (τ' : Fin links → Tosses) (z : Digest), ∃ π : Equiv.Perm Tail, ∀ t,
  (∀ place, (∃ i, place ∈ (A.asked false (τ i)).flatten) ∨ (∃ i, place ∈ (A.asked true (τ' i)).flatten) → A.word x t place = A.word A.blank (π t) place) ∧ A.answer x t (digestBytes z) = A.answer A.blank (π t) (digestBytes z)
end Lode
/-- Sites and safeguards by name, of any number. A master (none names that of the weights) has room for so many first copies and links. -/
structure Yard (V Report Tail : Type) where
  (Site Guard : Type)
  model : Lode Tail
  guard : Guard → Lode Tail
  ward : Site → Guard
  desk : ∀ i, Desk (model.Root × (guard (ward i)).Root) (model.Drawn × (guard (ward i)).Drawn) V Report
  pieces : Site → List Bytes
  budget : Site → LinkBudget
  (firsts links : Option Guard → ℕ)
  /-- The most masters of safeguards, and the most copies that they have room for in all. -/
  (masters copies : ℕ)
  verdictOf : Report → Option V
  second : ℕ
  (trees leaves : ℕ)
namespace Yard
variable (Y : Yard V Report Tail)
abbrev Secrets : Type := Y.model.Root × ∀ g, (Y.guard g).Root
def blank : Y.Secrets := (Y.model.blank, fun g => (Y.guard g).blank)
/-- **Counts by shares**: the sites that have joined fit the room of each master. -/
def Fits (l : List Y.Site) : Prop := l.Nodup ∧ (∀ side, let own := l.filter fun i => ∀ g ∈ side, Y.ward i = g; own.length ≤ Y.firsts side ∧ (own.map (Y.budget · |>.links)).sum ≤ Y.links side) ∧
  let born := (l.map Y.ward).dedup; born.length ≤ Y.masters ∧ (born.map fun g => Y.firsts (some g) + Y.links (some g)).sum ≤ Y.copies
/-- A site's batches are those of one key. -/
abbrev keys (i : Y.Site) : Keys V Report := ⟨1, Y.model.store false, fun _ => (Y.guard (Y.ward i)).store false, fun _ => Y.desk i, Y.verdictOf, Y.pieces i, Y.second, Y.trees, Y.leaves⟩
abbrev at' (x : Y.Secrets) (i : Y.Site) : (Y.keys i).Secrets := (x.1, fun _ => x.2 (Y.ward i))
/-- A turn names a site: a batch, a link, or that it joins. -/
abbrev face : Interface := { Ride.Linked Unit Report with
  Mode := (Σ i, Option (Y.desk i).Mode) ⊕ Y.Site, Published := Unit, BatchFile := (Ride.Linked Unit Report).BatchFile ⊕ Option (Commitment × List ProofFiles) }
variable [Fintype Tail] [Nonempty Tail]
/-- Fresh copies of both words. -/
def copiesOn (x : Y.Secrets) (i : Y.Site) (link : Bool) (μ ν : Master Tail) : RA (Y.keys i).Kept := (Y.model.make Y.trees Y.leaves link x.1 μ).bind fun a =>
  ((Y.guard (Y.ward i)).make Y.trees Y.leaves link (x.2 _) ν).bind fun b => (drawString (Y.pieces i)).asExperimentStep.bind fun s => .done (s, a, fun _ => b)
def files {i} (y : (Y.keys i).Kept) : List ProofFiles := Life.Kept.files (y.1, y.2.1.2, (y.2.2 0).2)
omit Y [Fintype Tail] [Nonempty Tail] in
/-- What all worlds keep: masters, the sites that joined with their turns and copies, and for each turn the site and number of its batch. -/
structure Soil (Site Guard Tail : Type) (Kept Own : Site → Type) where
  first : Master Tail
  late : Guard → Option (Master Tail)
  joined : List Site
  site : ∀ i, Option (List Served × Kept i × Own i)
  who : List (Option (Site × ℕ))
  /-- Copies of the weights have numbers: first copies as they come, then links as they come. These are the links so far, each site's copy, and the copy of each turn. -/
  links : ℕ := 0
  copy : Site → ℕ := fun _ => 0
  upon : List ℕ := []
abbrev Ground (Own : Y.Site → Type) : Type := Soil Y.Site Y.Guard Tail (fun i => (Y.keys i).Kept) Own
variable {Y} {Own : Y.Site → Type} {X : Type}
def Ground.start : RA (Y.Ground Own) := (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => .done ⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩
/-- A turn, with the copies made at the secrets x. A batch is left to serve, which gets a further state. -/
def Ground.turn (σ : Y.Ground Own) (x : Y.Secrets) (none' : ∀ i, Own i) (count : ∀ i, Own i → ℕ) (u : X)
    (serve : ∀ i, (Y.keys i).Kept → Own i → (Y.desk i).Mode → RA ((Y.keys i).face.BatchFile × (ℕ → (Y.keys i).face.Package) × Own i × X)) : Y.face.Mode → RA (Y.face.BatchFile × (ℕ → Y.face.Package) × Y.Ground Own × X)
  | .inr i => if Y.Fits (σ.joined ++ [i]) then ((σ.late (Y.ward i)).elim (master Tail ((Y.guard (Y.ward i)).part false).anchor.2.leaves) .done).bind fun ν => (Y.copiesOn x i false σ.first ν).bind fun y =>
      .done (.inr (some (y.2.1.2.commitment, files Y y)), fun _ => none, ⟨σ.first, update σ.late (Y.ward i) (some ν), σ.joined ++ [i], update σ.site i (some ([], y, none' i)), σ.who ++ [none], σ.links, update σ.copy i σ.joined.length, σ.upon ++ [0]⟩, u)
    else .done (.inr none, fun _ => none, { σ with who := σ.who ++ [none], upon := σ.upon ++ [0] }, u)
  | .inl ⟨i, move⟩ => match σ.site i, σ.late (Y.ward i) with
    | some (turns, y, own), some ν => if (Y.budget i).Allows turns move then match move with
        | none => (Y.copiesOn x i true σ.first ν).bind fun y' => .done (.inl (some (.inr (files Y y'))), fun _ => none, { σ with site := update σ.site i (some (turns ++ [.link], y', own)), who := σ.who ++ [none], links := σ.links + 1, copy := update σ.copy i (Y.firsts none + σ.links), upon := σ.upon ++ [0] }, u)
        | some m => (serve i y own m).bind fun z =>
          .done (.inl (some (.inl z.1)), fun j => some (z.2.1 j), { σ with site := update σ.site i (some (turns ++ [.batch], y, z.2.2.1)), who := σ.who ++ [some (i, count i own)], upon := σ.upon ++ [σ.copy i] }, z.2.2.2)
      else .done (.inl none, fun _ => none, { σ with site := update σ.site i (some (turns ++ [.refused], y, own)), who := σ.who ++ [none], upon := σ.upon ++ [0] }, u)
    | _, _ => .done (.inl none, fun _ => none, { σ with who := σ.who ++ [none], upon := σ.upon ++ [0] }, u)
variable (Y)
/-- **The service.** -/
def service (x : Y.Secrets) : Service Y.face where
  State := Y.Ground fun _ => List (ProofFiles × List Bytes × List Report)
  start := Ground.start.bind fun σ => .done (default, (), σ)
  batch σ move requests := (σ.turn x (fun _ => []) (fun _ => List.length) () (fun i y own m => (((Y.keys i).service (Y.at' x i)).batch (y, own) ⟨0, m⟩ requests).bind fun z => .done (z.1, z.2.1, z.2.2.2, ())) move).bind fun z =>
    .done (z.1, z.2.1, z.2.2.1)
  part σ t _ := .done (σ.who[t]?.join.bind fun w => (σ.site w.1).bind fun s => s.2.2[w.2]?, σ)
/-- **The simulator's program** at the secrets z; the simulator takes the blank ones. Each copy of the weights has a table for the seals that it lays. -/
def program (z : Y.Secrets) : Program Y.face (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := (Y.Ground fun i => List (Draft (Y.keys i).Outcome × Option (List Bytes))) × (ℕ → VerifiableInference.Table)
  laid σ := firstOf fun e : Fin (Y.firsts none - 1 + 1 + Y.links none) => σ.2 e
  start := Ground.start.bind fun σ => .done (default, (), σ, fun _ _ => none)
  batch σ move requests told := σ.1.turn z (fun _ => []) (fun _ => List.length) σ.2 (fun i y own m => ((Y.keys i).draft (Y.at' z i) y ⟨0, m⟩).bind fun d =>
    let u := (Y.keys i).fitting (σ.2 (σ.1.copy i), own) ⟨0, m⟩ d requests (told.getD default); .done (u.1, u.2.1, u.2.2.2, update σ.2 (σ.1.copy i) u.2.2.1)) move
  part σ t _ told := match σ.1.who[t]?.join, told with
    | some (i, number), some reports => (σ.1.site i).elim (.done (none, σ)) fun s => ((Y.keys i).opening (σ.2 (σ.1.upon.getD t 0), s.2.2) number reports).bind fun u =>
      .done (u.1, { σ.1 with site := update σ.1.site i (some (s.1, s.2.1, u.2.2)) }, update σ.2 (σ.1.upon.getD t 0) u.2.1)
    | _, _ => .done (none, σ)
def tells (x : Y.Secrets) : Batch Y.face.Mode → Option (List Bool × List ℕ) × Option (List Report)
  | ⟨.inl ⟨i, some m⟩, members⟩ => ((Y.keys i).told (Y.at' x i) ⟨⟨0, m⟩, members⟩).map some some
  | _ => (none, none)
def takes : Y.face.Mode → List ClientRequest → Prop
  | .inl ⟨i, some m⟩ => (Y.desk i).admits m
  | _ => (· = [])
end Yard
end FlashProve.Compiler
