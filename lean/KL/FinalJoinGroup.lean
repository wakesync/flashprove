-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinGroup.lean: several provers, each with sites that join on the way, and twins that tie their commitments to the weights to common roots. Definitions. After KL/FinalJoinRoots. -/
import KL.FinalJoinGood
import KL.Yards
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
/-- **Branches under secret roots.** Each branch has its own weights, safeguards and masters. A twin ties one first copy of a branch's weights to a root: the copy of the site that joins there after so many others. Branches, roots and these numbers are fixed ahead. -/
structure Branching where
  (n m k : ℕ)
  branch : Fin n → Joining
  (branchOf : Fin k → Fin n) (slot : Fin k → ℕ) (rootOf : Fin k → Fin m)
  early : ∀ e, slot e < (branch (branchOf e)).firsts none
  tie : ∀ e, let J := branch (branchOf e); Bound ((J.sets J.first).setup 0) ((J.site J.first).provider.plans 0) false
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, (tie e).told = (tie (maker (rootOf e))).told
  blank : ∀ e, (tie e).Hands
namespace Branching
variable (G : Branching)
abbrev Others : Type := ∀ j, (G.branch j).Others
abbrev runBy (others : G.Others) : Branching := { G with branch j := (G.branch j).runBy (others j) }
abbrev Secrets : Type := ∀ j, (G.branch j).Secrets
/-- What the provers of roots and twins hold: their own tables, the branch's weights, and one vector of rows for each root. -/
structure Hands (x : G.Secrets) where
  hand : ∀ e, (G.tie e).Hands
  own : ∀ e, (hand e).1.2.1 = (x (G.branchOf e)).1.1 (G.branch _).first
  rows : ∀ e, (hand e).2.rows = (hand (G.maker (G.rootOf e))).2.rows
abbrev Mode : Type := Σ j, (G.branch j).Mode
abbrev Files : Type := Fin G.k → Option (List Bytes)
/-- The start shows the roots, and for each branch the tag and seal of the index of its weights' one-time program. A turn names a branch and a turn there. -/
abbrev interfaceAsRun : Interface := (keyedTurns Unit).as G.Mode ((Fin G.m → Star.Posted) × (Fin G.n → Tag × Bytes)) (Joining.File × G.Files)
abbrev interface : Interface := naming G.interfaceAsRun
def limits [Lifetime] : Limits G.Mode := Limits.all (fun j => (G.branch j).limits.admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
abbrev taggedFace : Interface := { Yards.lane ℕ with Mode := Σ j, (G.branch j).taggedFace.Mode, Published := Fin G.m → Star.Posted, BatchFile := (Yards.lane ℕ).BatchFile × G.Files }
abbrev upon (Y : ∀ j, Yard ℕ ℕ (Slot p128 (G.branch j).size)) (room : ∀ j, (Y j).firsts none = (G.branch j).firsts none) : Yards.Roots (V := fun _ => ℕ) Y :=
  ⟨G.m, G.k, fun j => (G.tie (G.maker j)).wide.stock (G.blank _), fun e => (G.tie e).wide.bond (G.blank e, fun _ _ => 0, fun _ _ => 0), G.branchOf, G.slot, G.rootOf, fun e => room _ ▸ G.early e, fun _ => rfl⟩
variable {G} {x : G.Secrets} (hands : G.Hands x)
def Hands.at {Y room} (tape : ∀ j, let J := G.branch j; (Y j).model.Drawn → ((J.sets J.first).setup 0).kernel.model.Drawn (((J.sets J.first).setup 0).kernel.plansOf ((J.site J.first).provider.planned 0) false)) : (G.upon Y room).Secrets :=
  ⟨fun j => hands.hand (G.maker j), fun e d b => (hands.hand e, (tape _ d.1, fun _ _ => 0), Tied.retape [(G.tie e).told.1.tail - 1, (G.tie e).told.1.rows - 1] b)⟩
def provers (tags : Fin G.n → Bytes) : Service G.taggedFace :=
  Yards.Roots.service (Y := fun j => (Joining.campAt (x j) (tags j)).real fun _ _ _ => True) (hands.at (room := fun _ => rfl) fun _ => id) fun j => ((x j).1, fun g => (x j).2 g.1)
variable (x) in
abbrev shades (tags : Fin G.n → Bytes) (j) := (Joining.campAt (x j) (tags j)).shade fun _ _ _ => True
variable (x) in
/-- It stands where no copy is, and is never read. -/
def spare (tags j) : (shades x tags j).Print := let Y := shades x tags j; ((Y.model.make Y.trees Y.leaves false Y.model.blank (Classical.arbitrary _, default, default)).run fun _ => default).support_nonempty.some
def simulatorAt (tags : Fin G.n → Bytes) : ServiceSimulator G.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ServiceSimulator.extend (I := G.taggedFace) (Yards.Roots.program (Y := shades x tags) (hands.at (room := fun _ => rfl) fun _ => id) (spare x tags)).simulator (Star.same _).remembering
variable (G)
def indexes : Indexes p128 (Fin G.n) := ⟨List.finRange G.n, fun j => (G.branch j).indexes.system (), fun j => (G.branch j).indexes.frame ()⟩
/-- **The first step** makes the index of each branch's one-time program for the weights. -/
def making : DeterministicOracleAlgorithm (Fin G.n → Indexed Tag) := do let l ← (List.finRange G.n).mapM fun j => (G.branch j).making; pure fun j => l.getD j (fun _ => Indexes.nothing) ()
/-- The public programs of each branch; roots and twins pass. -/
def front : Front (G.taggedFace.also (Fin G.n → Indexed Tag)) G.Mode ((Fin G.m → Star.Posted) × (Fin G.n → Tag × Bytes)) (Joining.File × G.Files) where
  State := ∀ j, (G.branch j).front.State
  fresh c p := ((p.1, fun j => ((p.2 j).tag, (p.2 j).sealed)), fun j => ((G.branch j).front.fresh c ((), fun _ => p.2 j)).2)
  call σ m := do let y ← (G.branch m.1).front.call (σ _) m.2; pure (⟨m.1, y.1⟩, update σ _ y.2)
  file σ m f := do let y ← (G.branch m.1).front.file (σ _) m.2 f.1; pure ((y.1, f.2), y.2.1, update σ _ y.2.2)
  part f := f.1.elim Beside.keyedPart fun _ => id
variable {G} (x)
def route (m : G.Mode) (requests : List ClientRequest) : G.Mode := ⟨m.1, Joining.route (x _) m.2 requests⟩
def scores : Labels G.Mode (Option ℕ) := { Member.classes with label m := (Joining.scores (x _)).label m.2 }
/-- **The leak**: that of the branch. -/
def leak (b : VerifiableInference.Batch G.Mode) : PMF ((G.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) := (Joining.leak (x b.mode.1) ⟨b.mode.2, b.members⟩).map fun told => ((⟨_, told.1.1⟩, told.1.2), told.2)
variable {x}
def unruled : Service G.interface := routed (I := G.interfaceAsRun) (route x) (Service.grading (I := G.interfaceAsRun)
  (Service.fronted G.front (.after G.making.asExperimentStep fun model => provers hands (G.indexes.tags model)) :) (scores x))
/-- **The service**: the services of all branches on one hash function. It shows the roots at the start, and the twins on a first copy with the first files of the site that takes it. -/
def service : Service G.interface := (unruled hands).underRule endRule
/-- **The simulator** makes all copies of its own weights, roots and twins at the start, and knows no name ahead. -/
def simulator : ServiceSimulator G.interface (G.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := G.interfaceAsRun) (ServiceSimulator.grading (I := G.interfaceAsRun) (G.front.simulator (G.indexes.simulator id (simulatorAt hands)) :) Member.classes)
/-- The turns of a branch, without twins. -/
def turns (j) (l : List (VerifiableInference.Shown G.interface)) : List (VerifiableInference.Shown (G.branch j).interface) :=
  l.filterMap fun b => if e : b.1.1 = j ∧ b.2.1.1.1 = j then some (e.1 ▸ b.1.2, (e.2 ▸ b.2.1.1.2, b.2.1.2.1), b.2.2) else none
def only (view : ServiceView G.interface) (j) : ServiceView (G.branch j).interface := let who := view.batches.map (·.1.1)
  { commitment := view.commitment, published := (), batches := turns j view.batches, parts := view.parts.filterMap fun a => if who[a.1]? = some j then some ((who.take a.1).count j, a.2) else none }
def joined (j) (l : List (VerifiableInference.Shown G.interface)) := Joining.joined ((turns j l).map fun b => (b.2.1.1, b.2.1.2, b.2.2))
variable (G)
/-- The twin passes klv pair's check, for all texts that read the weights as those of the branch's first site do. -/
def Takes (e : Fin G.k) (hash : Hash) (stamp : Tag × Bytes) (y : Commitment × ProofFiles × Bytes) : Prop := let t := G.tie e; let J := G.branch (G.branchOf e)
  ∀ other : Setup, t.root.on ((J.sets J.first).setup 0).schedules false = t.root.on other.schedules false → (t.root.ahead other.schedules other.layout false ()).isSome →
    (comparesOnce other (some t.root) false y.2.1.safeguardCommitment y.1 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stamp)).evaluate hash = true
variable (x) in
/-- Each turn runs in the branch that it names, and each branch serves as alone. A site that is taken shows just the twins on its copy, and each passes on its first files and the files of its root. -/
def Served (hash : Hash) (view : ServiceView G.interface) : Prop := (∀ b ∈ view.batches, b.2.1.1.1 = b.1.1) ∧ (∀ j, Joining.Served (x j) hash (only view j)) ∧ ∀ t b, view.batches[t]? = some b → ∀ e, let j := G.branchOf e
  (joined j [b]).head?.elim (b.2.1.2.2 e = none) fun y => if G.slot e = (joined j (view.batches.take t)).length then
    ∃ files file, y.2.2 = [files] ∧ b.2.1.2.2 e = some file ∧ G.Takes e hash (view.published.2 j) (Star.filed false y.2.1 files (view.published.1 (G.rootOf e)) file) else b.2.1.2.2 e = none
/-- Each branch is formed, and one frame has one index. -/
def Formed : Prop := (∀ j, (G.branch j).Formed) ∧ ∀ i j, PublicFiles.OneIndex (((G.branch i).sets (G.branch i).first).setup 0) (((G.branch j).sets (G.branch j).first).setup 0)
/-- Each branch has room, with at most so many copies of its weights. Twins count as so many batches on a copy; roots have room; no batch begins as a twin does. -/
structure HasRoom (opens serves shows : Fin G.n → ℕ) (most : ℕ) : Prop where
  branch : ∀ j, let J := G.branch j; J.HasRoom (opens j) (serves j) ∧ J.firsts none + J.links none ≤ most ∧ 0 < shows j ∧ most * shows j ≤ 2 ^ 18 ∧ ∀ i, (J.site i).budget.batches + shows j ≤ serves j
  few : G.n ≤ 16 ∧ G.k ≤ 32 ∧ G.n * most < 2 ^ 16
  copies : ∀ j n, ∑ e with G.branchOf e = j ∧ G.slot e = n, (G.tie e).places ≤ shows j * opens j
  roots : ∀ j, let t := G.tie (G.maker j); ∑ e with G.rootOf e = j, (G.tie e).places ≤ t.places * t.plansOf.serves
  apart : ∀ e j i, ((G.branch j).member i).Apart (G.tie e).root.papers.describe
end Branching
end KL.Final
