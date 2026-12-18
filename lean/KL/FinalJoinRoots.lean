-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRoots.lean: sites that join on the way, with twins that tie their commitment to the weights to roots. Definitions. After KL/FinalRingOnce. -/
import KL.FinalJoin
import KL.YardRoots
import KL.FinalRingOnce
noncomputable section
namespace VerifiableInference
open FlashProve.Compiler in
/-- The same programs beside more files, which they pass on. -/
def Front.beside {I : Interface} {M F N : Type} (w : Front (I.also N) M I.Published F) (X Z : Type) {Q : Type} (show' : N → Q) (nothing : I.Published) :
    Front (Interface.also { I with Published := X, BatchFile := I.BatchFile × Z } N) M (X × Q) (F × Z) where
  State := w.State
  fresh c p := ((p.1, show' p.2), (w.fresh c (nothing, p.2)).2)
  call := w.call
  file σ m f := do let y ← w.file σ m f.1; pure ((y.1, f.2), y.2)
  part f := w.part f.1
end VerifiableInference
namespace KL.Final.Joining
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
/-- **Secret roots, and twins** that each tie one first copy of the weights to a root: the copy of the site that joins after so many others. Roots and these numbers are fixed ahead, and all roots are made at the start. Twins run on the first site's texts and plans. A root is committed once, by the plans of one of its twins. One frame; first copies at the join only; no klo yes is tied. -/
structure Roots (J : Joining) where
  (m k : ℕ)
  slot : Fin k → ℕ
  early : ∀ e, slot e < J.firsts none
  rootOf : Fin k → Fin m
  tie : Fin k → Bound ((J.sets J.first).setup 0) ((J.site J.first).provider.plans 0) false
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, (tie e).told = (tie (maker (rootOf e))).told
  blank : ∀ e, (tie e).Hands
namespace Roots
variable {J : Joining} (R : J.Roots)
abbrev runBy (others : J.Others) : (J.runBy others).Roots := { R with }
/-- What the provers of roots and twins hold: their own tables, the weights, and one vector of rows for each root. -/
structure Hands (x : J.Secrets) where
  hand : ∀ e, (R.tie e).Hands
  own : ∀ e, (hand e).1.2.1 = x.1.1 J.first
  rows : ∀ e, (hand e).2.rows = (hand (R.maker (R.rootOf e))).2.rows
abbrev Files : Type := Fin R.k → Option (List Bytes)
/-- The start shows the roots, and the tag and seal of the index of the weights' one-time program. -/
abbrev interfaceAsRun : Interface := (keyedTurns Unit).as J.Mode ((Fin R.m → Star.Posted) × Tag × Bytes) (File × R.Files)
abbrev interface : Interface := naming R.interfaceAsRun
abbrev taggedFace : Interface := { J.taggedFace with Published := Fin R.m → Star.Posted, BatchFile := J.taggedFace.BatchFile × R.Files }
abbrev upon (Y : Yard ℕ ℕ (Slot p128 J.size)) (room : Y.firsts none = J.firsts none) : Y.Roots :=
  ⟨R.m, R.k, fun j => (R.tie (R.maker j)).wide.stock (R.blank _), fun e => (R.tie e).wide.bond (R.blank e, fun _ _ => 0, fun _ _ => 0), R.slot, R.rootOf, fun e => room ▸ R.early e, fun _ => rfl⟩
variable {R} {x : J.Secrets} (hands : R.Hands x)
def Hands.at {Y : Yard ℕ ℕ (Slot p128 J.size)} {room} (tape : Y.model.Drawn → (((J.sets J.first).setup 0).kernel.model.Drawn (((J.sets J.first).setup 0).kernel.plansOf ((J.site J.first).provider.planned 0) false))) : (R.upon Y room).Secrets :=
  ⟨fun j => hands.hand (R.maker j), fun e d b => (hands.hand e, (tape d.1, fun _ _ => 0), Tied.retape [(R.tie e).told.1.tail - 1, (R.tie e).told.1.rows - 1] b)⟩
def provers (tag : Bytes) : Service R.taggedFace := Yard.Roots.service (Y := (campAt x tag).real fun _ _ _ => True) (hands.at (room := rfl) id) (x.1, fun g => x.2 g.1)
def simulatorAt (tag : Bytes) : ServiceSimulator R.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := let Y := (campAt x tag).shade fun _ _ _ => True
  ServiceSimulator.extend (I := R.taggedFace) (Yard.Roots.program (Y := Y) (hands.at (room := rfl) id) Y.blank).simulator (Star.same _).remembering
variable (R) in
def front := J.front.beside (Fin R.m → Star.Posted) R.Files (fun model => ((model ()).tag, (model ()).sealed)) ()
def unruled : Service R.interface := routed (I := R.interfaceAsRun) (route x) (Service.grading (I := R.interfaceAsRun)
  (Service.fronted R.front (.after J.making.asExperimentStep fun model => provers hands (J.indexes.tags model ())) :) (scores x))
/-- **The service**: Joining.service, which also shows the roots at the start, and the twins on a first copy with the first files of the site that takes it. -/
def service : Service R.interface := (unruled hands).underRule endRule
/-- **The simulator** makes roots and twins at its own secrets and hands. -/
def simulator : ServiceSimulator R.interface (J.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := R.interfaceAsRun) (ServiceSimulator.grading (I := R.interfaceAsRun) (R.front.simulator (J.indexes.simulator id fun tags => simulatorAt hands (tags ())) :) Member.classes)
variable (R)
/-- The view without roots and twins. -/
def bare (view : ServiceView R.interface) : ServiceView J.interface := { view with published := (), batches := view.batches.map fun b => (b.1, (b.2.1.1, b.2.1.2.1), b.2.2) }
/-- The twin passes klv pair's check, for all texts that read the weights as the first site's do. -/
def Takes (e : Fin R.k) (hash : Hash) (stamp : Tag × Bytes) (y : Commitment × ProofFiles × Bytes) : Prop := let t := R.tie e
  ∀ other : Setup, t.root.on ((J.sets J.first).setup 0).schedules false = t.root.on other.schedules false → (t.root.ahead other.schedules other.layout false ()).isSome →
    (comparesOnce other (some t.root) false y.2.1.safeguardCommitment y.1 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stamp)).evaluate hash = true
variable (x) in
/-- All is served as without roots. A site that is taken shows just the twins on its copy, and each passes on its first files and the files of its root. -/
def Served (hash : Hash) (view : ServiceView R.interface) : Prop := Joining.Served x hash (R.bare view) ∧ ∀ t b, view.batches[t]? = some b → ∀ e,
  let ahead := (joined ((asRun (R.bare view)).batches.take t)).length
  (joined [(b.2.1.1, b.2.1.2.1, [])]).head?.elim (b.2.1.2.2 e = none) fun y => if R.slot e = ahead then
    ∃ files file, y.2.2 = [files] ∧ b.2.1.2.2 e = some file ∧ R.Takes e hash view.published.2 (Star.filed false y.2.1 files (view.published.1 (R.rootOf e)) file) else b.2.1.2.2 e = none
/-- Twins count as so many batches on a copy; roots have room; no batch begins as a twin does. -/
structure HasRoom (opens serves shows : ℕ) : Prop where
  few : R.k ≤ 32 ∧ 0 < shows ∧ (J.firsts none + J.links none) * shows ≤ 2 ^ 18
  copies : (∀ i, (J.site i).budget.batches + shows ≤ serves) ∧ ∀ n, ∑ e with R.slot e = n, (R.tie e).places ≤ shows * opens
  roots : ∀ j, let t := R.tie (R.maker j); ∑ e with R.rootOf e = j, (R.tie e).places ≤ t.places * t.plansOf.serves
  apart : ∀ e i, (J.member i).Apart (R.tie e).root.papers.describe
end Roots
end KL.Final.Joining
