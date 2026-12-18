-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the programs of classes are cut. -/
import Run.Texts
import Run.Buckets
namespace Readable.Kernel
open Lean Meta Elab Term Command Menu
noncomputable section
#plain KL.Budget.Line
#steer Facts Chunk Outcome
end
def shapesBy (K : Menu.Class) (p : Parameters) : Shapes :=
  (match K.bounds.run { p with choices := {} } with | .ok x _ => Except.ok x.2.2 | .error e _ => .error e).toOption.getD []
def shapesOf (K : Menu.Class) : Shapes := shapesBy K.once (K.once.with (batchParameters K.once.cards 0))
theorem shapesOf_eq (K : Menu.Class) : shapesOf K = K.once.shapes.toOption.getD [] := rfl
/-- The commit proof, in a form that doesn't wait for the layout. -/
def commits (K : Menu.Class) (Y : Shapes) (lines : String) (file : ℕ) : Text :=
  let lengths := K.host.budgets.filter (·.head! = 0); let work := if lengths.length = 1 then 13 else 14 + largest (lengths.map (ceilDiv ·[2]! 8))
  .mk (K.with { Parameters.seldom K.cards true true with work }) <| blind =<< Tie.finish =<<
    stackSteps ((K.laid Y).1.stack 1 512) (startIndex file) file (K.proved Y lines) 1 (Leaf.mk wordsNumber [K.share, K.cards], (K.laid Y).2.2)
theorem commits_eq (K Y lines file c) : let x := commits K Y lines file; let y := K.commitProof Y lines file
    (x.expand c = y.expand c ∧ x.direct.expand c = y.direct.expand c) ∧ x.expandChecked c = y.expandChecked c := by
  intro x y; suffices x.expand c = y.expand c ∧ x.direct.expand c = y.direct.expand c from ⟨this, by funext; simp only [Text.expandChecked, this]⟩
  have (s : Transcript) (h : s.share = K.share) : modelWords s = .ok ⟨wordsNumber, [s.share, s.cards]⟩ s := by
    obtain ⟨n, e⟩ : ∃ n, K.share = n + 1 := by unfold Class.share; split <;> exact ⟨_, rfl⟩
    obtain ⟨⟨⟩⟩ := s; cases h.trans e; rfl
  constructor <;> simp only [x, y, Text.expand, Text.direct, commits, Class.commitProof, Bind.bindLeft, EStateM.run, bind, EStateM.bind] <;> rw [this _ rfl] <;> rfl
/-- Neither form stops at these tests. -/
def Spared (tests : List String) (x : Text) (c : Choices) : Prop := (∀ e, x.expand c = .error e → e ∉ tests) ∧ ∀ e, x.direct.expand c = .error e → e ∉ tests
def classes : Walk.Plan where
  cut := cuts.erase ``delegate ++ [``Menu.Timetable.stage, ``layClass, ``Class.bounds, ``testTiles, ``testPages, ``testWords, ``wordsInRange, ``ends, ``general, ``narrowing, ``KL.Menu.maskKey, ``toOutputs, ``commitWires, ``alongLine, ``overGates, ``hashTables,
    ``gatherLarge, ``groupLarge, ``descendLarge, ``endLarge, ``stackTables, ``drawsAt, ``forRun]
  opens := opens ++ [``polynomialIn, ``blind, ``common, ``Axles.site, ``Hybrid.behind, ``Integer.family, ``Hybrid.family, ``Broad.family,
    ``Menu.Far.function, ``Menu.Far.ends, ``Menu.Far.attention, ``Menu.Far.behind, ``Menu.Far.mixer, ``Menu.Far.heads]
  steering := [``Family, ``Menu.Ends, ``Menu.Plan, ``Common, ``Site, ``Hybrid.Behind, ``Hybrid.Block, ``Menu.Far.Piece, ``Menu.Far.Scored]
  once := [``shapesBy, ``laidClass, ``Class.with, ``setsBy, ``doubled, ``List.sortBy, ``Format.sets, ``Format.reading, ``Format.oracles, ``folded, ``inBuckets]
  shown := [``shapesOf, ``Class.laid, ``Text.parameters]
  facts := [``InRounds, ``Sorted, ``OnWords, ``OnTensors, ``OnTrees]
  tests := tests
  smaller := finer ++ [``forRun, ``Hybrid.experts, ``Hybrid.stateSpace, ``Hybrid.attention, ``Menu.newStream, ``Menu.Far.joined, ``Menu.Timetable.farStages, ``Menu.Timetable.stage]
  waits := true
/-- Cuts up the run of a class's program. -/
elab "#cut_class " n:ident K:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let text ← whnfR (← instantiateMVars (← elabTermAndSynthesize x none)); let choices ← elabTermAndSynthesize choices none
  unsafe Walk.cutClaim n.getId (mkApp6 (mkConst ``GivesOr) (mkConst ``tests) (mkConst ``no_test) text choices (← Walk.someProgram) (← Walk.someProgram))
    [(`model, ← elabTermAndSynthesize K none), (`choices, choices)] classes
end Readable.Kernel
