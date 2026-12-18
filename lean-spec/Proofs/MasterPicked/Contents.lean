-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.MasterPicked.Check
import Proofs.MasterPicked.Source
import Proofs.MasterSound.Matrices

/-! The contents of a master commitment are what the implementation's `rowsUnder` reads off the query log. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.MasterPicked
open Statements Proofs.MasterSound
open Proofs.Picked (picked)
open KL.Final (rowsUnder)
variable {C : Commitment} {log : Trace} {told : KL.Final.Stacks}

/-- The queries show this frame under the commitment. -/
def FrameUnder (C : Commitment) (log : Trace) (frame : Bytes) : Prop :=
  ∃ root : Bytes, root.length = 32 ∧ FlashProve.Compiler.preimage log (Nat.ofBits C) = some (FlashProve.Compiler.tagged 7 (frame ++ root))

def contentsOf (C : Commitment) (log : Trace) : MasterContents :=
  let frame := Classical.epsilon (FrameUnder C log)
  ⟨frame, Classical.epsilon (KL.Bridge.Tie.Beneath frame · C log),
    fun M => masterExtractor M C log⟩

theorem FrameUnder.frame {frame} (k : FrameUnder C log frame) : frame = (contentsOf C log).label :=
  let ⟨_, l', b⟩ := Classical.epsilon_spec ⟨_, k⟩; let ⟨_, l, a⟩ := k
  (List.append_inj' (FlashProve.Compiler.tagged_inj (u := 7) (by decide) (Option.some.inj (a.symm.trans b))) (l.trans l'.symm)).1

theorem contents_of (under : told ∈ rowsUnder C log) {stack layout text rows} (mem : rows ∈ told stack layout text) :
    stack.frame = (contentsOf C log).label ∧ layout = (contentsOf C log).description ∧ rows ∈ KL.Bond.rowsOf stack C log := by
  cases under
  obtain ⟨u, found⟩ := Option.ite_none_right_eq_some.1 mem
  have e := u.1.one (Classical.epsilon_spec (p := (KL.Bridge.Tie.Beneath (contentsOf C log).label · C log)) ⟨_, FrameUnder.frame u.1.1 ▸ u.1⟩)
  exact ⟨e.1, e.2, found⟩

theorem reframed_extracts {M : ReferenceFormat} {h stack : KL.Klv.Half} (l : Lists M h) {frame} (f : stack.frame = frame)
    (same : h.code = stack.code ∧ h.rows = stack.rows ∧ h.tail = stack.tail) {rows} (mem : rows ∈ KL.Bond.rowsOf stack C log) :
    ∃ matrix ∈ masterExtractor { M with label := frame } C log, arrayOf matrix = rows :=
  Lists.extracts (M := { M with label := frame }) ⟨f.symm, l.code.trans same.1, l.rows.trans same.2.1, l.tails.trans same.2.2, same.1 ▸ same.2.1 ▸ same.2.2 ▸ l.some⟩ mem

theorem hold_of (under : told ∈ rowsUnder C log) {G : Option PickedEquality} {π} {F : PickedVerifierDescription} {secret}
    (k : ToldBy told (picked F) secret ((sentOf G π).map (·.1.1))) : (contentsOf C log).Hold G F secret := by
  obtain _ | ⟨files, E, b, setup, root⟩ := G
  · obtain ⟨rows, mem, same⟩ := k
    obtain ⟨f, d, mem⟩ := contents_of under mem
    obtain ⟨matrix, found, rfl⟩ := reframed_extracts (lists_told (files := F.verifierDescription) none) f ⟨rfl, rfl, rfl⟩ mem
    exact ⟨f, d, matrix, found, (agrees_none (files := F.verifierDescription)).2 (same.trans (Proofs.Setup.clip_arrayOf matrix))⟩
  replace k : ToldBy told (picked F) secret (some b) := k
  obtain ⟨⟨own, -⟩, rows, mem, same⟩ := k
  obtain ⟨f, d, mem⟩ := contents_of under mem
  obtain ⟨matrix, found, rfl⟩ := reframed_extracts (lists E) f (by rw [← root]; exact ⟨rfl, rfl, rfl⟩) mem
  dsimp only [KL.Final.Bonded.layout] at d own same
  rw [setup] at d own same; rw [root] at d same
  exact ⟨f, ⟨d, matrix, found, agrees_of_weighs (some E) same⟩, own⟩

end Proofs.MasterPicked
