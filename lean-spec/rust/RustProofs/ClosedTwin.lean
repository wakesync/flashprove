-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.TwinRun
import RustProofs.Twin

/-! A twin that the Rust passes, on programs from the file of a closed twin, is an accepted same-weights proof. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
open Statements Proofs Proofs.Extra.Equal Proofs.MasterSound KL.Bond KL.Klv Proofs.Extra.EqualStamps FV FV.Front
open Quick.Run (L)

attribute [local irreducible] KL.Hash.blake sealing FV.lowerTwin FV.file readKept Statements.decides in
theorem Proofs.ClosedTwin.Runs.rust {V} {t : ClosedTwin V} {K} (runs : t.Runs K) (d) {kept sealed} {programs : fv.files.Programs} {own root twin}
    (read : readKept kept = some K) (seals : sealing (KL.Hash.blake false kept) kept t.indexCommitment = some sealed)
    (lowers : lowerTwin sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) (accepts : fv.twin.verify programs own root twin = .ok ()) :
    ∃ c score prompt, twin.clients.val = [c] ∧ c.request.prompt = score :: prompt ∧
      ((t.protocol d).toKeyed.under ((Core.Honest.ownLabels V).withReference (ownThree t.contents))).answer 0 none own.commitment (stringsOf own root twin)
        [({ score, prompt, output := c.request.reply, bits := 0 }, L (file c.receipt), L (file c.opening))] = [true] := by
  obtain ⟨c, one, yes⟩ := FV.Twin.agrees lowers accepts
  rw [onKept_closed read seals] at yes
  rcases e : c.request.prompt with _ | ⟨score, prompt⟩ <;> simp only [fv.files.Client.asked, e] at yes
  · generalize twin.shared own root = f, (own.link.map file, root.link.map file) = l at yes
    rw [runs.taken.2 (Option.isSome_of_any yes) _ _ _ _ ⟨[], c.request.reply, ⟨⟨L f.weights, L f.names, l.1.map L, keyIn t.indexCommitment⟩, ⟨L f.guardWeights, L f.guardNames, l.2.map L, {}⟩,
      root.commitment, L f.batch, L (file c.receipt)⟩, [L (file c.opening)]⟩ (by obtain ⟨_ | _, _ | _⟩ := l <;> rfl) rfl rfl, evaluate_checkEquality] at yes
    exact (verify_empty (P := t.E.iop) (fun _ _ _ _ _ _ a => by obtain ⟨⟨_, ⟨⟩, _⟩, _⟩ := a) (of_decide_eq_true yes).2.1).elim
  refine ⟨c, score, prompt, one, e, ?_⟩
  have run := runs.executable d false root.commitment own.commitment { stringsOf own root twin with slotString := L (file c.receipt) } ⟨prompt, c.request.reply, score, 0⟩ (L (file c.opening)) rfl
  simp only [stringsOf, ProofStrings.links, ProofStrings.shared, Option.map_map, Function.comp_def, back] at run
  erw [yes] at run
  exact congrArg ([·]) run.symm
