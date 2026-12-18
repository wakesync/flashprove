-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import FV.Proof.Twin
import Proofs.Extra.EqualRun
import RustProofs.Front

/-! A twin that the Rust passes is an accepted equality proof. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
open Statements Proofs.Extra.Equal Proofs.MasterSound KL.Bond KL.Klv Proofs.Extra.EqualStamps
open Quick.Run (L)
namespace FV.Front

theorem verify_empty {P : HolographicProtocol} (no : ∀ p s o i m y, ¬ P.acceptsSlot p s o i m [] y) {h C y π} : (P.verify C [] y π).evaluate h ≠ true := fun yes => by
  obtain ⟨p, key, f⟩ := π
  simp only [HolographicProtocol.verify, HolographicProtocol.check, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at yes
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 yes
  replace e : Check.at _ _ = _ := e
  simp only [HolographicProtocol.checkSlotString, Check.at_bind, Reading.at_whole, Reading.at_bind, Reading.at_guard, no, if_false, Option.bind_fun_none, Option.bind_none, FlashProve.Compiler.finished] at e
  cases e

attribute [local irreducible] readKept writeKept KL.Entry.noteOf KL.Hash.blake in
theorem kept_empty {d e V E} (k : Proofs.Extra.Equal.Reads d e V E) {file} (stored : e.cached d = some file) (M C f l y c o) :
    KL.Bond.onKept false false M C ⟨f, l, ([], y, c), o⟩ (KL.Hash.blake false file) file ≠ true := fun yes => by
  obtain ⟨kept, file', -, seals, stored', -, K, ahead, read⟩ := k.kept
  cases stored.symm.trans stored'
  obtain ⟨⟨src, none'⟩, on⟩ := Equal.onSealed_at ahead read seals (V.rooms.setup 0).kernel.bareKinds id false M C ⟨f, l, ([], y, c), o⟩
  let z : EqualityProof := ⟨[], y, ⟨⟨L f.weights, L f.names, l.1.map L, keyIn e.raw.indexCommitments⟩, ⟨L f.guardWeights, L f.guardNames, l.2.map L, {}⟩, M, L f.batch, L c⟩, o.map L⟩
  have suit : z.strings.Suit E.iop := ⟨fun u => none' (near_of_index u), fun _ => rfl⟩
  have same : (⟨f, l, ([], y, c), o⟩ : KL.Cards.Rooted.Files).given false M C = (given z).1 := by
    obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  rw [same, ← src] at on
  have := check_eq E (V.rooms.setup 0).kernel.bareKinds id FlashProve.blake2b M C z
  rw [@decide_eq_true _ (_) suit, Bool.true_and, evaluate_checkEquality] at this
  exact verify_empty (P := E.iop) (fun _ _ _ _ _ _ a => by obtain ⟨⟨_, ⟨⟩, _⟩, _⟩ := a) (of_decide_eq_true (this.trans (on.symm.trans yes))).2.1
theorem coded {t a : Bool} {c : Prop} {i : Decidable (a = true)} {j : Decidable c} (run : (exit true t).toNat = if a = true then if c then 0 else 2 else 1) : a = true ∧ (t = true ↔ c) := by
  revert run; cases t <;> split <;> (try split) <;> simp [exit, *]
end FV.Front

open FV.Front in
attribute [local irreducible] KL.Hash.blake keepTold sealing FV.lowerTwin FV.file KL.Bond.onKept Statements.decides in
theorem Proved.rustAcceptsOnlySameWeightsProofsThatPass : delta% Statements.Goal.rustAcceptsOnlySameWeightsProofsThatPass := by
  intro pp a b programs own root twin T T₀ keeps takes lowered accepts
  have stored : pp.sameWeights.cached pp.description = some b := Option.bind_eq_some_iff.2 ⟨a, keeps, takes⟩
  obtain ⟨c, one, yes⟩ := FV.Twin.agrees lowered accepts
  obtain ⟨V, E, k, -⟩ := reads pp
  rcases e : c.request.prompt with _ | ⟨score, prompt⟩
  · simp only [fv.files.Client.asked, e] at yes
    exact (kept_empty k stored _ _ _ _ _ _ _ yes).elim
  refine ⟨c, score, prompt, one, e, ?_⟩
  have run := (Proved.sameWeightsExecutableIsTheVerifier pp).1 false root.commitment own.commitment { stringsOf own root twin with slotString := L (FV.file c.receipt) }
    ⟨prompt, c.request.reply, score, 0⟩ (L (FV.file c.opening)) rfl
  simp only [runSameWeightsVerifier, stored, Option.elim_some, stringsOf, ProofStrings.links, ProofStrings.shared, Option.map_map, Function.comp_def, back] at run
  simp only [fv.files.Client.asked, e] at yes
  erw [yes] at run
  exact (coded run).imp_left (congrArg ([·]))
