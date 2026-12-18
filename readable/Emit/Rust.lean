-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Behind the seal, klv and the Rust verifier run the programs of the term. -/
import Emit.File
import KL.AnyTie
import KL.ClosedRun
import RustProofs.Front
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Emit
open Statements KL.Klv KL.Entry KL.Hash
open FV (file)
open Quick.Run (L)
def Collide (k k' : Kept) (guard : Bool) : Prop := let w := writeKept (k.side guard); let w' := writeKept (k'.side guard); w ≠ w' ∧ L (blake false w) = L (blake false w')
attribute [local irreducible] readKept writeKept blake Kept.side in
/-- **Equal pins**: the files check the commitment alike, or what they keep for it collides. -/
theorem pin_inj {k k' guard x} (u : x ∈ pin k guard) (v : x ∈ pin k' guard) : k.side guard = k'.side guard ∨ Collide k k' guard := by
  obtain ⟨r, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 u; obtain ⟨r', e⟩ := Option.ite_none_right_eq_some.1 v
  refine or_iff_not_imp_left.2 fun n => ⟨fun e => n (Option.some.inj (r.symm.trans ((congrArg readKept e).trans r'))), KL.Bridge.Tie.hex_inj ?_⟩
  exact List.map_injective_iff.2 (fun x y e => UInt8.toUInt32_inj.1 (congrArg Char.val e)) (String.ofList_inj.1 (Option.some.inj e).symm)
/-- The Rust verifier accepts, at once or in steps. -/
def Accepts (programs : fv.files.Programs) (weights safeguard : fv.files.Committed) (batch : fv.files.Batch) : Prop :=
  fv.verifier.verify programs weights safeguard batch = .ok () ∨ ∃ head head' last, fv.once.check programs.weights.deref weights = .ok head ∧
    fv.once.check programs.safeguard.deref safeguard = .ok head' ∧ fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last
def slotsOf (batch : fv.files.Batch) : List SlotRequest := batch.veiled.val.map fun x => ⟨x.slot.val, x.bits.val, L (file x.opening)⟩
variable {K : Kept} {build : String} {a seals sealed : ByteArray} (read : readKept a = some K) (takes : sealingAll build (blake false a) a seals = some sealed)
include read takes
attribute [local irreducible] sealsPass Kept.sealedAll readKept blake noteOf KL.Entry.fits sealingAll Kept.heads verifyKept FV.lower FV.file
theorem sealed_closed : (∃ k ∈ K.sealedAll (L seals), sealsPass K seals) ∧ ∀ log c c' f later layout,
    verifyKept log (opening none log c c' f later build (blake false sealed) sealed) f.batch layout = verifyClosed K seals log c c' f layout later := by
  obtain ⟨-, _, r, k, s, back, yes, -, -, fit⟩ := sealingAll_some takes; cases read.symm.trans r
  exact ⟨⟨k, s, yes⟩, fun _ _ _ _ _ _ => by simp only [verifyClosed, opening, opened, fit, back, yes, show _ = some k from s, if_true, Option.filter_some]⟩
open FV.Front in
attribute [local irreducible] opening verifyClosed in
theorem rust_closed {programs : fv.files.Programs} {weights safeguard batch} (lowers : FV.lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (accepts : Accepts programs weights safeguard batch) : let b := List.toByteArray; let π := stringsOf weights safeguard batch
    (batch.veiled.val = [] → batch.clients.val ≠ []) ∧ ∃ layout ∈ [batch.layout.map file, some batch.places],
      verifyClosed K seals false weights.commitment π.safeguardCommitment π.shared ((layout.map L).map b) π.links
        ((requestsOf batch).map fun (r, client, opening) => ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩) ((slotsOf batch).map fun x => ⟨x.slot, x.bits, b x.opening⟩) =
        ((requestsOf batch).map fun _ => true, (slotsOf batch).map fun _ => true) := by
  replace accepts : fv.verifier.verify programs weights safeguard batch = .ok () := accepts.elim id fun ⟨_, _, _, one, two, three⟩ => by
    simp [fv.verifier.verify, one, two, three]
  obtain ⟨-, -, -, -, -, -, -, -, -, fit⟩ := sealingAll_some takes
  obtain ⟨k, -, yes⟩ := FV.Guarantee.agrees lowers fit accepts
  have whole := words yes
  obtain ⟨yes, one⟩ := yes
  refine ⟨fun none => by simpa [none] using one, batch.layout.map FV.file <|> if k.papers.spans = 0 then some .empty else none, by
    unfold fv.files.Batch.places; cases batch.layout <;> split <;> simp, ?_⟩
  simp only [← (sealed_closed read takes).2, requestsOf, stringsOf, slotsOf, List.map_map, ProofStrings.links, ProofStrings.shared, Option.map_map, Function.comp_def, back, Option.map_id'] at yes ⊢
  refine Eq.trans ?_ yes
  congr 1
  exact List.map_congr_left fun c m => congrArg (fun p => (⟨(p, _, _), _, _⟩ : Asked)) (whole _ (List.mem_map_of_mem m))
omit read in open Aeneas.Std in
theorem rust_commits {programs : fv.files.Programs} {g : Bool} {z : fv.files.Committed} {front} (lowers : FV.lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (yes : fv.once_proof.first (if g then programs.safeguard else programs.weights).deref 0#u8 z.id z.proof = .ok front) :
    ∃ k ∈ readKept sealed, (k.commit g false z.commitment (L (file z.proof)).toByteArray).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, fit⟩ := sealingAll_some takes
  have := FV.Guarantee.commits lowers fit g z yes
  simp only [committing, if_true, told_eq, decide_eq_true_eq, Option.any_eq_true] at this
  rw [FV.Front.back]; exact this.2.imp fun _ => .imp_right And.right
end Readable.Emit
