-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From emit, seal and lower to the protocol of the text. -/
import Emit.Bytecode
import Emit.Holds
import Emit.Rust
import Proofs.Closed.AnyKeys
import Proofs.Closed.TwinKeys
import RustProofs.ClosedTwin
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Emit KL.Klv KL.Entry KL.Hash
open FV (file)
variable {r r' : Room} {files files'} {build twinBuild mark : String} {a sealed : ByteArray} {b : Option ByteArray}
variable (emits : r.emitted files build twinBuild = .ok (a, b))
include emits
attribute [local irreducible] verifyClosed sealsPass Kept.sealedAll in
/-- **A yes of the Rust program is a yes of the text.** -/
theorem Room.In.rust {c i} (h : r.In files c i)
    (takes : sealingAll mark (blake false a) a (c.indexCommitments i) = some sealed) {programs : fv.files.Programs} {weights safeguard batch}
    (lowers : FV.lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) (accepts : Accepts programs weights safeguard batch) :
    (batch.veiled.val = [] → batch.clients.val ≠ []) ∧ ∃ layout ∈ [batch.layout.map file, some batch.places],
      c.separated.answerWithSlots i (layout.map Quick.Run.L) weights.commitment (stringsOf weights safeguard batch) (requestsOf batch) (slotsOf batch) =
        ((requestsOf batch).map fun _ => true, (slotsOf batch).map fun _ => true) := by
  obtain ⟨_, ready, read⟩ := (h.filed emits).1
  obtain ⟨_, s, yes⟩ := (sealed_closed read takes).1
  refine (rust_closed read takes lowers accepts).imp_right (.imp fun _ => .imp_right (.trans ?_))
  rw [c.separated_eq]
  exact ((Proofs.Calls.closed_eq c.V i (raw := c.files.raw i) ready (c.kind i) s yes ..).trans (Proofs.Core.lean_eq "" i ..)).symm
attribute [local irreducible] pin batchFile twinFile readKept noteOf Kept.side blake sealingAll in
/-- **The pins in the notes** of a sealed key and of a twin are equal only if both check the weights' commitment alike. -/
theorem pins_tie {build' twinBuild' a' t digest seals} (emits' : r'.emitted files' build' twinBuild' = .ok (a', some t)) (takes : sealingAll mark digest a seals = some sealed) :
    ∃ k ∈ readKept a, ∃ k' ∈ readKept t, ∃ x x' rest rest', noteOf sealed = head build x ++ rest ∧ noteOf t = twinHead twinBuild' r'.setup x' ++ (rest' ++ ". ") ∧
      (x = x' → k.side false = k'.side false ∨ Collide k k' false) := by
  obtain ⟨_, -, u, -⟩ := Room.emitted_ok emits; obtain ⟨_, -, -, v⟩ := Room.emitted_ok emits'; obtain ⟨_, -, _, -, v⟩ := v _ rfl
  obtain ⟨p, -, -, x, q, _, n⟩ := batchFile_some u; obtain ⟨p', -, x', q', _, n'⟩ := twinFile_some v; obtain ⟨_, m⟩ := sealed_note takes
  exact ⟨_, p, _, p', x, x', _, _, by rw [m, n, String.append_assoc], n', fun e => pin_inj q (e ▸ q')⟩
omit emits
variable {keys : ByteArray} {programs : fv.files.Programs} {K : KL.Klv.Kept}
theorem ok_of {α} {x : Except String α} {y} (h : x.toOption = some y) : x = .ok y := by cases x <;> cases h; rfl
open Proofs.Closed in
theorem commit_keyed {c : Proofs.Closed} {i R key x y} {g : Bool} {D} {z : Bytes} (ready : R ∈ (c.V.variant i).ahead ()) : let K := keptOf (c.V.contents i).schedules R
    readKept a = some K → sealingAll mark (blake false a) a keys = some sealed → cut K (Quick.Run.L keys) = parts key x y → (∃ k ∈ readKept sealed, (k.commit g false D z.toByteArray).isSome) →
    let P := c.separated.iop; let passes {Secret} (E : Encoding Secret) (k) := (E.passes g P.drawString D (k, z)).evaluate blake2bHash
    if g then passes P.safeguard y else passes P.weights x := fun read takes e k => by
  let raw := { c.files.raw i with indexCommitments := keys }
  obtain ⟨q⟩ := (KL.Final.Proof.facts (c.V.rooms.setup i)).2.1; let p : c.V.iop.BatchLayout := ⟨i, (c.V.placeEquiv i).symm q⟩
  obtain ⟨_, s, -⟩ := (sealed_closed read takes).1
  obtain ⟨-, u, v⟩ := parts_inj ((cut_eq (raw := raw) p ready s).symm.trans e)
  have := Proofs.Calls.commit_passes c.V p (raw := raw) ⟨R, ready, read⟩ takes k
  rw [show c.separated.iop = c.V.iop from (congrArg (·.iop) c.separated_eq).trans (Proofs.Core.Honest.own_iop c.V), ← u, ← v]
  cases g <;> simpa only [if_true, if_false, Bool.false_eq_true] using this
variable {given}
open Proofs.Closed Aeneas.Std in
attribute [local irreducible] sealsPass Kept.sealedAll decides sealingAll Room.emitted FV.lower blake in
/-- The same, on the program that takes the keys. -/
theorem Room.In.keyed {c i} (h : r.In (filesOn given) c i) (kept : ∃ R ∈ (c.V.variant i).ahead (), K = keptOf (c.V.contents i).schedules R)
    (form : (K.sealed []).isSome ∧ K.formedOnce ∧ (c.V.variant i).RowsApart) :
    ∃ key x y, cut K (Quick.Run.L keys) = parts key x y ∧ ∀ programs : fv.files.Programs, r.bytecode given false keys = some ⟨file programs.weights, file programs.safeguard, file programs.batch⟩ → (∀ (g : Bool) (z : fv.files.Committed) front, fv.once_proof.first (if g then programs.safeguard else programs.weights).deref 0#u8 z.id z.proof = .ok front →
      let P := c.separated.iop; let passes {Secret} (E : Encoding Secret) (k) := (E.passes g P.drawString z.commitment (k, Quick.Run.L (file z.proof))).evaluate blake2bHash
      if g then passes P.safeguard y else passes P.weights x) ∧
    ∀ weights safeguard batch, Accepts programs weights safeguard batch → (batch.veiled.val = [] → batch.clients.val ≠ []) ∧ ∃ layout ∈ [batch.layout.map file, some batch.places],
      let run := runKeyed K false (layout.map Quick.Run.L) key weights.commitment { stringsOf weights safeguard batch with weights.key := x, safeguard.key := y } (requestsOf batch)
      run (slotsOf batch) = ((requestsOf batch).map fun _ => true, (slotsOf batch).map fun _ => true) ∧ (run []).1 = (requestsOf batch).map fun _ => true := by
  obtain ⟨key, x, y, e⟩ : ∃ key x y, cut K (Quick.Run.L keys) = parts key x y := ⟨_, _, _, rfl⟩
  refine ⟨key, x, y, e, fun programs made => ?_⟩
  obtain ⟨⟨a, b⟩, emits, made⟩ := Option.bind_eq_some_iff.1 made; obtain ⟨_, takes, lowers⟩ := Option.bind_eq_some_iff.1 made
  let c' : Proofs.Closed := { c with indexCommitments _ := keys }
  obtain ⟨R, ready, read⟩ := (h.filed (ok_of emits)).1
  obtain ⟨_, s, -⟩ := (sealed_closed read takes).1
  obtain ⟨_, ready', rfl⟩ := id kept; cases ready.symm.trans ready'
  refine ⟨fun g z _ yes => ?_, fun w g batch yes => (Room.In.rust (c := c') (ok_of emits) h takes (ok_of lowers) yes).imp_right (.imp fun l => .imp_right fun k => ?_)⟩
  · exact commit_keyed ready read takes e (rust_commits takes (ok_of lowers) yes)
  have one (π check) : KeyedIOP.passes { c.separated with key _ := key, commitKey _ g := bif g then y else x } i (l.map Quick.Run.L) π check = c'.separated.passes i (l.map Quick.Run.L) π check := by
    unfold KeyedIOP.passes
    show Option.any _ (c.separated.batchLayout i _) = Option.any _ (c.separated.batchLayout i _)
    rcases m : c.separated.batchLayout i (l.map Quick.Run.L) with _ | p; · rfl
    obtain rfl : p.1 = i := Fin.ext ((Proofs.Front.placements c.V).1 i _ p m)
    obtain ⟨u, v, z⟩ := parts_inj ((cut_eq (raw := c'.files.raw p.1) p ready s).symm.trans e)
    rw [← u, ← v, ← z]; rfl
  let π := stringsOf w g batch
  simp only [anyKeys kept form]
  refine (and_iff_left_of_imp (congrArg Prod.fst)).2 (.trans ?_ k)
  exact Prod.ext (List.map_congr_left fun ⟨r, client, o⟩ _ => one { π with slotString := client } (c.separated.iop.checkAll w.commitment π.safeguardCommitment r · o))
    (List.map_congr_left fun x _ => one { π with slotString := [] } (c.separated.iop.checkWithoutMessages w.commitment π.safeguardCommitment x))
open Proofs.ClosedTwin Proofs.Extra.EqualStamps in
attribute [local irreducible] decides KL.Bond.sealing Room.emitted FV.lowerTwin blake readKept in
/-- **The same for twins.** -/
theorem Room.Twins.keyed {V} {t : Proofs.ClosedTwin V} (h : r.Twins (filesOn given) t) (d : VerifierDescription)
    (kept : let T := (V.contents 0).schedules; ∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K = keptOf (t.contents.on T false) A) (form : K.formedOnce ∧ t.contents.papers.guard.part.near = none)
    (made : r.bytecode given true keys = some ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) :
    ∀ own root twin, fv.twin.verify programs own root twin = .ok () → ∃ c score prompt, twin.clients.val = [c] ∧ c.request.prompt = score :: prompt ∧
      runTwinKeyed K false own.commitment root.commitment { score, prompt, output := c.request.reply, bits := 0 }
        { stringsOf own root twin with weights.key := keyIn keys, slotString := Quick.Run.L (file c.receipt) } (Quick.Run.L (file c.opening)) := by
  obtain ⟨⟨a, b⟩, emits, made⟩ := Option.bind_eq_some_iff.1 made; obtain ⟨_, takes, lowers⟩ := Option.bind_eq_some_iff.1 made; obtain ⟨x, m, takes⟩ := Option.bind_eq_some_iff.1 takes
  obtain ⟨_, k, -, v⟩ := Room.emitted_ok (ok_of emits); obtain ⟨_, u, _, w, v⟩ := v x m
  obtain ⟨A, ahead, e⟩ := h _ _ _ u k w; obtain ⟨_, ahead', rfl⟩ := id kept; cases ahead.symm.trans ahead'
  have read := e ▸ (twinFile_some v).1
  have runs : Runs { t with indexCommitment := keys } _ := ⟨kept, form, by
    obtain ⟨_, r, size, _, s, -⟩ := KL.Bond.sealing_some takes; cases read.symm.trans r
    simp only [Kept.sealedOnce, Option.mem_def, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at s
    obtain ⟨-, ⟨_, _⟩, s, -⟩ := s
    have long : (Quick.Run.L keys).length = _ := .trans (by simp [Quick.Run.L]) size
    dsimp only; rw [(keyIn_src size s).1]; unfold Half.stampLength at long
    change _ = Option.elim (V.contents 0).schedules.model.part.near _ _ at long
    cases n : (V.contents 0).schedules.model.part.near <;> rw [n] at long
    exacts [List.length_eq_zero_iff.1 long, ((congrArg (· ++ _) (List.takeD_eq_take _ (by rw [long, Option.elim_some]; omega))).trans (List.take_append_drop ..)).symm]⟩
  refine fun own root twin yes => (runs.rust d read takes (ok_of lowers) yes).imp fun c => .imp fun _ => .imp fun _ => .imp_right (.imp_right fun k => ?_)
  exact (anyKeys kept form d _ _ _ _ _ _ ()).trans (List.head_eq_of_cons_eq k)
end Readable
