-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedEntry.lean: behind klv keep and klv seal, klv pair answers as the verifier under a key. -/
import KL.FinalKeyed
import KL.PathsTie
import KL.KeyedSlot
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L)
theorem readSome_eq {h : Hash} {H : ByteArray → ByteArray} {W S V O : Type} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h) {model : Committed ℕ W} {safeguard : Option (Committed ℕ S)} {configuration slots masks masks' rounds}
    {tests : O → Tests V} {pieces} (fs : List ByteArray) (q) : Check.at h ((shaped O model safeguard configuration slots masks masks' rounds tests pieces).readSome (fs.map L) q) =
      if fs.length ≤ slots then fs.mapM (shownBits H slots masks' (Prod.map id tests q)) else none := by
  simp only [Protocol.readSome, Check.at_bind, Check.at_guard, Check.at_mapM, List.mapM_map, List.length_map, comp]
  split; swap; · rfl
  rw [Option.bind_some]; congr 1; funext f
  refine (Sim.whole (f := id) ?_).trans Option.map_id'
  refine Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ =>
    .ask <| .ask <| Sim.bind (f := id) (by rw [hashL_eq hH]; exact pathL_sim hH _ _ _ _) fun _ => ?_
  simp only [id, Prod.map]
  cases (tests q.2).verdict _ _; exacts [.fail, .pure rfl]
end KL.File
namespace KL.Final
open KL.Klv KL.Ends KL.Main KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The tag of a seal: its ID under the index's frame, and its sample. -/
def PublicFiles.Tags (files : PublicFiles) (sealed : Bytes) (tag : Tag) : Prop := tag.1 = (idOf files.indexFrame sealed).evaluate (endRule.on blake2b) ++ (sealed.drop 32).take 32
noncomputable def keyedBitsReadOfSome (files : PublicFiles) (commitments : Commitment × Commitment) (proof : files.KeyedProof) (evidence : List Bytes) : ℕ → Option (files.Places × ℕ) :=
  (files.keyedBitCheckSome.read commitments (files.keyedBitCheck.shared proof) evidence).evaluate blake2b
/-- **The answer is that of the Lean verifier under the key**, and of its bit check, on all slots or on some. -/
def KeyedAnswer [reads : SlotsRead] (files : PublicFiles) (tag : Tag) (sealed : ByteArray) (commitment safeguardCommitment : Commitment) (bytes : ByteArray) (shared : Shared) (links : Links)
    (clients : List Client) (evidence : List ByteArray) (answer : Entry.Said) : Prop := match files.readPlaces bytes with
  | some chosen => let proof file : files.KeyedProof := ((chosen, tag), L sealed, shared.files safeguardCommitment file, links.files)
    answer.1 = clients.map (fun (prompt, output, file) => keyedVerifier files commitment prompt output (proof file)) ∧
    (fun slot => (answer.2.bind (·.lookup slot)).map (chosen, ·)) = (bif reads.all then keyedBitsRead else keyedBitsReadOfSome) files (commitment, safeguardCommitment) (proof .empty) (evidence.map L)
  | none => answer = Entry.no clients
namespace Proof
variable {T : Papers} {M : Meaning} {round total R k sealed} {tag : Tag} (d more spans room) {inp} (hin : inp = T.terms.packedInputs (F := ZMod HashCore.F128.p128) spans room T.own)
  (h : prepared T true round total = some R) (s : (keptOf T R).sealed (L sealed) = some k) (named : tag.1 = sealId T.indexFrame (L sealed) ++ ((L sealed).drop 32).take 32)
  (few : ∀ i ∉ T.lists.map (·.1), List.lookup i more = none) (yes : Seal.check T.kinds T.slim.index T.slim.part T.data (Public.front R.batch.1.ops) T.indexFrame sealed) (U proof)
include h s named few yes
theorem seal_taken : let S := (T.laidAs d more spans room).reading M inp
    32 ≤ (L sealed).length ∧ Check.at (hashBy true) ((S.sealing T.describe.length T.indexFrame U proof).take ((), tag) (L sealed)) = some () := by
  intro S
  obtain ⟨q, _, _, sizes, fit, ⟨z₁, -, -, -, z₅⟩, -⟩ := sealed_some s
  obtain ⟨n, len, rows, sizes', long, point, answers⟩ := Seal.check_ok yes
  have inBase := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ((Option.any_eq_true ..).1 yes).choose_spec.2).1).1).2.2
  replace fit := (of_decide_eq_true ((Option.any_eq_true ..).1 fit).choose_spec.2).2.1
  have front : S.defined = Public.front R.batch.1.ops := congrArg _ (Pair.ahead_ok ((prepared_safe (M := M) h).2.2.2 false)).1.ops.symm
  have size : S.indexSizes = (n, len, rows) := by rw [Pair.indexSizes, front, sizes']; rfl
  have length : (L sealed).length = 64 + 32 * rows := (by simp [L] : _ = sealed.size).trans long
  have id : (sealId T.indexFrame (L sealed)).length = 32 := by rw [sealId, File.hashL_eq (blake_eq true), evaluate_hash]; exact HashCore.Dig.length_bytes _
  have e : (idOf T.indexFrame (L sealed)).evaluate (hashBy true) = sealId T.indexFrame (L sealed) := by rw [idOf, evaluate_bind, sealId, File.hashL_eq (blake_eq true), File.hashL_eq (blake_eq true)]
  refine ⟨by omega, ?_⟩
  simp only [Guarded.sealing, Guarded.unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, size, e, named, List.take_left' id, List.drop_left' id, show (sampleOf _ _).evaluate _ = _ from point, and_self, if_true, true_and]
  rw [if_pos (by omega), Option.bind_some]
  refine if_pos ⟨named ▸ List.drop_left' id, size ▸ length, ?_⟩
  rw [size]; refine (answers S.toGround rfl _ fun _ _ => rfl).trans ?_
  have same i (a : i ∈ T.part.book.base) (b : i ∉ [givenAns, givenZ]) (c : i ∉ T.lists.map (·.1)) (x) : fed S.toGround T.slim.index (Function.update (T.data.leaves T.part) indexZ x) i =
      S.seen true (S.feed ((drawString T.index.pieces).evaluate (hashBy true)) (Function.update (S.batchData ()) indexZ x)) 0 0 i := by
    simp only [List.mem_cons, not_or] at b
    rw [System.seen, if_neg fun u : i = dom => z₅ (u ▸ a), if_neg b.1, if_neg b.2.1]; erw [if_pos a, ← fed_eq S true]
    refine congrArg (Option.elim _ · _) ?_
    simp only [Function.update_apply, S, Papers.reading, Data.leaves, Data.rep, List.lookup_append, few i c, Option.none_or]
  rw [Guarded.indexAt, front, (Public.sizes_ok (ρ := 0) sizes').2.2.2.2.2, (Public.sizes_ok (ρ := 0) sizes').2.2.2.2.2]
  exact congrArg₂ _ (same _ inBase.1 (by decide) z₁ _) (Public.rows_congr (Public.sizes_rows sizes').1 (Public.sizes_rows sizes').2 fun i m =>
    same i (inBase.2.1 m) (fun u => fit i m (List.mem_append_left _ (by simp only [List.mem_cons] at u ⊢; tauto))) (fun u => fit i m (List.mem_append_right _ u)) _)
include hin
omit hin h s named few yes
theorem held_sealed [SlotsRead] {log c c' k heads} : onSealedHeld log (some ((Kept.fused k).thin c c' heads)) = onSealed log (some (k, some heads)) := by
  funext proof places all evidence
  have same : (k.fused.thin c c' heads).papers.root = k.papers.root := by
    simp only [Papers.root, Kept.thin, Papers.only]; erw [Klv.lookup_filter (f := fun i => decide (i ∈ _)) (decide_eq_true (List.mem_append_left _ (List.mem_append_left _ (.head _))))]; rfl
  let t := k.fused.thin c c' (k.papers.rooted heads)
  have := (onThin_eq log c c' (fun _ => .empty) (fun _ => some t) (o := some (k, some (k.papers.rooted heads))) (a := .empty) (if_pos rfl) proof places all evidence).1
  rw [onThin, unheld, if_pos rfl, Option.filter_some] at this; erw [if_pos (decide_eq_true rfl)] at this
  simp only [onSealedHeld, onSealed, Option.map_some, Papers.rooted, same]; exact this
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept writeKept in
theorem kept_ready {pin texts certificates oneTimeNames batchNames statement tokens build kept} (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) :
    ∃ path : PublicFiles, path.Read pin texts statement tokens ∧ path.Beside certificates oneTimeNames batchNames ∧ ∃ R, path.ahead () = some R ∧ readKept kept = some (keptOf path.schedules R) ∧ path.shared = !path.schedules.lists.isEmpty := by
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 keeps
  obtain ⟨p, T, r, e⟩ := (pinned_eq ..).resolve_left (h.trans_ne nofun)
  replace h := e.symm.trans h; dsimp only at h; generalize l : Bridge.laidBy (laidOf texts) = laid at h
  obtain ⟨z, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold Entry.keepPapers at h; extract_lets note at h; clear_value note
  have read := Proof.found (tokens := tokens) (statement := statement) ⟨T, certificates, laid, oneTimeNames, batchNames⟩ p r ⟨rfl, l.symm⟩ z fun n e => by
    rw [if_neg n, e] at h; cases h
  generalize q : PublicFiles.mk _ _ _ = path at read
  obtain ⟨⟨write, h⟩, sh, rfl⟩ : (∃ write, keepOn write readKept T.thin (path.ahead ()) = some kept) ∧ (path.shared = !T.lists.isEmpty) ∧ T = path.schedules := by
    subst q; refine ⟨?_, rfl, rfl⟩; dsimp only; split at h
    · rw [keepThin] at h; rw [if_pos ‹_›]; refine ⟨_, .trans (congrArg _ ?_) h⟩
      cases T.lists <;> rfl
    · obtain ⟨q, m, h⟩ := Option.bind_eq_some_iff.1 h; rw [if_neg ‹_›, m]; exact ⟨_, h⟩
  simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, a, b, rfl⟩ := h
  exact ⟨path, read, (q ▸ ⟨rfl, rfl, rfl⟩ : path.Beside _ _ _), R, a, b, sh⟩
end Proof
end KL.Final
