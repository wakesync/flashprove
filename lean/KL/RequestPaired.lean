-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestPaired.lean: a slot and a request that klv pair accepts in two runs on the same files. -/
import KL.RequestRun
namespace KL.Final.OnRequests
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
attribute [local irreducible] verifies verifiesCommitted in
/-- **Two runs apart**, under one pin, id, gid, seals, commit files, links, places and batch file. If one accepts bits at a slot without texts, and the other a request whose receipt names this slot, the verifier of statement 1 accepts this request with these bits. -/
theorem pairedRuns {files : PublicFiles} {tag sealed commitments bytes shared links asked veiled answer asked' veiled' answer'}
    (one : Answer files tag sealed commitments bytes shared links asked veiled answer) (other : Answer files tag sealed commitments bytes shared links asked' veiled' answer')
    {x y} (slotPasses : (x, true) ∈ veiled.zip answer.2) (requestPasses : (y, true) ∈ asked'.zip answer'.1) (same : y.veiled.slot = x.slot) :
    ∃ chosen ∈ files.readPlaces bytes, verifies files commitments ⟨y.client.1, y.client.2.1, x.bits⟩ ((chosen, tag), L sealed, shared.files commitments.2 y.client.2.2, links.files) (L x.opening) = true := by
  unfold Answer at one other
  cases e : files.readPlaces bytes <;> rw [e] at one other <;> cases one <;> cases other
  · cases Final.Proof.zipped (f := fun _ => false) slotPasses
  rename_i chosen
  have u := Final.Proof.zipped requestPasses; have v := Final.Proof.zipped slotPasses
  obtain ⟨a, b, -⟩ := (verifies_iff_committed ..).1 u
  refine ⟨chosen, rfl, (verifies_iff_committed ..).2 ⟨a, b, ?_⟩⟩
  have k := (verifiesCommitted_iff ..).1 v
  rw [← same] at k; exact (verifiesCommitted_iff ..).2 k
/-- No two of these files, or of the two lines that are hashed, have one digest. -/
def Apart (held batch : ByteArray) (places : Option ByteArray) (held' batch' : ByteArray) (places' : Option ByteArray) : Prop :=
  let line held batch (places : Option ByteArray) := blake false held ++ blake false batch ++ places.elim .empty (blake false)
  Set.InjOn (blake false) {held, held', batch, batch', places.getD .empty, places'.getD .empty, line held batch places, line held' batch' places'}
/-- Equal printed digests name one held file, batch file and layout, short of a collision. -/
theorem filesDigest_names {held held' batch batch' : ByteArray} {places places' : Option ByteArray} (same : Entry.filesDigest (blake false held) batch places = Entry.filesDigest (blake false held') batch' places')
    (noCollision : Apart held batch places held' batch' places') : held = held' ∧ batch = batch' ∧ places = places' := by
  have long b : (L (blake false b)).length = 32 := by rw [blake_eq, evaluate_hash]; exact HashCore.Dig.length_bytes _
  have join (a b : ByteArray) : L (a ++ b) = L a ++ L b := by simp [L]
  have e := congrArg L (noCollision (by simp) (by simp) same)
  rw [join, join, join, join] at e
  obtain ⟨e, w⟩ := List.append_inj e (by simp [long])
  obtain ⟨u, v⟩ := List.append_inj e (by simp [long])
  refine ⟨noCollision (by simp) (by simp) (Quick.Run.L_inj u), noCollision (by simp) (by simp) (Quick.Run.L_inj v), ?_⟩
  have n := congrArg List.length w
  cases places <;> cases places'
  exacts [rfl, absurd (n.trans (long _)) (by decide), absurd (n.symm.trans (long _)) (by decide), congrArg some (noCollision (by simp) (by simp) (Quick.Run.L_inj w))]
attribute [local irreducible] Entry.holding Entry.sealingAll blake Entry.noteOf Answer Passed verifies readThin in
/-- **Two runs on held files, paired by the printed digest and the slot.** The client runs behind its own keep, seal and hold; the other run is anyone's. If that one accepts bits at the slot that the client's accepted receipt names, the verifier of statement 1 accepts the client's request with these bits. -/
theorem pairedByDigest {build file givenAtHold logAtHold} {commitments : Commitment × Commitment} {oneTime} {links : Links} {heads}
    (holds : heads ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 oneTime links build (blake false file) file)
    (setup : Setup) {kept} (keeps : setup.KeptAs build kept) (sealed) : ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ held, Reached build file heads commitments out held → ∃ tag, setup.OnceTags (L sealed) tag ∧
      ∀ given log batch (places : Option ByteArray) (asked : List Asked) veiled given' log' id gid build' held' batch' (places' : Option ByteArray) asked' (veiled' : List Veiled) (x : Veiled) (y : Asked),
        Entry.filesDigest (blake false held) batch places = Entry.filesDigest (blake false held') batch' places' → Apart held batch places held' batch' places' →
        (y, true) ∈ asked.zip (verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places asked veiled).1 →
        (x, true) ∈ veiled'.zip (verifyHeld log' (Entry.held given' id gid build' (blake false held') held') batch' places' asked' veiled').2 → y.veiled.slot = x.slot →
        ∃ chosen ∈ setup.readPlaces (places.getD .empty), verifies setup commitments ⟨y.client.1, y.client.2.1, x.bits⟩ ((chosen, tag), L sealed, Shared.files { oneTime with batch } commitments.2 y.client.2.2, links.files) (L x.opening) = true := fun out seals held road => by
  obtain ⟨-, tag, tags, k⟩ := joined_isTheVerifier holds setup keeps sealed out seals held road
  refine ⟨tag, tags, fun given log batch places asked veiled given' log' id gid build' held' batch' places' asked' veiled' x y same no a b slot => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := filesDigest_names same no
  have read {g c c' d t} (e : Entry.held g c c' d (blake false held) held = some t) : readThin held = some t := by
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; rw [unheld, if_pos rfl] at e; exact (Option.filter_eq_some_iff.1 e).1
  have none' l all some : verifyHeld l none batch places all some = noToAll all some := verdicts_none ..
  have one : Entry.held given' id gid build' (blake false held) held = Entry.held given commitments.1 commitments.2 build (blake false held) held := by
    cases u : Entry.held given' id gid build' (blake false held) held; · rw [u, none'] at b; cases Final.Proof.zipped (f := fun _ => false) b
    cases v : Entry.held given commitments.1 commitments.2 build (blake false held) held; · rw [v, none'] at a; cases Final.Proof.zipped (f := fun _ => false) a
    exact (read u).symm.trans (read v)
  rw [one] at b
  have u := (k given log batch places veiled).1 asked; have v := (k given log' batch places veiled').1 asked'
  dsimp only at u v
  split at u; swap; · rw [u] at a; cases Final.Proof.zipped (f := fun _ => false) a
  exact pairedRuns ((if_pos ‹_›).mp v) u b a slot
end KL.Final.OnRequests
