-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The proofs of Top.lean. -/
import FV.Gen.Funs
import FV.Lower
import FV.Proof.Once
import FV.Proof.Batch
import FV.Proof.Kept
import KL.RequestEntry
import KL.OnceCommit
namespace FV.Guarantee
open KL.Final
open Aeneas.Std (U8)
open Aeneas.Std.alloc.vec (Vec)
open Quick.Run (L)

theorem verify_steps {programs weights safeguard batch} (accepts : fv.verifier.verify programs weights safeguard batch = .ok ()) :
    ∃ head head' last, fv.once.check programs.weights.deref weights = .ok head ∧ fv.once.check programs.safeguard.deref safeguard = .ok head' ∧
      fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last := by
  unfold fv.verifier.verify at accepts
  obtain ⟨head, one, accepts⟩ := Tie.o_bind_inv accepts
  obtain ⟨head', two, accepts⟩ := Tie.o_bind_inv accepts
  obtain ⟨last, three, -⟩ := Tie.o_bind_inv accepts
  exact ⟨head, head', last, one, two, three⟩

/-- The heads of the one-time proofs, as klv finds them. -/
abbrev heads (k : KL.Klv.Kept) (weights safeguard : fv.files.Committed) (batch : fv.files.Batch) := let links := (weights.link.map file, safeguard.link.map file)
  k.heads false weights.commitment safeguard.commitment (batch.shared weights safeguard) links (k.papers.lists.isEmpty ∧ links = (none, none))

/-- What the Rust accepts passes on the sealed file's content. -/
theorem lowered {sealed} {programs : fv.files.Programs} (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) :
    ∃ k, KL.Klv.readKept sealed = some k ∧ (!k.papers.open && !k.papers.openOnce && seated k.papers) = true ∧ ∀ weights safeguard head head' batch,
      fv.once.check programs.weights.deref weights = .ok head → fv.once.check programs.safeguard.deref safeguard = .ok head' →
      (∀ {last}, fv.batch.unlisted programs.batch.deref head.deref head'.deref batch = .ok last → Batch.Passes k (heads k weights safeguard batch) batch) ∧
      (∀ {last}, fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last → (∀ c ∈ batch.clients.val, k.papers.allows c.request.prompt) ∧
        fv.batch.unlisted programs.batch.deref head.deref head'.deref batch = .ok last) ∧ (heads k weights safeguard batch).isSome := by
  unfold lower at lowers
  split at lowers; swap; cases lowers
  rename_i k read
  rcases first : Low.onceProgram k false with _ | a <;> rw [first] at lowers; cases lowers
  rcases second : Low.onceProgram k true with _ | b <;> rw [second] at lowers; cases lowers
  rcases third : Low.batchProgram k with _ | c <;> rw [third] at lowers <;> cases lowers
  replace read := Option.filter_eq_some_iff.1 read
  refine ⟨k, read.1, read.2, fun weights safeguard head head' batch one two => ?_⟩
  have found : heads k weights safeguard batch = some (Head.link k false (ByteIo.bytes head.deref.val), Head.link k true (ByteIo.bytes head'.deref.val)) := by
    rw [heads, Head.heads_eq, Tie.o_deref, Tie.o_deref]
    erw [Once.check_spec first _ _ one _ (by simp +contextual), Once.check_spec second _ _ two _ (by simp +contextual)]
    rfl
  rw [found]
  have same : ByteIo.bytes programs.batch.deref.val = L (file programs.batch) := by rw [Tie.o_deref]; exact (TreeKit.L_arr _).symm
  exact ⟨fun {_} => Batch.unlisted_spec third same _ _ _ _, fun {_} => Batch.check_spec third same _ _ _ _, rfl⟩

/-- The only layout that fits is the one that klv takes. -/
theorem places_eq {T : KL.Klv.Papers} {batch : fv.files.Batch} {places : Option ByteArray} (seats : seated T)
    (laid : places.getD .empty = batch.places ∧ T.lists.isEmpty = places.isNone ∧ places.all (T.Fits ·) ∧ (places = none → batch.layout = none)) :
    places = (batch.layout.map file <|> if T.spans = 0 then some .empty else none) := by
  obtain ⟨slots, spans⟩ := of_decide_eq_true seats
  obtain ⟨laid, kind, fits, bare⟩ := laid
  unfold fv.files.Batch.places at laid
  rcases given : batch.layout with _ | l <;> rw [given] at laid bare <;> cases places
  · rw [if_neg fun z => by cases (spans z).symm.trans kind]; rfl
  · obtain rfl : _ = ByteArray.empty := laid
    have size := (of_decide_eq_true fits).1
    rw [if_pos (by_contra fun z => by rw [if_neg z] at size; simp at size; omega)]; rfl
  · cases bare rfl
  · exact congrArg some laid

attribute [local irreducible] KL.Klv.onSealed KL.File.receipt KL.File.shownBits in
theorem alone {k heads batch} (seats : seated k.papers) (allowed : ∀ c ∈ batch.clients.val, k.papers.allows c.request.prompt) (h : Batch.Passes k heads batch) : (batch.clients.val ≠ [] ∨ batch.veiled.val ≠ []) ∧
    let run := @KL.Klv.onSealed ⟨false⟩ false (some (k, heads)) (file batch.proof) (batch.layout.map file <|> if k.papers.spans = 0 then some .empty else none)
    (∀ c ∈ batch.clients.val, k.papers.allows c.request.prompt ∧ run [c.asked.client] [file c.opening] = ([true], some [(c.asked.veiled.slot, c.bits.val)])) ∧
    ∀ x ∈ batch.veiled.val, run [] [file x.opening] = ([], some [(x.slot.val, x.bits.val)]) := by
  obtain ⟨asked, places, found, laid, said, met, opened⟩ := h
  have one {x} (h : Desk.Opens k.papers.slots (16 * KL.volume k.papers.maskShape) found x) : @KL.Klv.readingsBy k.papers ⟨false⟩ (some found) [x.opening] = some [(x.slot, x.bits)] := by
    simp [KL.Klv.readingsBy, show _ = _ from h, Nat.succ_le_of_lt (of_decide_eq_true seats).1]
  rw [← places_eq seats laid]
  exact ⟨asked, fun c mem => ⟨allowed c mem, (@said ⟨false⟩ _ _).trans (congrArg₂ Prod.mk (congrArg (fun x : Option Unit => [x.isSome]) (met c mem).1) (one (met c mem).2))⟩,
    fun x mem => (@said ⟨false⟩ _ _).trans (congrArg (Prod.mk _) (one (opened x mem)))⟩

open KL.Entry KL.Klv in
theorem agrees {sealed given build weights safeguard batch} {programs : fv.files.Programs}
    (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (noted : fits given build (noteOf sealed) = true) (yes : fv.verifier.verify programs weights safeguard batch = .ok ()) :
    ∃ content ∈ readKept sealed, let asked := batch.clients.val.map (·.asked); let veiled := batch.veiled.val.map (·.asked)
      AllYes asked veiled (verifyKept false (opening given false weights.commitment safeguard.commitment (batch.shared weights safeguard)
        (weights.link.map file, safeguard.link.map file) build (KL.Hash.blake false sealed) sealed) (file batch.proof)
        (batch.layout.map file <|> if content.papers.spans = 0 then some .empty else none) asked veiled) := by
  obtain ⟨head, head', _, one, two, three⟩ := verify_steps yes
  obtain ⟨k, read, closed, accepts⟩ := lowered lowers
  rw [Bool.and_eq_true, Bool.and_eq_true] at closed
  obtain ⟨asked, said, shown⟩ := alone closed.2 ((accepts _ _ _ _ _ one two).2.1 three).1
    ((accepts _ _ _ _ _ one two).1 ((accepts _ _ _ _ _ one two).2.1 three).2)
  refine ⟨k, read, ?_, by simpa only [List.length_map, ne_eq, List.length_eq_zero_iff] using asked⟩
  rw [verifyKept_eq, opening, if_pos noted, opened, if_pos rfl, read, Option.map_some, shutAll, shut, Option.filter_some, if_pos closed.1.2, Option.filter_some, if_pos closed.1.1]
  refine Prod.ext (List.map_congr_left (List.forall_mem_map.2 fun c mem => ?_))
    (List.map_congr_left (List.forall_mem_map.2 fun x mem => decide_eq_true ((congrArg (·.2.bind (·.lookup x.slot.val)) (shown x mem)).trans (by simp; rfl))))
  obtain ⟨listed, yes⟩ := said c mem
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨listed, congrArg (·.1.getD 0 false) yes⟩, (congrArg (·.2.bind (·.lookup c.asked.veiled.slot)) yes).trans (by simp; rfl)⟩

theorem sound {pin texts certificates oneTimeNames batchNames statement tokens build build' kept seals sealed} {programs : fv.files.Programs}
    (keeps : KL.Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept)
    (takes : KL.Entry.sealingAll build' (KL.Hash.blake false kept) kept seals = some sealed)
    (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) :
    ∃ (setup : Setup) (tag : _), (setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.OnceTags (L seals) tag) ∧
      setup.FormedOnce ∧ ∀ weights safeguard head head' batch last,
      fv.once.check programs.weights.deref weights = .ok head → fv.once.check programs.safeguard.deref safeguard = .ok head' →
      fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last →
      (batch.clients.val ≠ [] ∨ batch.veiled.val ≠ []) ∧ ∃ places ∈ setup.readPlaces batch.places,
        let proof receipt : setup.KeyedProof := ((places, tag), L seals, (batch.shared weights safeguard).files safeguard.commitment receipt,
          Links.files (weights.link.map file, safeguard.link.map file))
        (∀ c ∈ batch.clients.val, verifies setup (weights.commitment, safeguard.commitment) c.request (proof (file c.receipt)) (L (file c.opening)) = true) ∧
        ∀ x ∈ batch.veiled.val, verifiesCommitted setup (weights.commitment, safeguard.commitment) x.slot.val x.bits.val (proof .empty) (L (file x.opening)) = true := by
  obtain ⟨k, read, closed, accepts⟩ := lowered lowers
  obtain ⟨setup, reads, beside, formed, listed, tag, tags, same⟩ := Kept.onSealed_setup (reading := ⟨false⟩) keeps takes read
  refine ⟨setup, tag, ⟨reads, beside, tags⟩, formed, fun weights safeguard head head' batch _ one two three => ?_⟩
  obtain ⟨asked, said, shown⟩ := alone (Bool.and_eq_true_iff.1 closed).2 ((accepts _ _ _ _ _ one two).2.1 three).1
    ((accepts _ _ _ _ _ one two).1 ((accepts _ _ _ _ _ one two).2.1 three).2)
  specialize same weights.commitment safeguard.commitment (batch.shared weights safeguard) (weights.link.map file, safeguard.link.map file)
  have answer (c) (mem : c ∈ batch.clients.val) := same _ _ _ ((said c mem).2.trans_ne nofun)
  have answer' (x) (mem : x ∈ batch.veiled.val) := same _ _ _ ((shown x mem).trans_ne nofun)
  have laid : (batch.layout.map file <|> if k.papers.spans = 0 then some ByteArray.empty else none).getD .empty = batch.places := by
    unfold fv.files.Batch.places; cases batch.layout; split; all_goals rfl
  simp only [laid, Once.Answer] at answer answer'
  refine ⟨asked, ?_⟩
  cases r : setup.readPlaces batch.places with
  | none =>
    simp only [r] at answer answer'
    obtain ⟨c, mem⟩ | ⟨x, mem⟩ := asked.imp (List.exists_mem_of_ne_nil _) (List.exists_mem_of_ne_nil _)
    · cases (said c mem).2.symm.trans (answer c mem)
    · cases (shown x mem).symm.trans (answer' x mem)
  | some chosen =>
    simp only [r, cond_false] at answer answer'
    refine ⟨chosen, rfl, fun c mem => ?_, fun x mem => ?_⟩; swap
    · have b := (answer' x mem).2
      erw [shown x mem] at b
      exact (verifiesCommitted_iff ..).2 ((congrFun b x.slot.val).symm.trans (by simp))
    obtain ⟨a, b⟩ := answer c mem
    erw [(said c mem).2] at a b
    exact (verifies_iff ..).2 ⟨listed ▸ (said c mem).1, ⟨(List.head_eq_of_cons_eq a).symm, rfl⟩, (congrFun b c.asked.veiled.slot).symm.trans (by simp; rfl)⟩

theorem commits {sealed given build} {programs : fv.files.Programs} (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (noted : KL.Entry.fits given build (KL.Entry.noteOf sealed) = true) (guard : Bool) (x : fv.files.Committed) {front}
    (yes : fv.once_proof.first (if guard then programs.safeguard else programs.weights).deref 0#u8 x.id x.proof = .ok front) :
    KL.Entry.committing guard given false x.commitment build (KL.Hash.blake false sealed) sealed (file x.proof) = true := by
  unfold lower at lowers
  split at lowers; swap; cases lowers
  rename_i k read
  rcases first : Low.onceProgram k false with _ | a <;> rw [first] at lowers; cases lowers
  rcases second : Low.onceProgram k true with _ | b <;> rw [second] at lowers; cases lowers
  rcases third : Low.batchProgram k with _ | c <;> rw [third] at lowers <;> cases lowers
  obtain ⟨read, closed⟩ := Option.filter_eq_some_iff.1 read
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at closed
  refine decide_eq_true ⟨noted, ?_⟩
  rw [if_pos rfl, read, Option.any_some, KL.Klv.told_eq]
  refine decide_eq_true ⟨⟨by simp [closed.1], Batch.steps third⟩, ?_⟩
  cases guard
  exacts [Once.alone first _ _ yes, Once.alone second _ _ yes]
end FV.Guarantee
