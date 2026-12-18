-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedParts
import KL.FinalKeyedSeal
import KL.FinalOncePolicyRun
import KL.RequestRun
import Proofs.Iop.Files
import Proofs.Picked.Accepts
import Proofs.Picked.Source
import Proofs.Steps.SoundSteps
import Proofs.Surface.Pin

/-! The verifier program on raw files and a seal, in the page's terms. -/

noncomputable section
open scoped Classical
namespace Proofs.Picked
open Statements
open KL.Final (PublicFiles)

/-- A setup of the implementation as checked files with one set. -/
def single {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (S : KL.Final.Setup) {model} (named : scope S = some model)
    (formed : S.FormedOnce ∧ S.Unlisted) : ParsedVerifierDescription scope where
  last := 0
  few := by decide
  contents _ := S.toFiles
  settings _ := S.further
  sharedSlots _ := S.shared
  valid := ⟨fun _ => S.accepted, fun _ => S.listed, fun _ => ⟨formed.1, formed.2, fun _ _ => ⟨rfl, formed.1.1.rows_alike⟩⟩, fun _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩⟩
  sameSettings _ := rfl
  apart i j := ⟨rfl, fun _ => Subsingleton.elim (α := Fin 1) i j⟩
  toConstrainedModel := model
  gives := named

theorem readAs {raw : RawVerifierDescription} {F : KL.Final.PublicFiles} (r : F.Read raw.pin raw.texts raw.statement raw.tokens)
    (h : F.certificates = raw.certificates ∧ F.oneTimeNames = raw.oneTimeNames ∧ F.batchNames = raw.batchNames) : raw.ReadAs F :=
  ⟨r, h.1, h.2.1, h.2.2, Proofs.Surface.hashed r.pinned⟩

theorem read_unique {raw : RawVerifierDescription} {S S' : KL.Final.Setup} (a : raw.ReadAs S) (b : raw.ReadAs S') : S = S' := by
  obtain ⟨⟨⟨T, c, L, n, m⟩, X, s⟩, _, _⟩ := S
  obtain ⟨⟨⟨T', c', L', n', m'⟩, X', s'⟩, _, _⟩ := S'
  obtain rfl : T = T' := congrArg Prod.fst (Except.ok.inj (a.1.read.1.symm.trans b.1.read.1))
  obtain rfl : L = L' := a.1.read.2.symm.trans b.1.read.2
  obtain rfl : c = c' := a.2.1.trans b.2.1.symm
  obtain rfl : n = n' := a.2.2.1.trans b.2.2.1.symm
  obtain rfl : m = m' := a.2.2.2.1.trans b.2.2.2.1.symm
  obtain rfl : s = s' := a.1.kind.trans b.1.kind.symm
  obtain rfl : X = X' := by
    have u := a.1.stated
    have v := b.1.stated
    dsimp only at u v
    split_ifs at u v
    exacts [u.trans v.symm, u.2.trans v.2.symm]
  rfl

attribute [local irreducible] KL.Entry.keep KL.Entry.sealingAll KL.Hash.blake KL.Klv.readKept KL.Klv.Kept.sealedAll KL.Entry.sealsPass in
theorem kept_as {raw : RawVerifierDescription} {S : KL.Final.Setup} (read : raw.ReadAs S) {version out} (keeps : out ∈ raw.cached version) :
    ∃ R ∈ S.ahead (), ∃ k ∈ (KL.Klv.keptOf S.schedules R).sealedAll (Quick.Run.L raw.indexCommitments), KL.Klv.readKept out = some k ∧
      KL.Entry.sealsPass (KL.Klv.keptOf S.schedules R) raw.indexCommitments := by
  obtain ⟨first, keeps, seals⟩ := Option.bind_eq_some_iff.1 keeps
  obtain ⟨path, r, hints, R, ready, kept, -⟩ := KL.Final.Proof.kept_ready keeps
  obtain rfl := read_unique (S := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, KL.Final.Proof.listed _ r.listed.1⟩) (readAs r hints) read
  obtain ⟨-, k, a, k', s, b, yes, -⟩ := KL.Entry.sealingAll_some seals
  obtain rfl : KL.Klv.keptOf path.schedules R = k := Option.some.inj (kept.symm.trans a)
  exact ⟨R, ready, k', s, b, yes⟩

section
attribute [local irreducible] KL.Entry.opening KL.Entry.holding KL.Entry.held KL.Klv.onSealed KL.Klv.onSealedHeld KL.Entry.sealingAll
  KL.Hash.blake KL.Entry.keep KL.Final.Once.Answer KL.Entry.split KL.Entry.join KL.Entry.fits KL.Entry.noteOf

theorem setup_of_stored {raw : RawVerifierDescription} {version kept} (keeps : kept ∈ raw.cached version) :
    ∃ S : KL.Final.Setup, raw.ReadAs S ∧ S.FormedOnce ∧ S.Unlisted := by
  obtain ⟨first, keeps, seals⟩ := Option.bind_eq_some_iff.1 keeps
  obtain ⟨S, r, ⟨a, b, c⟩, -⟩ := KL.Final.Once.sealedAndHeld_eq_verifier keeps seals
  exact ⟨S, readAs r ⟨a, b, c⟩, (KL.Final.Setup.SealedAllAs.formed ⟨_, _, _, ⟨_, _, _, _, r, by rw [a, b, c]; exact keeps⟩, seals⟩).imp_right And.left⟩

end

open KL KL.Klv KL.Final FlashProve.Compiler Quick.Run in
attribute [local irreducible] Hash.blake Kept.sealed Seal.check in
theorem taken {files : PublicFiles} {R k sealed tag} (h : files.ahead () = some R) (s : (keptOf files.schedules R).sealed (L sealed) = some k) (named : files.Tags (L sealed) tag)
    (yes : let T := files.schedules; Seal.check T.kinds T.slim.index T.slim.part T.data (Public.front R.batch.1.ops) T.indexFrame sealed) (places) :
    FlashProve.Compiler.Check.at (Hash.hashBy true) (files.sealing.take (places, tag) (L sealed)) = some () := by
  rw [Final.Proof.ahead_eq] at h; replace h := (before_ok h).1
  replace named : tag.1 = sealId files.schedules.indexFrame (L sealed) ++ ((L sealed).drop 32).take 32 := by
    rw [named, idOf, evaluate_bind, sealId, File.hashL_eq (Hash.blake_eq true), File.hashL_eq (Hash.blake_eq true)]; rfl
  have turn {S S' : Guarded HashCore.F128.p128} {m m' frame x} (k : FlashProve.Compiler.Check.at x (S'.unseals frame (m', tag) (L sealed)) = some ()) (a : S.toPair.defined = S'.toPair.defined)
      (b : S.index = S'.index) (c : ∀ s z, S.seen true (S.feed s (Function.update (S.batchData m) indexZ z)) 0 0 = S'.seen true (S'.feed s (Function.update (S'.batchData m') indexZ z)) 0 0) :
      FlashProve.Compiler.Check.at x (S.unseals frame (m, tag) (L sealed)) = some () := by
    have e (s) : S.indexAt s m = S'.indexAt s m' := funext fun _ => by rw [Guarded.indexAt, a, c]; rfl
    unfold Guarded.unseals at k ⊢
    rw [show S.toPair.indexSizes = S'.toPair.indexSizes from congrArg (Public.sizes · |>.getD _) a, b]
    convert k using 12 <;> simp only [e]
  show FlashProve.Compiler.Check.at _ (files.kernel.unseals files.schedules.indexFrame (places, tag) (L sealed)) = _
  obtain ⟨files, X, _ | _⟩ := files
  · let path : PublicFiles := ⟨files, X, false⟩
    have := (Final.Proof.seal_taken (M := path.meaning) (inp := fun _ _ => none) files.schedules.describe [] 1 #[] h s named (fun _ _ => rfl) yes path.kernel.bareKinds id).2
    dsimp only [Guarded.sealing] at this
    exact turn (S := path.kernel) this rfl rfl fun _ _ => rfl
  let path : PublicFiles := ⟨files, X, true⟩
  have none' (g : ℕ × Bool × Array ℕ → Datum) : ∀ i ∉ files.schedules.lists.map (·.1), (files.schedules.lists.map fun q => (q.1, g q)).lookup i = none := fun i m =>
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => by simpa using fun e : i = q.1 => m (e ▸ List.mem_map_of_mem u))
  have := (Final.Proof.seal_taken (M := path.meaning) (inp := fun _ _ => none) [] (let e := Papers.entries places.1; files.schedules.lists.map fun q =>
    (q.1, .pick (if q.2.1 then e.mapIdx fun j x => j % files.schedules.spans - x else e))) 1 #[] h s named (none' _) yes path.kernel.bareKinds id).2
  dsimp only [Guarded.sealing] at this
  exact turn (S := path.kernel) this rfl rfl fun _ _ => rfl

/-- All seals in this string pass, the first under this tag. -/
def Taken {M W S V} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W S V} (Y : KL.Paths.Outer modes) (m : M) (tag : KL.Tag) (sealed : Bytes) : Prop :=
  FlashProve.Compiler.Check.at (KL.Hash.hashBy true) (Y.inner.take (m, tag) (Y.own m sealed)) = some () ∧ FlashProve.Compiler.Check.at (KL.Hash.hashBy true) (Y.take m sealed) = some ()

open KL KL.Klv KL.Final FlashProve.Compiler Quick.Run in
attribute [local irreducible] Hash.blake Kept.sealed Kept.sealedAll Seal.check Entry.sealsPass in
theorem taken_of {raw : RawVerifierDescription} {S : Setup} {R k} (ready : R ∈ S.ahead ()) (s : k ∈ (keptOf S.schedules R).sealedAll (L raw.indexCommitments))
    (yes : Entry.sealsPass (keptOf S.schedules R) raw.indexCommitments) {tag} (named : S.OnceTags (L raw.indexCommitments) tag) (places) : Taken S.outer places tag (L raw.indexCommitments) := by
  have p := ready; rw [Option.mem_def, Final.Proof.ahead_eq] at p; replace p := (before_ok p).1
  obtain ⟨-, k₁, s₁, -⟩ := all_some s
  have c := Once.Proof.own_checked s₁ yes
  have n := Once.Proof.own_length p s
  refine ⟨?_, ?_⟩
  · unfold PublicFiles.OnceTags at named
    show Check.at _ (S.sealing.take (places, tag) ((L raw.indexCommitments).take S.kernel.ownLength)) = _
    rw [n] at named ⊢; rw [Option.mem_def, ← Once.Proof.own_eq] at s₁; rw [← Once.Proof.own_eq] at named ⊢
    exact taken ready s₁ named c places
  · have t := all_taken (M := S.meaning) (inp := fun _ _ => none) S.schedules.describe [] 1 #[] p s yes
    obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := S <;> exact t

theorem taken_all {raw : RawVerifierDescription} {S : KL.Final.Setup} (read : raw.ReadAs S) {version out} (keeps : out ∈ raw.cached version) {tag} (named : S.OnceTags (Quick.Run.L raw.indexCommitments) tag) (places) :
    Taken S.outer places tag (Quick.Run.L raw.indexCommitments) :=
  let ⟨_, ready, _, s, _, yes⟩ := kept_as read keeps; taken_of ready s yes named places

/-- If all seals pass, the keys cut from them are those of the implementation's proof. -/
theorem raw_src (raw : RawVerifierDescription) {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes}
    (k : P.Outers p m modes Y) {tag} (t : Taken Y m tag (Quick.Run.L raw.indexCommitments)) :
    P.Takes (ruledHash FlashProve.blake2b) p (raw.key p) (raw.commitKey p false) (raw.commitKey p true) ∧
      ∀ files, P.outerProof m (raw.proof p files) = ((m, tag), Quick.Run.L raw.indexCommitments, files.src) := by
  have takes := k.takes_unpacked (ruledHash FlashProve.blake2b) t.1 t.2
  have back files := k.outerProof_ofOuter (ruledHash FlashProve.blake2b) files t.1 t.2
  obtain ⟨I, index⟩ : ∃ I, P.index p = some I := by obtain ⟨_, _, _, _, _, _, _, _, I, B, -⟩ := k; exact ⟨I, B.index⟩
  have e : P.unpacked p tag (Quick.Run.L raw.indexCommitments) = (raw.key p, raw.commitKey p false, raw.commitKey p true) := by
    rw [← KL.Bridge.Tie.toList_eq] at takes ⊢
    refine Prod.ext ?_ rfl
    have one := takes.1
    simp only [HolographicProtocol.unpacked, RawVerifierDescription.key, index, Option.elim_some] at one ⊢
    simp only [PublicIndex.check, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at one
    rw [evaluate_workRuled, Proofs.Hash.blake2bHash_eq]
    exact congrArg (IndexKey.mk · _) one.1.1.symm
  simp only [HolographicProtocol.ofOuter, e] at takes back
  exact ⟨takes, fun files => back files.src⟩

theorem raw_reads (raw : RawVerifierDescription) {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes}
    (k : P.Outers p m modes Y) {tag} (t : Taken Y m tag (Quick.Run.L raw.indexCommitments)) (h C) (files : ProofStrings) (evidence : List Bytes) :
    let π : Y.Proof := ((m, tag), Quick.Run.L raw.indexCommitments, files.src)
    let A := (Y.bitCheck false).underRule FlashProve.Compiler.endRule; let B := (Y.bitCheckSome false).underRule FlashProve.Compiler.endRule
    let page all slot := ((P.readOpenings C (raw.proof p files) evidence all).evaluate h slot).map (m, ·)
    (A.read C (A.shared π) evidence).evaluate h = page true ∧ (B.read C (B.shared π) evidence).evaluate h = page false := by
  intro π A B page
  have e := (raw_src raw k t).2 { files with slotString := [] }
  exact ⟨(congrArg (fun π => (A.read C π evidence).evaluate h) e).symm.trans (k.bitCheckRead_eq h C _ (raw.proof p files).2.2 _ []),
    (congrArg (fun π => (B.read C π evidence).evaluate h) e).symm.trans (k.bitCheckSomeRead_eq h C _ (raw.proof p files).2.2 _ [])⟩

/-- One commit file under its key. -/
theorem lone_of (raw : RawVerifierDescription) {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes}
    (k : P.Outers p m modes Y) {tag} (t : Taken Y m tag (Quick.Run.L raw.indexCommitments)) (C file) : let h := ruledHash FlashProve.blake2b; let K := Y.once m (Quick.Run.L raw.indexCommitments); let _ := modes.names
    Check.at h (do P.weights.checkString false false (← P.drawString) (raw.commitKey p false) C file) = FlashProve.Compiler.Check.at h (KL.Paths.Once.lone K.1 modes.model modes.randomString C file) ∧
    ∀ part ∈ modes.safeguard, Check.at h (do P.safeguard.checkString true false (← P.drawString) (raw.commitKey p true) C file) = FlashProve.Compiler.Check.at h (KL.Paths.Once.lone K.2 part modes.randomString C file) := by
  obtain ⟨takes, own⟩ := raw_src raw k t
  have e : P.packed p (raw.key p) (raw.commitKey p false) (raw.commitKey p true) = _ := congrArg (·.2.1) (own ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, C, [], []⟩)
  obtain ⟨_, _, _, _, _, _, Y, _, _, B, pack, -⟩ := k
  obtain ⟨-, -, w, s⟩ := pack _ _ _ _ takes
  rw [e] at w s
  obtain rfl := B.string
  refine ⟨?_, fun _ m => Option.some.inj m ▸ ?_⟩ <;> simp only [Check.at_bind, Check.at_liftM, Option.bind_some, KL.Paths.Once.lone, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_liftM, ← P.drawString_eq]
  exacts [Proofs.Compiler.keyed_first w .., Proofs.Compiler.keyed_first s ..]

theorem published_of (raw : RawVerifierDescription) {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes}
    (k : P.Outers p m modes Y) {tag} (t : Taken Y m tag (Quick.Run.L raw.indexCommitments)) (C : Commitment × Commitment) (f : ProofStrings) :
    let h := ruledHash FlashProve.blake2b; let K := Y.once m (Quick.Run.L raw.indexCommitments); let _ := modes.names; let s := (FlashProve.Compiler.drawString modes.randomString).evaluate h
    (FlashProve.Compiler.Check.at h (KL.Paths.Once.whole modes.model modes.modelLink K.1 s C.1 f.weights.commitString f.weights.link f.weights.copy)).isSome →
    (∃ part ∈ modes.safeguard, (FlashProve.Compiler.Check.at h (KL.Paths.Once.whole part modes.safeguardLink K.2 s C.2 f.safeguard.commitString f.safeguard.link f.safeguard.copy)).isSome) →
    (P.checkPublished C (raw.proof p f).2.2).evaluate blake2bHash = true := by
  obtain ⟨takes, own⟩ := raw_src raw k t
  have e : P.packed p (raw.key p) (raw.commitKey p false) (raw.commitKey p true) = _ := congrArg (·.2.1) (own f)
  obtain ⟨_, _, _, _, _, _, Y, _, _, B, pack, -⟩ := k
  obtain ⟨-, -, w, s⟩ := pack _ _ _ _ takes
  rw [e] at w s
  obtain rfl := B.string
  rintro h K _ string a ⟨_, ⟨⟩, b⟩
  rw [HolographicProtocol.checkPublished, evaluate_workRuled, Proofs.Hash.blake2bHash_eq]
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans (?_ : (Check.at h _).isSome = _)
  have u := Proofs.Compiler.filesAt_eq (h := h) w string C.1 (raw.proof p f).2.2.weights rfl
  have v := Proofs.Compiler.filesAt_eq (h := h) s string C.2 (raw.proof p f).2.2.safeguard rfl
  simp only [KL.Paths.Once.whole, FlashProve.Compiler.Check.at_bind] at a b
  obtain ⟨_, u, -⟩ := Option.bind_eq_some_iff.1 (u.symm.trans (Option.get_mem a))
  obtain ⟨_, v, -⟩ := Option.bind_eq_some_iff.1 (v.symm.trans (Option.get_mem b))
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Proofs.Compiler.checkFiles_split, P.drawString_eq h]
  erw [takes.2.1, takes.2.2, Option.bind_some, u, Option.bind_some, Option.bind_some, v]; rfl

theorem takes_of {P : HolographicProtocol} {p key a b} (t : P.Takes (ruledHash FlashProve.blake2b) p key a b) :
    ∀ check ∈ [P.keyPasses p key, P.weights.keyPasses a, P.safeguard.keyPasses b], check.evaluate blake2bHash = true := by
  rw [Proofs.Hash.blake2bHash_eq]
  refine List.forall_mem_cons.2 ⟨(Proofs.Steps.decides_iff _).2 ?_, List.forall_mem_cons.2 ⟨(Proofs.Steps.decides_iff _).2 ?_, List.forall_mem_singleton.2 ((Proofs.Steps.decides_iff _).2 ?_)⟩⟩
  exacts [by rw [Check.at_bind, Check.at_liftM, Option.bind_some]; exact Option.isSome_of_eq_some t.1, Option.isSome_of_eq_some t.2.1, Option.isSome_of_eq_some t.2.2]

/-- The decisions in parts: the test of the prompt, the check of the texts, and the bits at the slot. -/
theorem decisions_eq {P : HolographicProtocol} (C) (π : P.Proof) (requests bySlot) :
    let read (x : KL.Klv.Veiled) := (P.readOpenings (C, π.2.2.safeguardCommitment) π [Quick.Run.L x.opening] false).evaluate blake2bHash x.slot = some x.bits
    P.decisions C π requests bySlot = (requests.map fun x => decide ((x.client.1 ≠ [] ∧ P.Allows π.1 x.client.1) ∧
      (P.verify C x.client.1 x.client.2.1 (π.1, π.2.1, { π.2.2 with slotString := Quick.Run.L x.client.2.2 })).evaluate blake2bHash = true ∧ read x.veiled), bySlot.map fun x => decide (read x)) := by
  intro read
  refine Prod.ext (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_) (List.map_congr_left fun x _ => checkWithoutTexts_eq.trans (by rw [KL.Bridge.Tie.toList_eq]))
  obtain ⟨⟨_ | ⟨c, x⟩, y, file⟩, bits, opening⟩ := x; · simp
  refine checkAll_iff.trans ?_
  rw [checkWithoutTexts_iff, decide_eq_true_iff, KL.Bridge.Tie.toList_eq, KL.Bridge.Tie.toList_eq]
  unfold read KL.Klv.Asked.veiled; rw [Proofs.Compiler.number_eq]
  exact and_congr (and_iff_right nofun).symm (and_iff_right rfl)

attribute [local irreducible] KL.Final.PublicFiles.outer VerifiableInference.DeterministicOracleAlgorithm.evaluate in
/-- The answer under the key is that of the page's verifier. -/
theorem keyed_eq {scope} (files : ParsedVerifierDescription scope) (i) {raw : RawVerifierDescription} {d : Delivery} {said tag}
    (k : KL.Final.OnRequests.Answer (files.rooms.setup i) tag raw.indexCommitments (d.commitment, d.proof.safeguardCommitment) ((d.batchLayout.map List.toByteArray).getD .empty) d.proof.shared d.proof.links d.requests d.bySlot said)
    (taken : ∀ places, Taken (files.rooms.setup i).outer places tag (Quick.Run.L raw.indexCommitments)) (kind : d.batchLayout.isSome = files.sharedSlots i) : said = leanVerifier files i raw d := by
  let b (x : Bytes) : ByteArray := ⟨x.toArray⟩
  have bytes : (d.batchLayout.map b).getD .empty = b (d.batchLayout.getD []) := by cases d.batchLayout <;> rfl
  unfold KL.Final.OnRequests.Answer ProofStrings.shared ProofStrings.links at k
  rewrite [Standard.toByteArray_eq] at k
  have links : KL.Final.Links.files (d.proof.weights.link.map b, d.proof.safeguard.link.map b) = (d.proof.weights.link, d.proof.safeguard.link) := by
    cases d.proof.weights.link <;> cases d.proof.safeguard.link <;> rfl
  rw [leanVerifier, if_pos kind, files.readPlacement_eq, show (⟨(d.batchLayout.getD []).toArray⟩ : ByteArray) = _ from bytes.symm]
  cases e : (files.rooms.setup i).readPlaces ((d.batchLayout.map b).getD .empty) <;> rw [e] at k
  · exact k
  rename_i places
  obtain ⟨q, rfl⟩ := (files.placeEquiv i).surjective places
  rw [Option.map_some, show files.placementEquiv.symm ⟨i, files.placeEquiv i q⟩ = ⟨i, q⟩ from files.placementEquiv.symm_apply_apply ⟨i, q⟩]
  have m := files.outers_room ⟨i, q⟩
  have own := (raw_src raw m (taken _)).2
  dsimp only at k ⊢
  rw [links] at k
  rw [k, decisions_eq, Proofs.Hash.blake2bHash_eq]
  have r (x : KL.Klv.Veiled) (file) : let A := (files.rooms.setup i).onceBitCheckSome; let C := (d.commitment, d.proof.safeguardCommitment)
      (A.read C (A.shared ((files.placeEquiv i q, tag), Quick.Run.L raw.indexCommitments, ProofStrings.src { d.proof with slotString := file })) [Quick.Run.L x.opening]).evaluate FlashProve.blake2b x.slot =
        ((files.iop.readOpenings C (raw.proof ⟨i, q⟩ d.proof) [Quick.Run.L x.opening] false).evaluate FlashProve.blake2b x.slot).map (files.placeEquiv i q, ·) := by
    have r := (raw_reads raw m (taken _) FlashProve.blake2b (d.commitment, d.proof.safeguardCommitment) d.proof [Quick.Run.L x.opening]).2
    unfold KL.Final.PublicFiles.onceBitCheckSome
    generalize (files.rooms.setup i).outer = Y at r ⊢
    exact congrFun r x.slot
  have back {o : Option ℕ} {v} : o.map (files.placeEquiv i q, ·) = some (files.placeEquiv i q, v) ↔ o = some v := by cases o <;> simp
  refine Prod.ext (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_) (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_)
  · rw [KL.Final.verifies_iff, decide_eq_true_iff]
    refine and_congr ⟨fun a => ⟨fun z => ?_, (files.allows_iff ⟨i, q⟩ _).2 a⟩, fun a => (files.allows_iff ⟨i, q⟩ _).1 a.2⟩ (and_congr ((and_iff_left rfl).trans (iff_of_eq (congrArg (· = true) ?_))) (.trans (iff_of_eq (congrArg (· = _) (r x.veiled (Quick.Run.L x.client.2.2)))) back))
    · rw [show x.request.prompt = [] from z] at a; cases a
    exact ((m.verify_eq _ _ _ _ _ _).trans (by erw [own { d.proof with slotString := Quick.Run.L x.client.2.2 }]; rfl)).symm
  · rw [KL.Final.verifiesCommitted_iff, decide_eq_true_iff]
    exact .trans (iff_of_eq (congrArg (· = _) (r x []))) back

open KL KL.Klv in
attribute [local irreducible] Entry.opening Entry.holding Entry.held Entry.sealingAll Hash.blake Entry.keep Final.OnRequests.Answer verifyKept verifyHeld Entry.fits Entry.noteOf leanVerifier in
/-- On the stored file, and on a second file made from it. -/
theorem stored_eq {scope} (files : ParsedVerifierDescription scope) (i) {raw : RawVerifierDescription} (read : raw.ReadAs (files.variant i)) (d : Delivery) {version kept} (keeps : kept ∈ raw.cached version) (text log batch) :
    let C' := d.proof.safeguardCommitment; let f := { d.proof with batch }.shared
    let said := if Entry.fits text version (Entry.noteOf kept) then leanVerifier files i raw d else noToAll d.requests d.bySlot
    verifyKept log (Entry.opening text log d.commitment C' f d.proof.links version (Hash.blake false kept) kept) d.proof.batch.toByteArray (d.batchLayout.map List.toByteArray) d.requests d.bySlot = said ∧
    ∀ text₀ log₀, ∀ held ∈ Entry.holding text₀ log₀ d.commitment C' f d.proof.links version (Hash.blake false kept) kept,
      verifyHeld log (Entry.held text d.commitment C' version (Hash.blake false held) held) d.proof.batch.toByteArray (d.batchLayout.map List.toByteArray) d.requests d.bySlot = said := by
  intro C' f said
  obtain ⟨first, a, seals⟩ := Option.bind_eq_some_iff.1 keeps
  obtain ⟨x, r, hints, -, tag, tags, k⟩ := Final.OnRequests.program_isTheVerifier a seals
  obtain rfl := read_unique (raw := raw) (S' := files.rooms.setup i) (readAs r hints) read
  have one {s} (k : if Entry.fits text version (Entry.noteOf kept) ∧ (files.rooms.setup i).shared = (d.batchLayout.map List.toByteArray).isSome then
      Final.OnRequests.Answer (files.rooms.setup i) tag raw.indexCommitments (d.commitment, C') ((d.batchLayout.map List.toByteArray).getD .empty) d.proof.shared d.proof.links d.requests d.bySlot s else s = noToAll d.requests d.bySlot) : s = said := by
    rw [Option.isSome_map] at k
    split at k <;> rename_i c
    · exact (keyed_eq files i k (taken_all (S := files.rooms.setup i) read keeps tags) c.2.symm).trans (if_pos c.1).symm
    refine k.trans (Eq.symm (ite_eq_right_iff.2 fun y => ?_))
    unfold leanVerifier; rw [if_neg fun z => c ⟨y, z.symm⟩]; rfl
  replace k := k log (d.commitment, C') f d.proof.links
  exact ⟨one (k.1 text ..), fun _ _ _ m => one (k.2 _ _ _ m text ..)⟩

attribute [local irreducible] KL.Entry.sealingAll KL.Entry.keep KL.Entry.noteOf KL.Entry.checked KL.Entry.label in
theorem own_fits {raw : RawVerifierDescription} {version kept} (keeps : kept ∈ raw.cached version) : KL.Entry.fits raw.statement version (KL.Entry.noteOf kept) := by
  obtain ⟨first, a, seals⟩ := Option.bind_eq_some_iff.1 keeps
  have ⟨_, _, _, _, _, _, _, _, _, k⟩ := KL.Entry.sealingAll_some seals
  exact decide_eq_true ⟨(of_decide_eq_true k).1, .inl (KL.Final.Once.sealed_namesTheStatement a seals).1⟩

theorem stored_takes {scope} (files : ParsedVerifierDescription scope) (p : files.iop.BatchLayout) {raw : RawVerifierDescription} (read : raw.ReadAs (files.variant p.1)) {version}
    (some : (raw.cached version).isSome) : ∀ check ∈ [files.iop.keyPasses p (raw.key p), files.iop.weights.keyPasses (raw.commitKey p false),
      files.iop.safeguard.keyPasses (raw.commitKey p true)], check.evaluate blake2bHash = true := by
  obtain ⟨R, ready, k, s, -, yes⟩ := kept_as (S := files.rooms.setup p.1) read (Option.get_mem some)
  obtain ⟨tag, tags⟩ := KL.Final.Once.Proof.tagged ready s yes
  exact takes_of (raw_src raw (files.outers_room p) (taken_all (S := files.rooms.setup p.1) read (Option.get_mem some) tags _)).1

end Proofs.Picked
