-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ClosedHeld
import Proofs.Core.Executable
import Proofs.Extra.CallsExit
import Proofs.Extra.CallsFiles

/-! The calls on stored results give the answers of all checks. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Calls
open Statements KL.Entry Proofs.Picked Proofs.Front Proofs.Core
open KL.Klv hiding fits checked
open KL.Hash (blake)
open Quick.Run (L)

attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits keep farOf KL.Entry.checked label sealsPass Kept.sealedAll onceNote

theorem seal_eq {v v' d a s x y} (h : sealingAll v d a s = some x) (h' : sealingAll v' d a s = some y) : x = y ∧ fits none v (noteOf a) := by
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨_, ⟨f, r⟩, _, s, -, -, rfl⟩ := h; obtain ⟨_, ⟨-, r'⟩, _, s', -, -, rfl⟩ := h'
  cases r.symm.trans r'; cases s.symm.trans s'; exact ⟨rfl, f.1⟩

attribute [local irreducible] sealingAll keepSpecified keepNamed sealableAll in
/-- The two commands give a stored result. -/
theorem stored_of {d : VerifierDescription} {i build slots files text first stored}
    (a : first ∈ (cachingVerifierWithSlots build slots).cacheDescription d i files text) (b : stored ∈ (cachingVerifierWithSlots build slots).cacheKeys d i first) : let raw := d.raw (.ofNat _ i)
    let note := noteOf stored.toByteArray
    (∃ v, keep raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens v = some first.toByteArray ∧
      sealingAll v (blake false first.toByteArray) first.toByteArray raw.indexCommitments = some stored.toByteArray) ∧
    fits none (toString build) note ∧ ∀ far, endsAs note far ↔ far = farIn raw.texts := by
  intro raw note
  replace b : sealingAll .. = _ := out_mem b
  obtain ⟨-, _, -, _, -, -, -, -, far, fit⟩ := sealingAll_some b
  replace a := (Option.filter_eq_some_iff.1 (out_mem a)).1
  suffices ∃ v, keepNamed raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens v = some first.toByteArray ∧
      sealingAll v (blake false first.toByteArray) first.toByteArray raw.indexCommitments = some stored.toByteArray by
    obtain ⟨v, k, s⟩ := this
    exact ⟨⟨v, (keepNamed_eq k).1, s⟩, fit, fun x => by rw [← (keepNamed_eq k).2, endsAs, endsAs, far]⟩
  obtain ⟨t, e, a⟩ := Option.bind_eq_some_iff.1 a
  exact ⟨_, (Option.filter_eq_some_iff.1 e).1 ▸ (keepSpecified_eq a).2, b⟩

theorem no_of {log} : (∀ {o}, (@onSealed ⟨false⟩ log o = fun _ _ c _ => KL.Entry.no c) → ∀ x y, verifyKept log o x y = noToAll) ∧
    ∀ {o}, (@onSealedHeld ⟨false⟩ log o = fun _ _ c _ => KL.Entry.no c) → ∀ x y, verifyHeld log o x y = noToAll := by
  refine ⟨fun e x y => ?_, fun e x y => ?_⟩
  · obtain k | ⟨_, -, -, k⟩ := (KL.Final.OnRequests.program_runsTheSteps log x y).1 _; · exact k
    rw [k, e]; funext; exact byCalls_no ..
  · obtain k | ⟨_, -, -, k⟩ := (KL.Final.OnRequests.program_runsTheSteps log x y).2 _; · exact k
    rw [k, e]; funext; exact byCalls_no ..
theorem kept_none {log x y} : verifyKept log none x y = noToAll := funext₂ fun _ _ => verdicts_none ..
theorem held_none {log x y} : verifyHeld log none x y = noToAll := funext₂ fun _ _ => verdicts_none ..
theorem shut_all {o} (e : shut o = none) : shutAll o = none := by
  cases o; · rfl
  rw [shutAll, Option.filter_some]; split; exacts [e, rfl]

variable (build : ℕ) (o : CallOptions) (layout : Option Bytes) (C : Commitment) (π : ProofStrings)
/-- The two calls on files, for any lists. -/
def onKept (digest file : Bytes) : List Asked → List Veiled → Verdicts := let b := List.toByteArray
  verifyKept o.logging (opening o.printedSpec o.logging C π.safeguardCommitment { π with batch := [] }.shared π.links (toString build) (b digest) (b file)) (b π.batch) (layout.map b)
def onHeld (digest file : Bytes) : List Asked → List Veiled → Verdicts := let b := List.toByteArray
  verifyHeld o.logging (held o.printedSpec C π.safeguardCommitment (toString build) (b digest) (b file)) (b π.batch) (layout.map b)
def Back (right : List Asked → List Veiled → Verdicts) (call : Bytes → Bytes → List Asked → List Veiled → Verdicts) (written : Bytes) (Condition : Prop) : Prop :=
  ∀ file, Set.InjOn concreteHash {file, written} → call (concreteHash written) file = if file = written ∧ Condition then right else noToAll

variable {build o layout C π} {slots : List SlotRequest}
attribute [local irreducible] verifyKept verifyHeld opening held holding join split holdSide endsAs leanVerifier sealingAll committingBase Kept.commit

theorem back_of {right written} {Condition : Prop} : ((onKept build o layout C π (concreteHash written) written = if Condition then right else noToAll) → Back right (onKept build o layout C π) written Condition) ∧
    ((onHeld build o layout C π (concreteHash written) written = if Condition then right else noToAll) → Back right (onHeld build o layout C π) written Condition) := by
  refine ⟨fun h file apart => ?_, fun h file apart => ?_⟩ <;> (by_cases e : file = written; · subst e; simpa only [true_and] using h)
  all_goals
    have : L (blake false file.toByteArray) ≠ L (concreteHash written).toByteArray := fun k => e (apart (.inl rfl) (.inr rfl) (by rwa [← hash_L, Quick.Run.L_toByteArray] at k))
    rw [if_neg fun k => e k.1]
  · unfold onKept; dsimp only; rw [opening_other this, kept_none]
  · unfold onHeld; dsimp only; rw [held_other this, held_none]

theorem split_mem {file x} (m : x ∈ (cachingVerifierWithSlots build slots).split file) :
    split (toString build) (blake false file.toByteArray) file.toByteArray = some (x.1.toByteArray, x.2.toByteArray) := by
  obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 m
  dsimp only; rw [forth, forth]; exact k

open KL.Final in
attribute [local irreducible] OnRequests.Answer in
theorem closed_eq (V : ParsedVerifierDescription) (i) {raw : RawVerifierDescription} {R k} (ready : R ∈ (V.variant i).ahead ()) (kind : V.sharedSlots i = !(V.contents i).schedules.lists.isEmpty)
    (s : k ∈ (keptOf (V.contents i).schedules R).sealedAll (L raw.indexCommitments)) (yes : sealsPass (keptOf (V.contents i).schedules R) raw.indexCommitments) (log a b) :
    verifyClosed (keptOf (V.contents i).schedules R) raw.indexCommitments log C π.safeguardCommitment π.shared (layout.map List.toByteArray) π.links a b = Statements.leanVerifier V i raw ⟨"", C, layout, π, a, b⟩ := by
  let S := V.rooms.setup i
  obtain ⟨tag, named⟩ := Once.Proof.tagged (files := S) ready s yes
  have z := OnRequests.closed_answers (files := S) ready s yes named kind log C π.safeguardCommitment π.shared (layout.map List.toByteArray) π.links a b
  simp only [Option.isSome_map] at z
  by_cases g : S.shared = layout.isSome
  · exact keyed_eq V i (d := ⟨"", C, layout, π, _, _⟩) ((if_pos g).mp z) (taken_of (S := S) ready s yes named) g.symm
  refine ((if_neg g).mp z).trans ?_
  unfold Statements.leanVerifier; rw [if_neg fun z => g z.symm]; rfl

/-- The file holds the programs of this length variant. -/
def Holds (V : ParsedVerifierDescription) (i : Fin (V.last + 1)) (first : ByteArray) : Prop :=
  ∃ R ∈ (V.variant i).ahead (), readKept first = some (keptOf (V.contents i).schedules R)

theorem holds_of {V : ParsedVerifierDescription} {i} {raw : RawVerifierDescription} (read : raw.ReadAs (V.variant i)) {first v}
    (keeps : keep raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens v = some first) : Holds V i first := by
  let S := V.rooms.setup i
  exact KL.Final.Once.Proof.read (setup := S) ⟨_, _, _, _, read.1, by rw [show S.certificates = _ from read.2.1, show S.oneTimeNames = _ from read.2.2.1, show S.batchNames = _ from read.2.2.2.1]; exact keeps⟩

theorem calls (V : ParsedVerifierDescription) (i : Fin (V.last + 1)) {raw : RawVerifierDescription} (kind : V.sharedSlots i = !(V.contents i).schedules.lists.isEmpty) {first stored : Bytes} {v}
    (keeps : Holds V i first.toByteArray)
    (seals : sealingAll v (blake false first.toByteArray) first.toByteArray raw.indexCommitments = some stored.toByteArray)
    (mark : fits none (toString build) (noteOf stored.toByteArray)) :
    let S := cachingVerifierWithSlots build slots; let n := noteOf stored.toByteArray; let Fit : Prop := fits o.printedSpec v n
    let Back := Back fun a b => leanVerifier V i raw ⟨"", C, layout, π, a, b⟩; let one := onKept build o layout C π; let two := onHeld build o layout C π
    Back one stored Fit ∧
    (∀ D D' batch client second, let π' := { π with safeguardCommitment := D', batch, slotString := client }
      (S.IsCommitmentCache stored D π' second ∨ ∃ o' own common held, S.Parts stored own common ∧ S.IsCommitmentCache common D π' held ∧ second ∈ S.joinParts o' own held D D') →
      Back two second (Fit ∧ (D, D') = (C, π.safeguardCommitment))) ∧
    ((∀ file, file = first ∨ file ∈ (S.split stored).map (·.1) → Back one file False ∧ ∀ D π' second, S.IsCommitmentCache file D π' second → Back two second False) ∧
      ∀ file, (file ∈ (S.split stored).map (·.2) ∨ ∃ o' other g D own, file ∈ S.cacheOneCommitment o' other g D own) → Back two file False) ∧
    ∀ g D string hash, (S.commitOnKeyCache o hash stored g D string ∨ ∃ own hash' common, S.Parts stored own common ∧ S.commitOnParts o hash own hash' common g D string) →
      fits o.printedSpec v n ∧ ∃ k ∈ readKept stored.toByteArray, (k.commit g o.logging D string.toByteArray).isSome := by
  intro S n Fit Back one two
  letI : SlotsRead := ⟨false⟩
  obtain ⟨R, ready, r⟩ := keeps
  obtain ⟨-, _, r', _, s, -, pass, -, -, here⟩ := sealingAll_some seals; cases r.symm.trans r'
  have same t : fits t (toString build) n = fits t v n := Bool.eq_iff_iff.2 ⟨refit here, refit mark⟩
  have right := KL.Final.OnRequests.sealed_calls r seals o.printedSpec o.logging C π.safeguardCommitment { π with batch := [] }.shared π.links π.batch.toByteArray (layout.map List.toByteArray)
  erw [funext₂ (closed_eq (π := π) V i ready kind s pass o.logging)] at right
  have note {t log c c' f l u d a} := (@notes t log c c' f l u d a .empty .empty).1
  refine ⟨back_of.1 ?_, fun D D' batch client second m => back_of.2 ?_, ⟨fun file m => ?_, fun file m => back_of.2 ?_⟩, fun g D string hash yes => ?_⟩
  · unfold onKept; dsimp only; rw [hash_eq]
    refine .trans ?_ (right.1.trans (by congr))
    unfold opening; rw [same]
  · obtain ⟨t, u, m⟩ : ∃ t u, second.toByteArray ∈ holding t o.logging D D' { π with batch := [] }.shared π.links u (blake false stored.toByteArray) stored.toByteArray := by
      obtain m | ⟨_, own, common, _, ⟨_, _, _, room, other, apart⟩, once, joined⟩ := m; · exact held_of_second m _
      obtain ⟨_, _, once⟩ := held_of_second once o.logging
      replace joined := out_mem joined; replace room := split_mem room
      exact ⟨_, _, join_any room (split_mem other) (by rwa [back, back]) once joined⟩
    unfold onHeld; dsimp only; rw [hash_eq]
    by_cases e : (D, D') = (C, π.safeguardCommitment); swap
    · rw [held_ids m e, held_none, if_neg fun k => e k.2]
    cases e; simp only [and_true]
    refine .trans ?_ ((right.2 _ _ _ (holding_at here m)).trans (by congr))
    unfold held; rw [note _ m, same]
  · suffices k : ∃ u, fits none u (noteOf file.toByteArray) ∧ ∀ D (π' : ProofStrings) t, let f := { π' with batch := [] }.shared
        (∀ x y, verifyKept o.logging (opening t o.logging D π'.safeguardCommitment f π'.links u (blake false file.toByteArray) file.toByteArray) x y = noToAll) ∧
        ∀ z ∈ holding none o.logging D π'.safeguardCommitment f π'.links u (blake false file.toByteArray) file.toByteArray, ∀ x y,
          verifyHeld o.logging (held t D π'.safeguardCommitment u (blake false z) z) x y = noToAll by
      obtain ⟨u, fit, k⟩ := k
      refine ⟨back_of.1 ?_, fun D π' second m => back_of.2 ?_⟩
      · unfold onKept; dsimp only; rw [hash_eq, if_false]
        obtain e | e := opening_at fit <;> rw [e]; exacts [by rw [kept_none], by rw [(k ..).1]]
      obtain ⟨_, _, m⟩ := held_of_second m o.logging
      unfold onHeld; dsimp only; rw [hash_eq, if_false]
      by_cases e : (D, π'.safeguardCommitment) = (C, π.safeguardCommitment); swap; · rw [held_ids m e, held_none]
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e; rw [← e']
      obtain e | e := held_at (a := second.toByteArray) (note _ m ▸ fit) <;> rw [e]; exacts [by rw [held_none], by rw [(k ..).2 _ (holding_at fit m)]]
    obtain rfl | m := m
    · let T := (V.variant i).schedules
      have z : (T.part.data.lookup KL.indexZ).isSome :=
        List.lookup_isSome_iff.2 (by simpa using List.mem_map.1 (show KL.indexZ ∈ T.part.data.map (·.1) from (V.formed i).1.based.1))
      refine ⟨v, (seal_eq seals seals).2, fun D π' t => ?_⟩
      have k := KL.Final.OnRequests.open_refused (build := v) r (KL.Final.OnRequests.waits (setup := V.rooms.setup i) z) t o.logging D π'.safeguardCommitment { π' with batch := [] }.shared π'.links
      refine ⟨fun x y => ?_, fun z m x y => ?_⟩ <;> funext a b
      · rw [verifyKept, shut_all k.1]; exact verdicts_none ..
      · rw [verifyHeld, k.2 z m]; exact verdicts_none ..
    obtain ⟨x, m', rfl⟩ := Option.map_eq_some_iff.1 m
    have room := split_mem m'
    obtain ⟨_, -, e, -⟩ := split_gives room
    refine ⟨_, e ▸ base_fits .., fun D π' t => ?_⟩
    obtain ⟨u, -, w⟩ := KL.Final.partsUnderSeal_refuse room t o.logging D π'.safeguardCommitment { π' with batch := [] }.shared π'.links
    exact ⟨no_of.1 u, fun z m => no_of.2 (w _ z m)⟩
  · unfold onHeld; dsimp only; rw [hash_eq, if_false]
    obtain m | ⟨_, _, _, _, _, m⟩ := m; swap; · rw [side_unheld (out_mem m), held_none]
    obtain ⟨x, m', rfl⟩ := Option.map_eq_some_iff.1 m
    have room := split_mem m'
    rw [(parts_refuse (log := false) (f := π.shared) (later := (none, none)) room .empty none [] []).2.1, held_none]
  obtain yes | ⟨_, _, _, ⟨_, _, _, room, other, apart⟩, yes⟩ := yes
  · obtain ⟨fit, y⟩ := of_decide_eq_true yes
    split at y; swap; · cases y
    obtain ⟨k, e, y⟩ := (Option.any_eq_true _ _).1 y; rw [told_eq] at y
    exact ⟨refit here fit, k, e, (of_decide_eq_true y).2⟩
  replace room := split_mem room
  simp only [S, cachingVerifierWithSlots, cachingCalls] at yes
  obtain ⟨fit, k, e, -, y⟩ := base_any room (split_mem other) (by rwa [back, back]) yes
  exact ⟨refit here fit, k, e, y⟩

theorem commit_back {stored g D string file file'} : let S := cachingVerifierWithSlots build slots
    (Set.InjOn concreteHash {file, stored} ∧ S.commitOnKeyCache o (concreteHash stored) file g D string ∨ ∃ own common, S.Parts stored own common ∧
      Set.InjOn concreteHash {file, own} ∧ Set.InjOn concreteHash {file', common} ∧ S.commitOnParts o (concreteHash own) file (concreteHash common) file' g D string) →
    ∃ hash, S.commitOnKeyCache o hash stored g D string ∨ ∃ own hash' common, S.Parts stored own common ∧ S.commitOnParts o hash own hash' common g D string := by
  have same {α} {x y : Bytes} {r : Option α} {p} (apart : Set.InjOn concreteHash {x, y}) (k : (if L (blake false x.toByteArray) = L (concreteHash y).toByteArray then r else none).any p) : x = y ∧ r.any p := by
    split at k; swap; · cases k
    rename_i e; exact ⟨apart (.inl rfl) (.inr rfl) (by rwa [← hash_L, Quick.Run.L_toByteArray] at e), k⟩
  rintro S (⟨apart, yes⟩ | ⟨own, common, parts, a, b, yes⟩)
  · obtain rfl := (same apart (of_decide_eq_true yes).2).1
    exact ⟨_, .inl yes⟩
  have k := yes; simp only [S, cachingVerifierWithSlots, cachingCalls] at k; unfold committingBase at k
  obtain ⟨rfl, k'⟩ := same a (of_decide_eq_true k).2
  obtain ⟨t, -, k⟩ := (Option.any_eq_true ..).1 k'
  obtain rfl := (same b (of_decide_eq_true k).2).1
  exact ⟨_, .inr ⟨_, _, _, parts, yes⟩⟩

theorem commit_passes (V : ParsedVerifierDescription) (p : V.iop.BatchLayout) {raw : RawVerifierDescription} {v first kept} (keeps : Holds V p.1 first) (seals : sealingAll v (blake false first) first raw.indexCommitments = some kept) {g log D} {file : Bytes}
    (yes : ∃ k ∈ readKept kept, (k.commit g log D file.toByteArray).isSome) :
    let passes {Secret} (E : Encoding Secret) := (E.passes g V.iop.drawString D (raw.commitKey p g, file)).evaluate blake2bHash
    if g then passes V.iop.safeguard else passes V.iop.weights := by
  let S := V.rooms.setup p.1
  obtain ⟨R, ready, r⟩ := keeps
  obtain ⟨-, _, r', k, s, back, y, -⟩ := sealingAll_some seals; cases r.symm.trans r'
  obtain ⟨_, e, yes⟩ := yes; cases back.symm.trans e
  obtain ⟨tag, tags⟩ := KL.Final.Once.Proof.tagged (files := S) ready s y
  have taken := taken_of (S := S) ready s y tags (V.placeEquiv p.1 p.2)
  have keys := takes_of (raw_src raw (V.outers_room p) taken).1
  have lone := KL.Final.OnRequests.committed (setup := S) ready s yes (V.placeEquiv p.1 p.2)
  have := lone_of raw (V.outers_room p) taken D file
  rw [Quick.Run.L_toByteArray] at lone
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some] at this
  have fin {Secret} (E : Encoding Secret) (a : (E.keyPasses (raw.commitKey p g)).evaluate blake2bHash = true)
      (b : (Check.at (ruledHash blake2bHash) (E.checkString g false (V.iop.drawString.evaluate (ruledHash blake2bHash)) (raw.commitKey p g) D file)).isSome) :
      (E.passes g V.iop.drawString D (raw.commitKey p g, file)).evaluate blake2bHash = true := by
    refine (DeterministicAlgorithm.evaluate_bind ..).trans ((DeterministicAlgorithm.evaluate_bind ..).trans ?_)
    exact Bool.and_eq_true_iff.2 ⟨a, Proofs.Steps.verify_split_iff.2 b⟩
  cases g
  · exact fin _ (keys _ (.tail _ (.head _))) (by rw [Proofs.Hash.blake2bHash_eq]; exact (congrArg Option.isSome this.1).trans lone)
  · exact fin _ (keys _ (.tail _ (.tail _ (.head _)))) (by rw [Proofs.Hash.blake2bHash_eq]; exact (congrArg Option.isSome (this.2 _ rfl)).trans lone)

theorem lean_each (V : ParsedVerifierDescription) (i raw) : ∃ f : Asked → Bool, (∀ x, x.client.1 = [] → f x = false) ∧ ∃ g : Veiled → Bool, ∀ v a b, leanVerifier V i raw ⟨v, C, layout, π, a, b⟩ = (a.map f, b.map g) := by
  simp only [leanVerifier]
  by_cases c : layout.isSome = V.sharedSlots i; swap; · simp only [if_neg c]; exact ⟨fun _ => false, fun _ _ => rfl, _, fun _ _ _ => rfl⟩
  simp only [if_pos c]; cases V.readBatchLayout (i, layout.getD [])
  · exact ⟨fun _ => false, fun _ _ => rfl, _, fun _ _ _ => rfl⟩
  · refine ⟨_, ?_, _, fun _ _ _ => rfl⟩; rintro ⟨⟨_, _⟩, _⟩ ⟨⟩; rfl

attribute [local irreducible] KL.Dsl.Inputs.ties Statements.attachFiles in
theorem stated_at {s par d} (yes : checkSpec s par d) (i) : ∃ own, (d.raw i).statement = some own := by
  obtain ⟨key, -, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 (of_decide_eq_true yes).2.2 i (List.mem_finRange i))
  obtain ⟨own, e, -⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true k).2
  exact ⟨own, e⟩

/-- What the public parameters say of a length variant. -/
theorem facts (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i : Fin pp.shapes.variants) (build : ℕ) : let raw := pp.description.raw (.ofNat _ i)
    (raw.cached (toString build)).isSome ∧ ∃ (V : ParsedVerifierDescription) (j : _), raw.ReadAs (V.variant j) ∧
      (∀ t, label raw.statement = label (some t) ↔ fingerprint t.toUTF8.toList = pp.published.separators.specDigest i) ∧
      ∀ g D file, (∀ p : V.iop.BatchLayout, p.1 = j → let passes {Secret} (E : Encoding Secret) := (E.passes g V.iop.drawString D (raw.commitKey p g, file)).evaluate blake2bHash
          if g then passes V.iop.safeguard else passes V.iop.weights) → let I := pp.published.translated; ∀ p, I.iop.indexOf p = i →
        let passes {Secret} (E : Encoding Secret) := (E.passes g I.iop.drawString D (I.commitKey p g, file)).evaluate blake2bHash
        if g then passes I.iop.safeguard else passes I.iop.weights := by
  obtain ⟨_, -, ⟨-, tie, -⟩, each, -⟩ := check_gives pp.passes
  refine ⟨Versions.stored_at (each _).1 (fun a m => by simpa only [descriptionCacheSize, Option.mem_def.1 m, Option.elim_some] using (each (.ofNat _ i)).2.2) (Versions.digits build), ?_⟩
  clear each
  obtain ⟨i, lt⟩ := i
  obtain ⟨V, c, told⟩ := reads pp
  have n := told.variants; clear told
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  unfold SeparatedParameters.published SeparatedParameters.translated
  dsimp only at n lt tie ⊢
  rw [Core.Honest.stored_eq read, c.interpret]
  rw [n] at lt
  lift i to Fin (V.last + 1) using lt
  simp only [Fin.ofNat_val_eq_self]
  refine ⟨V, i, read i, fun t => ?_, fun g D file k p e => ?_⟩
  · obtain ⟨own, e⟩ := stated_at tie i
    have := (Proved.programValidatesModelSpec V i _ (read i)).1 _ e
    rw [show (raw i).statement = _ from e, Surface.label_iff, ← this, Core.Honest.ownLabels, eq_comm]; simp only [Fin.ofNat_val_eq_self]
  · obtain rfl : p.1 = i := Fin.ext e
    have := k p rfl
    simp only [interp, Fin.ofNat_val_eq_self]
    generalize (raw p.1).commitKey (P := V.iop) p g = key at this ⊢
    rw [Honest.own_iop]; exact this

attribute [local irreducible] RawVerifierDescription.cached in
theorem gives (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i : Fin pp.shapes.variants) (build o) (B : ClientBatch) (slots) :
    (cachingVerifierWithSlots build slots).Gives pp i o B (B.answer pp i ++ (pp.published.translated.openAnswer i B.batchLayout B.commitment B.proof [] slots).2) := by
  unfold CachingVerifier.Gives; intro d Right
  obtain ⟨own, V, j, read, text, commit⟩ := facts pp i build
  have once log a b := Proved.executableVerifier_eq_leanVerifier log ⟨toString build, B.commitment, B.batchLayout, B.proof, a, b⟩ ⟨_, own, V, j, read⟩
  obtain ⟨f, none', f', each⟩ := lean_each (C := B.commitment) (layout := B.batchLayout) (π := B.proof) V j (d.raw (.ofNat _ i))
  have at' a b := (atVersion pp false i own B.batchLayout B.commitment B.proof a b).symm.trans ((once ..).trans (each ..))
  let a := B.records.map (asked B.sent); let b : List Veiled := slots.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩
  have one : B.answer pp i = a.map f := by
    refine .trans (List.map_congr_left fun r _ => ?_) List.map_map.symm
    have k := asked_eq B r
    rcases e : B.request r with _ | ⟨x, client, opening⟩ <;> rw [e] at k
    · exact (none' _ k).symm
    rw [Option.any_some, Function.comp, k.2, Bool.eq_iff_iff, decide_eq_true_iff]
    exact .trans (iff_of_eq (congrArg (· = _) (congrArg Prod.fst (at' [(x, client, opening)] [])))) List.singleton_inj
  have right {c c' : Prop} {_ : Decidable c} (e : c ↔ c') (v) {g : List Asked → List Veiled → Verdicts}
      (k : g = if c then fun a b => leanVerifier V j (d.raw (.ofNat _ i)) ⟨v, B.commitment, B.batchLayout, B.proof, a, b⟩ else noToAll) : Right c' ((g a b).1 ++ (g a b).2) := by
    unfold Right; rw [one, at']
    subst k; split <;> rename_i y <;> rw [e] at y
    · simp only [each, y, true_and, Bool.decide_eq_true, List.map_id']; rfl
    · simp only [noToAll, y, false_and, decide_false, List.map_append, List.map_map, b]; rfl
  refine ⟨(right (c := True) (c' := True) .rfl _ ((funext₂ (once o.logging)).trans (if_pos (h := instDecidableTrue) trivial).symm)).trans (by simp only [true_and, Bool.decide_eq_true, List.map_id']), fun files words first x stored y => ?_⟩
  intro Apart ReadsBack
  obtain ⟨⟨v, keeps, seals⟩, mark, -⟩ := stored_of x y
  have kept : stored.toByteArray ∈ (d.raw (.ofNat _ i)).cached v := by unfold RawVerifierDescription.cached; exact Option.bind_eq_some_iff.2 ⟨_, keeps, seals⟩
  have fit : fits o.printedSpec v (noteOf stored.toByteArray) ↔ ∀ t ∈ o.printedSpec, fingerprint t.toUTF8.toList = pp.published.separators.specDigest i := by
    have here := own_fits kept
    unfold fits at here ⊢
    rw [(KL.Final.Once.sealed_namesTheStatement keeps seals).1, decide_eq_true_iff, and_iff_right (of_decide_eq_true here).1]
    cases o.printedSpec; · simp
    simp only [← text, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, or_false]; exact .rfl
  have fit' : fits o.printedSpec v (noteOf stored.toByteArray) ↔ o.Fit pp i := fit
  obtain ⟨k₁, k₂, ⟨k₃, k₄⟩, k₅⟩ := calls (slots := slots) (o := o) (layout := B.batchLayout) (C := B.commitment) (π := B.proof) V j read.1.kind (holds_of read keeps) seals mark
  refine ⟨fun file apart => (right (by rw [fit', and_true]) _ (k₁ file apart)), fun D D' batch client second m file apart => (right (by rw [fit']) _ (k₂ D D' batch client second m file apart)), fun _ _ _ _ => rfl,
    ⟨fun x m => ⟨fun file apart => (right (by simp) _ ((k₃ x m).1 file apart)), fun D π' second y file apart => (right (by simp) _ ((k₃ x m).2 D π' second y file apart))⟩,
      fun x m file apart => (right (by simp) _ (k₄ x m file apart))⟩, fun g D string file file' yes => ?_⟩
  obtain ⟨_, yes⟩ := commit_back yes
  obtain ⟨w, k⟩ := k₅ g D string _ yes
  refine ⟨fit.1 w, commit g D string ?_⟩
  rintro p rfl; exact commit_passes V p (holds_of read keeps) seals k

theorem _root_.Proved.cachedCallsAreTheVerifier : delta% Statements.Goal.cachedCallsAreTheVerifier := fun pp i build o B =>
  List.append_nil (B.answer pp i) ▸ gives pp i build o B []

end Proofs.Calls
