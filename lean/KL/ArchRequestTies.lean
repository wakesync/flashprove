-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestTies.lean: the verifier of KL/ArchRequestTop is the test of the place, and then the verifier of requests (KL/RequestSystem), which klv pair runs (KL/RequestRun).
Limits. The ties to klv are for well-formed requests, with both links or none, and one opening in the proof. Under the indexer's keys they ask the indexer's seals, which no program shows; clients rest on 1 and the games on digests. With kits klv reads one kit's files. -/
import KL.ArchRequestTop
import KL.KeyedGJoinedMet
import KL.RequestRootDigests
import KL.RequestRun
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
open KL.Arch.Proof
open KL.Keyed.Top (CutAtHeads cutAtHeads proofOfFiles atKit linkAt)
open KL.Keyed.Once (OnceAccepts)
open Quick.Run (L)
/-- What klv pair gets for a request: texts and the client's file, bits, and their opening. -/
def Request.given (x : Request) (file opening : ByteArray) : Asked := ⟨(x.text, x.reply, file), x.bits, opening⟩
/-- The client's part of a proof, with the opening of its bits. -/
def proofWith (shared : Klv.Shared) (file : ByteArray) (opening : Bytes) : Keyed.Proof := { proofOfFiles shared file with evidence := [opening] }
section
variable {Mode Room Seals Proofs Link Pf Cm : Type}
/-- **Steps 5 and 7 under seals that the provider brings**: the test of the request, and then the steps below at places and score. The places name the room. -/
def underSeals (allows : Mode → List Token → Bool) (below : Cm → Cm → Seals × (Mode × Fin 42) × Proofs × Option Keyed.Request × (Link ⊕ (Option Link × Pf)) → OracleAlgorithm 256 Bool)
    (model safeguard : Cm) (x : Seals × Proofs × Request × Option Link × Mode × Pf) : OracleAlgorithm 256 Bool :=
  if allows x.2.2.2.2.1 x.2.2.1.text then below model safeguard (x.1, (x.2.2.2.2.1, x.2.2.1.score), x.2.1, some x.2.2.1.below, .inr (x.2.2.2.1, x.2.2.2.2.2)) else .pure false
end
namespace Proof
theorem gate {c q : Prop} {i j k} {p : PMF Bool} (e : p = .pure (@decide q j)) : @ite _ c i p (.pure false) = .pure (@decide (c ∧ q) k) := by
  by_cases z : c <;> simp [z, e]
theorem gated {c : Prop} {i j} {p p' : PMF Bool} (e : p = p') : @ite _ c i p (.pure false) = @ite _ c j p' (.pure false) := by cases e; congr
theorem gateHere {α} {a : α} {c q : Prop} {i j k} {p : PMF Bool} (e : p = .pure (@decide q j)) : @ite _ (a = a ∧ c) i p (.pure false) = .pure (@decide (c ∧ q) k) := by
  by_cases z : c <;> simp [z, e]
theorem gate' {c q : Prop} {i j k f} {p : OracleAlgorithm 256 Bool} (e : p.run f = .pure (@decide q j)) : (@ite _ c i p (.pure false)).run f = .pure (@decide (c ∧ q) k) := by
  rw [← gate (i := i) e]; split <;> rfl
theorem sealsSound {Mode Room W S Seals Proofs Link Pf : Type} {room : Mode → Room} {allows : Room → List Token → Bool} {R : Relation (Mode × Fin 42) W S Keyed.Request Unit} {R' : Relation Room W S Request Unit} {Takes} (placing : Placing room Takes)
    {N : Named 256 (Mode × Fin 42) W S Keyed.Request Unit} (P : RoomKeys N.argument (room ·.1)) (same : ∀ mode w s x, R'.holds (room mode) w s x ↔ allows (room mode) x.text ∧ R.holds (mode, x.score) w s x.below) {below ε}
    (k : CheatsAtMost N.linking.argument (N.linking.extractor N.extractor) (Answer := Seals × (Mode × Fin 42) × Proofs × Option Keyed.Request × (Link ⊕ (Option Link × Pf))) (fun _ => below) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', R.withLinks.holds x.2.1 w s x.2.2.2.1) ε) :
    let own := N.moved (placing.moves allows) P
    CheatsAtMost own.argument own.extractor (fun _ => underSeals (allows <| room ·) below) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', R'.holds (room x.2.2.2.2.1) w s x.2.2.1) ε := by
  have := Moves.underSeals (X := placing.moves allows) P (Wrong' := fun found found' (x : Seals × Proofs × Request × Option Link × Mode × Pf) => ¬∃ w ∈ found, ∃ s ∈ found', R'.holds (room x.2.2.2.2.1) w s x.2.2.1)
    (fun x => if allows (room x.2.2.2.2.1) x.2.2.1.text then some (x.1, (x.2.2.2.2.1, x.2.2.1.score), x.2.1, some x.2.2.1.below, .inr (x.2.2.2.1, x.2.2.2.2.2)) else none)
    (fun _ _ x y e bad ⟨w, a, s, b, right⟩ => by obtain ⟨allowed, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact bad ⟨w, a, s, b, (same ..).2 ⟨allowed, right _ rfl⟩⟩) (CommitAndProve.Preprocessing.Proof.cheats_of_linked N.linking k :)
  refine (congrArg (CheatsAtMost _ _ · _ ε) ?_).mp this
  funext _ c c' x; unfold underSeals; split <;> rfl
theorem anyProver {Key W G Rq Group Answer : Type} (X : NamedByKey 256 Key W G Rq Unit Group) (U : Prover X.linking) {tried Q Q'} (T : Try Q (X.provedBy U).argument) (T' : Try Q' X.argument) {judge : _ → _ → Answer → _} {Wrong ε}
    (k : CheatsAtMost (X.inOrder T' tried).argument (X.inOrder T' tried).extractor (fun _ => judge) Wrong ε) : CheatsAtMost ((X.provedBy U).inOrder T tried).argument ((X.provedBy U).inOrder T tried).extractor (fun _ => judge) Wrong ε := fun a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  exact congrArg (X.inOrder T' tried).argument.index.withTrace.bind (funext fun | (none, _) => rfl | (some _, _) => rfl)
theorem tested {Key W G Rq Room Asked Answer Answer' : Type} {X : Moves Key Rq Room Asked} {A : Argument 256 Key W G Rq} (P : RoomKeys A X.room) {E : Extractor A} {judge : _ → _ → Answer → _} {Wrong Wrong' ε} (test : Answer' → Bool) (read : Answer' → Answer)
    (wrong : ∀ m g x, test x → Wrong' m g x → Wrong m g (read x)) (k : CheatsAtMost A E (fun _ => judge) Wrong ε) : CheatsAtMost (X.argument P) (X.extractor P E) (fun _ cm cm' x => if test x then judge cm cm' (read x) else .pure false) Wrong' ε := by
  have := Moves.underSeals (X := X) P (Wrong' := Wrong') (fun x => if test x then some (read x) else none) (fun _ _ x y e bad => by obtain ⟨yes, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact wrong _ _ _ yes bad) k
  refine (congrArg (CheatsAtMost _ _ · _ ε) ?_).mp this
  funext _ c c' x; split <;> rfl
section
attribute [local irreducible] blake2b
variable {zero files : PublicFiles} {places : files.Places} {tag : Tag} {sealed : Bytes} {c c' : Commitment} {shared : Klv.Shared} {links : Option (ByteArray × ByteArray)} {x : Request} {file : ByteArray} {opening : Bytes}
theorem wholeFiles : let cuts := cutAtHeads zero c c' shared links
    Keyed.whole cuts.1 cuts.2.1 (proofWith shared file opening) = shared.files c' file ∧ Keyed.linkFiles cuts.2.2 = Links.files (links.map (·.1), links.map (·.2)) :=
  ⟨by simp only [Keyed.whole, cutAtHeads, Keyed.cut, List.take_append_drop]; rfl, by cases links <;> simp [Keyed.linkFiles, cutAtHeads, Links.files]⟩
theorem onFiles (fit : files.WellFormed x.text x.reply) : let cuts := cutAtHeads zero c c' shared links
    files.allows x.text ∧ OnceAccepts files places tag sealed x.score cuts.1 cuts.2.1 cuts.2.2 x.below (proofWith shared file opening) ↔
      verifies files (c, c') x.asked ((places, tag), sealed, shared.files c' file, Links.files (links.map (·.1), links.map (·.2))) opening := by
  intro cuts
  refine (Keyed.Once.onceAccepts_iff files places tag sealed x.score cuts.1 cuts.2.1 cuts.2.2 x.words x.reply x.bits _ opening rfl).trans ?_
  rw [wholeFiles.1, (wholeFiles (file := file) (opening := opening)).2]; exact and_iff_right fit
theorem cutOf : let cuts := cutAtHeads files c c' shared links
    OnceAccepts files places tag sealed x.score cuts.1 cuts.2.1 cuts.2.2 x.below (proofWith shared file opening) → CutAtHeads files cuts.1 cuts.2.1 cuts.2.2 := by
  intro cuts yes
  have one := yes.2.1; rw [wholeFiles.1, (wholeFiles (file := file) (opening := opening)).2, Keyed.Once.Proof.verifier_eq] at one
  obtain ⟨_, batch, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (Keyed.Proof.Sound.isSome_unit.1 one))
  obtain ⟨a, b⟩ := Keyed.Once.Proof.cut_of_batch (modes := files.tagged) (place := id) (Y := files.outer) (part := files.safeguardPart) rfl batch
  refine ⟨a, fun _ m => ?_⟩
  obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
  exact ⟨b.1 _ rfl, b.2 _ rfl⟩
theorem entry {sealed bytes links asked veiled answer} (k : OnRequests.Answer files tag sealed (c, c') bytes shared links asked veiled answer) (read : files.readPlaces bytes = some places) {i : ℕ} {opening} (at' : asked[i]? = some (x.given file opening)) :
    answer.1.getD i false = verifies files (c, c') x.asked ((places, tag), L sealed, shared.files c' file, links.files) (L opening) := by
  unfold OnRequests.Answer at k; rw [read] at k; cases k
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, at', Option.map_some, Option.getD_some]; rfl
/-- On the program's files, cut at their heads, test and OnceAccepts are the program's answer. -/
theorem sameAnswer {sealed bytes asked veiled answer} (k : OnRequests.Answer files tag sealed (c, c') bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) (read : files.readPlaces bytes = some places) {i : ℕ} {opening}
    (at' : asked[i]? = some (x.given file opening)) (fit : files.WellFormed x.text x.reply) : let cuts := cutAtHeads zero c c' shared links
    files.allows x.text ∧ OnceAccepts files places tag (L sealed) x.score cuts.1 cuts.2.1 cuts.2.2 x.below (proofWith shared file (L opening)) ↔ answer.1.getD i false = true := by
  rw [entry k read at']; exact onFiles fit
theorem answeredCut {sealed bytes asked veiled answer} (k : OnRequests.Answer files tag sealed (c, c') bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) (read : files.readPlaces bytes = some places) {i : ℕ} {opening}
    (at' : asked[i]? = some (x.given file opening)) (fit : files.WellFormed x.text x.reply) : let cuts := cutAtHeads files c c' shared links
    files.allows x.text ∧ CutAtHeads files cuts.1 cuts.2.1 cuts.2.2 ∧ OnceAccepts files places tag (L sealed) x.score cuts.1 cuts.2.1 cuts.2.2 x.below (proofWith shared file (L opening)) ↔ answer.1.getD i false = true :=
  (and_congr_right' (and_iff_right_of_imp cutOf)).trans (sameAnswer k read at' fit)
theorem decided {p : Prop} {i} {b : Bool} (k : p ↔ b = true) : PMF.pure (@decide p i) = PMF.pure b := congrArg PMF.pure (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans k))
end
theorem sameAllows (setup other : Setup) {pinned pinned' : Keyed.OneSetup.Pinned} {spec par} (a : pinned.States setup spec par) (b : pinned'.States other spec par) : setup.allows = other.allows := by
  obtain ⟨x, -, u, tie, -⟩ := Keyed.Top.Proof.overTheSpec setup a
  obtain ⟨y, -, v, tie', -⟩ := Keyed.Top.Proof.overTheSpec other b
  obtain ⟨-, j, k⟩ := tie.scores; obtain ⟨-, j', k'⟩ := tie'.scores
  rw [show x.own = y.own from congrArg (·.inner) (u.1.one v.1).1.1] at j k
  have s : setup.schedules.scores = other.schedules.scores := Nat.eq_of_testBit_eq fun c => by
    by_cases lt : c < 42; · exact (j.2 c lt).trans (j'.2 c lt).symm
    have le := Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt lt)
    rw [Nat.testBit_lt_two_pow (j.1.trans_le le), Nat.testBit_lt_two_pow (j'.1.trans_le le)]
  funext p; simp only [PublicFiles.allows, Papers.allows, s, k, k']
/-- The same keys, openings, extractor and steps 5 and 7. -/
def Same {Key W S} (own other : Named 256 Key W S Request Unit) : Prop := let A := own.linking.argument; let B := other.linking.argument
  A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧
    own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll
section
open Keyed
variable {M Mode Room Tag W S : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part : Committed modes.Name S} {Fits} {P P' : _ → Keyed.Provider M W S _ _} {key : Mode × Fin 42 → Mode × ℕ}
  {room : Mode → Room} {allows : Room → List Token → Bool} {Takes Takes'} {placing : Placing room Takes} {placing' : Placing room Takes'} {model safeguard}
theorem sameAhead {index home sim sim'} : let of P sim : Named 256 _ W S Keyed.Request Unit := (Keyed.Once.ahead Y part Fits P key index).named (Indexed.extractor Y.inner part Fits _ key index model safeguard) sim
    Same ((of P sim).moved (placing.moves allows) (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home key (.refl _) (.refl _))) ((of P' sim').moved (placing'.moves allows) (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home key (.refl _) (.refl _))) :=
  ⟨rfl, rfl, rfl, rfl, heq_of_eq (by simp only [Named.moved, Moves.argument, CommitKeys.named, Linking.argument, CommitKeys.argument, Indexed.argumentBy, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl),
    .rfl, .rfl, .rfl, .rfl, heq_of_eq (by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩
theorem sameLate {sim sim'} : let of P sim : Named 256 _ W S Keyed.Request Unit := (Keyed.Once.late Y part Fits P key).named (Late.extractor Y.inner part Fits _ key model safeguard) sim
    Same ((of P sim).moved (placing.moves allows) ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩) ((of P' sim').moved (placing'.moves allows) ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩) :=
  ⟨rfl, rfl, rfl, rfl, heq_of_eq (by simp only [Named.moved, Moves.argument, CommitKeys.named, Linking.argument, CommitKeys.argument, Late.argumentBy, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl),
    .rfl, .rfl, .rfl, .rfl, heq_of_eq (by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩
end
end Proof
namespace Top
attribute [local irreducible] blake2b
variable [Lifetime]

/-! ## The relation -/

omit [Lifetime] in
/-- **What a right request is**, at a setup: the relation of KL/RequestSystem. At a score that allows no gap each token is the one that the function draws. -/
theorem right_iff (setup : Setup) (Takes weights safeguard) (x : Request) : let R := relation (fun _ : Unit => setup.allows) (fun _ => setup.ValidOutput) (fun _ => setup.IsVerdict) Takes
    (R.holds () weights safeguard x ↔ setup.Holds weights safeguard x.asked) ∧
    (R.holds () weights safeguard x → x.score.1 % 7 = 0 → ∀ position (within : position < x.reply.length), setup.nextToken weights (x.words ++ x.reply.take position) = some x.reply[position]) :=
  ⟨.rfl, fun k exact => (validOutput_atExactClass setup weights _ exact ..).1 k.2.1⟩
/-- **The rooms of one spec allow the same scores and temperatures.** -/
theorem roomsAllowAlike {pp : Keyed.Rooms.PublicParameters} (passes : pp.Passes) (room other : pp.Room) : (pp.room room).allows = (pp.room other).allows :=
  sameAllows (passes.rooms.setup room) (passes.rooms.setup other) (passes.stated room) (passes.stated other)
omit [Lifetime] in
attribute [local irreducible] verifies in
/-- **With the test, OnceAccepts is the verifier of requests**, on a proof with one opening. -/
theorem onceAccepts_iff (files : PublicFiles) (places tag sealed) (model safeguard : Keyed.Sealed × Bytes) (link) (x : Request) (proof : Keyed.Proof) (opening) (one : proof.evidence = [opening]) :
    files.allows x.text ∧ OnceAccepts files places tag sealed x.score model safeguard link x.below proof ↔ files.WellFormed x.text x.reply ∧
      verifies files (model.1.1, safeguard.1.1) x.asked ((places, tag), sealed, Keyed.whole model safeguard proof, Keyed.linkFiles link) opening :=
  Keyed.Once.onceAccepts_iff files places tag sealed x.score model safeguard link x.words x.reply x.bits proof opening one

/-! ## One setup -/

section
variable {pp : Keyed.OneSetup.PublicParameters} (passes : Keyed.Once.OneSetup.Passes pp)
/-- **The verifier.** With BLAKE2b for the oracle, steps 5 and 7 say yes just if the files allow score and temperature, the files are cut at their heads and OnceAccepts holds at the proof's places under the indexer's seals. -/
theorem acceptsAll_eq_onceVerifier (rules : Keyed.OneSetup.Rules) (placings : OneSetup.Placings OneSetup.alone) : let own := OneSetup.keyed (rules pp passes.toPasses) (placings pp passes.toPasses); let A := own.linking.argument
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    OneSetup.named rules placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (places : pp.files.Places) (model safeguard : Keyed.Sealed × Bytes) link (x : Request) proof,
      (A.acceptsAll keys model.1 safeguard.1 ((), (model.2, safeguard.2), some x, .inr (link, places, proof))).run blake2b =
        PMF.pure (decide (pp.files.allows x.text ∧ CutAtHeads pp.files model safeguard link ∧ OnceAccepts pp.files places made.tag (pp.files.outer.pack places made.sealed once) x.score model safeguard link x.below proof)) := by
  obtain ⟨-, keys, a, b⟩ := Keyed.Once.OneSetup.acceptsAll_eq_onceVerifier passes rules
  obtain ⟨own, c, d⟩ := Named.moved_reads (X := (placings pp passes.toPasses).moves fun _ => pp.files.allows) (setupKeys (rules pp passes.toPasses)) a
  exact ⟨dif_pos passes, own, c, fun places model safeguard link x proof => (d ..).trans (gateHere (b places x.score model safeguard link x.below proof))⟩
/-- **It is the program's**, on the indexer's seals: steps 5 and 7 say what klv pair says to this request. -/
theorem acceptsAll_eq_program (rules : Keyed.OneSetup.Rules) (placings : OneSetup.Placings OneSetup.alone) : let A := (OneSetup.keyed (rules pp passes.toPasses) (placings pp passes.toPasses)).linking.argument
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ sealed tag, pp.files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer pp.files tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ pp.files.readPlaces bytes, L sealed = pp.files.outer.pack places made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → pp.files.WellFormed x.text x.reply →
      let (model, safeguard, link) := cutAtHeads pp.files commitment safeguardCommitment shared links
      (A.acceptsAll keys model.1 safeguard.1 ((), (model.2, safeguard.2), some x, .inr (link, places, proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier passes rules placings
  refine ⟨keys, a, fun sealed tag named c c' bytes shared links asked veiled answer k places read packed i x file opening at' fit => (b ..).trans (decided ?_)⟩
  have taken := (Keyed.Indexed.OneSetup.Proof.honest (passes := passes.toPasses) passes.formed.1 (endRule.on blake2b) (places, x.score)).taken
  rw [Keyed.Indexed.OneSetup.index, through_evaluate_bind] at taken
  have own := ((Keyed.Once.Proof.honestAt passes.formed.2.1 pp.files.onceFrame pp.files.indexFrame _ _ (endRule.on blake2b)).1.own _ _ taken).1
  have e : tag = _ := Keyed.Indexed.Proof.tagged taken ((congrArg (pp.files.Tags · tag) ((congrArg (List.take _) packed).trans own)).mp named)
  rw [← packed, ← show tag = ((pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b)).tag from e]; exact answeredCut k read at' fit
variable (rule : Keyed.OneSetup.Rule passes.toPasses)
/-- **Soundness under any seals that pass their checks.** The cheater sees the keys and names tag, seals and places last. -/
theorem soundUnderAnySeals (placing) : let own := OneSetup.keyed rule placing
    CheatsAtMost own.argument own.extractor (fun _ => underSeals (fun _ => pp.files.allows) (Keyed.Once.OneSetup.underSeals passes rule))
      (fun found found' x => ¬∃ weights ∈ found, ∃ safeguard ∈ found', (OneSetup.relation OneSetup.alone pp).holds () weights safeguard x.2.2.1) fun a b => indexedError (a + b) :=
  sealsSound (allows := fun _ => pp.files.allows) (R := pp.relation) (R' := OneSetup.relation OneSetup.alone pp) placing (OneSetup.roomKeys rule) (fun _ _ _ _ => holds_iff) (Keyed.Once.OneSetup.soundUnderAnySeals passes rule)
/-- **That verifier is the program's**, on any seals. -/
theorem underSeals_eq_program {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer pp.files tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) {places} (placed : pp.files.readPlaces bytes = some places)
    {i : ℕ} {x : Request} {file opening} (asks : asked[i]? = some (x.given file opening)) (wellFormed : pp.files.WellFormed x.text x.reply) :
    let (model, safeguard, link) := cutAtHeads pp.files commitment safeguardCommitment shared links
    (underSeals (fun _ => pp.files.allows) (Keyed.Once.OneSetup.underSeals passes rule) model.1 safeguard.1 ((tag, L sealed), (model.2, safeguard.2), x, link, places, proofWith shared file (L opening))).run blake2b = PMF.pure (answer.1.getD i false) :=
  (gate' (k := Classical.propDecidable _) ((Keyed.Once.run_underSeals (modes := pp.files.tagged) (place := id) (key := pp.key) rfl blake2b tag _ (places, x.score) ..).trans (congrArg PMF.pure (@decide_eq_decide _ _ _ (Classical.propDecidable _) |>.2 Keyed.Once.Proof.accepts_iff)))).trans (decided (answeredCut answers placed asks wellFormed))
end

/-! ## Rooms -/

section
variable {pp : Keyed.Rooms.PublicParameters} (passes : Keyed.Once.Rooms.Passes pp)
/-- **The verifier for rooms** also refuses places of another room than the key's. -/
theorem acceptsAll_eq_onceVerifier_forRooms (rule : Keyed.Rooms.Rule) (placings : Rooms.Placings Rooms.alone) : let own := Rooms.keyed (rule pp passes.toPasses) (placings pp passes.toPasses); let A := own.linking.argument
    let once := passes.rooms.outer.make.evaluate (endRule.on blake2b)
    Rooms.named rule placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ room : pp.Room, ∃ first, let made := ((pp.room room).sealing.make first).evaluate (endRule.on blake2b)
      ∀ (key : pp.Room) (places : (pp.room room).Places) (model safeguard : Keyed.Sealed × Bytes) link (x : Request) proof,
      (A.acceptsAll keys model.1 safeguard.1 (key, (model.2, safeguard.2), some x, .inr (link, ⟨room, places⟩, proof))).run blake2b =
        PMF.pure (decide ((room = key ∧ (pp.room key).allows x.text) ∧ CutAtHeads (pp.room room) model safeguard link ∧ OnceAccepts (pp.room room) places made.tag (passes.rooms.outer.pack ⟨room, places⟩ made.sealed once) x.score model safeguard link x.below proof)) := by
  obtain ⟨-, keys, a, b⟩ := Keyed.Once.Rooms.acceptsAll_eq_onceVerifier passes rule
  obtain ⟨own, c, d⟩ := Named.moved_reads (X := (placings pp passes.toPasses).moves fun ρ => (pp.room ρ).allows) (roomsKeys (rule pp passes.toPasses)) a
  exact ⟨dif_pos passes, own, c, fun room => (b room).imp fun _ b key places model safeguard link x proof => (d ..).trans (gate (b places x.score model safeguard link x.below proof))⟩
/-- **It is the program's**, on the indexer's seals for the key's room. -/
theorem acceptsAll_eq_program_forRooms (rule : Keyed.Rooms.Rule) (placings : Rooms.Placings Rooms.alone) : let A := (Rooms.keyed (rule pp passes.toPasses) (placings pp passes.toPasses)).linking.argument
    let once := passes.rooms.outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ room : pp.Room, let files := pp.room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ files.readPlaces bytes, L sealed = passes.rooms.outer.pack ⟨room, places⟩ made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let (model, safeguard, link) := cutAtHeads files commitment safeguardCommitment shared links
      (A.acceptsAll keys model.1 safeguard.1 (room, (model.2, safeguard.2), some x, .inr (link, ⟨room, places⟩, proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier_forRooms passes rule placings
  refine ⟨keys, a, fun room => (b room).imp fun first b sealed tag named c c' bytes shared links asked veiled answer k places read packed i x file opening at' fit => (b ..).trans (decided ?_)⟩
  let files := pp.room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed.1 room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  rw [← packed, ← show tag = ((files.sealing.make first).evaluate (endRule.on blake2b)).tag from Keyed.Indexed.Proof.tagged taken.taken (own ▸ named)]
  exact (and_congr_left' (and_iff_right rfl)).trans (answeredCut k read at' fit)
variable (rule : passes.toPasses.Rule)
theorem soundUnderAnySeals_forRooms (placing) : let own := Rooms.keyed rule placing
    CheatsAtMost own.argument own.extractor (fun _ => underSeals (fun m : pp.Mode => (pp.room m.1).allows) (Keyed.Once.Rooms.underSeals passes rule))
      (fun found found' x => ¬∃ weights ∈ found, ∃ safeguard ∈ found', (Rooms.relation Rooms.alone pp).holds x.2.2.2.2.1.1 weights safeguard x.2.2.1) fun a b => indexedError (a + b) :=
  sealsSound (allows := fun ρ : pp.Room => (pp.room ρ).allows) (R := pp.relation) (R' := Rooms.relation Rooms.alone pp) placing (Rooms.roomKeys rule) (fun _ _ _ _ => holds_iff) (Keyed.Once.Rooms.soundUnderAnySeals passes rule)
theorem underSeals_eq_program_forRooms (room : pp.Room) {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer (pp.room room) tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) {places} (placed : (pp.room room).readPlaces bytes = some places)
    {i : ℕ} {x : Request} {file opening} (asks : asked[i]? = some (x.given file opening)) (wellFormed : (pp.room room).WellFormed x.text x.reply) :
    let (model, safeguard, link) := cutAtHeads (pp.room room) commitment safeguardCommitment shared links
    (underSeals (fun m : pp.Mode => (pp.room m.1).allows) (Keyed.Once.Rooms.underSeals passes rule) model.1 safeguard.1 ((tag, L sealed), (model.2, safeguard.2), x, link, ⟨room, places⟩, proofWith shared file (L opening))).run blake2b = PMF.pure (answer.1.getD i false) :=
  (gate' (k := Classical.propDecidable _) ((Keyed.Once.run_underSeals (modes := Keyed.Indexed.Rooms.modes passes.rooms) (place := Keyed.Indexed.Rooms.place _) (key := pp.key) rfl blake2b tag _ (⟨room, places⟩, x.score) ..).trans (congrArg PMF.pure (@decide_eq_decide _ _ _ (Classical.propDecidable _) |>.2 (Keyed.Once.Rooms.Proof.joined_iff passes room ..))))).trans (decided (answeredCut answers placed asks wellFormed))
end

/-! ## Any keys -/

open Keyed.Late.Any (modes place) in
/-- The proof brings tag and seal. -/
theorem acceptsAll_eq_program_forAnyKeys {pp : Keyed.Any.PublicParameters} (passes : Keyed.Once.Any.Passes pp) (rule : passes.toPasses.Rule) (placing) : let A := (Any.keyed rule placing).linking.argument
    let once := passes.keys.outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (key name : pp.Name) (own : Bytes), own.length = (pp.publicFiles name).kernel.ownLength → ∀ tag sealed commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer (pp.publicFiles name) tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ (pp.publicFiles name).readPlaces bytes,
      L sealed = passes.keys.outer.pack ⟨name, places⟩ own once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → (pp.publicFiles name).WellFormed x.text x.reply →
      let (model, safeguard, link) := cutAtHeads (pp.publicFiles name) commitment safeguardCommitment shared links
      (A.acceptsAll keys model.1 safeguard.1 (key, (model.2, safeguard.2), some x, .inr (link, ⟨name, places⟩, (tag, own), proofWith shared file (L opening)))).run blake2b = PMF.pure (decide (name = key ∧ answer.1.getD i false = true)) := by
  intro A once; let keys := passes.keys
  obtain ⟨made, c, d⟩ := Named.moved_reads (X := Placing.moves placing fun ρ : pp.Name => (pp.publicFiles ρ).allows) (anyKeys rule) (f := blake2b)
    ((congrArg (CommitAndProve.OracleAlgorithm.run _) Keyed.Once.Proof.index_late).trans ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..))))
  refine ⟨made, c, fun key name own long tag sealed cm cm' bytes shared links asked veiled answer k places read packed i x file opening at' fit => ?_⟩
  have k' := answeredCut k read at' fit; rw [packed] at k'
  refine (d ..).trans ((gate (k := Classical.propDecidable _) ((Keyed.Once.run_late_joined (modes := modes keys) (place := place keys) (Y := keys.outer) (key := pp.key) rfl blake2b once (⟨name, places⟩, x.score) (Keyed.Once.Any.Proof.honest passes.formed _).1 tag own
    ((congrArg (List.take _) (List.append_assoc ..)).trans (List.take_left' long)) ..).trans (congrArg PMF.pure (@decide_eq_decide _ _ _ (Classical.propDecidable _) |>.2 (.trans (and_congr (iff_of_eq (congrFun₃ (Keyed.Late.Any.Proof.heads keys name) ..)) ?_) (Keyed.Once.Proof.accepts_iff (files := pp.publicFiles name))))))).trans
    (congrArg PMF.pure (decide_eq_decide.2 (and_assoc.trans (and_congr_right fun (e : name = key) => (and_congr_left' (iff_of_eq (congrArg (fun n => (pp.publicFiles n).allows x.text = true) e.symm))).trans k')))))
  exact and_congr .rfl (and_congr (iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).isSome = true) (Keys.Once.Proof.batch_eq keys passes.formed ..)))
    (forall₂_congr fun _ _ => iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).bind _ = _) (Keys.Once.Proof.batch_eq keys passes.formed ..))))

/-! ## The prover as run -/

/-- **Indexer, verifiers, openings and extractor follow neither the provider nor the law of the places**, so the ties above hold for the prover of KL/KeyedGRunTop. -/
theorem sameVerifier : let Same {Key W S} (own other : Named 256 Key W S Request Unit) := let A := own.linking.argument; let B := other.linking.argument
      A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧
        own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll
    (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) seating (run : Keyed.AsRun.OneSetup.Run passes seating) (rule : Keyed.OneSetup.Rule passes) placing placing', Same (OneSetup.keyedAsRun run placing) (OneSetup.keyed rule placing')) ∧
    (∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) seating (run : Keyed.AsRun.Rooms.Run passes seating) (rule : passes.Rule) placing placing', Same (Rooms.keyedAsRun run placing) (Rooms.keyed rule placing')) ∧
    ∀ (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) seating (run : Keyed.AsRun.Any.Run passes seating) (rule : passes.Rule) placing placing', Same (Any.keyedAsRun run placing) (Any.keyed rule placing') :=
  ⟨fun _ _ _ _ _ _ _ => sameAhead, fun _ _ _ _ _ _ _ => sameAhead, fun _ _ _ _ _ _ _ => sameLate⟩

/-! ## Kits -/

section
open Keyed.Once.Kits (AllPass)
variable {copies : ℕ} {pp : Keyed.SeveralKits.PublicParameters} (passes : Keyed.Once.Kits.Passes copies pp) (rule : Keyed.SeveralKits.Rule copies)
theorem acceptsAll_eq_onceVerifier_forKits (placings : Kits.Placings copies) : let own := Kits.keyed passes.toPasses (rule pp passes.toPasses) (placings pp passes.toPasses); let A := own.linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    Kits.named rule placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, ∃ first, let files := (pp.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ (key : Kits.Room pp) places (model safeguard : (pp.Kit → Keyed.Sealed) × (pp.Kit → Bytes)) link (x : Request) proof,
      (A.acceptsAll keys model.1 safeguard.1 (key, (model.2, safeguard.2), some x, .inr (link, ⟨kit, room, places⟩, proof))).run blake2b =
        PMF.pure (decide ((⟨kit, room⟩ = key ∧ ((pp.kit key.1).room key.2).allows x.text) ∧ AllPass once model safeguard link ∧ OnceAccepts files places made.tag ((passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit)) x.score
          (atKit kit model) (atKit kit safeguard) (linkAt kit link) x.below proof)) := by
  obtain ⟨-, keys, a, b⟩ := Keyed.Once.Kits.acceptsAll_eq_onceVerifier passes rule
  obtain ⟨own, c, d⟩ := Named.moved_reads (X := (placings pp passes.toPasses).moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (kitsKeys _ (rule pp passes.toPasses)) a
  exact ⟨dif_pos passes, own, c, fun kit room => (b kit room).imp fun _ b key places model safeguard link x proof => (d ..).trans (gate (b places x.score model safeguard link x.below proof))⟩
/-- **The program** reads one kit's files; AllPass is a premise, which no program checks. -/
theorem acceptsAll_eq_program_forKits (placings : Kits.Placings copies) : let A := (Kits.keyed passes.toPasses (rule pp passes.toPasses) (placings pp passes.toPasses)).linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, let files := (pp.kit kit).room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit) →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      ∀ (model safeguard : (pp.Kit → Keyed.Sealed) × (pp.Kit → Bytes)) link, (atKit kit model, atKit kit safeguard, linkAt kit link) = cutAtHeads ((pp.kit kit).room 0) commitment safeguardCommitment shared links → AllPass once model safeguard link →
      (A.acceptsAll keys model.1 safeguard.1 (⟨kit, room⟩, (model.2, safeguard.2), some x, .inr (link, ⟨kit, room, places⟩, proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier_forKits passes rule placings
  refine ⟨keys, a, fun kit room => (b kit room).imp fun first b sealed tag named c c' bytes shared links asked veiled answer k places read packed i x file opening at' fit model safeguard link cuts all => (b ..).trans (decided ?_)⟩
  let files := (pp.kit kit).room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed.1 kit room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  rw [← packed, ← show tag = ((files.sealing.make first).evaluate (endRule.on blake2b)).tag from Keyed.Indexed.Proof.tagged taken.taken (own ▸ named), show atKit kit model = _ from congrArg (·.1) cuts, show atKit kit safeguard = _ from congrArg (·.2.1) cuts,
    show linkAt kit link = _ from congrArg (·.2.2) cuts]
  exact (and_congr (and_iff_right rfl) (and_iff_right all)).trans (sameAnswer k read at' fit)
theorem soundUnderAnySeals_forKits (rule : Keyed.Beside.Rule passes.beside) (placing) : let own := Kits.keyed passes.toPasses rule placing
    CheatsAtMost own.argument own.extractor (fun _ => underSeals (fun place : pp.Place => ((pp.kit place.1).room place.2.1).allows) (Keyed.Once.Kits.underSeals passes rule))
      (fun found found' x => ¬∃ weights ∈ found, ∃ safeguards ∈ found', (Kits.relation pp).holds (Kits.room x.2.2.2.2.1) weights safeguards x.2.2.1) fun a b => indexedError (a + b) :=
  sealsSound (allows := fun ρ : Kits.Room pp => ((pp.kit ρ.1).room ρ.2).allows) (R := pp.relation) (R' := Kits.relation pp) placing (Kits.roomKeys _ rule) (fun _ _ _ _ => holds_iff) (Keyed.Once.Kits.soundUnderAnySeals passes rule)
end

/-! ## Kits that share a commitment -/

section
open Keyed.Kits.Outers.Own (only)
open Keyed (cut headLength)
variable {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) {pp : Keyed.OwnCounts.PublicParameters} (passes : Keyed.InOrder.OwnCounts.Passes copies order pp)
theorem Proof.sharedReads (P : pp.Passes copies) (placing) {R} (attempt : Try R (Keyed.Joined.AsRun.below P (provider.runs pp P)).own.argument) {f keys} :
    let B := ((Keyed.Joined.AsRun.below P (provider.runs pp P)).keyed order attempt).linking.argument pp.kitOf; let A := (Shared.keyed provider P placing).linking.argument (·.1)
    B.index.run f = .pure (some keys) → ∃ own : A.Keys, A.index.run f = .pure (some own) ∧ ∀ key c c' proofs x link (place : pp.Place) proof, (A.acceptsAll own c c' (key, proofs, some x, .inr (link, place, proof))).run f =
      if Shared.room place = key ∧ ((pp.kit key.1).room key.2).allows x.text then (B.acceptsAll keys c c' ((place, x.score), proofs, some x.below, .inr (link, proof))).run f else .pure false := fun a => by
  obtain ⟨⟨-, -, -, -, index, -, -, -, -, -, -, -, accepts⟩, -⟩ := Keyed.Joined.WithKeys.sameVerifier provider P attempt
  rw [← eq_of_heq accepts]
  obtain ⟨own, c, d⟩ := NamedByKey.moved_reads (X := Placing.moves placing fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (N := Keyed.Joined.WithKeys.keyed provider P) (tried (sharedKeys provider P) _ _) (fun ρ : Shared.Room pp => ρ.1)
    ((congrArg (OracleAlgorithm.run f) (eq_of_heq index)).trans a)
  exact ⟨own, c, fun _ _ _ _ _ _ _ _ => (d ..).trans (gated rfl)⟩
/-- **The verifier**, given the files of the key's kit alone. The places asked lie in the key's room, and the bit names the room that ran. -/
theorem acceptsAll_eq_onceVerifier_forSharedCommitments (placings : Shared.Placings copies) : let P := passes.once; let own := Shared.keyed provider P (placings pp P); let A := own.linking.argument (·.1)
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    Shared.named provider placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (asked : (pp.kit kit).Mode) (bit : Bool),
      let ran := if bit then order pp kit asked else asked; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate (endRule.on blake2b)
      ∀ (key : Shared.Room pp) (c c' : List Commitment) (oneTime : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) (x : Request) proof, let zero := (pp.kit kit).room 0
      let model := cut (headLength zero.protocols.model) (c.headD default, oneTime.1); let safeguard := cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, oneTime.2)
      (A.acceptsAll keys c c' (key, (only (K := Keyed.Beside.tagged P.beside) kit oneTime.1, only (K := Keyed.Beside.tagged P.beside) kit oneTime.2), some x, .inr (link, ⟨kit, asked⟩, bit, oneTime, proof))).run blake2b =
        PMF.pure (decide ((⟨kit, asked.1⟩ = key ∧ ((pp.kit key.1).room key.2).allows x.text) ∧ CutAtHeads zero model safeguard link ∧ OnceAccepts files ran.2 made.tag ((P.each kit).rooms.outer.pack ran made.sealed (once kit)) x.score model safeguard link x.below proof)) := by
  let below := Keyed.Joined.AsRun.below passes.once (provider.runs pp passes.once)
  let attempt : Try ((Keyed.AsRun.Kits.relation pp).showing fun _ _ _ _ => false) below.own.argument := .inFull (fun _ _ _ _ => .pure false) fun _ _ _ _ _ _ _ => rfl
  obtain ⟨keys, a, first, b⟩ := Keyed.Joined.acceptsAll_eq_onceVerifier (order := order) below attempt
  obtain ⟨own, c, d⟩ := Proof.sharedReads provider passes.once (placings pp passes.once) attempt a
  exact ⟨dif_pos passes, own, c, first, fun kit asked bit key c c' oneTime link x proof => (d ..).trans (gate (b kit asked bit x.score c c' oneTime link x.below proof))⟩
/-- **The program**, on the indexer's seals for the room that the bit names. Its test of score and temperature is that of the room asked (roomsAllowAlike). -/
theorem acceptsAll_eq_program_forSharedCommitments (placings : Shared.Placings copies) : let P := passes.once; let A := (Shared.keyed provider P (placings pp P)).linking.argument (·.1); let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (mode : (pp.kit kit).Mode) (bit : Bool),
      let ran := if bit then order pp kit mode else mode; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ (c c' : List Commitment) bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (c.headD default, c'.getD (pp.guardOf kit) default) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → files.readPlaces bytes = some ran.2 →
      L sealed = (P.each kit).rooms.outer.pack ran made.sealed (once kit) →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let link := (cutAtHeads ((pp.kit kit).room 0) default default shared links).2.2
      (A.acceptsAll keys c c' (⟨kit, mode.1⟩, (only (K := Keyed.Beside.tagged P.beside) kit (L shared.weights), only (K := Keyed.Beside.tagged P.beside) kit (L shared.guardWeights)), some x,
          .inr (link, ⟨kit, mode⟩, bit, (L shared.weights, L shared.guardWeights), proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨-, keys, a, first, b⟩ := acceptsAll_eq_onceVerifier_forSharedCommitments provider passes placings
  refine ⟨keys, a, first, fun kit mode bit => ?_⟩
  replace b := b kit mode bit
  intro ran files made sealed tag named c c' bytes shared links asked veiled answer k read packed i x file opening at' fit link
  refine (b ⟨kit, mode.1⟩ c c' (L shared.weights, L shared.guardWeights) link x (proofWith shared file (L opening))).trans (decided ?_)
  change (_ ∧ ((pp.kit kit).room mode.1).allows x.text) ∧ _ ∧ OnceAccepts files ran.2 made.tag ((passes.once.each kit).rooms.outer.pack ran made.sealed _) _ _ _ _ _ _ ↔ _
  rw [roomsAllowAlike (passes.once.each kit) mode.1 ran.1]
  clear b; clear_value ran; obtain ⟨room, places⟩ := ran
  have taken : files.sealing.Honest (endRule.on blake2b) made places := Guarded.Formed.honest (passes.once.formed.1 kit room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  let zero := (pp.kit kit).room 0
  have cuts : (cut (headLength zero.protocols.model) (c.headD default, L shared.weights), cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, L shared.guardWeights), link) =
    cutAtHeads zero (c.headD default) (c'.getD (pp.guardOf kit) default) shared links := rfl
  refine (and_congr (and_iff_right rfl) (and_iff_right_of_imp (Keyed.Once.Kits.Proof.cut_ofAccepts (rooms := (passes.once.each kit).rooms) (room := room) (passes.once.formed.2.1 kit) cuts))).trans ?_
  rw [← packed, ← show tag = made.tag from Keyed.Indexed.Proof.tagged taken.taken (own ▸ named)]
  exact sameAnswer (zero := zero) k read at' fit
omit [Lifetime] in
/-- The request holds in this room for what is extracted from the digests: the weights, and the safeguard of the kit. -/
def RightOnDigests (J : Final.Beside) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) (kit : Fin (J.last + 1)) (room : (J.sets kit).Room) (x : Request) : Prop := let rooms := J.sets kit
  ∃ weights ∈ Sets.extractor J.sets c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (J.guardOf kit)) log, (rooms.setup room).Holds ((weights.1 kit).at room) (safeguard.at room) x.asked
omit provider in
attribute [local irreducible] PublicFiles.outer Final.Rooms.outer in
/-- **A yes of the Lean verifier lies in the game on digests** (Keyed.Joined.soundOnDigests_onRequests): the request holds in the room asked, or the files win at BLAKE2b. -/
theorem yes_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (mode : (pp.kit kit).Mode) (bit : Bool) {x : Request} : let room := (if bit then order pp kit mode else mode).1
    ∀ {places tag sealed files opening}, verifies ((pp.kit kit).room room) (c.1, c.2 (pp.guardOf kit)) x.asked ((places, tag), sealed, files) opening → ∀ log, RightOnDigests passes.once.beside c log kit mode.1 x ∨
      Keyed.Beside.WrongRequest passes.once.beside (endRule.on blake2b) c log ⟨kit, .inr (x.asked, ((⟨room, places⟩, tag), sealed, files), opening)⟩ := by
  intro room places tag sealed files opening yes log
  refine (Classical.em (RightOnDigests passes.once.beside c log kit room x)).imp (fun y => ?_) fun no => ⟨?_, no⟩
  · obtain ⟨w, u, g, v, right⟩ := y
    cases bit; · exact ⟨w, u, g, v, right⟩
    have k := Final.Rooms.sameTerms_sameClaims (rooms := passes.once.beside.sets kit) (i := room) (j := mode.1) ((passes.ordered kit).terms mode)
    exact ⟨w, u, g, v, (congrFun (roomsAllowAlike (passes.once.each kit) mode.1 room) _).trans right.1, (k ..).1 right.2.1, (k ..).2 _ _ right.2.2⟩
  have e := Final.Rooms.OnRequests.verify_eq_room (passes.once.beside.sets kit) (passes.once.formed.2.1 kit) (c.1, c.2 (pp.guardOf kit)) x.asked ((⟨room, places⟩, tag), sealed, files) opening
  exact (Paths.Outer.verifier_iff _ _ _ _ x.asked (_, opening)).1 ((evaluate_underRule ..).symm.trans ((congrArg (DeterministicOracleAlgorithm.evaluate blake2b) e).trans yes))
omit provider in
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll verifyHeld blake Entry.noteOf Keyed.Beside.WrongRequest RightOnDigests verifies in
/-- **klv pair plays that game**, behind keep, seal and hold on the files of the room that ran. After its yes the request holds in the room asked, or its files win at BLAKE2b. -/
theorem pair_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (mode : (pp.kit kit).Mode) (bit : Bool)
    {build keptFile sealed out file givenAtHold logAtHold oneTime links heads held} : let room := (if bit then order pp kit mode else mode).1; let told := c.2 (pp.guardOf kit)
    ((passes.once.each kit).rooms.setup room).KeptAs build keptFile → Entry.sealingAll build (blake false keptFile) keptFile sealed = some out →
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) asked veiled, let answer := verifyHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes asked veiled
      ∀ (i : ℕ) (x : Request) own opening, asked[i]? = some (x.given own opening) → answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes.once.beside c trace kit mode.1 x ∨
        Keyed.Beside.WrongRequest passes.once.beside (endRule.on blake2b) c trace ⟨kit, .inr (x.asked, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told own, Links.files links), L opening)⟩ := by
  intro room told a b d e
  obtain ⟨-, tag, named, k⟩ := OnRequests.joined_isTheVerifier (commitments := (c.1, told)) d _ a sealed out b held e
  refine ⟨tag, named, fun given log batch bytes asked veiled => ?_⟩
  intro answer i x own opening at' yes
  have no : answer ≠ noToAll asked veiled := fun z => by rw [z, noToAll, List.getD_eq_getElem?_getD, List.getElem?_map, at'] at yes; cases yes
  have k := (k given log batch bytes veiled).1 asked
  split at k; swap; · exact absurd k no
  cases read : ((pp.kit kit).room room).readPlaces (bytes.getD .empty) with
  | none => unfold OnRequests.Answer at k; erw [read] at k; exact absurd k no
  | some places => exact ⟨places, rfl, yes_isInTheGame passes c kit mode bit ((entry k read at').symm.trans yes)⟩
end

/-! ## Under a pinned root -/

section
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open Keyed.OwnRoot (TwinPasses)
variable {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) {pp : Keyed.OwnRoot.PublicParameters} (passes : Keyed.Joined.UnderRoot.Passes copies order pp)
/-- **The verifier.** On one kit's files alone, steps 5 and 7 are the test of place and request, and step 7 under the indexer's seals at the places that the bit names. -/
theorem acceptsAll_eq_underSeals_underAPinnedRoot (placings : Rooted.Placings copies) : let P := passes.once; let own := Rooted.keyed provider P (placings pp P); let A := own.linking.argument (·.1)
    let rooms kit := (P.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    Rooted.named provider placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (asked : pp.kits.Place) (x : Request) (bit : Bool), let ran := ranAt order.key (asked, x.score) bit; let kit := ran.1.1
      ∃ first, let made := (((pp.kits.kit kit).room ran.1.2.1).sealing.make first).evaluate (endRule.on blake2b)
      ∀ (key : Shared.Room pp.kits) (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option Keyed.Proof.Sound.Link) proof, let only := only (K := Keyed.Beside.tagged P.tree.beside) (α := KitFiles) kit
      (A.acceptsAll keys root masters (key, (only part, only { part with file }), some x, .inr (link.map (·, ()), asked, bit, (part, file), proof))).run blake2b =
        if Shared.room asked = key ∧ ((pp.kits.kit key.1).room key.2).allows x.text then
          (Keyed.OwnRoot.underSeals P root masters (((made.tag, (rooms kit).outer.pack ran.1.2 made.sealed (once kit)), Final.stampsOf (once kit) false), ran, (part, file), link, x.below, proof)).run blake2b else .pure false := by
  let fresh := Keyed.Joined.UnderRoot.keepingAll order provider.runs
  obtain ⟨-, keys, a, b⟩ := Keyed.Joined.UnderRoot.acceptsAll_eq_underSeals fresh passes
  obtain ⟨-, ⟨-, -, -, -, index, -, -, -, -, accepts⟩, -⟩ := Keyed.Joined.UnderRoot.WithKeys.sameVerifier provider passes fresh rfl
  rw [← eq_of_heq accepts] at b
  obtain ⟨own, c, d⟩ := NamedByKey.moved_reads (X := (placings pp passes.once).moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (N := Keyed.Joined.UnderRoot.WithKeys.keyed provider passes.once) (tried (rootedKeys provider passes.once) _ _) (fun ρ : Shared.Room pp.kits => ρ.1)
    ((congrArg (OracleAlgorithm.run blake2b) (eq_of_heq index)).trans a)
  exact ⟨dif_pos passes, own, c, fun asked x bit => (b (asked, x.score) bit).imp fun _ b key root masters part file link proof => (d ..).trans (gated (b root masters part file link x.below proof))⟩
/-- **Step 7 alone is sound under any seals that pass**, with the test in front: at the places that the bit names, and for the claim of the room asked. -/
theorem soundUnderAnySeals_underAPinnedRoot (placing) : let P := passes.once; let own := Rooted.keyed provider P placing
    CheatsAtMost own.argument own.extractor (fun _ root masters (x : Bool × ((Tag × Bytes) × Tag × Bytes) × pp.kits.Place × (KitFiles × Bytes) × Option Keyed.Proof.Sound.Link × Request × Keyed.Proof) => let request := x.2.2.2.2.2.1
        if ((pp.kits.kit x.2.2.1.1).room x.2.2.1.2.1).allows request.text then Keyed.OwnRoot.underSeals P root masters (x.2.1, ranAt order.key (x.2.2.1, request.score) x.1, x.2.2.2.1, x.2.2.2.2.1, request.below, x.2.2.2.2.2.2) else .pure false)
      (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, (Rooted.relation pp).holds (Shared.room x.2.2.1) r s x.2.2.2.2.2.1) fun a b => Keyed.UnderRoot.Pinned.rootError (a + b) := by
  let fresh := Keyed.Joined.UnderRoot.keepingAll order provider.runs; let P := passes.once; let N := Keyed.Joined.UnderRoot.WithKeys.keyed provider P
  have k := anyProver ((provider.runs pp P).pinned pp.kits.key P.standIn) ((provider.runs pp P).prover (provider.keys pp P) pp.kits.key P.standIn) (provider.attempt pp P) (fresh.attempt pp P) (Keyed.Joined.UnderRoot.soundUnderAnySeals fresh passes :)
  have := tested (X := Placing.moves placing fun ρ : Shared.Room pp.kits => ((pp.kits.kit ρ.1).room ρ.2).allows) (A := N.argument) ((Rooted.roomKeys provider P).tried (provider.attempt pp P) order.key) (E := N.extractor)
    (Wrong' := fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, (Rooted.relation pp).holds (Shared.room x.2.2.1) r s x.2.2.2.2.2.1)
    (fun x : Bool × ((Tag × Bytes) × Tag × Bytes) × pp.kits.Place × (KitFiles × Bytes) × Option Keyed.Proof.Sound.Link × Request × Keyed.Proof => ((pp.kits.kit x.2.2.1.1).room x.2.2.1.2.1).allows x.2.2.2.2.2.1.text)
    (fun x => (x.1, x.2.1, (x.2.2.1, x.2.2.2.2.2.1.score), x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1.below, x.2.2.2.2.2.2)) (fun _ _ _ allowed bad ⟨w, a, s, b, right⟩ => bad ⟨w, a, s, b, (rootedHolds ..).2 ⟨allowed, right⟩⟩) k
  dsimp only [Rooted.keyed, NamedByKey.moved] at this ⊢
  exact this
omit provider in
/-- **The program klv pair**, on any seals: with the test of any room of the kit in front, step 7 says yes just if the twin passes and klv pair says yes. -/
theorem underSeals_eq_program_underAPinnedRoot (kit : pp.kits.Kit) (key room) {root masters : List Commitment} {tag sealed own bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer ((pp.kits.kit kit).room room) tag sealed (own, masterDigest (K := Keyed.Beside.tagged passes.once.tree.beside) masters (pp.guardOf kit)) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer)
    {places} (placed : ((pp.kits.kit kit).room room).readPlaces bytes = some places) {i : ℕ} {x : Request} {file opening} (asks : asked[i]? = some (x.given file opening))
    (wellFormed : ((pp.kits.kit kit).room room).WellFormed x.text x.reply) (bond stamp) :
    (if ((pp.kits.kit kit).room key).allows x.text then (Keyed.OwnRoot.underSeals passes.once root masters (((tag, L sealed), stamp), (⟨kit, room, places⟩, x.score), (⟨own, L shared.weights, bond⟩, L shared.guardWeights), (cutAtHeads ((pp.kits.kit kit).room 0) own own shared links).2.2,
        x.below, proofWith shared file (L opening))).run blake2b else .pure false) =
      PMF.pure (decide (TwinPasses passes.once kit (modelDigest root) own bond stamp ∧ answer.1.getD i false = true)) := by
  rw [roomsAllowAlike (passes.once.each kit) key room, entry answers placed asks]
  split <;> rename_i allowed
  · exact Keyed.Joined.UnderRoot.underSeals_onRequests passes kit room root masters tag (L sealed) own shared links places x.score x.words x.reply file x.bits (L opening) bond stamp wellFormed allowed
  · exact congrArg PMF.pure (decide_eq_false fun z => allowed ((verifies_iff ..).1 z.2).1).symm
end

/-! ## The simulator -/

omit [Lifetime] in
theorem Proof.sameMoved {Key W S Rq Room : Type} {N N' : Named 256 Key W S Rq Unit} {X : Moves Key Rq Room Request} {P : RoomKeys N.argument X.room} {P' : RoomKeys N'.argument X.room} :
    let A := N.argument; let B := N'.argument; let Same {Key Rq} (own other : Named 256 Key W S Rq Unit) := let S := own.simulator; let S' := other.simulator; S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew
    A.ModelKey = B.ModelKey ∧ A.SafeguardsKey = B.SafeguardsKey ∧ A.ProverKey = B.ProverKey ∧ A.VerifierKey = B.VerifierKey ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ N.linking.Link = N'.linking.Link ∧ N.linking.LinkProof = N'.linking.LinkProof →
    P.Prover = P'.Prover ∧ P.Verifier = P'.Verifier ∧ P.made ≍ P'.made → Same N N' → Same (N.moved X P) (N'.moved X P') := by
  obtain ⟨⟨⟩, ⟨⟩, _, ⟨⟩, _⟩ := N; obtain ⟨⟨⟩, ⟨⟩, _, ⟨⟩, _⟩ := N'; cases P; cases P'
  dsimp only
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, ⟨⟩⟩ ⟨rfl, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  exact ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
omit [Lifetime] in
/-- The same simulator. -/
def Alike {Key W S Rq} (own other : Named 256 Key W S Rq Unit) : Prop := let S := own.simulator; let S' := other.simulator; S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew
section
open Keyed
omit [Lifetime]
variable {M Mode Room Tag W S Key : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part : Committed modes.Name S} {Fits} {P P' : _ → Keyed.Provider M W S _ _} {key : Key → Mode × ℕ} {X : Moves Key Keyed.Request Room Request} {model safeguard}
theorem Proof.aheadAlike {index home sim sim'} : let of P sim : Named 256 _ W S Keyed.Request Unit := (Keyed.Once.ahead Y part Fits P key index).named (Indexed.extractor Y.inner part Fits _ key index model safeguard) sim
    Alike (of P sim) (of P' sim') → Alike ((of P sim).moved X (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home key (.refl _) (.refl _))) ((of P' sim').moved X (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home key (.refl _) (.refl _))) :=
  Proof.sameMoved ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, .rfl⟩
theorem Proof.lateAlike {sim sim'} : let of P sim : Named 256 _ W S Keyed.Request Unit := (Keyed.Once.late Y part Fits P key).named (Late.extractor Y.inner part Fits _ key model safeguard) sim
    Alike (of P sim) (of P' sim') → Alike ((of P sim).moved X ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩) ((of P' sim').moved X ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩) :=
  Proof.sameMoved ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, .rfl⟩
end
/-- **The simulator follows the law of the places, and no rule.** The prover draws the place and is then that of KL/FinalTop (Moves.argument), whose service provider_isTheService names. -/
theorem oneSimulator : (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) (rule other : Keyed.OneSetup.Rule passes) placing, Alike (OneSetup.keyed rule placing) (OneSetup.keyed other placing)) ∧
    (∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) (rule other : passes.Rule) placing, Alike (Rooms.keyed rule placing) (Rooms.keyed other placing)) ∧
    ∀ (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) (rule other : passes.Rule) placing, Alike (Any.keyed rule placing) (Any.keyed other placing) :=
  ⟨fun _ _ rule other _ => Proof.aheadAlike (Keyed.Once.OneSetup.oneSimulator rule other), fun _ passes rule other _ => Proof.aheadAlike (Keyed.Once.Rooms.oneSimulator passes rule other),
    fun _ passes rule other _ => Proof.lateAlike (Keyed.Once.Any.oneSimulator passes rule other)⟩
end Top
end KL.Arch
