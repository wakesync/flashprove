-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestAny.lean: soundness on requests with bits where the provider brings all public files and seals with each proof, and for a judge. -/
import KL.FinalRequestKits
import KL.FinalOnceText
import KL.FinalOnceJudge
import KL.FinalOnceProgram
import KL.FinalOnceSetsAny
import KL.FinalAnyKeysOnceBrought
import KL.FinalKeysMany
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest HashCore.F128
open scoped ENNReal NNRat Classical

/-! ## A judge: a second model, whose answer on the same text is a bit -/

/-- The files list the prompt's score and temperature. -/
def Judge.allows (judge : Judge) (prompt : List Token) : Bool := judge.schedules.allows prompt
def Judge.requestVerifier (judge : Judge) : Verifier := (judge.outer.verifier fun _ => judge.allows).underRule endRule
/-- The bits are the judge's answer on the text that it is asked about, and the mark of a piece. -/
def Judge.Holds (judge : Judge) (weights : judge.Weights) (safeguard : judge.Safeguard) (request : OnRequest.Request) : Prop :=
  judge.allows request.prompt ∧ judge.IsReading weights safeguard request.prompt request.reply ((), request.bits)
def PickedJudge.requestVerifier (picked : PickedJudge) : Verifier := (picked.outer.verifier fun _ => picked.judge.allows).underRule endRule
def Judge.follows (judge : Judge) : OnRequest.Follows judge.requestVerifier judge.onceBitCheckSome := (judge.outer.follows fun _ => judge.allows).underRule endRule
/-- **A judge under keys**, over one proof and many. Both commitments bind as without keys. -/
theorem Judge.soundnessOnRequests (judge : Judge) (formed : judge.FormedOnce) : judge.requestVerifier.Sound judge.extractor judge.safeguardExtractor (fun _ => judge.Holds) keyedError ∧
    ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → judge.requestVerifier.SoundForMany judge.extractor judge.safeguardExtractor (fun _ => judge.Holds) variants keyedErrorForMany :=
  have k := judge.onceVerdictsOfSomeSlots formed
  ⟨(judge.follows.one k.1).imp fun _ _ _ _ => id, fun variants few => (judge.follows.many (k.2 variants few)).imp fun _ _ _ _ => id⟩

namespace OnRequests
open Final.Once (Brings BringsJudge tie)
/-- The error for files that are brought, where so many further commitments are told: a term for collisions for each 7 of them. -/
def errorForBrought (further queries checks : ℕ) : ℝ≥0∞ := Keyed.errorForAnyFiles queries checks + (further / 7 : ℕ) * collisionError (queries + checks * 2 ^ 49)
/-- The request holds under these files, for the weights and the safeguard that are extracted under them. -/
def HoldsUnder (picked : Picked) (weights : ∀ picked : Picked, Option picked.files.Weights) (safeguard : ∀ picked : Picked, Option picked.files.Safeguard) (request : OnRequest.Request) : Prop :=
  ∃ w ∈ weights picked, ∃ s ∈ safeguard picked, picked.files.Holds w s request
namespace Proof
open Once.Brought Counted
abbrev Either := (Σ x : Brings, x.1.files.KeyedProof) ⊕ Σ x : BringsJudge, x.1.outer.Proof
def check (c : Commitment × Commitment) (r : OnRequest.Request) (y : Bytes) : Either → DeterministicOracleAlgorithm Bool
  | .inl π => do pure ((← tie π.1) && (← π.1.1.files.requestVerifier.verify c r (π.2, y)))
  | .inr π => do pure ((← π.1.1.onceTie) && (← π.1.1.requestVerifier.verify c r (π.2, y)))
def Found (c : Commitment × Commitment) (log : QueryLog) (r : OnRequest.Request) : Either → Prop
  | .inl π => HoldsUnder π.1 (·.weights c.1 log) (·.safeguard c.2 log) r
  | .inr π => ∃ w ∈ π.1.1.weights c.1 log, ∃ s ∈ π.1.1.safeguard c.2 log, π.1.1.judge.Holds w s r
theorem summedBrought {q n a k : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 43 + (k - 6)) (q + n * a) + 1 / 2 ^ 250 ≤
    errorForBrought k q n := by
  have u : (138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) ≤ 1 / 2 ^ 119 :=
    le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono (show (138 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 1 / 2 ^ 119 by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  have b := collisions (a := 10 + 43 + (k - 6)) (b := 4 + k / 7) (Nat.add_le_add_left (Nat.mul_le_mul_left n few) q) (by omega)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (le_of_eq (by simp [up, div_eq_mul_inv]) : _ ≤ (q / 2 ^ 128 : ℝ≥0∞)) (mul_le_mul_right u _)) le_rfl) b) le_rfl).trans_eq ?_
  rw [errorForBrought, Keyed.errorForAnyFiles, div_eq_mul_one_div (n : ℝ≥0∞)]; push_cast; ring
theorem ruled_iff {Mode W S} {modes : Modes (Mode × Tag) W S ℕ} (Y : Paths.Outer modes) (allows) {h} (z : endRule.on h = h) (c r) (π : Y.Proof) (y) : (((Y.verifier allows).underRule endRule).verify c r (π, y)).evaluate h = true ↔ (allows π.1.1 r.prompt ∧ π.2.2.1.safeguardCommitment = c.2) ∧
    Check.at h (Y.check false c.1 r.prompt r.reply π) = some () ∧ (Check.at h (Y.readSome c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) [y])).bind (·.lookup (Y.slot π)) = some r.bits := by
  rw [Y.readSome_shared, ← Paths.Outer.committed_iff, ← Paths.Outer.verify_iff _ allows]; exact (iff_of_eq (congrArg (· = true) (evaluate_underRule ..))).trans (by rw [z]; exact Paths.Outer.verifier_iff _ _ h c r (π, y))
attribute [local irreducible] PublicFiles.outer in
set_option maxHeartbeats 800000 in
theorem brought {A W G : Type} {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) {further} (told : A → List Commitment) (count : ∀ a, (told a).length ≤ further + 1)
    (U : Verifier A) (under : Commitment × A → U.Proof → Commitment × Commitment) (among : ∀ c π, (under c π).1 ∈ c.1 :: told c.2 ∧ (under c π).2 ∈ c.1 :: told c.2) (pick : U.Proof → Either × Bytes) (allows : U.Key → List Token → Bool)
    (allowed : ∀ π, allows (U.key π) = (pick π).1.elim (·.1.1.files.allows) (·.1.1.judge.allows)) (same : ∀ c r π, U.verify c r π = check (under c π) r (pick π).2 (pick π).1)
    {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {Holds} (gives : ∀ (c : Commitment × A) log π r, Found (under c π) log r (pick π).1 → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Holds (U.key π) w g r) :
    U.SoundForMany e e' Holds variants (errorForBrought further) := by
  let who : Either → Seat (Stool ⊕ BringsJudge) := Sum.elim (fun π => seat programs' (.inl ⟨π.1, π.2.1.1⟩) π.2.1.2 π.2.2.1) fun π => seat programs' (.inr π.1) π.2.1.2 π.2.2.1
  let files : Either → ProofFiles × LinkFiles := Sum.elim (·.2.2.2) (·.2.2.2)
  have all := (roster either_placed programs_eq).onRequests Once.Brought.leafy Final.Proof.rare few (brief either_placed programs_eq) (fields := 43) narrowed (gate ·.1.1) (gate_few ·.1.1) gate_opens
    (t := further - 6) told (fun x => (count x).trans (by omega)) U under among (fun π => who (pick π).1) (fun π => files (pick π).1) (fun π => (pick π).2) allows (e := e) (e' := e') (Holds := Holds) (fun h z c r π => ?_) fun c log π r u w a t b t' g i j => gives c log π r ?_
  · exact fun a b n St x y p q => (all a b n St x y p q).trans (summedBrought (by norm_num))
  · rw [same, allowed]; generalize pick π = x; obtain ⟨x | x, y⟩ := x <;> simp only [check, who, files, gate_inl, gate_inr, Sum.elim_inl, Sum.elim_inr, evaluate_bind, evaluate_pure, Bool.and_eq_true] <;> refine and_congr_right fun t => ?_
    · have k := checked either_placed programs_eq x.1.1.files.kernel.bareKinds id (.inl ⟨x.1, x.2.1.1⟩) x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (lengths t) h
      rw [k.1, k.2.2]; unfold PublicFiles.requestVerifier PublicFiles.outer; exact ruled_iff _ _ z ..
    · have k := checked either_placed programs_eq x.1.1.kernel.bareKinds id (.inr x.1) x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (lengths t) h
      rw [k.1, k.2.2]; exact ruled_iff _ _ z ..
  rw [allowed] at u; revert w g t t' u; generalize pick π = x; obtain ⟨π | π, y⟩ := x <;> dsimp only [who, files, Sum.elim_inl, Sum.elim_inr] <;> intro u w a t b t' g i j
  · exact ⟨w, (Once.Brought.found (x := π.1.1)).1 t ((extractedL ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).1 a), g, (Once.Brought.found (x := π.1.1)).2 t' ((extractedL ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).2.1 i), u,
      (extractedL (c := default) (log := []) ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).2.2 b, (Final.Proof.right_iff ..).1 j⟩
  exact ⟨w, (if_pos (Tie.onceUnder (g := false) (Keyed.Brought.told t))).trans ((extractedR π.1 π.2.1.2 π.2.2.1).1 a), g, (if_pos (Tie.onceUnder (g := true) (Keyed.Brought.told t'))).trans ((extractedR π.1 π.2.1.2 π.2.2.1).2 i), u,
    Judge.Proof.right π.1.1.judge w g _ _ ((), _) j⟩
theorem alone {k} (small : k < 7) : errorForBrought k = Keyed.errorForAnyFiles := by funext q n; simp [errorForBrought, Nat.div_eq_of_lt small]
end Proof

/-- Each proof brings its files, tags and seals. The verifier tests the files' digests. -/
abbrev verifierOfAnyFiles : Verifier := .bringing (fun picked : Brings => picked.1.files.requestVerifier) (tie ·.1) fun told _ => told
variable (variants : List Token → List (List Token)) (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
/-- **No file and no index is fixed ahead.** After committing, and after any queries, the provider brings all public files for each proof, with places, links, tags and any seals, and sees all decisions.
Whoever made the trees under the seals, after a yes the request holds under these files, for weights and safeguard read from the queries up to the commitments. -/
theorem soundnessForAnyFiles : verifierOfAnyFiles.SoundForMany (fun commitment log => some (·.weights commitment log)) (fun commitment log => some (·.safeguard commitment log)) (fun key => HoldsUnder key.1.1) variants Keyed.errorForAnyFiles :=
  Proof.alone (k := 0) (by decide) ▸ Proof.brought few ([·]) (fun _ => le_rfl) verifierOfAnyFiles (fun c _ => c) (fun _ _ => ⟨.head _, .tail _ (.head _)⟩) (fun π => (.inl ⟨π.1, π.2.1⟩, π.2.2)) (·.1.1.files.allows) (fun _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ _ k => ⟨_, rfl, _, rfl, k⟩
/-- The rule, under whichever files with this ending yield weights and take a request. -/
theorem soundnessOfTheRuleForAnyFiles : verifierOfAnyFiles.Always variants (fun told log accepted => ∀ (ending : Bool) (record : Record), record.Passes →
    record.Backed (fun prompt reply => ∃ key bits, key.1.1.files.ending = ending ∧ accepted key ⟨prompt, reply, bits⟩) →
    record.Near fun line gap => ∃ picked : Picked, picked.files.ending = ending ∧ ∃ weights ∈ picked.weights told.1 log, picked.files.Gaps weights line gap) Keyed.errorForAnyFiles :=
  Verifier.Always.imp (soundnessForAnyFiles variants few) fun c log _ all b R yes backed => by
  have := Ruled.near yes (at' := fun i : Σ x : {x : Picked // x.files.ending = b}, {w // w ∈ x.1.weights c.1 log} => ⟨i.1.1.setup, i.2.1⟩) backed fun p o ⟨x, _, e, k⟩ => by
    obtain ⟨_, ⟨⟩, _, ⟨⟩, w, m, -, -, -, v, -⟩ := all _ _ k
    exact ⟨⟨⟨⟨x.1.1, e⟩, w, m⟩, v.1⟩, fun i fit => ((anyFiles_oneClaim x.1.1 i.1.1 w m _ i.2.2).2.2.2 (e.trans i.1.2.symm) p o ⟨v.1, fit⟩).1.1 v⟩
  simp only [Sigma.exists, Subtype.exists, exists_prop] at this; exact (congrArg R.Near (funext₂ fun _ _ => propext ⟨fun ⟨x, e, k⟩ => ⟨x, e, k⟩, fun ⟨x, e, k⟩ => ⟨x, e, k⟩⟩)).mp this
omit few
/-- Four commitments: weights and safeguard of the served model, then the judge's. Each proof is of either and brings its files, tags and seals. -/
abbrev verifierWithJudge : Verifier (Commitment × Commitment × Commitment) :=
  .bringing (Sum.elim (fun picked : Brings => picked.1.files.requestVerifier) fun picked : BringsJudge => picked.1.requestVerifier) (Sum.elim (tie ·.1) (·.1.onceTie)) fun told => Sum.elim (fun _ => (told.1, told.2.1)) fun _ => told.2.2
def HoldsForEither (key : verifierWithJudge.Key) (weights : ∀ picked : Picked, Option picked.files.Weights) (others : OtherSecrets) (request : OnRequest.Request) : Prop := match key.1 with
  | .inl picked => HoldsUnder picked weights others.1 request
  | .inr picked => ∃ w ∈ others.2.1 picked, ∃ s ∈ others.2.2 picked, picked.1.judge.Holds w s request
include few
/-- **With a judge, no file and no index fixed ahead.** After the four commitments, and after any queries, the provider brings proofs for either model in any order. -/
theorem soundnessWithJudge : verifierWithJudge.SoundForMany (fun commitment log => some (·.weights commitment log)) (fun told log => some (otherSecrets told log)) HoldsForEither variants Keyed.errorForAnyFiles := by
  refine Proof.alone (k := 2) (by decide) ▸ Proof.brought few (fun a => [a.1, a.2.1, a.2.2]) (fun _ => le_rfl) verifierWithJudge (fun c π => π.1.elim (fun _ => (c.1, c.2.1)) fun _ => c.2.2) (by rintro _ ⟨_ | _, _⟩ <;> simp)
    (fun | ⟨.inl x, π⟩ => (.inl ⟨x, π.1⟩, π.2) | ⟨.inr x, π⟩ => (.inr ⟨x, π.1⟩, π.2)) (fun k => k.1.elim (·.1.files.allows) (·.1.judge.allows)) ?_ ?_ ?_
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro _ _ ⟨_ | _, _⟩ <;> rfl
  · rintro _ _ ⟨_ | _, _⟩ _ k <;> exact ⟨_, rfl, _, rfl, k⟩
end OnRequests

namespace Sets.OnRequests
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- Each proof brings the files of a room of a kit, and is checked under the commitment that is told for the kit's safeguard. -/
abbrev verifierOfBrought : Verifier (Fin (last + 1) → Commitment) := .bringing (fun brought : Once.Brings sets => brought.1.files.requestVerifier) (Final.Once.tie ·.1.toPicked) fun told brought => (told.1, told.2 brought.1.kit)
def HoldsOfBrought (key : (verifierOfBrought sets).Key) (weights : Weights sets) (safeguard : ∀ brought : Brought sets, Option brought.files.Safeguard) (request : OnRequest.Request) : Prop :=
  ValidAs sets key.1.1.kit weights request.prompt request.reply ∧ ∃ s ∈ safeguard key.1.1, key.1.1.files.Holds (weights.under key.1.1) s request
variable {sets}
/-- **Kits, with files brought.** After a yes the reply is valid under the function of the proof's kit, for the one vector read from the queries up to the commitment. Up to 7 kits the error is that of one. Binding is Sets.broughtFiles_bind. -/
theorem soundnessForBroughtFiles (one : OneFrame sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (verifierOfBrought sets).SoundForMany (sealedExtractor sets)
    (fun told log => some fun brought => brought.safeguard (told brought.kit) log) (HoldsOfBrought sets) variants (Final.OnRequests.errorForBrought last) := by
  refine Final.OnRequests.Proof.brought few List.ofFn (fun _ => List.length_ofFn.le) (verifierOfBrought sets) (fun c π => (c.1, c.2 π.1.1.kit)) (fun _ _ => ⟨.head _, .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩)
    (fun π => (.inl ⟨⟨π.1.1.toPicked, π.1.2⟩, π.2.1⟩, π.2.2)) (·.1.1.files.allows) (fun _ => rfl) (fun _ _ _ => rfl) fun c log π r ⟨w, a, s, b, k⟩ => ?_
  obtain ⟨v, m, e, u⟩ := Sets.Proof.picks one π.1.1.isRoom a
  obtain rfl : w = v.under π.1.1 := Subtype.ext (e.trans (Sets.Proof.under ..).symm)
  exact ⟨v, m, _, rfl, u _ _ k.2.1, s, b, k⟩
/-- **On one copy**, for files and seals that are brought with each proof, and for files that klv read. One extractor serves all kits, and they have one function. -/
theorem oneCopy_soundness (one : OneCopy sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (verifierOfBrought sets).SoundForMany (sealedExtractor sets) (fun told log => some fun brought => brought.safeguard (told brought.kit) log)
      (fun key weights safeguard request => ValidOutput sets weights request.prompt request.reply ∧ HoldsOfBrought sets key weights safeguard request) variants (Final.OnRequests.errorForBrought last) ∧
    ∀ (_ : Kept sets) (_ : AllFormedOnce sets), (requestVerifier sets).SoundForMany (extractor sets) (safeguardExtractor sets)
      (fun key weights safeguard request => ValidOutput sets weights request.prompt request.reply ∧ Holds sets key weights safeguard request) variants (errorForKits last) :=
  ⟨(soundnessForBroughtFiles one.one.toOneFrame variants few).imp fun _ _ _ _ h => ⟨(validAs_iff one.one.function _).2.1 ▸ h.1, h⟩,
    fun kept formed => (soundnessForManyProofs kept formed one.one.toOneFrame variants few).imp fun _ _ _ _ h => ⟨(validAs_iff one.one.function _).2.1 ▸ h.1, h⟩⟩
end Sets.OnRequests

namespace Keys.OnRequests
variable {Name : Type} (keys : Keys Name)
abbrev verifierOfBrought : Verifier := .bringing (fun brought : Once.Brings keys => brought.1.files.requestVerifier) (Final.Once.tie ·.1.toPicked) fun told _ => told
/-- **Any keys, with files brought.** After a yes the reply is valid under all keys, for the one vector read from the queries up to the commitment. -/
theorem soundnessForBroughtFiles (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (verifierOfBrought keys).SoundForMany keys.sealedExtractor (fun commitment log => some fun brought : keys.Brought => brought.safeguard commitment log)
    (fun key weights safeguard request => keys.ValidOutput weights request.prompt request.reply ∧ ∃ s ∈ safeguard key.1.1, key.1.1.files.Holds (weights.under key.1.1) s request) variants Final.Keyed.errorForAnyFiles := by
  refine Final.OnRequests.Proof.alone (k := 0) (by decide) ▸ Final.OnRequests.Proof.brought few ([·]) (fun _ => le_rfl) (verifierOfBrought keys) (fun c _ => c) (fun _ _ => ⟨.head _, .tail _ (.head _)⟩)
    (fun π => (.inl ⟨⟨π.1.1.toPicked, π.1.2⟩, π.2.1⟩, π.2.2)) (·.1.1.files.allows) (fun _ => rfl) (fun _ _ _ => rfl) fun c log π r ⟨w, a, s, b, k⟩ => ?_
  obtain ⟨v, m, e, u⟩ := Keys.Proof.picked π.1.1 a
  subst e
  exact ⟨v, m, _, rfl, u _ _ k.2.1, s, b, k⟩
end Keys.OnRequests
end KL.Final
