-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGStagedTop.lean: binding and soundness in stages, on digests, for the arguments of the single theorem with a key for each commitment: one setup, rooms, kits, any keys, and kits under a root. Definitions in KL/KeyedGStagedNotion.
A name is the digest of a commitment, which programs pin; heads come last. The limits at the heads of KL/FinalTop's single theorem and of KL/KeyedGStagedNotion hold. Further limits:
- Under seals that the prover brings, soundness in stages is stated for one setup, rooms and kits (the judge is klv pair's by underSeals_eq_program); binding in stages, any keys and the root only under the indexer's seals. For kits that judge reads all kits, which no program does: for several sets without a root no program's yes meets a staged statement.
- New safeguards must fit the same public files; a further site with another plan isn't covered. For kits the name of the safeguards is the list of all masters' digests, told at once; a change of one master tells a new list.
- A second commitment from the same state of the defined provider reuses all coins of the first and restarts the count. It must not be served; hiding of neither secret holds then by any theorem. The programs change safeguards in another way. -/
import KL.KeyedGStagedSteady
import KL.KeyedOnceTopKits
import KL.KeyedOnceRootTop
import KL.FinalKeyedBits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Once
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing
/-- A later answer meets an earlier one, a named digest or a digest in an earlier query. -/
def steadyError (queries namings : ℕ) : ℝ≥0∞ := collisionError (queries + namings + 2 ^ 55)
/-- For kits a name holds up to 16 digests that are read, at up to 17 places. -/
def steadyErrorForKits (queries namings : ℕ) : ℝ≥0∞ := 2 * collisionError (queries + 16 * namings + 2 ^ 55)
/-- Up to 2^62 queries and 2^50 namings: q/2^128 plus 2^-119.4. -/
theorem stagedError_le {queries namings : ℕ} (few : queries ≤ 2 ^ 62) (few' : namings ≤ 2 ^ 50) :
    indexedError queries + steadyError queries namings ≤ queries / 2 ^ 128 + 3 / 2 ^ 121 ∧ indexedError queries + steadyErrorForKits queries namings ≤ queries / 2 ^ 128 + 3 / 2 ^ 121 := by
  have a : collisionError (queries + 2 ^ 55) ≤ collisionError (2 ^ 62 + 2 ^ 55) := by unfold collisionError; gcongr
  have b : collisionError (queries + 16 * namings + 2 ^ 55) ≤ collisionError (2 ^ 62 + 16 * 2 ^ 50 + 2 ^ 55) := by unfold collisionError; gcongr
  have c : steadyError queries namings ≤ steadyErrorForKits queries namings := by
    rw [steadyError, steadyErrorForKits, two_mul]; refine le_add_right ?_; unfold collisionError; gcongr <;> omega
  refine ⟨(add_le_add le_rfl c).trans ?_, ?_⟩
  all_goals
    rw [indexedError, setupError, steadyErrorForKits, add_assoc, add_assoc, add_assoc, add_assoc]; grw [a, b]; gcongr _ + ?_
    rw [collisionError, collisionError, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
namespace Proof.Staged
open Keyed.Staged (FindAlike)
variable {Key Model Safeguards Request Shown : Type}
theorem unmapped {α β : Type} (g : α → β) : ∀ (c : CommitAndProve.OracleAlgorithm 256 α) t, (c.bind fun a => .pure (g a)).QueryBound t → c.QueryBound t
  | .pure _, _, _ => by simp [CommitAndProve.OracleAlgorithm.QueryBound]
  | .query _ _, 0, h => h
  | .query _ k, t + 1, h => fun r => unmapped g (k r) t (h r)
  | .sample _ k, t, h => by cases t <;> exact fun r => unmapped g (k r) _ (h r)
variable {D : Type} {X : Named 256 Key Model Safeguards Request Shown} {N : CommitmentNames X.argument D}
variable (N) in
/-- Without links and with them, with room for two more namings. -/
def Steadies (δ : ℕ → ℕ → ℝ≥0∞) : Prop := ∃ δ', (Steady X.extractor N δ' ∧ Steady (X.linking.extractor X.extractor) ⟨N.model, N.safeguards⟩ δ') ∧ ∀ t n, ∀ j ≤ 2, δ' t (n + j) ≤ δ t n
theorem steadies {P} {step : DeterministicOracleAlgorithm P} {keys : P → _} (index : X.linking.argument.index = (Indexed.reading endRule step).bind fun made => .pure (some (keys made)))
    (plain : step.underRule endRule = step) (short : FewAlg step (2 ^ 54) Any) {c m δ} (same : ∀ t n, δ t n = (c : ℕ) * collisionError (t + m * n + 2 ^ 55)) (small : m ≤ 16) (told : D → List Commitment) (few : ∀ c, (told c).length ≤ m) (at' : List ℕ)
    (model : ∀ key c c' log later, N.model c' = N.model c → (∀ d ∈ told (N.model c), FindAlike at' d log later) → X.extractor.model key c log = X.extractor.model key c' later)
    (safeguards : ∀ key c c' log later, N.safeguards c' = N.safeguards c → (∀ d ∈ told (N.safeguards c), FindAlike at' d log later) → X.extractor.safeguards key c log = X.extractor.safeguards key c' later)
    (room : at'.length + 12 ≤ 16 * c) : Steadies N δ := by
  have bound : X.linking.argument.index.QueryBound (2 ^ 54) := by
    rw [index, Indexed.reading, plain]; exact CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 short.queryBound)
  refine ⟨_, ⟨Keyed.Staged.steady (unmapped _ _ _ bound) told few at' model safeguards, Keyed.Staged.steady (A := X.linking.argument) (E := X.linking.extractor X.extractor) bound told few at' model safeguards⟩, fun t n j le => ?_⟩
  have : 2 ^ 54 + t + m * (n + j) ≤ t + m * n + 2 ^ 55 := by have := Nat.mul_le_mul small le; rw [mul_add]; omega
  rw [same]; generalize 2 ^ 54 + t + m * (n + j) = a at this; generalize t + m * n + 2 ^ 55 = b at this
  refine mul_le_mul' (ENNReal.div_le_of_le_mul' (by exact_mod_cast room)) ?_
  unfold collisionError; gcongr
variable {R : Relation Key Model Safeguards Request Shown} {e : ℕ → ℝ≥0∞} {δ : ℕ → ℕ → ℝ≥0∞}
theorem Steadies.staged {requests links turns α ζ} (steady : Steadies N δ) (secure : X.Secure R requests links turns α (fun a b => e (a + b)) (fun a b => e (a + b)) ζ) :
    IsStagedWithLinks R X.extractor N X.linking δ fun t n => e t + δ t n :=
  let ⟨_, k, le⟩ := steady; ⟨.of secure.core.binding secure.core.soundness k.1 le, .of secure.linked.binding secure.linked.soundness k.2 le⟩
theorem Steadies.sound {Sent : Type} {judge} {asked : Sent → Key × Option Request} (steady : Steadies N δ)
    (plain : CheatsAtMost X.linking.argument (X.linking.extractor X.extractor) judge (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.withLinks.holds (asked x).1 m s (asked x).2) fun a b => e (a + b)) :
    SoundInStages R.withLinks (X.linking.extractor X.extractor) ⟨N.model, N.safeguards⟩ judge asked fun t n => e t + δ t n :=
  let ⟨_, k, le⟩ := steady; fun t n P b => (SoundInStages.of plain k.2 t n P b).trans (add_le_add le_rfl (le t n 2 le_rfl))
def modelAt (files : PublicFiles) : ℕ := files.protocols.model.frame.length + 32 * files.protocols.model.publicFiles.length
def guardAt (files : PublicFiles) : ℕ := files.safeguardPart.frame.length + 32 * files.safeguardPart.publicFiles.length
theorem sameModel {files : PublicFiles} {at' d log later} (k : FindAlike at' d log later) (m : modelAt files ∈ at') : files.extractor d log = files.extractor d later := k files.protocols.model _ trivial m
theorem sameGuard {files : PublicFiles} {at' d log later} (k : FindAlike at' d log later) (m : guardAt files ∈ at') : files.safeguardExtractor d log = files.safeguardExtractor d later := k files.safeguardPart _ trivial m
theorem modelOf (files : PublicFiles) {c c' : Commitment} {log later} (e : c' = c) (k : ∀ d ∈ [c], FindAlike [modelAt files, guardAt files] d log later) : files.extractor c log = files.extractor c' later := by
  subst e; exact sameModel (k _ (.head _)) (.head _)
theorem guardOf (files : PublicFiles) {c c' : Commitment} {log later} (e : c' = c) (k : ∀ d ∈ [c], FindAlike [modelAt files, guardAt files] d log later) : files.safeguardExtractor c log = files.safeguardExtractor c' later := by
  subst e; exact sameGuard (k _ (.head _)) (.tail _ (.head _))
theorem guardsOf {J : Final.Beside} (masters : J.guards ≤ 16) {digest digest' : Fin J.guards → Commitment} {b log later} (e : List.ofFn digest' = List.ofFn digest)
    (k : ∀ d ∈ (List.ofFn digest).take 16, FindAlike (b :: List.ofFn fun master => guardAt ((J.sets (J.keeper master)).setup 0).toPublicFiles) d log later) :
    Beside.safeguardsExtractor J digest log = Beside.safeguardsExtractor J digest' later := by
  cases List.ofFn_injective e
  rw [List.take_of_length_le (by simpa using masters)] at k
  exact congrArg (fun found : (master : Fin J.guards) → Option (J.sets (J.keeper master)).Safeguard => if all : ∃ safeguards : Beside.Safeguards J, ∀ master, found master = some (safeguards.1 _) then some all.choose else none)
    (funext fun master => sameGuard (files := ((J.sets (J.keeper master)).setup 0).toPublicFiles) (k _ (List.mem_ofFn.2 ⟨master, rfl⟩)) (.tail _ (List.mem_ofFn.2 ⟨master, rfl⟩)))
theorem steadyError_eq (t n) : steadyError t n = (1 : ℕ) * collisionError (t + 1 * n + 2 ^ 55) := by rw [Nat.cast_one, one_mul, one_mul, steadyError]
end Proof.Staged
open _root_.KL.Keyed.Once.Proof Proof.Staged
variable [Lifetime]
namespace OneSetup
variable {pp : Keyed.OneSetup.PublicParameters} (passes : Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses)
/-- The name of a commitment is its digest. -/
def digests : CommitmentNames (keyed rule).argument Commitment := ⟨fun c : Sealed => c.1, fun c : Sealed => c.1⟩
theorem Proof.steadies : Steadies (digests passes rule) steadyError := by
  refine Once.Proof.Staged.steadies index_ahead ?_ ?_ steadyError_eq (by omega) ([·]) (fun _ => le_rfl) _ (fun _ _ _ _ _ => modelOf pp.files) (fun _ _ _ _ _ => guardOf pp.files) (by simp)
  · exact plain_both (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex passes.formed.1 _).seq fun _ _ => trivial)) (fewOnce passes.formed.2.1 _).2
  · exact (few_both (Indexed.OneSetup.Proof.counted (passes := passes.toPasses) passes.formed.1).1 (fewOnce passes.formed.2.1 _).1).mono (fun _ => id) (by norm_num)
/-- **One setup**, where the indexer's check passes. -/
theorem isStaged : let own := keyed rule; IsStagedWithLinks pp.relation own.extractor (digests passes rule) own.linking steadyError fun t n => indexedError t + steadyError t n :=
  (Proof.steadies passes rule).staged (Proof.secure passes rule)
/-- **Under any seals that pass.** Digests are told on the way; heads, tag and seals come last. -/
theorem stagedUnderAnySeals : let own := keyed rule; let N := digests passes rule
    SoundInStages pp.relation.withLinks (own.linking.extractor own.extractor) ⟨N.model, N.safeguards⟩ (fun _ => underSeals passes rule) (fun x => (x.2.1, x.2.2.2.1)) fun t n => indexedError t + steadyError t n :=
  (Proof.steadies passes rule).sound (soundUnderAnySeals passes rule)
end OneSetup
namespace Rooms
variable {pp : Keyed.Rooms.PublicParameters} (passes : Passes pp) (rule : passes.toPasses.Rule)
def digests : CommitmentNames (keyed passes.toPasses rule).argument Commitment := ⟨fun c : Sealed => c.1, fun c : Sealed => c.1⟩
theorem Proof.steadies : Steadies (digests passes rule) steadyError := by
  refine Once.Proof.Staged.steadies index_ahead ?_ ?_ steadyError_eq (by omega) ([·]) (fun _ => le_rfl) _ (fun _ _ _ _ _ => modelOf (passes.rooms.setup 0).toPublicFiles) (fun _ _ _ _ _ => guardOf (passes.rooms.setup 0).toPublicFiles) (by simp)
  · exact plain_both (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (passes.formed.1 i).1 _).seq fun _ _ => trivial)) (fewOnce (passes.formed.2 0).1.2.1 _).2
  · exact (few_both (Rooms.Proof.fewIndex passes.formed _) (fewOnce (passes.formed.2 0).1.2.1 _).1).mono (fun _ => id) (by norm_num)
/-- **Rooms.** -/
theorem isStaged : let own := keyed passes.toPasses rule; IsStagedWithLinks pp.relation own.extractor (digests passes rule) own.linking steadyError fun t n => indexedError t + steadyError t n :=
  (Proof.steadies passes rule).staged (Proof.secure passes rule)
theorem stagedUnderAnySeals : let own := keyed passes.toPasses rule; let N := digests passes rule
    SoundInStages pp.relation.withLinks (own.linking.extractor own.extractor) ⟨N.model, N.safeguards⟩ (fun _ => underSeals passes rule) (fun x => (x.2.1, x.2.2.2.1)) fun t n => indexedError t + steadyError t n :=
  (Proof.steadies passes rule).sound (soundUnderAnySeals passes rule)
end Rooms
namespace Kits
variable {copies : ℕ} {pp : SeveralKits.PublicParameters} (passes : Passes copies pp) (rule : Beside.Rule passes.beside)
/-- The model's name is the digest that all kits share, that of the safeguards the digests of all masters. -/
def digests : CommitmentNames (keyed passes.toPasses rule).argument (List Commitment) := let J := passes.beside
  ⟨fun c : Fin (J.last + 1) → Sealed => [(c 0).1], fun c : Fin (J.last + 1) → Sealed => List.ofFn fun master => (c (J.keeper master)).1⟩
theorem Proof.steadies : Steadies (digests passes rule) steadyErrorForKits := by
  let J := passes.beside; have formed := Beside.formedOnce passes.formed; have masters : J.guards ≤ 16 := passes.few.1
  let files (kit) := ((J.sets kit).setup 0).toPublicFiles
  refine Once.Proof.Staged.steadies Keyed.Kits.Outers.Proof.index_eq (plain_both (Beside.index_plain formed.2 _) (Beside.make_plain formed.1))
    ((few_both (Beside.index_few formed.1 _ passes.rooms) (Beside.make_few formed.1 (Beside.fewKits passes.rooms))).mono (fun _ => id) (by norm_num)) (c := 2) (fun _ _ => rfl) le_rfl (·.take 16) (fun _ => List.length_take_le ..)
    (modelAt (files 0) :: List.ofFn fun master => guardAt (files (J.keeper master))) (fun _ c c' log later e k => ?_) (fun _ _ _ _ _ => guardsOf masters) (by simp; omega)
  exact congrArg (Option.bind · _) ((sameModel (files := files 0) (k _ (.head _)) (.head _)).trans (congrArg ((files 0).extractor · later) (List.head_eq_of_cons_eq e).symm))
/-- **Kits.** -/
theorem isStaged : let own := keyed passes.toPasses rule; IsStagedWithLinks pp.relation own.extractor (digests passes rule) own.linking steadyErrorForKits fun t n => indexedError t + steadyErrorForKits t n :=
  (Proof.steadies passes rule).staged (secure passes rule)
end Kits
namespace Any
variable {pp : Keyed.Any.PublicParameters} (passes : Passes pp) (rule : passes.toPasses.Rule)
def digests : CommitmentNames (keyed passes.toPasses rule).argument Commitment := ⟨fun c : Sealed => c.1, fun c : Sealed => c.1⟩
/-- **Any keys.** -/
theorem isStaged : let own := keyed passes.toPasses rule; IsStagedWithLinks pp.relation own.extractor (digests passes rule) own.linking steadyError fun t n => indexedError t + steadyError t n := by
  have once := fewOnce (passes.formed.2 passes.keys.base).1.2.1 (passes.keys.setup passes.keys.base).onceFrame
  refine Steadies.staged (N := digests passes rule) ?_ (Proof.secure passes rule)
  refine steadies index_late ?_ ?_ steadyError_eq (by omega) ([·]) (fun _ => le_rfl) _ (fun _ _ _ _ _ => modelOf (passes.keys.setup passes.keys.base).toPublicFiles) (fun _ _ _ _ _ => guardOf (passes.keys.setup passes.keys.base).toPublicFiles) (by simp)
  exacts [once.2, once.1.mono (fun _ => id) (by norm_num)]
end Any
end KL.Keyed.Once
namespace KL.Keyed.UnderRoot.Once
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Keyed.Once Keyed.Once.Proof.Staged
variable [Lifetime] {copies : ℕ} {pp : PublicParameters} (passes : Passes copies pp) (rule : passes.toPasses.tree.Rule)
/-- The model's name is the root's digest, that of the safeguards the digests of all masters. -/
def digests : CommitmentNames (keyed passes.toPasses rule).argument (List Commitment) := let J := passes.toPasses.tree.beside
  ⟨fun c : Keyed.Kits.Root.Told (Beside.tagged J) => [c.1.1], fun c : Keyed.Kits.Root.Told (Beside.tagged J) => List.ofFn fun master => (c.2 (J.keeper master)).1⟩
/-- **Kits under one root.** The model is the root's rows; the kits' own digests of the weights come last. The limits at the head of KL/KeyedOnceRootTop hold. -/
theorem isStaged : let own := keyed passes.toPasses rule
    IsStagedWithLinks pp.relation own.extractor (digests passes rule) own.linking steadyErrorForKits fun t n => 2 * indexedError t + steadyErrorForKits t n := by
  refine Steadies.staged (N := digests passes rule) (e := (2 * indexedError ·)) ?_ (secure passes rule)
  let T := passes.toPasses.tree; let J := T.beside; let root := T.papers.papers.guard.committed false
  have masters : J.guards ≤ 16 := by have : T.guards ≤ T.last + 1 := Tree.Proof.masters; have : 2 * (T.last + 1) + T.guards ≤ 35 := passes.fewer; show T.guards ≤ 16; omega
  refine steadies Keyed.Kits.Root.Proof.indexOnce_eq (Beside.Proof.indexingOnce passes.rooms passes.formedOnce _).1.2 (Tree.Proof.shortOnce (T := T) passes.rooms passes.formedOnce _) (c := 2) (fun _ _ => rfl) le_rfl (·.take 16) (fun _ => List.length_take_le ..)
    ((root.frame.length + 32 * root.publicFiles.length) :: List.ofFn fun master => guardAt ((J.sets (J.keeper master)).setup 0).toPublicFiles) (fun _ c c' log later e k => ?_) (fun _ _ _ _ _ => guardsOf masters) (by simp; omega)
  have same : rowsOfRoot T.papers c.1.1 log = rowsOfRoot T.papers c'.1.1 later := by
    rw [show c'.1.1 = c.1.1 from List.head_eq_of_cons_eq e]; unfold rowsOfRoot Bond.rowsOf; exact k _ (.head _) root _ trivial (.head _)
  exact congrArg (fun x => (Option.map _ x).bind _) same
end KL.Keyed.UnderRoot.Once
