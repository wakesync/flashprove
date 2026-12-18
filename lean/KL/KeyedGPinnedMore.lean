-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGPinnedMore.lean: the staged form for the verifier that reads one kit under a pinned root (KL/KeyedGRootTop): step 7 alone, under any seals that pass.
The limits at the head of that file hold, with those of KL/KeyedGStagedNotion for stages. The checks are those of that file, so its statements that a check can pass stand. Further limits:
- A name is a whole commitment: the digest of the model or of the root, or the list of all safeguards' digests, told at once. A change of one safeguard tells a new list. New safeguards must fit the same public files. A client pins one safeguard's digest; the claim needs it at its master's place in a told list, which no program sees.
- On a master where no kit finds its safeguard the extractor puts any, the same at each naming. So the staged form doesn't say that the key's safeguard was extracted. The game on digests says so, and isn't stated in stages.
- Under seals that the prover brings, soundness in stages is stated for the pinned root alone.
- Under a root there is one N, a link renews all kits, and a link isn't checked apart: completeness says nothing of a link by itself.
- Completeness and hiding after a change of safeguards aren't stated. -/
import KL.KeyedGStagedTop
import KL.KeyedInOrderOwn
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Once.Proof.Staged
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.Staged (FindAlike)
/-- The digests that are read of a list. -/
def readOf (c : List Commitment) : List Commitment := .ofFn fun j : Fin 16 => c.getD j default
theorem readOf_few (c) : (readOf c).length ≤ 16 := List.length_ofFn.le
theorem head_readOf (c : List Commitment) : c.headD default ∈ readOf c := List.mem_ofFn.2 ⟨0, by cases c <;> rfl⟩
theorem someGuardsOf {J : Final.Beside} (common : J.Common) (masters : J.guards ≤ 16) {c : List Commitment} {b log later}
    (k : ∀ d ∈ readOf c, FindAlike (b :: List.ofFn fun master => guardAt ((J.sets (J.keeper master)).setup 0).toPublicFiles) d log later) :
    Beside.someSafeguards J (fun j => c.getD j default) log = Beside.someSafeguards J (fun j => c.getD j default) later := by
  have each kit : (J.sets kit).safeguardExtractor (c.getD (J.guardOf kit) default) log = (J.sets kit).safeguardExtractor (c.getD (J.guardOf kit) default) later := by
    have same : (J.sets (J.keeper (J.guardOf kit))).safeguardExtractor (c.getD (J.guardOf kit) default) log = (J.sets (J.keeper (J.guardOf kit))).safeguardExtractor (c.getD (J.guardOf kit) default) later :=
      sameGuard (files := ((J.sets (J.keeper (J.guardOf kit))).setup 0).toPublicFiles) (k _ (List.mem_ofFn.2 ⟨⟨_, (J.guardOf kit).2.trans_le masters⟩, rfl⟩)) (.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩))
    refine Option.map_injective Subtype.val_injective ?_
    exact (Beside.oneVector common _ log (J.keeps (J.guardOf kit))).symm.trans ((congrArg (Option.map _) same).trans (Beside.oneVector common _ later (J.keeps (J.guardOf kit))))
  exact congrArg (fun found : (kit : Fin (J.last + 1)) → Option (J.sets kit).Safeguard =>
    if all : ∃ safeguards : Beside.Safeguards J, (∃ kit, (found kit).isSome) ∧ ∀ kit, ∀ own ∈ found kit, safeguards.1 kit = own then some all.choose else none) (funext each)
variable {Key Model Safeguards Request : Type} {X : Named 256 Key Model Safeguards Request Unit} {R} (T : Try R X.argument) (tried : Key → Key)
theorem index_inOrder {P} {c : CommitAndProve.OracleAlgorithm 256 P} {keys : P → _} (index : X.linking.argument.index = c.bind fun made => .pure (some (keys made))) :
    (X.inOrder T tried).linking.argument.index = c.bind fun made => .pure (some (T.keys tried (CommitAndProve.Preprocessing.Proof.downKeys X.linking (keys made))).withCommitKeys) := by
  have e : (X.inOrder T tried).linking.argument.index = X.linking.argument.index.bind fun o => .pure (o.map fun k => (T.keys tried (CommitAndProve.Preprocessing.Proof.downKeys X.linking k)).withCommitKeys) := by
    simp only [Named.inOrder, Linking.argument, Try.argument, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]
    exact congrArg _ (funext fun | none => rfl | some _ => rfl)
  rw [e, index]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
theorem Steadies.soundAlone {Shown D} {X : Named 256 Key Model Safeguards Request Shown} {N : CommitmentNames X.argument D} {R : Relation Key Model Safeguards Request Shown} {e : ℕ → ℝ≥0∞} {δ Sent judge} {asked : Sent → Key × Request} (steady : Steadies N δ)
    (plain : CheatsAtMost X.argument X.extractor judge (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.holds (asked x).1 m s (asked x).2) fun a b => e (a + b)) :
    SoundInStages R X.extractor N judge asked fun t n => e t + δ t n :=
  let ⟨_, k, le⟩ := steady; fun t n P b => (SoundInStages.of plain k.1 t n P b).trans (add_le_add le_rfl (le t n 2 le_rfl))
/-- Links by key. -/
theorem stagedByKey {Shown Group} {J : Final.Beside} (common : J.Common) (masters : J.guards ≤ 16) {X : NamedByKey 256 Key J.Weights (Beside.Safeguards J) Request Shown Group} (N : CommitmentNames X.argument (List Commitment))
    (bound : X.argument.index.QueryBound (2 ^ 54)) (model : ∀ key c, X.extractor.model key c = Sets.extractor J.sets ((N.model c).headD default)) (guards : ∀ key c, X.extractor.safeguards key c = Beside.someSafeguards J fun j => (N.safeguards c).getD j default)
    {R group requests links turns α ζ} {e : ℕ → ℝ≥0∞} (secure : X.Secure R group requests links turns α (fun a b => e (a + b)) (fun a b => e (a + b)) ζ) : let ε t n := e t + steadyErrorForKits t n
    IsStaged R X.extractor N steadyErrorForKits ε ∧ IsStaged R.withLinks (X.linking.extractor group X.extractor) ⟨N.model, N.safeguards⟩ steadyErrorForKits ε := by
  let files (kit) := ((J.sets kit).setup 0).toPublicFiles; let at' := modelAt (files 0) :: List.ofFn fun master => guardAt (files (J.keeper master))
  have a key c c' log later (e : N.model c' = N.model c) (k : ∀ d ∈ readOf (N.model c), FindAlike at' d log later) : X.extractor.model key c log = X.extractor.model key c' later := by
    rw [model, model, e]; exact congrArg (Option.bind · _) (sameModel (files := files 0) (k _ (head_readOf _)) (.head _))
  have b key c c' log later (e : N.safeguards c' = N.safeguards c) (k : ∀ d ∈ readOf (N.safeguards c), FindAlike at' d log later) : X.extractor.safeguards key c log = X.extractor.safeguards key c' later := by
    rw [guards, guards, e]; exact someGuardsOf common masters k
  have le t n j (le : j ≤ 2) : ((at'.length + 12 : ℕ) : ℝ≥0∞) / 16 * collisionError (2 ^ 54 + t + 16 * (n + j)) ≤ steadyErrorForKits t n := by
    have room : at'.length + 12 ≤ 16 * 2 := by simp [at']; omega
    have : 2 ^ 54 + t + 16 * (n + j) ≤ t + 16 * n + 2 ^ 55 := by omega
    rw [steadyErrorForKits]; generalize 2 ^ 54 + t + 16 * (n + j) = a at this; generalize t + 16 * n + 2 ^ 55 = b at this
    refine mul_le_mul' (ENNReal.div_le_of_le_mul' (by exact_mod_cast room)) ?_
    unfold collisionError; gcongr
  exact ⟨.of secure.core.binding secure.core.soundness (Keyed.Staged.steady bound readOf readOf_few at' a b) le, .of secure.linked.binding secure.linked.soundness
    (Keyed.Staged.steady (A := X.linking.argument group) (E := X.linking.extractor group X.extractor) (N := ⟨N.model, N.safeguards⟩) (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ bound) readOf readOf_few at' a b) le⟩
end KL.Keyed.Once.Proof.Staged

/-! ## The verifier of one kit -/

namespace KL.Keyed.Own
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted CommitAndProve.Preprocessing Keyed.Once Keyed.Once.Proof Keyed.Once.Proof.Staged
variable [Lifetime] {copies : ℕ}
variable {pp : SeveralKits.PublicParameters} (passes : Once.Kits.Passes copies pp)
theorem Proof.steadyAt {Shown} {X : Named 256 pp.Key pp.Model pp.Safeguards Request Shown} (N : CommitmentNames X.argument (List Commitment)) {keys : _ → _} : let J := passes.beside
    (X.linking.argument.index = (Indexed.reading endRule (Keyed.Once.both (Beside.index J (Beside.roomOf (J := J) pp.key)) (Beside.outers J).make)).bind fun made => .pure (some (keys made))) →
    (∀ key c, X.extractor.model key c = Sets.extractor J.sets ((N.model c).headD default)) → (∀ key c, X.extractor.safeguards key c = Beside.someSafeguards J fun j => (N.safeguards c).getD j default) → Steadies N steadyErrorForKits := by
  intro J index model guards
  have formed := Beside.formedOnce passes.formed; have masters : J.guards ≤ 16 := passes.few.1
  let files (kit) := ((J.sets kit).setup 0).toPublicFiles
  refine steadies index (plain_both (Beside.index_plain formed.2 _) (Beside.make_plain formed.1))
    ((few_both (Beside.index_few formed.1 _ passes.rooms) (Beside.make_few formed.1 (Beside.fewKits passes.rooms))).mono (fun _ => id) (by norm_num)) (c := 2) (fun _ _ => rfl) le_rfl readOf readOf_few
    (modelAt (files 0) :: List.ofFn fun master => guardAt (files (J.keeper master))) (fun _ c c' log later e k => ?_) (fun _ c c' log later e k => ?_) (by simp; omega)
  · rw [model, model, e]; exact congrArg (Option.bind · _) (sameModel (files := files 0) (k _ (head_readOf _)) (.head _))
  · rw [guards, guards, e]; exact someGuardsOf passes.common masters k
/-- **In stages.** A name is the whole commitment: the model's digest, or the list of the masters' digests. All files come last. -/
theorem isStaged (rule : Beside.Rule passes.beside) : let own := keyed passes.toPasses rule
    IsStagedWithLinks pp.relation own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) own.linking steadyErrorForKits fun t n => indexedError t + steadyErrorForKits t n :=
  (Proof.steadyAt passes (X := keyed passes.toPasses rule) ⟨id, id⟩ Keyed.Kits.Outers.Own.Proof.index_eq (fun _ _ => rfl) fun _ _ => rfl).staged (InOrder.Own.Proof.below passes rule)
namespace ByKit
variable {pp : OwnCounts.PublicParameters} (passes : pp.Passes copies) (rule : Beside.Rule passes.beside)
theorem Proof.short : (keyed passes rule).argument.index.QueryBound (2 ^ 54) := by
  let J := passes.beside; have formed := Beside.formedOnce passes.formed
  have plain := plain_both (Beside.index_plain formed.2 (Beside.roomOf (J := J) pp.key)) (Beside.make_plain formed.1)
  have short : FewAlg _ (2 ^ 54) Any := (few_both (Beside.index_few formed.1 (Beside.roomOf (J := J) pp.key) passes.rooms) (Beside.make_few formed.1 (Beside.fewKits passes.rooms))).mono (fun _ => id) (by norm_num)
  refine unmapped _ _ _ (?_ : (Keyed.Kits.Outers.Own.linking (Beside.outers J) rule.onceProvider pp.key (Beside.index J (Beside.roomOf pp.key))).argument.index.QueryBound _)
  rw [Keyed.Kits.Outers.Own.Proof.index_eq, Indexed.reading]; erw [plain]
  exact CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 short.queryBound)
/-- **In stages, with links by kit**: without links and with them. -/
theorem isStaged : let own := keyed passes rule; let ε t n := indexedError t + steadyErrorForKits t n
    IsStaged pp.relation own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged pp.relation.withLinks (own.linking.extractor pp.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  stagedByKey (J := passes.beside) passes.common passes.few.1 (X := keyed passes rule) ⟨id, id⟩ (Proof.short passes rule) (fun _ _ => rfl) (fun _ _ => rfl) (Proof.secure passes rule)
end ByKit
end KL.Keyed.Own

/-! ## The pinned root -/

namespace KL.Keyed.UnderRoot.Pinned
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Keyed.Once Keyed.Once.Proof.Staged
variable [Lifetime] {copies : ℕ}
omit [Lifetime] in
/-- **The error in stages, in numbers.** Up to 2^62 queries and 2^50 namings: q / 2^127 plus 13 / 2^122 (2^-118.3). -/
theorem stagedError_le {queries namings : ℕ} (few : queries ≤ 2 ^ 62) (few' : namings ≤ 2 ^ 50) : rootError queries + steadyErrorForKits queries namings ≤ queries / 2 ^ 127 + 13 / 2 ^ 122 := by
  have a : collisionError (queries + 1 + 2 ^ 55) ≤ collisionError (2 ^ 62 + 1 + 2 ^ 55) := by unfold collisionError; gcongr
  have b : collisionError (queries + 16 * namings + 2 ^ 55) ≤ collisionError (2 ^ 62 + 16 * 2 ^ 50 + 2 ^ 55) := by unfold collisionError; gcongr
  grw [rootError_le]
  rw [steadyErrorForKits, add_assoc, add_assoc]; grw [a, b]; gcongr _ + ?_
  rw [collisionError, collisionError, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
variable {pp : PublicParameters} (passes : Once.Passes copies pp) (rule : passes.toPasses.tree.Rule)
omit rule in
theorem Proof.steadyAt {Shown} {X : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Shown} (N : CommitmentNames X.argument (List Commitment)) {keys : _ → _} : let T := passes.toPasses.tree
    (X.linking.argument.index = (Indexed.reading endRule (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make)).bind fun made => .pure (some (keys made))) →
    (∀ key c, X.extractor.model key c = T.extractor ((N.model c).headD default)) → (∀ key c, X.extractor.safeguards key c = Beside.someSafeguards T.beside fun j => (N.safeguards c).getD j default) → Steadies N steadyErrorForKits := by
  intro T index model guards
  let J := T.beside; let root := T.papers.papers.guard.committed false
  have masters : J.guards ≤ 16 := by have : T.guards ≤ T.last + 1 := Tree.Proof.masters; have : 2 * (T.last + 1) + T.guards ≤ 35 := passes.fewer; show T.guards ≤ 16; omega
  refine steadies index (Beside.Proof.indexingOnce passes.rooms passes.formedOnce _).1.2 (Tree.Proof.shortOnce (T := T) passes.rooms passes.formedOnce _) (c := 2) (fun _ _ => rfl) le_rfl readOf readOf_few
    ((root.frame.length + 32 * root.publicFiles.length) :: List.ofFn fun master => guardAt ((J.sets (J.keeper master)).setup 0).toPublicFiles) (fun _ c c' log later e k => ?_) (fun _ c c' log later e k => ?_) (by simp; omega)
  · rw [model, model, e]
    have same : rowsOfRoot T.papers ((N.model c).headD default) log = rowsOfRoot T.papers ((N.model c).headD default) later := by
      unfold rowsOfRoot Bond.rowsOf; exact k _ (head_readOf _) root _ trivial (.head _)
    exact congrArg (fun x => (Option.map _ x).bind _) same
  · rw [guards, guards, e]; exact someGuardsOf passes.common masters k
theorem Proof.steadies : Steadies (X := keyed passes.toPasses rule) (D := List Commitment) ⟨id, id⟩ steadyErrorForKits :=
  Proof.steadyAt passes _ Keyed.Kits.Root.Pinned.index_eq (fun _ _ => rfl) fun _ _ => rfl
/-- **In stages.** A name is the whole commitment: the root's digest, or the list of the safeguards' digests. A kit's digest of the weights, its twin and all files come last. -/
theorem isStaged : let own := keyed passes.toPasses rule
    IsStagedWithLinks pp.relation own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) own.linking steadyErrorForKits fun t n => rootError t + steadyErrorForKits t n :=
  (Proof.steadies passes rule).staged (Proof.secure passes rule)
/-- **Step 7 alone in stages, under any seals that pass.** The judge is that of underSeals_eq_program. -/
theorem stagedUnderAnySeals : let own := keyed passes.toPasses rule
    SoundInStages pp.relation own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) (fun _ => underSeals passes) (fun x => (x.2.1, x.2.2.2.2.1)) fun t n => rootError t + steadyErrorForKits t n :=
  (Proof.steadies passes rule).soundAlone (soundUnderAnySeals passes rule)
end KL.Keyed.UnderRoot.Pinned

/-! ## With first programs in order -/

namespace KL.Keyed.InOrder
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.UnderRoot.Pinned (rootError underSeals)
open Keyed.Once (steadyErrorForKits)
open Keyed.Once.Proof.Staged (index_inOrder)
variable [Lifetime] {copies : ℕ} {order : Kits.Order}
namespace Own
variable {kept : Kits.Bit} (provider : Provider copies order kept)
/-- **In stages.** -/
theorem isStaged {pp : SeveralKits.PublicParameters} (passes : Kits.Passes copies order pp) : let own := keyed provider passes.once.toPasses
    IsStagedWithLinks (pp.relation.showing (kept pp)) own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) own.linking steadyErrorForKits fun t n => indexedError t + steadyErrorForKits t n :=
  (Keyed.Own.Proof.steadyAt passes.once (X := keyed provider passes.once.toPasses) ⟨id, id⟩ (index_inOrder _ _ Keyed.Kits.Outers.Own.Proof.index_eq) (fun _ _ => rfl) fun _ _ => rfl).staged (Proof.secure provider passes)
end Own
/-- **In stages, with links by kit.** -/
theorem OwnByKit.isStaged {order : OwnCounts.Order} {kept : OwnCounts.Bit} (provider : OwnByKit.Provider copies order kept) {pp : Keyed.OwnCounts.PublicParameters} (passes : OwnCounts.Passes copies order pp) :
    let own := OwnByKit.keyed provider passes.once; let R := pp.relation.showing (kept pp); let ε t n := indexedError t + steadyErrorForKits t n
    IsStaged R own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged R.withLinks (own.linking.extractor pp.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  Once.Proof.Staged.stagedByKey (J := passes.once.beside) passes.once.common passes.once.few.1 (X := OwnByKit.keyed provider passes.once) ⟨id, id⟩
    (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ (Keyed.Own.ByKit.Proof.short passes.once _)) (fun _ _ => rfl) (fun _ _ => rfl) (OwnByKit.Proof.secure provider passes)
namespace Pinned
variable {kept : UnderRoot.Bit} (provider : Provider copies order kept)
variable {pp : Keyed.UnderRoot.PublicParameters} (passes : UnderRoot.Passes copies order pp)
theorem Proof.steadies : Once.Proof.Staged.Steadies (X := keyed provider passes.once.toPasses) (D := List Commitment) ⟨id, id⟩ steadyErrorForKits :=
  Keyed.UnderRoot.Pinned.Proof.steadyAt passes.once _ (index_inOrder _ _ Keyed.Kits.Root.Pinned.index_eq) (fun _ _ => rfl) fun _ _ => rfl
/-- **In stages.** -/
theorem isStaged : let own := keyed provider passes.once.toPasses
    IsStagedWithLinks (pp.relation.showing (kept pp)) own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) own.linking steadyErrorForKits fun t n => rootError t + steadyErrorForKits t n :=
  (Proof.steadies provider passes).staged (Proof.secure provider passes)
/-- **Step 7 alone in stages, under any seals that pass**, at the key that the bit names; the claim is that of the key asked. -/
theorem stagedUnderAnySeals : let own := keyed provider passes.once.toPasses
    SoundInStages (pp.relation.showing (kept pp)) own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment))
      (fun _ root masters (x : Bool × _ × pp.kits.Key × _) => underSeals passes.once root masters (x.2.1, ranAt order.key x.2.2.1 x.1, x.2.2.2)) (fun x => (x.2.2.1, x.2.2.2.2.2.1)) fun t n => rootError t + steadyErrorForKits t n :=
  (Proof.steadies provider passes).soundAlone (soundUnderAnySeals provider passes)
end Pinned
end KL.Keyed.InOrder
