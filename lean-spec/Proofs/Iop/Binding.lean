-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Games.Soundness
import Proofs.Iop.Files

/-! Binding of the page's commitments, whose padding may depend on the random string. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Iop
open Statements
open HashCore.F128 (p128)
open FlashProve.Iop (Scheme SchemeLayout)
open FlashProve.Compiler (endRule collisionError)

theorem binds_of_encodes {F : CommitmentFormat} {g} {Secret} {s : Scheme ℕ Secret} {layout pieces ε}
    (m : F.encoding.Shaped g (s.dress layout).salted) (equiv : F.Secret ≃ Secret) (f : Padding → List Bytes → s.Randomness)
    (e : ∀ string w padding salts, F.encoding.Encodes (s.dress layout).salted string w (padding, salts) (equiv w) (f padding string, salts))
    {E} (binds : VerifiableInference.Binds (fun w r => (((later s).dress layout).salted.commit pieces w r).underRule endRule) E ε) :
    BindsWith (commitOf F g pieces) (fun c log => (E c log).map equiv.symm) ε := by
  refine Games.bindsWith_iff_rare.2 (((Games.src_binds_iff_rare ⟨(f 0, fun _ => [])⟩).1 binds).mono (fun o => (equiv o.1, f o.2.1, o.2.2)) ?_)
  rintro h c log ⟨w, padding, salts⟩ ⟨a, b⟩
  refine ⟨Eq.trans ?_ ((commitOf_eq m (e ..)).symm.trans a), fun k => b (by simp [k])⟩
  exact (Src.evaluate_endRuled ..).trans ((later_commit ..).trans (Src.evaluate_endRuled ..).symm)

theorem system_binds {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c frame}
    (e : F = Before.formatOf S 0 c (fun _ => S.onceData) frame) (equiv : F.Secret ≃ S.Weights) (val : ∀ w, arrayOf w.1 = (equiv w).1)
    {pieces : List Bytes} {calls} (few : 41 * S.code.n + 46 + pieces.length ≤ calls) :
    BindsWith (commitOf F false pieces) (fun c log => ((S.scheme.dress S.schemeLayout).salted.extractor S.scheme.extract c log).map equiv.symm)
      fun q => collisionError (q + calls) + 1 / 2 ^ 250 :=
  binds_of_encodes (system_shaped e) equiv (fun padding string => tailsOf (padding string))
    (fun _ w _ => system_encodes yes pt e _ _ (val w) fun _ _ _ _ => rfl) (later_binds (S.decodes yes) rfl rfl (S.sizes yes).1 few)

theorem safeguard_binds {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c frame}
    (e : F = Before.formatOf S.safe S.index.spare c (S.feed · S.guardData) frame) (equiv : F.Secret ≃ S.Bare) (val : ∀ g, arrayOf g.1 = (equiv g).1)
    {pieces : List Bytes} {calls} (few : 41 * S.guard.code.n + 46 + pieces.length ≤ calls) :
    BindsWith (commitOf F true pieces) (fun c log => ((S.indexScheme.dress S.guardLayout).salted.extractor S.indexScheme.extract c log).map equiv.symm)
      fun q => collisionError (q + calls) + 1 / 2 ^ 250 :=
  binds_of_encodes (safeguard_shaped yes e) equiv (fun padding string => (tailsOf (padding string), fun s => spareOf S.guard.tail (padding s)))
    (fun _ w _ => safeguard_encodes yes pt e _ _ (val w) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl)
    (later_binds (KL.Guarded.index_decodes yes) rfl rfl (S.safe.sizes (KL.Guarded.sides yes).2).1 few)

theorem commit_calls (S : KL.Guarded p128) :
    41 * S.code.n + 46 + S.index.pieces.length ≤ S.calls ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.calls := by
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _
  have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _
  have n := S.index.length_pieces
  have : S.calls = S.queries + S.guard.queries + 2 * S.index.counts.sum := rfl
  omega

end Proofs.Iop

namespace Statements.ParsedVerifierDescription
open Proofs.Iop
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

/-- The page's commitments bind, though their padding may depend on the string. -/
theorem commitsBind [files.Wide] : BindsWith files.iop.commit files.extractor fixedBindingError ∧
    BindsWith files.iop.commitSafeguard files.safeguardExtractor fixedBindingError := by
  let S := (files.rooms.setup 0).kernel
  have calls : S.calls ≤ 2 ^ 48 := (KL.Final.Proof.checked (files.rooms.setup 0).accepted).2.1
  have wide (q) : FlashProve.Compiler.collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ fixedBindingError q :=
    add_le_add (Proofs.Games.collision_mono (by omega)) le_rfl
  have a := system_binds (S := files.ownSystem) (KL.Guarded.sides (files.kernel_passes 0)).1 rfl (files.weights_eq 0) files.arraysEquiv (fun _ => rfl) (commit_calls S).1
  have b := safeguard_binds (files.kernel_passes 0) rfl (files.safeguard_eq 0) files.safeguardEquiv (fun _ => rfl) (commit_calls S).2
  exact ⟨Proofs.Games.bindsWith_iff_rare.2 ((Proofs.Games.bindsWith_iff_rare.1 a).weaken wide),
    Proofs.Games.bindsWith_iff_rare.2 ((Proofs.Games.bindsWith_iff_rare.1 b).weaken wide)⟩

end Statements.ParsedVerifierDescription
