-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Calls
import Proofs.Extra.SpecDigest

/-! The calls on cache files, from a file that holds the programs of a closed protocol. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open KL.Hash (blake)

/-- The calls of klv, with the first file and the call without files from the programs as a term. -/
def caching (K : ℕ → Kept) (key : ℕ → ByteArray) (first : ℕ → Option ByteArray) (build : ℕ) (slots : List SlotRequest) : CachingProgram Unit := let b := List.toByteArray
  { cachingVerifierWithSlots build slots with
    cacheDescription _ i _ _ := (first i).map (·.toList)
    cacheKeys _ i a := (sealingAll (toString build) (blake false (b a)) (b a) (key i)).map (·.toList)
    onDescription log _ i B :=
      let said := verifyClosed (K i) (key i) log B.commitment B.proof.safeguardCommitment B.proof.shared (B.batchLayout.map b) B.proof.links
        (B.records.map (asked B.sent)) (slots.map fun x => ⟨x.slot, x.bits, b x.opening⟩)
      said.1 ++ said.2 }

abbrev member (all : ℕ → Closed) (k : ℕ) : (@flashProveTranslator (intake all)).family.Separated := ⟨checked all k, ownLabels (all k).V⟩
theorem member_keyed (all k) : (member all k).published.keyed = (all k).separated := congrArg₂ KeyedIOP.under (keyed all k) (published all k)

attribute [local irreducible] noteOf blake readKept fits KL.Entry.checked label sealingAll verifyClosed verifyKept verifyHeld opening held holding join split holdSide leanVerifier committingBase Kept.commit in
/-- **All calls on caches are the verifier.** -/
theorem cachedCalls {all : ℕ → Closed} {k} {i : Fin ((all k).V.last + 1)} {K key first} (runs : (all k).Runs i (K i)) (keys : key i = (all k).indexCommitments i)
    (filed : ∀ a ∈ first i, readKept a = some (K i) ∧ KL.Entry.checked (noteOf a) = label ((all k).statement i)) (build slots o) (B : ClientBatch) :
    (caching K key first build slots).Gives () (member all k) i o B
      (B.decisions (member all k) i ++ ((all k).separated.answerWithSlots i B.batchLayout B.commitment B.proof [] slots).2) := by
  unfold CachingProgram.Gives ClientBatch.decisions; rw [member_keyed]; intro Right
  let c := all k; let raw := c.files.raw i
  obtain ⟨f, none', f', each⟩ := lean_each (C := B.commitment) (layout := B.batchLayout) (π := B.proof) c.V i raw
  have at' a b := (checksSlots runs false B.batchLayout B.commitment B.proof a b).symm.trans ((runs.lean ..).trans (each ..))
  let a := B.records.map (asked B.sent); let b : List Veiled := slots.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩
  have one : (B.records.map fun r => (B.request r).any fun x => c.separated.answer i B.batchLayout B.commitment B.proof [x] = [true]) = a.map f := by
    refine .trans (List.map_congr_left fun r _ => ?_) List.map_map.symm
    have k := asked_eq B r
    rcases e : B.request r with _ | ⟨x, client, opening⟩ <;> rw [e] at k
    · exact (none' _ k).symm
    rw [Option.any_some, Function.comp, k.2, Bool.eq_iff_iff, decide_eq_true_iff]
    exact .trans (iff_of_eq (congrArg (· = _) (congrArg Prod.fst (at' [(x, client, opening)] [])))) List.singleton_inj
  have right {y y' : Prop} {_ : Decidable y} (e : y ↔ y') {g : List Asked → List Veiled → Verdicts}
      (k : g = if y then fun a b => leanVerifier c.V i raw ⟨"", B.commitment, B.batchLayout, B.proof, a, b⟩ else noToAll) : Right y' ((g a b).1 ++ (g a b).2) := by
    unfold Right; rw [one, at']
    subst k; split <;> rename_i y <;> rw [e] at y
    · simp only [each, y, true_and, Bool.decide_eq_true, List.map_id']; rfl
    · simp only [noToAll, y, false_and, decide_false, List.map_append, List.map_map, b]; rfl
  refine ⟨?_, fun _ _ file x stored y => ?_⟩
  · simp only [caching, keys]
    exact (right (y := True) (y' := True) .rfl ((funext₂ (runs.lean o.logging _ _ _)).trans (if_pos (h := instDecidableTrue) trivial).symm)).trans (by simp only [true_and, Bool.decide_eq_true, List.map_id'])
  intro Apart ReadsBack
  obtain ⟨r, told⟩ := filed _ (out_mem x)
  have seals : sealingAll .. = _ := out_mem y
  rw [keys] at seals
  have holds : Holds c.V i file.toByteArray := let ⟨R, u, e⟩ := runs.kept; ⟨R, u, e ▸ r⟩
  obtain ⟨-, -, -, -, -, -, -, note, -, here⟩ := sealingAll_some seals
  have fit : fits o.printedSpec (toString build) (noteOf stored.toByteArray) ↔ o.Matches (member all k) i := by
    have d : (member all k).published.separators.specDigest i = fingerprint (c.statement i).toUTF8.toList := by
      rw [Surface.fingerprint_eq, ← (c.ties i).framed.1]; exact @Extra.SpecDigest.states (intake all) _ _ (is all k) i
    unfold fits at here ⊢; unfold CallOptions.Matches
    rw [note, told, decide_eq_true_iff, and_iff_right (of_decide_eq_true here).1, d]
    cases o.printedSpec; · simp
    simp only [Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, or_false, Surface.label_iff]; exact eq_comm
  obtain ⟨k₁, k₂, ⟨k₃, k₄⟩, k₅⟩ := calls (build := build) (slots := slots) (o := o) (layout := B.batchLayout) (C := B.commitment) (π := B.proof) c.V i (raw := raw) (c.kind i) holds seals here
  refine ⟨fun file apart => (right (by rw [fit, and_true]) (k₁ file apart)), fun D D' batch client second m file apart => (right (by rw [fit]) (k₂ D D' batch client second m file apart)), fun _ _ _ _ => rfl,
    ⟨fun x m => ⟨fun file apart => (right (by simp) ((k₃ x m).1 file apart)), fun D π' second y file apart => (right (by simp) ((k₃ x m).2 D π' second y file apart))⟩,
      fun x m file apart => (right (by simp) (k₄ x m file apart))⟩, fun g D string file file' yes => ?_⟩
  obtain ⟨_, yes⟩ := commit_back (build := build) (slots := slots) yes
  obtain ⟨w, z⟩ := k₅ g D string _ yes
  refine ⟨fit.1 w, c.at_own (φ := fun P _ b => ∀ p, P.indexOf p = i → let passes {Secret} (E : Encoding Secret) := (E.passes g P.drawString D (b p g, string)).evaluate blake2bHash
    if g then passes P.safeguard else passes P.weights) fun p e => ?_⟩
  obtain rfl : p.1 = i := Fin.ext e
  exact commit_passes c.V p holds seals z

end Proofs.Closed
