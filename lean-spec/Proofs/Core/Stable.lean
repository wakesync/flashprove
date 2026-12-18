-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Extract

/-! The extractors for specs find the same at all times after a digest was queried. -/

noncomputable section
open scoped ENNReal Classical
set_option maxRecDepth 20000
namespace Proofs.Core
open Statements Proofs.Games Proofs.Picked HashCore HashCore.Game FlashProve.Compiler KL.Bridge.Tie

section
variable {L H : Game.Log} {Q' Q : VerifiableInference.QueryLog} {C : VerifiableInference.Commitment}

theorem spells_iff (good : Good (KL.AnyFiles.places spelled) L) (e : preimage Q = preAt L) {u x} : Spells Q u x ↔ Names L x u := by
  refine ⟨fun ⟨b, ⟨l, s⟩, k⟩ => ?_, fun ⟨d, m, s⟩ => ⟨_, ⟨d.length_bytes, s⟩, by rw [e, number_bytes, good.pre m]⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d : Dig, d.bytes = b := ⟨_, bytes_ofBytes l⟩
  rw [e, number_bytes] at k
  exact ⟨d, pre_some k, s⟩

variable (good : Good (KL.AnyFiles.places spelled) H) (s : L <:+ H) (e' : preimage Q' = preAt L) (e : preimage Q = preAt H) (told : digOfDigest C ∈ seen (KL.AnyFiles.places spelled) L)
include good s e' e told

theorem tied_stable {T laid text g model S F} {part : Committed ℕ S} (extract : Oracle → Option F) (ok : part.anchor.2.Regular) (frame : part.frame = (halfAt T g).frame ∧ part.publicFiles = []) :
    (if Under T laid text g C Q' model then part.extractor extract C Q' else none) = if Under T laid text g C Q model then part.extractor extract C Q else none := by
  have top : preimage Q' (Nat.ofBits C) = preimage Q (Nat.ofBits C) := by rw [e, e', ofBits_digest, preAt_toNat, preAt_toNat, good.pre_stable s told]
  by_cases framed : ∃ root : FlashProve.Compiler.Bytes, root.length = 32 ∧ preimage Q (Nat.ofBits C) = some (FlashProve.Compiler.tagged 7 ((halfAt T g).frame ++ root)); swap
  · rw [if_neg fun k => framed (top ▸ k.1.1), if_neg fun k => framed k.1.1]
  obtain ⟨root, l, k⟩ := framed
  have m : (_, digOfDigest C) ∈ L := pre_some (by rw [← preAt_toNat, ← ofBits_digest, ← e', top, k])
  have one {u x} (q : Names H x u → unhex u ∈ spelled (FlashProve.Compiler.tagged 7 ((halfAt T g).frame ++ root))) : Spells Q' u x ↔ Spells Q u x :=
    (spells_iff (good.mono s) e').trans (.trans ⟨fun ⟨d, a, b⟩ => ⟨d, s.subset a, b⟩, fun a => a.early good s m (q a)⟩ (spells_iff good e).symm)
  refine if_congr (and_congr (and_congr (by rw [top]) (one fun _ => by simp [spelled, marks, unH_tagged, l]))
    (and_congr (forall_congr' fun _ => and_congr_right' (forall₂_congr fun _ _ => one fun _ => by simp [spelled, unH_tagged, l])) (forall₂_congr fun _ _ => one ?_))) ?_ rfl
  · intro a; simp [spelled, unH_tagged, l]
  have place := seen_place m (extra_mem (X := KL.AnyFiles.places spelled) (KL.AnyFiles.last_mem (n := part.frame.length + 32 * part.publicFiles.length) (o := 32) (by decide) (by simp [unH_tagged, frame, l])))
  have same := openAt_stable (part := part) good s place ok
  rw [Committed.extractor, Committed.extractor, top, k, e, e', Option.bind_some, Option.bind_some]
  simp only [digestAt_eq, preAt_toNat]
  exact congrArg extract same.symm

theorem picked_stable (x : KL.Final.Picked) : rows x C Q' = rows x C Q ∧ x.safeguard C Q' = x.safeguard C Q :=
  ⟨congrArg (Option.map _) (tied_stable good s e' e told (g := false) _ (by exact trivial) ⟨rfl, rfl⟩),
    tied_stable good s e' e told (g := true) (part := safeguardPart x) x.files.kernel.indexScheme.extract (by exact trivial) ⟨rfl, rfl⟩⟩
end

theorem stable_picked : IsStable (fun C Q => ((rows · C Q), fun x : KL.Final.Picked => x.safeguard C Q)) bindingErrorForAnyProtocol := by
  intro n a few
  rw [← prob_toSrc, RandomizedAlgorithm.toSrc_withTrace]
  refine (KL.Keyed.Staged.Proof.marked_le (X := KL.AnyFiles.places spelled) (k := 52) (N := n) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (spelled_few x)))
    (fun h r ys e => by simpa using ((reach_log e).1.bound ((RandomizedAlgorithm.queryBound_toSrc ..).2 few)).2) fun h r ys e won good _ => ?_).trans ?_
  · obtain ⟨C, Q', ⟨rest, cut⟩, told, no⟩ := won
    have all := (reach_log e).2
    rw [List.map_nil, List.append_nil] at all
    have e : mkLog r.2.reverse = logOf h ys := congrArg mkLog all.symm
    rw [← cut, List.reverse_append] at all
    obtain ⟨t, zs, rfl, -, early⟩ := List.map_eq_append_iff.1 all
    have m : List.ofFn C ∈ zs := by
      obtain ⟨x, m, q⟩ := List.mem_map.1 told
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (early ▸ List.mem_reverse.2 m)
      exact q ▸ mz
    have e' : mkLog Q'.reverse = logOf h zs := congrArg mkLog early.symm
    have same := picked_stable good (suffix_logOf (List.suffix_append ..)) (e' ▸ preimage_eq_all Q') (e ▸ preimage_eq_all r.2) (Steps.announced m)
    exact no (Prod.ext (funext fun x => (same x).1) (funext fun x => (same x).2))
  · refine le_add_right (ENNReal.div_le_div_right ?_ _)
    generalize 2 ^ 49 = b
    have : (52 + 12) * (n * (n + 1) / 2) ≤ 32 * (n + b + 1) * (n + b + 2) := by have := Nat.div_mul_le_self (n * (n + 1)) 2; nlinarith [Nat.zero_le b, Nat.zero_le (n * b), Nat.zero_le (b * b)]
    exact_mod_cast this

theorem stable : IsStable (fun C Q => (modelExtractor C Q, safeguardExtractor C Q)) bindingErrorForAnyProtocol := by
  refine fun n a few => le_trans (MeasureTheory.lintegral_mono fun h => MeasureTheory.measure_mono ?_) (stable_picked n a few)
  rintro ⟨_, Q⟩ ⟨C, Q', cut, told, no⟩
  refine ⟨C, Q', cut, told, fun same => no ?_⟩
  obtain ⟨u, v⟩ := Prod.mk.inj same
  refine Prod.ext (congrArg chosen (funext fun _ => ?_)) (congrArg chosen (funext fun _ => ?_))
  · simp only [GivesModel, congrFun u]
  · simp only [GivesSafeguard, congrFun v]

end Proofs.Core
