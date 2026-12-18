-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.KeyedGStagedSteady
import Proofs.Goals.Stable
import Proofs.Steps.Sound

/-! The extractor finds the same at all times after a digest was queried. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open Statements Proofs.Games HashCore HashCore.Game FlashProve.Compiler

theorem bits_le : ∀ k n : ℕ, bitsOfBytes (le k n) = (List.range (8 * k)).map n.testBit
  | 0, _ => rfl
  | k + 1, n => by
    have := bits_le k n
    rw [bitsOfBytes, le] at this
    rw [le, bitsOfBytes, List.range_succ (n := k), List.map_append, List.flatMap_append, this, mul_add, List.range_add (n := 8 * k), List.map_append, List.map_map, List.map_singleton, List.flatMap_singleton]
    refine congrArg _ (List.map_congr_left fun i m => ?_)
    have : i < 8 := List.mem_range.1 m
    simp [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, this, -Nat.reducePow]

theorem announced {X h} {zs : Qs} {C : Statements.Commitment} (m : List.ofFn C ∈ zs) : digOfDigest C ∈ seen X (logOf h zs) := by
  have e : bitsOfBytes (digOfDigest C).bytes = List.ofFn C := by
    rw [Dig.bytes, bits_le]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i a b => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrFun (digestOfDig_digOfDigest C) ⟨i, _⟩
  obtain ⟨d, k⟩ : ∃ d, ((digOfDigest C).bytes, d) ∈ logOf h zs := asked_logOf.2 (e ▸ m)
  refine seen_place k ?_
  have := digAt_mem (X := X) (digOfDigest C).bytes (i := 0) (by omega)
  rwa [Game.digAt, mul_zero, List.drop_zero, List.take_of_length_le (by simp), Dig.ofBytes_bytes] at this

theorem found_stable {X h} {zs ys : Qs} {Q' Q : Statements.Trace} (good : Good X (logOf h ys)) (s : zs <:+ ys) (e' : mkLog Q'.reverse = logOf h zs) (e : mkLog Q.reverse = logOf h ys)
    {C : Statements.Commitment} (m : List.ofFn C ∈ zs) {frame rows code} (place : ∀ y, Game.digAt y frame.length ∈ X y) : found frame rows code C Q' = found frame rows code C Q := by
  have s' := suffix_logOf (h := h) s
  simp only [found, preimage_eq_all, e, e', ofBits_digest, digestAt_eq, preAt_toNat, good.pre_stable s' (announced m)]
  refine Option.bind_congr fun y k => ?_
  rw [good.pre_stable s' (seen_place (pre_some k) (extra_mem (place y)))]
  exact congrArg (fun o => some (valueOf rows code (sampled _ o))) (oracleAt_stable good s' (anchorRoot_seen _) (by exact trivial)).symm

theorem stable (F F' : CommitmentFormat) : IsStable (fun C Q => (extractor F C Q, extractor F' C Q)) fixedBindingError := by
  intro n a few
  rw [← prob_toSrc, RandomizedAlgorithm.toSrc_withTrace]
  refine (KL.Keyed.Staged.Proof.marked_le (X := fun y => [Game.digAt y F.label.length, Game.digAt y F'.label.length]) (k := 2) (N := n) (fun _ => le_rfl)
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
    have same {frame rows code} := @found_stable _ h zs _ Q' r.2 good (List.suffix_append ..) (congrArg mkLog early.symm) e C m frame rows code
    exact no (Prod.ext (congrArg (fun x => F.secretIn (Option.map _ x)) (same fun _ => .head _)) (congrArg (fun x => F'.secretIn (Option.map _ x)) (same fun _ => .tail _ (.head _))))
  · rw [bindingError_eq]
    refine le_add_right (le_trans ?_ (collision_mono le_self_add))
    refine ENNReal.div_le_div_right ?_ _
    have : (2 + 12) * (n * (n + 1) / 2) ≤ 8 * (n + 1) * (n + 2) := by have := Nat.div_mul_le_self (n * (n + 1)) 2; nlinarith
    exact_mod_cast this

theorem stable_secrets (F F' : CommitmentFormat) : IsStable (fun C Q => (FormatExtractor.secret extractor F C Q, FormatExtractor.secret extractor F' C Q)) fixedBindingError := by
  simpa only [secretIn_loose] using stable F F'

theorem logged_bind {α β} (h : Hash) (f : α → RandomizedAlgorithm β) (a : RandomizedAlgorithm α) :
    (a >>= f).withTrace.run h = (a.withTrace.run h).bind fun x => ((f x.1).withTrace.run h).map fun y => (y.1, x.2 ++ y.2) := by
  have b {α β} (a : RandomizedAlgorithm α) (r : α → RandomizedAlgorithm β) : (a.bind r).run h = _ := RandomizedAlgorithm.run_bind h a r
  induction a with
  | done x => refine .symm (.trans (PMF.pure_bind (x, []) _) ?_); exact PMF.map_id _
  | query i k ih =>
    show ((k (h i) >>= f).withTrace.bind _).run h = (((k (h i)).withTrace.bind _).run h).bind _
    rw [b, b, ih, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun x => (PMF.bind_map ..).trans (.symm (.trans (PMF.pure_bind (x.1, (i, h i) :: x.2) _) ?_))); rfl
  | sample n k ih =>
    show PMF.bind _ (fun d => (k d >>= f).withTrace.run h) = (PMF.bind _ fun d => (k d).withTrace.run h).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext ih)
end Proofs.Steps
open Statements Proofs.Steps Proofs.Games

