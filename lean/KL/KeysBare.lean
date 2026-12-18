-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysBare.lean: a release without public files hashes no file. After KL/StarOnly. -/
import KL.StarOnly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Star HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
variable {α β Name Secret W S V Report : Type} {h : Hash} {ok : BitString → Prop}
/-- The property holds at inputs of even length, of trees, files and searches, and within transcripts at states that are answers. -/
structure Bare (h : Hash) (ok : BitString → Prop) : Prop where
  even : ∀ b : Bytes, Even b.length → ok (bitsOfBytes b)
  use : ∀ u ∈ [1, 7, 16, 18, 21, 22, 44], ∀ x, ok (bitsOfBytes (tagged u x))
  inner : ∀ y, ∀ label ∈ innerLabels, ∀ data, ok (chainInput (digestBytes (h y)) label data)
  cell : ∀ y, ∀ u ∈ [3, 8, 12], ∀ x, ok (bitsOfBytes (tagged u (digestBytes (h y) ++ x)))
namespace Bare
variable (lets : Bare h ok)
include lets
theorem tagged (u : ℕ) (x : Bytes) (m : u ∈ [1, 7, 16, 18, 21, 22, 44] := by decide) : Only h ok (hash (tagged u x)) := only_hash (lets.use u m x)
theorem leaf (rule : LeafRule) (place : ℕ) (salt content : Bytes) (even : rule = .whole → Even content.length) : Only h ok (rule.hash place salt content) := by
  cases rule with
  | salted tree padded => exact lets.tagged 1 _
  | whole => exact only_hash (lets.even _ (even rfl))
  | parts count =>
    refine (only_mapM fun i _ => only_hash ?_).bind (only_hash ?_) <;> split
    exacts [lets.even _ (by rw [‹List.length _ = _›]; decide), lets.use 16 (by decide) _, lets.even _ (Ride.even_flatten (by simp)), lets.use 18 (by decide) _]
theorem levelAbove : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelAbove l)
  | [], _ | [_], _ => only_pure _
  | a :: b :: l, all => (only_hash (lets.even _ (by rw [List.length_append, all a (by simp), all b (by simp)]; decide))).bind
    ((levelAbove l fun d m => all d (by simp [m])).bind (only_pure _))
theorem levelsAbove : ∀ (k : ℕ) (l : List Bytes), (∀ d ∈ l, d.length = 32) → Only h ok (levelsAbove k l)
  | 0, _, _ => only_pure _
  | k + 1, l, all => (lets.levelAbove l all).bind ((levelsAbove k _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
theorem fours : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelOfFours l)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => only_pure _
  | a :: b :: c :: d :: l, all => (only_hash (lets.even _ (by simp only [List.length_append, all a (by simp), all b (by simp), all c (by simp), all d (by simp)]; decide))).bind
    ((fours l fun d m => all d (by simp [m])).bind (only_pure _))
theorem build {shape : TreeShape} {leaves : Leaves} (even : shape.EvenAt leaves) : Only h ok (shape.build leaves) := by
  refine (only_mapM fun place m => lets.leaf _ _ _ _ fun e => even e place (List.mem_range.1 m)).bind ?_
  have long : ∀ d ∈ ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h, d.length = 32 := by simp [length_leafHash]
  dsimp only
  split
  · exact (lets.fours _ long).bind ((lets.levelsAbove _ _ (levelOfFours_facts h _).2.1).bind (only_pure _))
  · exact (lets.levelsAbove _ _ long).bind (only_pure _)
theorem flush {t : Transcript} (l : Answer h t.state) : Only h ok t.flush ∧ Answer h (t.flush.evaluate h).state := by
  unfold Transcript.flush
  split
  exacts [⟨only_pure _, l⟩, let ⟨_, e⟩ := l; chain' (e ▸ lets.inner _ _ (by decide) _)]
theorem absorb {t : Transcript} (l : Answer h t.state) (label data) (inner : label ∈ innerLabels := by decide) : Only h ok (t.absorb label data) ∧ Answer h ((t.absorb label data).evaluate h).state :=
  have ⟨a, _, e⟩ := lets.flush l
  have b := chain' (h := h) (e ▸ lets.inner _ label inner data)
  ⟨a.bind b.1, by rw [Transcript.absorb, evaluate_bind]; exact b.2⟩
theorem value {state : Bytes} (l : Answer h state) (cell : Cell) : Only h ok (cell.value state) := by
  obtain ⟨y, rfl⟩ := l
  cases cell
  exacts [only_hash (lets.cell y 3 (by decide) _), only_hash (lets.cell y 8 (by decide) _), only_hash (List.append_assoc .. ▸ lets.cell y 12 (by decide) _)]
theorem search (bits : ℕ) (state : Bytes) : ∀ tries first, Only h ok (search bits state tries first)
  | 0, _ => only_pure _
  | tries + 1, first => (lets.tagged 44 _).bind (by
    split
    exacts [only_pure _, search bits state tries _])
variable [DecidableEq Name]
theorem run (s : Strategy Name α) : s.EvenLeaves → ∀ (t : Transcript) trees file, Answer h t.state → Only h ok (s.run t trees file) := by
  induction s with
  | done => exact fun _ _ _ _ l => only_pure _
  | message _ _ ih => exact fun e _ _ _ l => ih e _ _ _ l
  | oracle _ _ _ _ ih => exact fun e t _ _ l => (lets.build e.1).bind ((lets.absorb l _ _).1.bind (ih e.2 _ _ _ (lets.absorb l _ _).2))
  | coins _ _ ih => exact fun e t _ _ l => (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (ih _ (e _) _ _ _ (lets.flush l).2))
  | draw _ _ ih => exact fun e t _ _ l => have a := lets.absorb (lets.flush l).2 "drawn" []
      (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (a.1.bind (ih _ (e _) _ _ _ a.2)))
  | answer _ _ marked _ ih =>
    intro e t _ _ l
    cases marked
    exacts [(lets.flush l).1.bind (ih e _ _ _ (lets.flush l).2), (lets.absorb l "open" []).1.bind (ih e _ _ _ (lets.absorb l "open" []).2)]
  | work _ _ ih => exact fun e t _ _ l => have a d := lets.absorb (lets.flush l).2 "c" d
      (lets.flush l).1.bind ((lets.search _ _ _ _).bind ((a _).1.bind (ih _ (e _) _ _ _ (a _).2)))
theorem write {attempts : Attempts Name α} (even : ∀ second, (attempts second).2.EvenLeaves) {label} {statement : Bytes → Bytes} (first : ∀ o, ok (chainInput zeros label (statement o))) (retry trees) :
    Only h ok (attempts.write retry label statement trees) := by
  have one (second : Bool) : Only h ok (chain zeros label (statement (attempts second).1) >>= fun t => (attempts second).2.run t trees [] >>= fun r => pure ((attempts second).1, r)) :=
    (chain' (first _)).1.bind ((lets.run _ (even _) _ _ _ (chain' (first _)).2).bind (only_pure _))
  refine (one false).bind ?_
  split
  exacts [one true, only_pure _]
theorem release {part : Committed Name Secret} (s) (prover : part.Prover) (plain : Plain part) (even : ∀ a b second, (prover.attempts s a b second).2.EvenLeaves)
    (first : ∀ s l d, ok (chainInput s l d)) : Only h ok (part.release s prover) := by
  have point {s l d} := chain' (h := h) (first s l d)
  have files : Only h ok part.fileHashes := by rw [Committed.fileHashes, plain.2.2.1]; exact only_pure _
  have told {root} : Only h ok (part.commitment root) := files.bind fun _ m => List.mem_singleton.1 m ▸ lets.use 7 (by decide) _
  exact (lets.build (even_salted plain.1 _)).bind ((only_mapM fun _ _ => lets.build (even_salted plain.2.1 _)).bind ((only_mapM fun _ _ => lets.tagged 21 _).bind
    ((lets.levelsAbove _ _ (by simp)).bind ((point.1.bind (lets.value point.2 _)).bind ((lets.build (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _)).bind
    (told.bind (files.bind ((lets.write (even _ _) (fun _ => first ..) _ _).bind (only_pure _)))))))))
end Bare
theorem bare : Bare h (¬HasUse [9] ·) ∧ ∀ s l d, ¬HasUse [9] (chainInput s l d) := by
  have use {u x} (lt : u < 128) (no : u ≠ 9) : ¬HasUse [9] (bitsOfBytes (tagged u x)) := fun ⟨v, m, _, e⟩ => no ((Hide.Twin2.tagged_use lt (by simp_all) (bitsOfBytes_injective e)).1.trans (List.mem_singleton.1 m))
  exact ⟨⟨fun b even ⟨_, _, _, e⟩ => Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m _ => use (by revert u; decide) (by revert u; decide),
    fun _ _ _ _ => use (u := 2) (by decide) (by decide), fun _ u m _ => use (by revert u; decide) (by revert u; decide)⟩, fun _ _ _ => use (u := 2) (by decide) (by decide)⟩
end FlashProve.Compiler.Keys
