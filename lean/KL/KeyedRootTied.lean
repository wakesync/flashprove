-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootTied.lean: the games of KL/KeyedRootGame for kept kits and kept twins, after the honest indexer. After KL/KeyedKitsSealedSound. -/
import KL.KeyedRootGame
import KL.KeyedRootTwins
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths KL.Final KL.Klv KL.Bond
open scoped ENNReal Classical
open Proof Proof.OneGame Proof.Sound
namespace Rooted.Proof
theorem at_length {α β : Type} {h : Hash} {f : α → Check β} : ∀ {l : List α} {r}, Check.at h (l.mapM f) = some r → r.length = l.length
  | [], _, e => by cases e; rfl
  | x :: l, _, e => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_, -, _, k, rfl⟩ := e; exact congrArg (· + 1) (at_length k)
section
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {under : Sets.UnderRoot sets}
theorem equal {kit root own log p o v} : let M := Sets.UnderRoot.Proof.member under kit
    ∀ w ∈ M.model.extractor M.extract own log, ∀ s ∈ M.guard.extractor M.extract' root log, M.IsRight w s p o v →
      ∃ w ∈ rowsOf (under.setup kit).schedules.model own log, ∃ r ∈ rowsOfRoot (under.root kit) root log, Equal (under.root kit).pairs w r := fun w a s b right => by
  have rows := reads (under.papers kit) ((under.root kit).meaning (under.setup kit).schedules false) (under.setup kit).kernel.bareKinds id
  obtain ⟨x, mx, ex⟩ := rows.1 _ log w a; obtain ⟨y, my, ey⟩ := rows.2 _ log s b
  exact ⟨x, mx, y, my, (congrArg₂ (Equal (under.root kit).pairs) (ex.trans (rows_clip mx)) (((congrArg _ ey).trans (clip_clip _ _)).trans (rows_clip my))).mp right⟩
end
/-- All but collisions. -/
def rest (q : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + 47 / 2 ^ 125 + 1 / 2 ^ 250 + setupError
theorem twice {a b q : ℕ} (le : max 5 a + max 5 b ≤ 42) : rest q + collisionErrorAt a (q + 2 ^ 55) + (rest q + collisionErrorAt b (q + 2 ^ 55)) ≤ 2 * indexedError q := by
  rw [indexedError, rest]
  generalize q + 2 ^ 55 = m
  have : collisionErrorAt a m + collisionErrorAt b m ≤ 2 * (2 * collisionError m) := by
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, collisionErrorAt, ← ENNReal.add_div, ← add_mul, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 a + 11 + (max 5 b + 11) ≤ 2 * 2 * 16 by omega)
  refine le_of_eq_of_le (b := 2 * (q / 2 ^ 128 + 47 / 2 ^ 125 + 1 / 2 ^ 250 + setupError) + (collisionErrorAt a m + collisionErrorAt b m)) (by ring) ((add_le_add le_rfl this).trans_eq (by ring))
end Rooted.Proof
namespace Beside
variable {J : Final.Beside} {Key : Type} [Lifetime] (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormed J.sets) (room : Key → Σ kit, (J.sets kit).Room)
include rooms formed
omit rooms formed [Lifetime] in
/-- **The root** opens to the rows under it, short of a collision. -/
theorem rootGame {setup : Setup} {root : Bond.Root} (taken : TakesRoot setup root) {P} {pre : DeterministicOracleAlgorithm P} {w} (first : FewAlg pre w Any) :
    GameOn pre (fun (_ : Commitment) (x : RootRows root × RootCoins setup root) => commitRoot setup root x.1 x.2) (fun c log x digest => digest = c ∧ rootExtractor root c log ≠ some x.1)
      fun q => collisionErrorAt 10 (w + q + 2 ^ 48) + 1 / 2 ^ 250 := by
  let S := rootKernel setup root; obtain ⟨k, calls, -⟩ := Bond.Root.vouched (Final.Proof.owed setup) taken; have yes : S.passes := k.passes
  have g := openGame (fun c : Commitment => [c]) (t := 0) (fun _ => by simp) first (fun _ : Unit => (rootParts setup root).safeguard.get rfl) (fun _ => S.index.pieces) (fun _ => S.indexScheme.extract)
    (fun _ => Final.Proof.opened (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial) (fun _ => rfl) (fun c _ => c) (fun c _ => .head _) (Q := 2 ^ 48) fun _ _ _ => ?_
  · refine (GameOn.ruled g).worse (fun x => ⟨(), ⟨x.1.1, x.1.2, trivial⟩, x.2⟩) fun h c log x => And.imp_right (mt fun m => ?_)
    obtain ⟨_, a, e⟩ := (reads (root.on setup.schedules false) (root.meaning setup.schedules false) S.bareKinds id).2 c log _ m
    exact rootExtractor_iff.2 (a.trans (congrArg some (e.trans (rows_clip a)).symm))
  have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := calls
  exact few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..) (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ _ by omega)
end Beside
end KL.Keyed
