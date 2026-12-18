-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedOurs.lean: our proof system is an oracle proof with an index, and the verifier under a key is the compiler's output. -/
import KL.IopIndexed
import KL.PathsHonest
noncomputable section
namespace KL.IndexedIop.Proof
open FlashProve FlashProve.Compiler
variable {Name α : Type}
def undress : Rounds Name α → Iop.Verifier Name α
  | .accept a => .accept a
  | .reject => .reject
  | .message n next => .message n fun m => undress (next m)
  | .oracle own shape next => .oracle own ⟨shape.1, shape.2⟩ (undress next)
  | .coins n next => .toss n fun c => undress (next c)
  | .draw cells next => .toss cells.length fun c => undress (next c)
  | .query names places _ next => .query names places fun found => undress (next found)
  | .work _ next => undress next
theorem undress_dress (layout : Iop.Layout) (v : Iop.Verifier Name α) : ∀ i j k, undress (v.dress layout i j k) = v := by
  induction v <;> intro i j k <;> simp only [Iop.Verifier.dress, undress, Iop.Size.tree, *]
  cases layout.cells j <;> split <;> simp only [Option.elim, undress, List.length_map, List.length_range, *]
theorem reads_of_calm [DecidableEq Name] {name : Name} {n} {layout : Iop.Layout} (v : Iop.Verifier Name α) : ∀ {i j k c}, Paths.Calm name n (v.dress layout i j k) c → ReadsAlone name n v c := by
  induction v with
  | accept | reject => exact fun _ => trivial
  | message _ _ ih => exact fun y m => ih m (y m)
  | oracle _ _ _ ih => exact fun y => ⟨y.1, ih y.2⟩
  | toss _ _ ih => intro i j k c y; simp only [Iop.Verifier.dress] at y; revert y; cases layout.cells j <;> split <;> exact fun y m => ih m (y m)
  | query _ _ _ ih => exact fun y => ⟨by have := y.1; split <;> simp_all, fun m => ih m (y.2 m)⟩
end KL.IndexedIop.Proof
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
variable {p : ℕ} [Big p] (S : Guarded p) (front : ℕ) (frame : Bytes)
/-- The keyed verifier from these leaves: the answers are read off their bytes, and the index's columns are queried. -/
def keyedFrom (answers : Bytes) (second : Bool) (start : Leaves (ZMod p)) : Iop.Verifier ℕ (System.Outcome p) := let rows := S.indexSizes.2.2
  (Public.keyed S.indexSizes.1 rows (fun x y => number ((answers.drop (16 * (x * rows + y))).take 16)) (S.steps second)).elim .reject fun steps => steps.verifier S.toGround (fun σ ρ => (second, σ, ρ)) start 0
/-- **The oracle proof with its index.** -/
def indexed : IndexedIop S.Mode S.model.Weights S.Bare ℕ := let T := S.tagged front; let rows := S.indexSizes.2.2
  { Name := ℕ, Outcome := System.Outcome p, stringLength := S.index.counts.sum, model := T.model.scheme, safeguard := T.indexScheme, slots _ := S.slots
    masks _ := 16 * volume S.maskShape, verdictMasks _ := 16 * volume S.maskShape
    online m string options data data' := (T.at string).proofBatch m (Iop.isSecond options) data.1 data'.1
    holds := T.client, verdict := T.read, name := indexWord, size _ := ⟨S.indexSizes.1, 16 * rows⟩
    word string mode := column rows (S.indexAt string mode [] indexWord)
    answers string mode sample := writeLeaf [1, rows - 1] (S.indexAt string mode sample indexAns)
    True string mode sample answers := answers.length = 32 * rows ∧ readLeaf [1, rows - 1] answers = S.indexAt string mode sample indexAns
    keyed m answers string options data data' := S.keyedFrom answers (Iop.isSecond options) ((T.at string).seenBoth m data.1 data'.1) }
def indexedLayout : (S.indexed front).Layout := ⟨(S.tagged front).spun, (.whole, false), fun _ => frame⟩
theorem roundsFrom_eq (sealed second start) : S.roundsFrom sealed second start = (S.keyedFrom (sealed.drop 64) second start).dress (S.batchLayout second) 0 0 0 := by
  have e : answersIn S.indexSizes.2.2 sealed = fun x y => (number (((sealed.drop 64).drop (16 * (x * S.indexSizes.2.2 + y))).take 16) : ℤ) := funext₂ fun _ _ => by rw [answersIn, List.drop_drop]
  rw [roundsFrom, keyedFrom, e]; cases Public.keyed .. <;> rfl
/-- **The direct family, its layout and the sealing are the compiler's.** -/
theorem indexed_eq (U : ServiceTypes) (proof : U.Package → ProofFiles) : (S.indexed front).direct = (S.tagged front).strings ∧ (S.indexedLayout front frame).modes U proof = S.taggedModes front U proof ∧ (S.indexedLayout front frame).sealing U proof = S.sealing front frame U proof := by
  refine ⟨rfl, rfl, ?_⟩
  have a : (S.indexedLayout front frame).key U proof = S.key front U proof := funext₂ fun m sealed => congrArg (Key.mk (P := (S.taggedModes front U proof).at m) _ _ _) (funext₂ fun _ _ => funext₂ fun _ _ => (S.roundsFrom_eq ..).symm)
  refine congrArg₂ (Sealing.mk (modes := S.taggedModes front U proof) · · (S.indexer frame)) a (funext₂ fun m sealed => ?_)
  unfold IndexedIop.Layout.take unseals
  by_cases long : 64 ≤ sealed.length
  · have e : (sealed.drop 64).length = 32 * S.indexSizes.2.2 ↔ sealed.length = 64 + 32 * S.indexSizes.2.2 := by rw [List.length_drop]; omega
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    congr 1; exact propext (and_congr_right' (and_congr_left' e))
  · simp only [_root_.guard, if_neg long]; rfl
variable {S} (F : S.Formed)
include F
theorem Formed.inlines : (S.indexed front).Inlines := by
  obtain ⟨-, -, -, pos⟩ := F.positive
  refine ⟨show given ≠ indexWord ∧ guardWord ≠ indexWord by decide, fun _ _ _ => column_length pos _ _, fun s m z => ⟨?_, ?_⟩, fun m a s o x y => ?_, fun m a s o x y t => ?_⟩
  · show (writeLeaf _ _).length = _; rw [writeLeaf_length]; simp [volume]; omega
  · show readLeaf _ (writeLeaf _ _) = _; rw [readLeaf_writeLeaf, (F.indexAt ..).2]; exact clip_clip ..
  · have k := (F.calm (List.replicate 64 0 ++ a) (Iop.isSecond o) (((S.tagged front).at s).seenBoth m x.1 y.1)).1
    rw [roundsFrom_eq, List.drop_left' List.length_replicate] at k; exact IndexedIop.Proof.reads_of_calm _ k
  · have k := F.inlined_plain (describe := (S.tagged front).describe) (points := fun tag : Tag => readLeaf [1] (tag.1.drop 32)) (sealed := List.replicate 64 0 ++ a) s m
      (by rw [List.drop_left' List.length_replicate]; exact t.2.trans (F.indexAt ..).2) (Iop.isSecond o) x.1 y.1
    dsimp only at k; rw [roundsFrom_eq, List.drop_left' List.length_replicate, inline_dress _ _ (fun _ => rfl) _ 0 0 0 0, ← (F.indexAt s m.1 []).1] at k
    exact (IndexedIop.Proof.undress_dress ..).symm.trans ((congrArg IndexedIop.Proof.undress k).trans (IndexedIop.Proof.undress_dress ..))
theorem Formed.oneIndex : (S.indexedLayout front frame).OneIndex := fun m m' _ => ⟨rfl, fun s => by
  have same : (S.at s).trueRows m = (S.at s).trueRows m' := F.rows_alike s ..
  refine ⟨?_, funext fun z => ?_⟩ <;> simp only [indexed, (F.indexAt _ _ _).1, (F.indexAt _ _ _).2, trueWord, trueAnswers] <;> erw [same]⟩
end KL.Guarded
