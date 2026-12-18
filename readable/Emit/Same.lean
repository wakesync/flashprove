-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Labels fix the programs in the files of emit. -/
import Direct.RoomLabels
import Emit.Emitted
namespace Readable
open KL KL.Klv KL.Entry Emit
/-- A file without its labels. -/
def withoutLabels (k : Klv.Kept) : Klv.Kept := let f (h : Half) := { h with frame := [], bound := [], indexFrame := [] }
  { k with papers := { k.papers with model := f k.papers.model, guard := f k.papers.guard, describe := [], indexFrame := [] } }
/-- **The digits from place n on fix the programs**, short of a collision among the files that are hashed. -/
def Fixes (x x' : List UInt8) (n : ℕ) (k k' : Klv.Kept) (hashed hashed' : Klv.Kept) : Prop := (x.drop n).take 64 = (x'.drop n).take 64 →
  withoutLabels k = withoutLabels k' ∨ let w := writeKept hashed; let w' := writeKept hashed'; w ≠ w' ∧ Quick.Run.L (Hash.blake false w) = Quick.Run.L (Hash.blake false w')
variable {K K' : Key} {N N' : Labels} {files files' s s'}
theorem withoutLabels_kept : withoutLabels (K.kept N {}) = K.unlabelled N.files N.states := by
  simp only [Key.unlabelled, Key.kept, Key.ready, Key.slim, Committed.half, ite_self]; rfl
attribute [local irreducible] Ahead.read Klv.cut Program.moves Committed.hidden Program.listed codeOf in
theorem withoutLabels_side (g) (lone : (K.unlabelled N.files N.states).lone g) : withoutLabels ((K.kept N {}).side g) = let k := (K.side g).alone.unlabelled N.files []; withoutLabels (k.side g) := by
  have : (K.kept N {}).lone g := by rw [← withoutLabels_kept] at lone; generalize K.kept N {} = k at lone; cases g <;> exact lone
  simp only [Klv.Kept.side, this, if_true]; generalize Klv.Kept.lone _ g = b; cases g <;> cases b <;> rfl
attribute [local irreducible] readKept writeKept Hash.blake Says.digest Says.made Room.laidAs Text.expand
theorem Key.digest_inj (a : K.readsBack files s) (b : K'.readsBack files' s') (e : K.digest files s = K'.digest files' s') : let k := K.unlabelled files s; let k' := K'.unlabelled files' s'
    k = k' ∨ writeKept k ≠ writeKept k' ∧ Quick.Run.L (Hash.blake false (writeKept k)) = Quick.Run.L (Hash.blake false (writeKept k')) :=
  or_iff_not_imp_left.2 fun n => ⟨fun u => n (Option.some.inj ((of_decide_eq_true a).symm.trans (u ▸ of_decide_eq_true b))), Bridge.Tie.hex_inj e⟩
theorem digest_at {u v : List UInt8} {n} (l : u.length = n) : ((u ++ K.digest files s ++ v).drop n).take 64 = K.digest files s := by
  rw [List.append_assoc, List.drop_left' l, List.take_left' Key.length_digest]
/-- The labels have the digests, the batch's at place n of this one, and what is hashed reads back. -/
def Key.Named (K : Key) (N : Labels) (label : List UInt8) (n : ℕ) : Prop := K.hashed N ∧ (label.drop n).take 64 = K.digest N.files N.states ∧
  ∀ g, ((N.proofLabel g).drop 64).take 64 = (K.side g).alone.digest N.files
/-- **Labels fix the programs** of the key, and all that the check of a commitment reads. Notes and index records are apart. -/
theorem Key.Named.fixes {x x' n} (a : K.Named N x n) (b : K'.Named N' x' n) : let k := K.kept N {}; let k' := K'.kept N' {}
    Fixes x x' n k k' (withoutLabels k) (withoutLabels k') ∧ ∀ g, Fixes (N.proofLabel g) (N'.proofLabel g) 64 (k.side g) (k'.side g)
      ((K.side g).alone.unlabelled N.files []) ((K'.side g).alone.unlabelled N'.files []) := by
  obtain ⟨h, u, v⟩ := a; obtain ⟨h', u', v'⟩ := b; replace h := of_decide_eq_true h; replace h' := of_decide_eq_true h'
  refine ⟨fun e => by rw [withoutLabels_kept, withoutLabels_kept]; exact Key.digest_inj h.1 h'.1 (u ▸ u' ▸ e), fun g e => ?_⟩
  rw [withoutLabels_side g (h.2 g).2, withoutLabels_side g (h'.2 g).2]
  exact (Key.digest_inj (h.2 g).1 (h'.2 g).1 (by rw [← v, ← v', e])).imp_left fun e => by rw [e]
/-- **The files of emit are of this kind.** -/
theorem Room.emitted_named {r : Room} {build twinBuild a t} (h : r.emitted files build twinBuild = .ok (a, t)) :
    ∃ K, r.key files = .ok K ∧ (let N := r.labels files K; readKept a = K.kept N {} ∧ K.Named N N.batchIndexLabel 64) ∧
      ∀ b ∈ t, ∃ R ∈ r.root, ∃ J, r.twin R K = .ok J ∧ let N := r.twinLabels files R K J; readKept b = J.kept N {} ∧ J.Named N N.batchLabel 0 := by
  obtain ⟨K, k, ⟨u, v⟩, z⟩ := Room.emitted_all h
  have once g : (((r.labels files K).proofLabel g).drop 64).take 64 = (K.side g).alone.digest files := by rw [Room.proofLabel_eq, proofNamed, digest_at length_serial]
  refine ⟨K, k, ⟨(batchFile_some u).1, v, ?_, once⟩, fun b m => ?_⟩
  · simp only [Room.labels]; rw [indexNamed, List.append_assoc, digest_at length_serial]
  obtain ⟨R, m, J, e, u, v⟩ := z b m
  have : J.side false = K.side false := by
    revert e; unfold Room.twin; cases t : twinKey .. <;> rintro ⟨⟩
    obtain ⟨_, -, t⟩ := except_bind t; obtain ⟨_, -, t⟩ := except_bind t; obtain ⟨_, -, t⟩ := except_bind t; obtain ⟨_, -, ⟨⟩⟩ := except_bind t; rfl
  have f : (r.labels files K).files = files := rfl
  refine ⟨R, m, J, e, (twinFile_some u).1, v, ?_, Bool.rec ?_ ?_⟩ <;> simp only [Room.twinLabels, cond, f]
  exacts [by rw [List.drop_zero, List.take_left' Key.length_digest], by rw [once, this], by rw [proofNamed, digest_at length_serial, Key.side, cond]]
end Readable
