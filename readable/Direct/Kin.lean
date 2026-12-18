-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Several sets of keys: equal labels stand on equal programs. -/
import Direct.Suite
import Proofs.Closed.Scores
import Proofs.Earlier.Sites
import HashCoreProof.Hash.Blake2bSpec
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Final Statements
namespace Variant
variable (v v' : Variant) (g : Bool)
abbrev half : Half := Tie.halfAt v.files.schedules g
/-- The same one-time programs on the same files; and with the same rule. -/
def Twin : Prop := v.key.side g = v'.key.side g ∧ v.picks.once g = v'.picks.once g ∧ v.labels.files = v'.labels.files
def Shares : Prop := v.Twin v' g ∧ v.asides.once g = v'.asides.once g
theorem half_is : v.half g = (v.key.side g).half v.labels g (v.asides.once g) [(v.asides.once g).rule] (v.key.onceMoves v.labels v.picks v.asides g) := by cases g <;> rfl
variable {v v' g}
theorem Shares.half (h : v.Shares v' g) (e : let l (N : Labels) := (N.label g, N.proofLabel g, N.indexLabel g); l v.labels = l v'.labels) : v.half g = v'.half g := by
  obtain ⟨⟨a, b, c⟩, d⟩ := h; simp only [Prod.mk.injEq] at e
  have : v.key.onceGoal v.labels v.asides g = v'.key.onceGoal v'.labels v'.asides g := by
    unfold Key.onceGoal; rw [← d]; obtain ⟨⟨⟩, _⟩ := v; obtain ⟨⟨⟩, _⟩ := v'; cases g <;> cases a <;> rfl
  simp only [half_is, Committed.half, Key.onceMoves, Key.onceSteps, a, b, c, d, e, this]
theorem Twin.index (h : v.Twin v' g) : onceHead (v.half g) = onceHead (v'.half g) ∧ onceData (v.half g) = onceData (v'.half g) := by
  obtain ⟨a, b, c⟩ := h
  have : onceFront (v.half g) = onceFront (v'.half g) := by
    simp only [half_is, onceFront, Committed.half, Committed.tie, Key.onceMoves, Key.onceSteps, a, b]; exact if_congr .rfl (opening_trusting ..) rfl
  simp only [onceHead, onceData, onceReads, this]; simp only [half_is, Committed.half, a, c, and_self]
end Variant
/-- A digest in the words of the reference, which the kernel can run. -/
theorem digest_eq (x) : Says.digest x = hex ((Run.Blake2b.Spec.blake2b #[] (HashCore.spreadBytes (FlashProve.Compiler.tagged 9 x)).toArray 64).toList.take 32) := by
  rw [HashCore.Blake2bSpec.spec_eq_bytes, ← Hash.off (rule := false) (by simp), ← Quick.Run.L_toByteArray (FlashProve.Compiler.tagged 9 x), ← Hash.blake_eq]; rfl
namespace Suite
variable (s s' : Suite) (g : Bool)
abbrev first : Variant := s.variant 0
/-- The digest of the commitment's parameters, which both labels hold. -/
def mark : List UInt8 := Says.digest (Dsl.tag ++ Dsl.commitmentText s.parameters.value).toUTF8.toList
theorem marked : ((Says.front (s.first.half g).frame).drop (bif g then 94 else 18)).take 64 = s.mark := by
  obtain ⟨M, -, h⟩ := (Option.any_eq_true ..).1 (s.tied 0).ties.1.headed
  unfold Variant.half mark; generalize s.first.files.schedules = T, Dsl.tag ++ Dsl.commitmentText _ = C at h ⊢
  simp only [Says.headed, decide_eq_true_eq] at h; obtain ⟨-, ⟨a, b⟩, -⟩ := h
  have n x : (Says.digest x).length = 64 := Says.length_hexDigest _
  have k {u v w x y : List UInt8} {m} (e : (u ++ v).length = m) (c : w.length = 64) : ((u ++ (v ++ w ++ x ++ y)).drop m).take 64 = w := by
    rw [show u ++ _ = (u ++ v) ++ (w ++ (x ++ y)) by simp, List.drop_left' e, List.take_left' c]
  cases g; exacts [a ▸ k (by decide +kernel) (n _), b ▸ k (by simp only [List.length_append, n]; decide +kernel) (n _)]
/-- **What two sets owe each other**, for one secret. -/
structure Beside : Prop where
  lengths : (s.first.labels.proofLabel g).length = (s'.first.labels.proofLabel g).length
  form : s.mark = s'.mark → let C := s.first.key.side g; let C' := s'.first.key.side g; (C.code C.symbols, C.rows + C.spare) = (C'.code C'.symbols, C'.rows + C'.spare) ∧
    (s.first.labels.proofLabel g = s'.first.labels.proofLabel g → s.first.Shares s'.first g ∧ s.first.labels.indexLabel g = s'.first.labels.indexLabel g)
  index : s.first.labels.indexLabel g = s'.first.labels.indexLabel g → s.first.Twin s'.first g
  apart : s.first.labels.indexLabel g ≠ s'.first.labels.indexLabel (!g) ∧ ∀ i, s.first.labels.indexLabel g ≠ (s'.variant i).labels.batchIndexLabel
/-- Its one-time programs have an index and draw no matrix. -/
def Quiet : Prop := s.first.files.schedules.onceDrawn = [] ∧ ∀ g, (s.first.key.side g).commit.index.isSome
open Proofs.Closed in
/-- Equal setups may share their labels. -/
theorem kin_onto {J : Type} {f : J → Final.Setup} (formed : ∀ j, (f j).FormedOnce) (k : ∀ {I} (g : I → J), (f <| g ·).Injective → LabelsApart (f <| g ·)) : Final.Once.Proof.Kin f := by
  have := kin_along ((k (Set.rangeSplitting f) fun _ _ e => Subtype.ext (by simpa only [Set.apply_rangeSplitting] using e)).kin fun _ => formed _) (Set.rangeFactorization f)
  simp only [Set.apply_rangeSplitting] at this; exact this
theorem kindred {ι : Type} (s : ι → Suite) (b : ∀ n, Fin ((s n).last + 1) → ByteArray) (quiet : ∀ n, (s n).Quiet) (beside : ∀ n n' g, (s n).Beside (s n') g) :
    let N (j : Σ n, Fin ((s n).last + 1)) := ((s j.1).variant j.2).labels
    (∀ i j, (N i).batchLabel.length = (N j).batchLabel.length ∧ ((N i).batchLabel = (N j).batchLabel ∨ (N i).batchIndexLabel = (N j).batchIndexLabel → (s i.1).variant i.2 = (s j.1).variant j.2)) →
    Proofs.Closed.Kindred fun n => ((s n).papered (b n)).toClosed := fun batch => by
  let f := Proofs.Closed.setups fun n => (s n).parsed
  have half j g : Proofs.Closed.side f j g = (s j.1).first.half g := by have := ((s j.1).alike j.2).programs; cases g; exacts [this.1, this.2.1]
  have near n g : ((s n).first.half g).part.near.isSome := by rw [Variant.half_is]; exact Option.isSome_map.trans ((quiet n).2 g)
  have frame j g : (f j).onceFrame g = (s j.1).first.labels.indexLabel g :=
    (show _ = (Proofs.Closed.side f j g).indexFrame by cases g <;> rfl).trans (by rw [half, Variant.half_is]; exact if_pos ((quiet _).2 g))
  have formed j : (f j).FormedOnce := (s j.1).parsed.formedOnce j.2
  have same i j (e : (s i.1).variant i.2 = (s j.1).variant j.2) : f i = f j := by
    have {a b : Final.Setup} (e : a.toPublicFiles = b.toPublicFiles) : a = b := by cases a; cases b; cases e; rfl
    exact this (((s i.1).whole i.2).trans ((congrArg Variant.files e).trans ((s j.1).whole j.2).symm))
  refine kin_onto (f := f) formed fun r one => ⟨fun i j => ⟨(batch _ _).1, (one <| same _ _ <| (batch _ _).2 <| .inl ·)⟩, fun i j e => ?_, fun i j g => ?_,
    fun i j g u => ⟨frame (r i) g ▸ (beside _ _ g).apart.2 (r j).2, fun g' u' e => ?_⟩⟩
  · cases one (same _ _ ((batch _ _).2 (.inr e))); exact ⟨rfl, rfl, fun _ => (formed _).1.rows_alike _⟩
  all_goals clear one; unfold Proofs.Closed.side at *; beta_reduce at *; generalize r i = i, r j = j at *
  · erw [half, half]; have k := beside i.1 j.1 g
    refine ⟨⟨by simp only [Variant.half_is]; exact k.lengths, by rw [near, near]⟩, fun e => ?_⟩
    obtain ⟨x, y⟩ := k.form (by rw [← marked _ g, e, marked])
    refine ⟨by simp only [Variant.half_is]; exact Prod.mk.inj x, fun z => ?_⟩
    simp only [Variant.half_is] at e z
    refine ⟨(y z).1.half (Prod.ext e (Prod.ext z (y z).2)), ?_⟩
    have := (quiet i.1).1
    simp only [Papers.onceDrawn, Bridge.drawnKinds, List.flatMap_eq_nil_iff, List.forall_mem_map, List.mem_eraseDups, reduceCtorEq] at this
    refine List.map_congr_left fun q m => (this q ?_).elim
    obtain ⟨l, u, w⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 m)
    exact List.mem_flatMap.2 ⟨l, .tail _ (by cases g; exacts [List.mem_append_left _ u, List.mem_append_right _ u]), w⟩
  erw [frame, frame] at e
  obtain rfl : g = g' := by_contra fun n => (beside _ _ g).apart.1 (e.trans (by rw [Bool.eq_not.2 (Ne.symm n)]))
  have each (t : Final.Setup) : let S := Guarded.stack t.kernel g; let h := Tie.halfAt t.schedules g
      h.part = S.once ∧ h.ties.1 = S.offline false ∧ S.onceData = h.data.leaves h.part ∧ S.accepts := by
    have k := Guarded.sides (Final.Proof.checked t.accepted).1.passes
    obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := t <;> cases g <;> first | exact ⟨rfl, rfl, rfl, k.1⟩ | exact ⟨rfl, rfl, rfl, k.2⟩
  have x := each (f i); have y := each (f j); have k := ((beside _ _ g).index e).index; erw [← half i, ← half j] at k
  exact (once_same ⟨x.2.2.2, y.2.2.2⟩ ⟨(formed i).2.1.1 _ u, (formed j).2.1.1 _ u'⟩ ⟨x.1, y.1⟩ ⟨x.2.1, y.2.1⟩ ⟨x.2.2.1, y.2.2.1⟩ (by simp only [onceBytes, k]) fun _ => k.2).imp_right And.right
end Suite
end Readable
