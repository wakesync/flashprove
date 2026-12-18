-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceShare.lean: systems with the same one-time programs have the same keys for them. -/
import KL.OnceMember
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
variable {p : ℕ} [Big p]
theorem System.SameOnce.tagged {A B : System p} (k : A.SameOnce B) (t) : (A.tagged t).SameOnce (B.tagged t) := by
  have x := k.texts; simp only [Prod.mk.injEq] at x
  exact ⟨k.1, by simp only [Prod.mk.injEq]; exact ⟨x.1, x.2.1, x.2.2.1, congrArg (· ++ _) x.2.2.2.1, x.2.2.2.2⟩, k.3, k.4, k.5⟩
theorem System.SameOnce.link {A B : System p} (k : A.SameOnce B) (a : A.accepts) (b : B.accepts) (s) : A.scheme.rounds A.schemeLayout true s = B.scheme.rounds B.schemeLayout true s := funext fun o => by
  obtain ⟨x, y, -⟩ := k.eq a b
  have u (A : System p) c point answer : A.scheme.proof true s c point answer = A.proofOnce (A.tie true c) point answer := rfl
  simp only [Iop.Scheme.rounds, u, x, y]
namespace Guarded
theorem half_rounds (A : Guarded p) (g s t) : let X := (A.halfAt g s).tagged t; let Y := (A.stackAt g s).tagged t
    X.onceRounds = Y.onceRounds ∧ X.scheme.rounds X.schemeLayout true s = Y.scheme.rounds Y.schemeLayout true s := by
  cases g; · exact ⟨rfl, rfl⟩
  intro X Y
  have e : X.seen false X.onceData = Y.seen false Y.onceData := by
    funext z a i; simp only [X, Y, halfAt, stackAt, cond_true, System.seen, System.masked, Programs.part, Bool.false_eq_true, if_false]; split_ifs <;> rfl
  have u (A : System p) c point answer : A.scheme.proof true s c point answer = A.proofOnce (A.tie true c) point answer := rfl
  exact ⟨funext₂ fun _ _ => by simp only [System.onceRounds, e]; rfl, funext fun _ => by simp only [Iop.Scheme.rounds, u, System.proofOnce, e]; rfl⟩
variable {A B : Guarded p} {round total round' total'} (a : A.Vouched round total) (b : B.Vouched round' total') (F : A.FormedOnce) (G : B.FormedOnce) (k : ∀ g s, (A.halfAt g s).SameOnce (B.halfAt g s))
include a b F G
theorem keys_at (g) (k : ∀ s, (A.halfAt g s).SameOnce (B.halfAt g s)) : ((A.stack g).once.near = (B.stack g).once.near ∧ (A.stack g).bound = (B.stack g).bound ∧ ((A.stack g).once.near.isSome → (A.stack g).onceRows = (B.stack g).onceRows)) ∧
    A.stampLength g = B.stampLength g ∧ A.onceKey g = B.onceKey g ∧ ∀ frames, A.takeOnce frames g = B.takeOnce frames g := by
  have yes {A : Guarded p} {r t'} (a : A.Vouched r t') s t : ((A.halfAt g s).tagged t).accepts := by have := sides (a.onceTagged fun _ => t).passes; cases g; exacts [this.1, this.2]
  have yes' {A : Guarded p} {r t'} (a : A.Vouched r t') s : (A.halfAt g s).accepts := by have := sides a.passes; cases g; exacts [this.1, this.2]
  have x := (k []).texts; simp only [Prod.mk.injEq] at x
  have near : (A.stack g).once.near = (B.stack g).once.near := by cases g <;> exact congrArg (·.near) x.1
  have bound : (A.stack g).bound = (B.stack g).bound := by cases g <;> exact x.2.2.2.1
  have frame : (A.stack g).frame = (B.stack g).frame := by cases g <;> exact x.2.2.2.2
  have has : A.hasIndex g = B.hasIndex g := congrArg Option.isSome near
  have sizes : (A.stack g).onceSizes = (B.stack g).onceSizes := by simp only [Programs.onceSizes, near]
  have rows (u : A.hasIndex g) : (A.stack g).onceRows = (B.stack g).onceRows := (halfAt_once F u []).2.symm.trans (((k []).keyed (yes' a _) (yes' b _)).2.1.trans (halfAt_once G (has ▸ u) []).2)
  refine ⟨⟨near, bound, rows⟩, by simp only [stampLength, has, sizes], funext fun z => ?_, fun frames => funext fun z => ?_⟩
  · simp only [onceKey, has, System.onceKey, sizes, bound, frame]
    refine if_congr .rfl (congrArg some (congrArg₂ (Once.mk _ _ _ _) (funext fun s => ?_) (funext fun s => ?_))) rfl
    · exact congrFun ((half_rounds A g s _).1.symm.trans (((((k s).tagged _).keyed (yes a ..) (yes b ..)).1).trans (half_rounds B g s _).1)) _
    · exact (half_rounds A g s _).2.symm.trans ((((k s).tagged _).link (yes a ..) (yes b ..) s).trans (half_rounds B g s _).2)
  · unfold takeOnce; rw [← has]; split; swap; · rfl
    rename_i u
    have e x : (A.stack g).onceIndex x indexAns = (B.stack g).onceIndex x indexAns := by
      rw [((F.1 g u).onceAt x).2, ((G.1 g (has.symm.trans u)).onceAt x).2, System.onceAnswers, System.onceAnswers, sizes, rows u]
    unfold System.unsealsOnce
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    congr 1; rw [e, sizes]
include k
theorem keys_same (g) : type_of% (keys_at a b F G g (k g)) := keys_at a b F G g (k g)
theorem packed_same (n frames) : A.onceAtPacked n = B.onceAtPacked n ∧ A.takePacked frames n = B.takePacked frames n := by
  have e := keys_same a b F G k
  have at' g : A.stampAt n g = B.stampAt n g := by funext z; simp only [stampAt, (e _).2.1]
  exact ⟨by funext z; simp only [onceAtPacked, at', (e _).2.2.1], by funext z; simp only [takePacked, at', (e _).2.1, (e _).2.2.2]⟩
end Guarded
end KL
