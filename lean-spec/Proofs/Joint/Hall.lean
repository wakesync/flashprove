-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Seats

open scoped Proofs.Conditions

/-! The implementation's hall of an installation, at one choice of tables. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

variable {n : ℕ} (V : Installation n) (c : Fin (V.coServices.last + 1))

abbrev place : V.Server ≃ Fin (V.coServices.count + V.judges) := finSumFinEquiv

/-- Seats for all servers, and the ties on them. -/
structure Seating where
  consistent : V.Consistent
  seat : Fin (V.coServices.count + V.judges) → Chair
  tables : ∀ k, (seat k).Tables
  at' : ∀ i, Seated V c i (seat (place V i)) (tables _)
  owner : Fin n → V.Server × Bool
  owns : ∀ k, (V.server (owner k).1).commitmentOf (owner k).2 = k
  fill : Fin V.ties.count → Masters.Fill
  (marks made : Fin (V.coServices.count + V.judges) → KL.Stamps)

theorem seating_exists [V.Total] (consistent : V.Consistent) (some : V.Secrets) : ∃ Z : Seating V c, Z.fill = Masters.fillOf some.masters := by
  choose s T k using fun i => seated_exists V c i some
  choose i g owns using consistent.2.2.1
  have each (i) : Nonempty (Seated V c i (s ((place V).symm (place V i))) (T _)) := by rw [Equiv.symm_apply_apply]; exact k i
  exact ⟨⟨consistent, fun k => s ((place V).symm k), fun _ => T _, fun i => (each i).some, fun k => (i k, g k), owns, _, fun _ _ => KL.Indexes.nothing, fun _ _ => KL.Indexes.nothing⟩, rfl⟩

namespace Seating
variable {V c} (Z : Seating V c)

abbrev mark (marks made : Fin (V.coServices.count + V.judges) → KL.Stamps) : Seating V c := { Z with marks, made }
def Marked (h : Hash) : Prop := ∀ k, Joint.Marked (Z.seat k) h (Z.marks k) (Z.made k)
abbrev adder (i : V.Server) := (Z.at' i).adder (Z.marks (place V i)) (Z.made (place V i))
theorem formed (k) : (Z.seat k).FormedOnce := by obtain ⟨i, rfl⟩ := (place V).surjective k; exact (Z.at' i).formed
/-- The same seats, with the indexes that are made at this hash function. -/
abbrev markAt (h : Hash) : Seating V c := let made k := (Z.seat k).making.evaluate (ruledHash h); Z.mark made made
theorem marked (h) : (Z.markAt h).Marked h := fun _ => ⟨rfl, fun _ => rfl⟩

theorem tieable (e) : Tieable V c (V.ties.setupOf e) (Z.seat (place V (.inl (V.ties.setupOf e)))) (Z.tables _) (Z.at' (.inl (V.ties.setupOf e))).x := (Z.at' _).ties _ rfl
def tie (e) := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose
def ownAt (e) := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose
theorem grounded (e) : Masters.Grounded ((V.coServices.member (V.ties.setupOf e)).proverDescription.contents 0) ((Z.tie e).site.member.footing (Z.tie e).tables)
    (V.coServices.tables c _) (Z.ownAt e) := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.1
theorem joined_eq (e) : (Z.tie e).joined = (Z.grounded e).tie (V.ties.tie e) (Z.fill e) (V.ties.labels e).2 := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.2.1
theorem own_eq (e y) : (Z.tie e).own ((Z.at' _).x y) = Z.ownAt e (y.coServices.own _) := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.2.2.1 y

include Z in
theorem same_half (e) : (V.ties.tie e).sameWeights.contents.half false =
    (V.ties.tie (V.ties.maker (V.ties.masterOf e))).sameWeights.contents.half false :=
  (Z.consistent.1 e _ (V.ties.makes (V.ties.masterOf e)).symm).1

theorem form_eq (i g) : (V.server i).form g = let s := Z.seat (place V i)
    (g, (((s.half g).code, (s.half g).rows, (s.half g).tail, (s.half g).frame), bif g then some (s.papers.index.labels, s.papers.index.carried, s.papers.index.spare) else none), s.frame g) := by
  simp only [Chair.half, KL.Final.Seat.half, (Z.at' i).papers, (Z.at' i).frame]; rfl

theorem owner_form (i g) : (V.server i).form g = let o := Z.owner ((V.server i).commitmentOf g); (V.server o.1).form o.2 :=
  Z.consistent.2.2.2 _ _ _ _ (Z.owns _).symm
theorem owner_side (i g) : (Z.owner ((V.server i).commitmentOf g)).2 = g := (congrArg (·.1) (Z.owner_form i g)).symm
theorem owner_shares (i g) : (V.server i).commitmentOf g = (V.server (Z.owner ((V.server i).commitmentOf g)).1).commitmentOf g :=
  ((congrArg (V.server _).commitmentOf (Z.owner_side i g)).symm.trans (Z.owns _)).symm

def leaves (k : Fin n) : ℕ := ((V.server (Z.owner k).1).form (Z.owner k).2).2.1.1.1.n
theorem leaves_eq (i g) : ((Z.seat (place V i)).half g).code.n = Z.leaves ((V.server i).commitmentOf g) :=
  congrArg (·.2.1.1.1.n) ((Z.form_eq i g).symm.trans (Z.owner_form i g))
theorem leaves_le (k) : Z.leaves k ≤ 2 ^ 35 := by
  rw [← Z.owns k, ← leaves_eq]; exact (Z.at' _).small _

variable (N : ℕ) {L : Fin n → ℕ} (same : Z.leaves = L)

@[reducible] def hall : HallBy ⟨n, N, L⟩ where
  n := V.coServices.count + V.judges
  m := V.ties.masters
  k := V.ties.count
  seat := Z.seat
  formed := (place V).forall_congr_right.1 fun i => Chair.formedOf (Z.at' i).formed
  master k := (V.server ((place V).symm k)).commitmentOf
  owner k := (place V (Z.owner k).1, (Z.owner k).2)
  owns k := by dsimp only; rw [Equiv.symm_apply_apply, leaves_eq, Z.owns, same]; exact ⟨rfl, rfl⟩
  alike k g := by
    obtain ⟨i, rfl⟩ := (place V).surjective k
    dsimp only
    rw [Equiv.symm_apply_apply]
    have k := Z.consistent.2.2.2 _ _ _ _ (Z.owner_shares i g)
    simp only [Z.form_eq, Prod.mk.injEq] at k
    obtain ⟨-, ⟨⟨a, b, c, -⟩, d⟩, f⟩ := k
    exact ⟨Z.owner_side i g, by simp only [Chair.stamp, a, b, c, f], by rintro rfl; exact onWord_eq d⟩
  tables := Z.tables
  memberOf e := place V (.inl (V.ties.setupOf e))
  rootOf := V.ties.masterOf
  guard _ := false
  tie := Z.tie
  maker := V.ties.maker
  makes := V.ties.makes
  same e := by
    obtain ⟨-, k, a, b⟩ := Z.consistent.1 e _ (V.ties.makes (V.ties.masterOf e)).symm
    exact ⟨rfl, by rw [joined_eq, joined_eq, Masters.told_eq, Masters.told_eq]; exact Prod.ext (Z.same_half e) (Prod.ext k (Prod.ext a b))⟩

  marks := Z.marks

/-- These secrets of the hall are those of the installation. -/
structure Holds (y : V.Secrets) (x : (Z.hall N same).Secrets) : Prop where
  own : ∀ i, x.own (place V i) = (Z.at' i).x y
  rows : ∀ j, x.rows j = arrayOf (y.masters.master j)
  fill : Z.fill = Masters.fillOf y.masters

theorem holds_exists (y) (fill : Z.fill = Masters.fillOf y.masters) : ∃ x, Z.Holds N same y x := by
  let own := Equiv.piCongrLeft (fun k => (Z.seat k).Secrets) (place V) fun i => (Z.at' i).x y
  have e i : own (place V i) = (Z.at' i).x y := Equiv.piCongrLeft_apply_apply ..
  refine ⟨⟨own, fun j => arrayOf (y.masters.master j), fun t => ?_⟩, e, fun _ => rfl, fill⟩
  show (Z.tie t).joined.Matches ((Z.tie t).own (own (place V _))) _
  rw [e, own_eq, joined_eq]
  exact (Masters.matches_iff (Z.grounded t) _ _ _).2 ⟨by rw [Z.same_half t]; exact Masters.clip_master _ _, y.masters.tied t⟩

variable {Z N same}

theorem Holds.matrix {y x} (k : Z.Holds N same y x) (i g) :
    ((Z.seat (place V i)).troupe (Z.tables _)).rows g (x.own (place V i)) = V.matrix y.coServices y.judge c i g := by
  rw [k.own]; exact funext ((Z.at' i).rows y g)

theorem Holds.tied {y x} (k : Z.Holds N same y x) : HallBy.Tied x := fun i => by
  obtain ⟨i, rfl⟩ := (place V).surjective i
  have e g := (k.matrix i g).trans ((y.tied c _ _ g (Z.owner_shares i g)).trans (k.matrix _ g).symm)
  dsimp only [hall]
  rw [Equiv.symm_apply_apply]
  exact ⟨congrFun (e false) [], e true⟩

theorem Holds.quiet {y x} (k : Z.Holds N same y x) (quiet : y.coServices.Quiet) : x.Quiet := fun i => by
  obtain ⟨i, rfl⟩ := (place V).surjective i
  rw [k.own]; exact (Z.at' i).quiet y quiet

variable (Z N same)

theorem copies_eq : (Z.hall N same).copies = ∑ i, ((V.server i).bound.links + 1) :=
  ((place V).sum_comp _).symm.trans (Finset.sum_congr rfl fun i _ => congrArg (·.links + 1) (Z.at' i).budget)

theorem points_eq (s : Chair) (g) : s.points g = symbolsOpened (listedOneTimeProgram s.papers s.plans g false).moves.1 1 +
    s.budget.links * symbolsOpened (listedOneTimeProgram s.papers s.plans g true).moves.1 1 := by
  simp only [Chair.points, Counts.opened_eq]
  cases g <;> rfl

theorem room (fit : V.Fit .univ) (size : V.cells ≤ N) : (Z.hall N same).HasRoom := by
  obtain ⟨few, ⟨copies, words⟩, ⟨ties, apart, roots⟩, members⟩ := fit
  have all {p : Fin (V.coServices.count + V.judges) → Prop} (k : ∀ i, p (place V i)) : ∀ k, p k := (place V).forall_congr_right.1 k
  have word i := words ⟨i, Finset.mem_univ i⟩
  have places e : ((Z.hall N same).joined e).places = batchOpens (V.ties.tie e).sameWeights.joint.schedules :=
    (congrArg (·.places) (Z.joined_eq e)).trans (Masters.places_eq ..)
  refine ⟨all fun i => (Z.at' i).renews, ⟨⟨by simpa using few, ties⟩, ?_, all fun i => ⟨?_, (Z.at' i).size.trans size⟩⟩, all fun i g => ?_, fun k => ?_,
    fun e => all fun i => (Z.at' i).apart _ fun d m => ?_, all ?_, fun j => ?_⟩
  · rw [copies_eq]; exact (Finset.sum_coe_sort _ fun i => (V.server i).bound.links + 1).ge.trans copies
  · exact (congrArg (·.batches) (Z.at' i).budget).trans_le (word i).1
  · have k := ((word i).2 g).1
    simp only [Chair.Spares, KL.Final.Seat.Spares, (Z.at' i).plans]
    cases g <;> exact k
  · have le := ((word (Z.owner k).1).2 (Z.owner k).2).2
    simp only [Chair.half, KL.Final.Seat.half, (Z.at' _).papers]
    refine le_trans (Nat.add_le_add_right (le_of_eq ?_) 2) le
    rw [← (place V).sum_comp, Finset.sum_filter, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun ⟨i, _⟩ _ => ?_
    simp only [Equiv.symm_apply_apply, Z.owns, Finset.sum_filter]
    rw [Finset.sum_eq_single (Z.owner k).2 (fun g _ ne => if_neg fun e => ne (by rw [← e, Z.owner_side])) (by simp), points_eq, (Z.at' i).papers, (Z.at' i).plans, (Z.at' i).budget]
    rfl
  · have k := apart e d (Set.mem_iUnion.2 ⟨⟨i, Finset.mem_univ i⟩, m⟩)
    erw [show (Z.hall N same).joined e = _ from Z.joined_eq e]
    exact k
  · intro i
    simp only [places, (Z.at' i).papers, (Z.at' i).plans, (Z.at' i).budget, ← Counts.opens_eq, ← Counts.serves_eq, (place V).apply_eq_iff_eq]
    obtain i | j := i
    · obtain ⟨s, wide, r, most, room, opens, some⟩ := members i
      exact ⟨s, r, ⟨wide, room⟩, ⟨most, fun e k => Nat.one_le_iff_ne_zero.1 (some e (Sum.inl_injective k))⟩, fun g => by cases g <;> simpa [Ties.opens] using opens⟩
    · exact ⟨_, 0, ⟨le_rfl, Nat.mul_le_mul_left _ (V.judge j).renews.2.2⟩, by simp⟩
  · simp only [places]
    erw [show (Z.hall N same).joined _ = _ from Z.joined_eq _, Masters.tie_serves]
    exact roots j

end Seating
end Proofs.Joint
