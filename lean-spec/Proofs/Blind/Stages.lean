-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Fleets
import Proofs.Blind.Staged

/-! A fleet with ties is simulated from any other tables. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace KL
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proofs.Blind
open scoped Proofs.Blind.Kernel
open FlashProve.Compiler.Joint (ownFace First)
attribute [local irreducible] FlashProve.Compiler.withSalts

theorem service_by {Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites ℕ Tail) (more : _ → RandomizedOracleAlgorithm X) (x) {d} (e : S.masters = d) :
    Compiler.Joint.service S more x = (Kits.together (I := Ride.Linked Unit ℕ) d (fun i => (S.node i).service (x i))
      fun i ν => Kits.outset _ (x i) (S.write i ν)).also fun σ => more fun i => (σ.1 i).2.2.1 := by subst e; rfl

namespace Fleet
variable {F : Fleet p128} (f : ∀ i, (F.C i).Filling)

abbrev replanned (plans : ∀ i, F.I i → PairPlans) : Fleet p128 := { F with C i := { (F.C i).refilled (f i) with plans := plans i } }

set_option maxHeartbeats 4000000 in
theorem staged [Lifetime] {plans} (same : plans = fun i => (F.C i).plans) {blank blank' x : F.Secrets} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop}
    (ready : F.Ready) (ready' : (replanned f plans).Ready) (stands : F.Tied blank) (tied : (replanned f plans).Tied x)
    (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    (idle : ∀ i m, (F.C i).Met (blank i) m [])
    (met : ∀ i m l, (admits i m l → ((replanned f plans).C i).Met (x i) m l) ∧ ((replanned f plans).C i).Met (blank' i) m [])
    (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15)
    (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves) (most : ∀ i, shows i ≤ 64)
    {m k : ℕ} (few : F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) {nodeOf : Fin k → Fin F.m} {stockOf : Fin k → Fin m} {maker : Fin m → Fin k}
    {a₀ a : ∀ e, Rig ((F.C (nodeOf e)).S.Both (F.C (nodeOf e)).H × Salts)} (kin : ∀ e, (a₀ e).Kin (a e)) (shown : ∀ e, shows (nodeOf e) ≠ 0) :
    let S := F.sites blank; let A := (replanned f plans).narrowed blank' x admits
    let T := Rig.star S.node nodeOf stockOf maker a₀
    let files := Rig.files A.node nodeOf stockOf maker a x; let files₀ := Rig.files S.node nodeOf stockOf maker a₀ blank
    Compiler.Joint.Good T (First S.toKits) (fun j => (a₀ (maker j)).D.plans.opens * (a₀ (maker j)).D.plans.serves)
      (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48) →
    (∀ i g τ, (T.atNode τ i g).flatten.toFinset.card ≤ shows i * places i) →
    (Rig.star A.node nodeOf stockOf maker a).Ready (Rig.hands A.node nodeOf stockOf maker a x) (1 / 2 ^ 180) →
    T.Ready (Rig.hands S.node nodeOf stockOf maker a₀ blank) (1 / 2 ^ 180) →
    (∀ i, ∃ b o, Nonempty ((A.node i).Good b ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ o (2 ^ 53 + 2 ^ 48))) →
    (∀ r, (files r).QueryBound (2 ^ 60)) → (∀ r, (files₀ r).QueryBound (2 ^ 60)) →
    Proofs.Blind.Staged (Mode := Σ i, Option (F.C i).Mode) (Compiler.Joint.service A files x) (Compiler.Joint.program S (F.firsts blank) files₀)
      (leakOfAll fun i => (A.node i).tells (x i)) (fun m => (A.node m.1).takes m.2) (∑ i, ((F.budget i).links + 1)) := by
  subst same
  intro S A T files files₀ roots opened fits fits₀ nodes cheap cheap₀
  obtain ⟨spare, ⟨good⟩⟩ := grafted_wide (f := f) (blank' := blank') (x := x) (admits := admits) ready ready' stands size idle met work (fun i => (serves i).1) only wide
  let L := graftedLives f blank blank' x admits ready
  let B := graftLives S (F.side f blank blank' x admits)
  let parts (i) : PartsAt (B.node i) := (((F.C i).refilled (f i)).node (F.L i) (F.first i) (blank' i) (2 ^ 26) (F.budget i)).parts
  have hands i := troupe_handed (F.C i) (f i) (F.L i) (F.first i) (blank i) (blank' i) (2 ^ 26) (F.budget i) (Q := fun _ => True) trivial
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using most i).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 few.1))
  have key := staged_of B parts x admits (same% hands) (y := fun e => some (x (F.split e).1)) ⟨F.firsts blank, L.fresh, L.counts, L.only, L.each⟩ good
    (nodeOf := nodeOf) (stockOf := stockOf) (maker := maker) (a₀ := a₀) (a := a) kin roots
    (grafted_sided f blank blank' x admits ready) (graftLives_sided S _
      (Eq.mp (congrArg (Compiler.Joint.Sided (S := S) (F.firsts blank) · blank) (funext fun e => (Troupe.lives_form _ _ _ _ _ _ _ _ _ false).2.1.2.symm)) (Fleet.sided ready blank blank)))
    fits fits₀ (shows := shows) shown
    (fun e g zero => ⟨(Troupe.lives_sides (L := F.L _) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) (ready.steady _).1.1.one.base.1.passes (F.budget _)
      ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero)).1 g, opened _ g⟩)
    few (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (Troupe.livesSide_admits (C := F.C (F.split e).1) (f := f _) (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (blank' _) (x _) (admits _) (2 ^ 26)
      (F.budget (F.split e).1).batches ((F.split e).2.1 != 0)).1)
    (grafted_tied (blank := blank) blank' admits ready ready' tied) (grafted_matched blank' admits ready ready' tied stands size room)
    (fun e => add_le_add (L.each e).1.le (by split; exacts [le_rfl, Nat.zero_le _])) rare nodes fun r => ⟨cheap r, cheap₀ r⟩
  have service : Compiler.Joint.service A files x = Compiler.Joint.service (partSites B parts x admits) files x :=
    same% (service_by A files x (same% ((Fleet.masters_eq (F := F.refilled f) blank' ready').trans (same% (Fleet.masters_eq blank ready).symm : _ = S.masters)) : A.masters = S.masters))
  rw [service, ← graftLives_program S (F.side f blank blank' x admits)]
  exact same% key
end Fleet
end KL
