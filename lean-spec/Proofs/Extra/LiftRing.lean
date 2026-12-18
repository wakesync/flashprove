-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedSetAt
import Proofs.Blind.Halls

/-! Sites with ties, simulated from other tables, where the hash function has given answers. The proofs follow Proofs/Blind. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
namespace Proofs.Blind
open KL HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Star VerifiableInference Counted
open FlashProve.Compiler.Kits (Sites)
open FlashProve.Compiler.Joint (ownFace)
variable {Tail : Type} [Fintype Tail] [Nonempty Tail]

/-- Staged.near, after given answers. -/
structure StagedAt [Lifetime] {Mode Files : Type} (s : Service (ownFace Mode Files ℕ)) (P : Star.Program (ownFace Mode Files ℕ) (Option (List Bool × List ℕ)) (Option (List ℕ)))
    (told : VerifiableInference.Batch Mode → Option (List Bool × List ℕ) × Option (List ℕ)) (admits : Mode → List ClientRequest → Prop) (copies : ℕ) : Prop where
  near : ∀ [Star.At.Given] q, q + Star.At.size ≤ Lifetime.turns * 2 ^ 56 → Star.At.Below s.world (P.world told) ⟨admits, Lifetime.turns, q, 2 ^ 64⟩
    (copies * Lifetime.turns / 2 ^ (if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck)

theorem close_of_below {I : Interface} {A B} {s : Service I} {P : Star.Program I A B} {told limits} {ε c : ℝ≥0∞} {l : QueryLog}
    (near : letI : Star.At.Given := ⟨l⟩; Star.At.Below s.world (P.world told) limits (ε + c * Star.At.law Star.At.stuck)) :
    Given.Close l (P.simulatorFrom (l.lookup ·)) s (fun b => PMF.pure (told b)) limits (ε + c * Given.stuckAt l) := fun run => by
  let _ : Star.At.Given := ⟨l⟩
  have := Star.At.Program.lazy _ _ run ▸ near.near run
  rwa [At.chance_eq, ← Given.stuck_law] at this

open Compiler.Joint in
theorem ring_twoAt [Star.At.Given] (S : Sites ℕ Tail) (h x blank admits) {y} (L : (handedSites S h x blank admits).Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks)
    {m k : ℕ} {nodeOf : Fin k → Fin S.m} {stockOf : Fin k → Fin m} {maker : Fin m → Fin k} {a₀ a : ∀ e, Rig (S.node (nodeOf e)).T.Randomness} (kin : ∀ e, (a₀ e).Kin (a e))
    (roots : Compiler.Joint.Good (Rig.star S.node nodeOf stockOf maker a₀) (First S.toKits) (fun j => (a₀ (maker j)).D.plans.opens * (a₀ (maker j)).D.plans.serves)
      (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    (sided : Sided (S := handedSites S h x blank admits) L.first y x) (sided₀ : Sided (S := S) L.first S.blank fun i => (S.node i).honest.blank)
    (ready : (Rig.star (handedSites S h x blank admits).node nodeOf stockOf maker a).Ready (Rig.hands (handedSites S h x blank admits).node nodeOf stockOf maker a x) (1 / 2 ^ 180))
    (ready₀ : (Rig.star S.node nodeOf stockOf maker a₀).Ready (Rig.hands S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank) (1 / 2 ^ 180))
    {shows : Fin S.m → ℕ} (shown : ∀ e, shows (nodeOf e) ≠ 0)
    (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧
      ∀ τ, ((Rig.star S.node nodeOf stockOf maker a₀).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0
      ∀ lists (more : _ → RandomizedOracleAlgorithm (((Fin m → Posted) × (Fin k → List Bytes)) × Entries)),
      (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (m * (2 ^ 53 + 2 ^ 48 + 2) + k * (2 ^ 53 + 2 ^ 48 + (2 ^ 25 * 2 ^ 41 + 5)))) →
      Star.At.Below (Compiler.Joint.above (K := S.toKits) (Kits.real y) y shows lists more) (Compiler.Joint.above (K := S.toKits) (Kits.feigned y) S.blank shows lists more)
        (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    let A := handedSites S h x blank admits
    Star.At.Below (I := (nodes S.node).also ((Fin m → Posted) × (Fin k → List Bytes))) (Compiler.Joint.service A (Rig.files A.node nodeOf stockOf maker a x) x).world
      ((Compiler.Joint.program S L.first (Rig.files S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank)).world (leakOfAll fun i => (A.node i).tells (x i)))
      (Limits.all (fun i => (A.node i).takes) b q p)
      (ε + 2 * Compiler.Joint.Lay.At.bondError (Rig.star S.node nodeOf stockOf maker a₀) (2 ^ 25) (1 / 2 ^ 180) (1 / 2 ^ 381)
        ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 53 + 2 ^ 48) (S.n * (9 * once + 18)) (Kits.turn sizes once asks) b q) := by
  choose c X X' f f' u v u' v' sound e₀ e₁ using kin
  obtain rfl := funext e₀
  obtain rfl := funext e₁
  intro A
  let B : Sites ℕ Tail := { S with node i := joined (S.node i) (h i) (· = x i) (admits i) }
  let T := Rig.star B.node nodeOf stockOf maker c
  let z : (onSites B T nodeOf).Secrets := ⟨fun i => some (x i), fun j => f' _ (v' (maker j)), fun e r d => (f' e (v' e), (c e).draws r, KL.Final.Tied.retape (c e).shape d)⟩
  let z₀ : (onSites B T nodeOf).Secrets := ⟨fun _ => none, fun j => f _ (v (maker j)), fun e r d => (f e (v e), (c e).draws r, KL.Final.Tied.retape (c e).shape d)⟩
  choose _ _ _ each using fun e => (sound e).each
  have key := Compiler.Joint.At.ring_by (S := B) (T := T) (nodeOf := nodeOf) (z := z) (z' := z₀) (y := y) (x := z.x) (side := fun i => (B.node i).sides (z.x i)) (side' := fun i => (B.node i).sides (z₀.x i)) ⟨L.first, L.fresh, L.counts, L.only, L.each⟩ good
    ⟨fun j => Ridden.stockGoodBy (each (maker j)) (sound _).big _, fun e => Ridden.bondGoodBy (each e) (sound e).big _ (sound e).small (sound e).light,
      roots.shapes, roots.few, roots.apart, roots.form⟩ sided sided₀ ready ready₀ shown first near
  rw [show (fun i => (A.node i).tells (x i)) = fun i => (B.node i).tells (some (x i)) from funext₂ fun _ => fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl]
  exact key

end Proofs.Blind

namespace KL
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proofs.Blind
open scoped Proofs.Blind.Kernel
open FlashProve.Compiler.Joint (ownFace First)

open Compiler.Joint in
theorem stagedAt_of [Lifetime] {Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites ℕ Tail) (parts : ∀ i, PartsAt (S.node i)) (x admits) (hands : ∀ i, Handed (S.node i) (parts i) fun _ => True) {y} (L : (partSites S parts x admits).Lives x y) {bounds}
    (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    {m k : ℕ} {nodeOf : Fin k → Fin S.m} {stockOf : Fin k → Fin m} {maker : Fin m → Fin k} {a₀ a : ∀ e, Rig (S.node (nodeOf e)).T.Randomness} (kin : ∀ e, (a₀ e).Kin (a e))
    (roots : Compiler.Joint.Good (Rig.star S.node nodeOf stockOf maker a₀) (First S.toKits) (fun j => (a₀ (maker j)).D.plans.opens * (a₀ (maker j)).D.plans.serves)
      (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    (sided : Sided (S := partSites S parts x admits) L.first y x) (sided₀ : Sided (S := S) L.first S.blank fun i => (S.node i).honest.blank)
    (ready : (Rig.star (partSites S parts x admits).node nodeOf stockOf maker a).Ready (Rig.hands (partSites S parts x admits).node nodeOf stockOf maker a x) (1 / 2 ^ 180))
    (ready₀ : (Rig.star S.node nodeOf stockOf maker a₀).Ready (Rig.hands S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank) (1 / 2 ^ 180))
    {shows : Fin S.m → ℕ} (shown : ∀ e, shows (nodeOf e) ≠ 0)
    (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧
      ∀ τ, ((Rig.star S.node nodeOf stockOf maker a₀).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens)
    (few : S.m ≤ 16 ∧ S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y)
    (room : ∀ e, (S.life e).batches + (if S.number e = 0 then shows (S.site e) else 0) ≤ (bounds e).serves) (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) :
    let A := partSites S parts x admits
    let files := Rig.files A.node nodeOf stockOf maker a x; let files₀ := Rig.files S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank
    (∀ i, ∃ b o, Nonempty ((A.node i).Good b ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ o (2 ^ 53 + 2 ^ 48))) →
    (∀ r, (files r).QueryBound (2 ^ 60) ∧ (files₀ r).QueryBound (2 ^ 60)) →
    Proofs.Blind.StagedAt (Mode := (Star.nodes S.node).Mode) (Compiler.Joint.service A files x) (Compiler.Joint.program S L.first files₀)
      (leakOfAll fun i => (A.node i).tells (x i)) (fun m => (A.node m.1).takes m.2) S.n := by
  choose h V blank e _ using hands
  obtain rfl := funext e
  intro A files files₀ _ _
  refine ⟨fun q le => ?_⟩
  have := ring_twoAt S h x blank admits L good kin roots sided sided₀ ready ready₀ shown first (b := Lifetime.turns) (q := q) (p := 2 ^ 64)
    fun lists more inner places cheap => Compiler.Joint.At.above_hides good few.2.1 small valid tied matched room rare inner places cheap
      (c := if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 71 else 252) (by clear * - few le; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right
    (Compiler.Joint.At.bondError_le few.2.2.1 few.2.2.2 (by clear * - few; omega) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b s : ℝ≥0∞} (u : a ≤ Lifetime.turns / b) (v : (2 * (Lifetime.turns / 2 ^ 161) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 160) : n * a + 2 * s + 2 * (Lifetime.turns / 2 ^ 161 + s) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 160 + 4 * s :=
    le_of_eq_of_le (by ring) (add_le_add (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v) le_rfl)
  clear * - sum
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns

namespace Fleet
variable {F : Fleet p128} (f : ∀ i, (F.C i).Filling)
set_option maxHeartbeats 4000000 in
theorem stagedAt [Lifetime] {plans} (same : plans = fun i => (F.C i).plans) {blank blank' x : F.Secrets} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop}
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
    Proofs.Blind.StagedAt (Mode := Σ i, Option (F.C i).Mode) (Compiler.Joint.service A files x) (Compiler.Joint.program S (F.firsts blank) files₀)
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
  have key := stagedAt_of B parts x admits (same% hands) (y := fun e => some (x (F.split e).1)) ⟨F.firsts blank, L.fresh, L.counts, L.only, L.each⟩ good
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

namespace Final.HallBy
open KL.Klv KL.Bridge KL.Bond KL.Cards
variable {G : FloorBy} {J : HallBy G} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets}
open _root_.KL.Final.JoinedBy in
set_option maxHeartbeats 6000000 in
theorem stagedAt [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (room' : (J.redo O).HasRoom) (k : Tied x) :
    Proofs.Blind.StagedAt (Mode := J.seated.Mode) (Files := J.seated.Published) (seats (J := J.redo O) x) (seatsProgram standIn) (tells (J := J.redo O) x) (HallBy.takes (J := J.redo O) x) J.copies := by
  choose places shows wide most fit using room.members
  have f i := (J.seat i).factsStamped (J.tables i) (standIn.own i) (J.marks i) (J.formed i) (room.renews i)
  have f' (y : (J.redo O).Secrets) i := (J.seat i).factsStamped (O.tables i) (y.own i) (J.marks i) (J.formed i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures room
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  have few e τ c : ((J.star.bond e).lists τ c).flatten.toFinset.card ≤ (J.joined e).places :=
    le_of_le_of_eq (Ridden.few_lists (each (J.joined e)) (any e) τ c) (freeFacts _).2.2.2.2.2.1
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  let some := standIn.redo O
  have quiet' : some.Quiet := quiet
  obtain ⟨nodes, files⟩ := loose (x := x) room' quiet'
  have key := Fleet.stagedAt (F := J.fleet) (fun i => let C := (J.seat i).stampedTroupe (O.tables i) (J.marks i); ⟨C.W, C.tables, C.verdict⟩)
    (plans := fun i => ((J.seat i).stampedTroupe (O.tables i) (J.marks i)).plans) (funext fun i => (J.seat i).samePlans (O.tables i) (J.tables i) _)
    (blank := standIn.held) (blank' := same% some.held) (x := same% x.held) (admits := fun i => (J.seat i).FitsTagged (O.tables i) (x.own i))
    ready (ready (J := J.redo O)) (tied stands) (tied (J := J.redo O) k) size tails
    (fun i => (f i).2.1 (quiet i)) (fun i m l => ⟨(f' x i).1 m l, (f' some i).2.1 (quiet' i) m⟩)
    work
    (fun i => ⟨(f i).2.2.2.1.1, (room.few.2.2 i).1⟩) only wide (fun i => (most i).1)
    ⟨room.few.1.1, room.few.2.1, m, room.few.1.2⟩ (nodeOf := J.memberOf) (stockOf := J.rootOf) (maker := J.maker)
    (a₀ := fun e => (J.tie e).rig (standIn.tied e)) (a := fun e => (O.tie e).rig (x.tied e)) (fun e => Chair.TieBy.kin _ _ (O.kin e) _ _) (fun e => (most _).2 e rfl)
    ⟨fun j => Ridden.stockGoodBy (each (J.joined (J.maker j))) (forest_le _) _, fun e => Ridden.bondGoodBy (each (J.joined e)) (forest_le _) (any e) (freeFacts _).2.1 (freeFacts _).2.2.1,
      fun e c => (shapes _ _ (J.same e).2 (any e) c).trans (congrArg (Star.Bond.order _ _ · c) ((J.tie e).shape _ (standIn.held _)).symm),
      fun τ j => (card_lists _ _ _ fun e => few e _ _).trans ((room.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm), apart room, Compiler.Joint.First.form⟩
    (fun i g τ => (card_lists _ _ _ fun e => few e _ g).trans
      (le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun e _ => and_congr_right' (Eq.congr_left (freeFacts (J.joined e)).1)) fun _ _ => rfl) (fit i g)))
    (star_ready (J := J.redo O) x) (star_ready standIn) nodes (files x) ((loose (x := standIn) room quiet).2 standIn)
  rw [seats_eq x some, HallBy.tells, ← tells_eq x some]
  exact same% key

end Final.HallBy
end KL
