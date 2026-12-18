-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Benches
import Proofs.Extra.LiftCourtAll

/-! A court whose simulator runs other provers than the service does, after given answers. The proofs follow Proofs/Blind. -/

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
section
open KL FlashProve FlashProve.Compiler VerifiableInference

theorem joined_even {B : Star.Node ℕ} {h : B.Secrets → Hand B} {V₀ admits₀ V blank admits bounds sizes opens asks abort}
    (b : (B.narrow V₀ admits₀).Good bounds sizes opens asks) (a : (handed B h V blank admits).Good bounds sizes opens asks)
    (joint : ∃ k : (joined B h V admits).honest.Hides (fun x => x.elim (fun b => PMF.pure (B.told B.honest.blank b)) fun x b => PMF.pure ((h x).told b)) admits bounds,
      k.abort = abort ∧ Nonempty ((joined B h V admits).honest.HidesLinks (joined B h V admits).later k B.budget.links opens)) :
    ∃ g : (joined B h V admits).Good bounds sizes opens asks, g.hides.abort = abort := by
  obtain ⟨g⟩ := joined_good b a (joint.imp fun _ => And.right)
  rw [show (fun x : Option B.Secrets => x.elim (fun b => PMF.pure (B.told B.honest.blank b)) fun x b => PMF.pure ((h x).told b)) =
    fun x b => PMF.pure ((joined B h V admits).told x b) from funext fun | none | some _ => rfl] at joint
  obtain ⟨k, e, ⟨l⟩⟩ := joint
  exact ⟨{ g with hides := k, hidesLinks := l }, e⟩

set_option maxHeartbeats 3200000 in
theorem troupe_joinedAt {p} [Big p] {I : Type} (C₀ : Troupe p I) (W tables verdict) {L K trees budget} {w b n asks wide serves start e : ℕ} {g ε}
    (first : C₀.Mode) (blank₀ blank : C₀.Secrets) (V : C₀.Secrets → Prop) (admits : C₀.Mode → List ClientRequest → Prop) :
    let C : Troupe p I := { C₀ with W, tables, verdict }
    C₀.Steady w b n g ε → (C₀.atLink L K).Steady w b n g ε → C.Steady w b n g ε → (C.atLink L K).Steady w b n g ε → L.passes C₀.S.toPair C₀.H →
    (∀ m, C₀.Met blank₀ m []) → (∀ x m l, V x ∧ admits m l ∨ x = blank ∧ l = [] → C.Met x m l) → w + n + 2 ≤ trees → C₀.S.Mode →
    (∀ i, 37 * (C₀.room i).slots + effort ((C₀.room i).online false) + effort ((C₀.room i).online true) + C₀.S.index.counts.sum + 9 ≤ e) → start + e ≤ asks →
    C₀.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C₀.S).toPair.sizes.start ≤ start → C₀.H.opens ≤ wide ∧ wide * serves ≤ C₀.H.opens * C₀.H.serves →
    LinkBudget.links budget * L.opens ≤ C₀.H.spare →
    ∃ k : (joined (C₀.node L first blank₀ trees budget) (fun x => { handOf (C.node L first blank trees budget) x with }) V admits).Good
      ⟨wide, serves, C₀.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ L.opens asks, k.hides.abort = fun _ => ε := by
  intro C r₀ r₀' r r' links idle met room one few most le more spare
  obtain ⟨g₀⟩ := r₀.nodeGood (first := first) (blank := blank₀) (V := fun _ => False) (admits := admits) r₀' links
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact idle m) room one few most le more spare
  obtain ⟨g₁⟩ := r.nodeGood (C := C) (first := first) (blank := blank) (V := V) (admits := admits) r' links met room one few most le more spare
  refine joined_even (B := C₀.node L first blank₀ trees budget) (blank := blank) g₀ (by exact g₁) ?_
  have k := troupe_linked C₀ W tables verdict first blank₀ blank (fun _ => True) V r₀ r₀' r r' links idle met room le
  rw [← joinLater_congr (C₀.dressed first blank₀ (fun _ => True) trees) (L := C₀.later L first blank₀ (fun _ => True) trees) (L' := C₀.later' L first blank₀ (fun _ => True) trees)
    (P := (C.later L first blank V trees).provers) (Q := (C.later L first blank V trees).strategy)
    (P' := (C.later' L first blank V trees).provers) (Q' := (C.later' L first blank V trees).strategy)
    (C₀.later_eq L first blank₀ (fun _ => True) trees) (C.later_eq L first blank V trees)] at k
  obtain ⟨k, even, -, l⟩ := k
  have ease : HidingBounds.Eases ⟨C₀.H.opens, C₀.H.serves, C₀.H.spare, ε, g⟩ ⟨wide, serves, C₀.H.spare, ε, g⟩ := ⟨more.1, more.2, le_rfl, le_rfl, le_rfl⟩
  exact ⟨k.eased ease, even, ⟨(l budget.links).1.some.eased ease⟩⟩

def SitsAt (B : Star.Node ℕ) (P : PartsAt B) (y : B.Secrets) (fits : B.T.Mode → List ClientRequest → Prop) : Prop := Handed B P fun h =>
  ∃ a b o, ∃ g : (joined B h (· = y) fits).Good ⟨a, B.budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ o (2 ^ 54), g.hides.abort = fun _ => 1 / 2 ^ 180

variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {f : C.Filling} {L : PairLinks} {first : C.Mode} {blank₀ blank : C.Secrets} {trees : ℕ} {budget : LinkBudget} in

theorem troupe_sitsAt {K} {y : C.Secrets} {fits : C.Mode → List ClientRequest → Prop} (r₀ : (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
      L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48)
    (r : (C.refilled f).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ ((C.refilled f).atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180))
    (idle₀ : ∀ m, C.Met blank₀ m []) (idle : ∀ m, (C.refilled f).Met blank m []) (met : ∀ m l, fits m l → (C.refilled f).Met y m l) (big : 2 ^ 24 + 2 ^ 24 + 2 ≤ trees)
    (facts : Nonempty C.S.Mode ∧ (budget.batches ≤ C.H.serves ∧ budget.links * L.opens ≤ C.H.spare) ∧
      ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) :
    SitsAt (C.node L first blank₀ trees budget) ((C.refilled f).node L first blank trees budget).parts y fits :=
  troupe_handed C f L first blank₀ blank trees budget ⟨C.H.opens, C.H.spare, L.opens,
    troupe_joinedAt C f.W f.tables f.verdict (trees := trees) (budget := budget) (serves := budget.batches) (e := 2 ^ 53) first blank₀ blank (· = y) fits r₀.1.1 r₀.1.2 r.1 r.2 r₀.2.1 idle₀
      (by rintro x m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met m l a, idle m]) big facts.1.some facts.2.2 (show 2 ^ 48 + 2 ^ 53 ≤ 2 ^ 54 by norm_num) r₀.2.2
      ⟨le_rfl, Nat.mul_le_mul_left _ facts.2.1.1⟩ facts.2.1.2⟩
end

open KL HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Star VerifiableInference Counted
open FlashProve.Compiler.Joint (ownFace)
variable [Star.At.Given]

open Compiler.Joint in
theorem unjoin_belowAt {Note Mode Files : Type} {n r} {K : Fin r → Stock} {s : Service (ownFace Mode Files ℕ)} {P : Program (ownFace Mode Files ℕ) _ _}
    (node : Fin n → Node ℕ) (h : ∀ j, (node j).Secrets → Hand (node j)) (y blank : ∀ j, (node j).Secrets)
    (V V' : ∀ j, (node j).Secrets → Prop) (a a' : ∀ j, (node j).T.Mode → List ClientRequest → Prop) {lines told limits ε}
    (near : Star.At.Below (Compiler.Joint.court Note K (member Note s fun j => (joined (node j) (h j) (V j) (a j)).service (some (y j))) lines).world
      ((courtProgram Note K P fun j => joined (node j) (h j) (V j) (a j)).world
        (leakOfAll fun i => (who i).told told (none, none) fun j => (joined (node j) (h j) (V j) (a j)).tells (some (y j)))) limits ε) :
    Star.At.Below (Compiler.Joint.court Note K (member Note s fun j => (handed (node j) (h j) (V' j) (blank j) (a' j)).service (y j)) lines).world
      ((courtProgram Note K P node).world
        (leakOfAll fun i => (who i).told told (none, none) fun j => (handed (node j) (h j) (V' j) (blank j) (a' j)).tells (y j))) limits ε := by
  have programs : memberProgram Note P (fun j => joined (node j) (h j) (V j) (a j)) = memberProgram Note P node := funext fun
    | .first | .board => rfl
    | .other j => congrArg (showing Sum.inr) (show (joined (node j) (h j) (V j) (a j)).program = (node j).program by
      delta Star.Node.program; delta Star.Node.turn Star.Node.bitCheck; delta Star.Node.turn.match_1 Star.Node.bitCheck.match_1 Star.Node.bitCheck.match_3; rfl)
  have leaks : (fun j => (joined (node j) (h j) (V j) (a j)).tells (some (y j))) = fun j => (handed (node j) (h j) (V' j) (blank j) (a' j)).tells (y j) :=
    funext₂ fun _ => fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl
  unfold courtProgram at near ⊢
  rw [← programs, ← leaks]; exact near


/-- What a court asks of its first member. -/
structure Seated [Lifetime] {Mode Files : Type} (s : Service (ownFace Mode Files ℕ)) (P : Star.Program (ownFace Mode Files ℕ) (Option (List Bool × List ℕ)) (Option (List ℕ)))
    (told : VerifiableInference.Batch Mode → Option (List Bool × List ℕ) × Option (List ℕ)) (admits : Mode → List ClientRequest → Prop) (ε : ℝ≥0∞) : Prop where
  meet : Nonempty (Star.Meet s P (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns)
  turns : (∀ σ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, (P.batch σ m r a).QueryBound (3 * 2 ^ 53)
  near : ∀ q, q + Star.At.size ≤ Lifetime.turns * 2 ^ 56 → Star.At.Below s.world (P.world told) ⟨admits, Lifetime.turns, q, 2 ^ 64⟩ ε
end Proofs.Blind

namespace KL.Final
open KL.Klv HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proofs.Blind
open scoped Proofs.Blind.Kernel

open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Seated.joined [Star.At.Given] [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits ε} (k : Proofs.Blind.Seated s P told admits ε) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (lines) (most : n ≤ 16) (node : Fin n → Star.Node ℕ) (parts : ∀ j, PartsAt (node j))
    (y : ∀ j, (node j).Secrets) (fits : ∀ j, (node j).T.Mode → List ClientRequest → Prop) (sits : ∀ j, Proofs.Blind.SitsAt (node j) (parts j) (y j) (fits j)) (links : ∀ j, (node j).budget.links ≤ 2 ^ 15) :
    let real j := (parts j).node (node j).budget
    Star.At.Below (Compiler.Joint.court (Other := fun j => (node j).T.Mode) Note K (member Note s fun j => (real j).service (y j)) lines).world
      ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told (Other := fun j => (node j).T.Mode) told (none, none) fun j => (real j).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (node j).T.Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  choose h V blank e good using sits
  obtain rfl := funext e
  have near := court_at fewer (Note := Note) (K := K) k.meet.some k.turns k.near (node := fun j => Proofs.Blind.joined (node j) (h j) (· = y j) (fits j)) (x := fun j => some (y j)) (fun _ => rfl) ⟨most, searches.few⟩
    (fun j => let ⟨a, b, o, g⟩ := good j; ⟨a, b, _, o, g, links j, by norm_num⟩) searches.good lines
  have := unjoin_belowAt node h y blank (fun j => (· = y j)) V fits (fun _ _ _ => True) near
  exact same% this

/-- The service and its leak are those of other hands for the node. -/
def StandsAt (B : Star.Node ℕ) (Z : Service (Ride.Linked B.T.Mode ℕ)) (tells : VerifiableInference.Batch (Option B.T.Mode) → Option (List Bool × List ℕ) × Option (List ℕ))
    (fits : B.T.Mode → List ClientRequest → Prop) : Prop := ∃ P y, Proofs.Blind.SitsAt B P y fits ∧ Z = (P.node B.budget).service y ∧ tells = (P.node B.budget).tells y

section
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (f : C.Filling) (L : PairLinks) (first : C.Mode) (blank₀ blank : C.Secrets) (trees : ℕ) (budget : LinkBudget) (y : C.Secrets)

theorem standsAt_of {fits : C.Mode → List ClientRequest → Prop} (k : Proofs.Blind.SitsAt (C.node L first blank₀ trees budget) ((C.refilled f).node L first blank trees budget).parts y fits) :
    StandsAt (C.node L first blank₀ trees budget) (refilledService C f L first blank trees budget y) (refilledTells C f L first blank trees budget y) fits :=
  ⟨_, _, k, rfl, funext fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl⟩
end

open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Seated.stands [Star.At.Given] [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits ε} (k : Proofs.Blind.Seated s P told admits ε) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (lines) (most : n ≤ 16) (node : Fin n → Star.Node ℕ) (Z : ∀ j, Service (Ride.Linked (node j).T.Mode ℕ)) (tells : ∀ j, _) (fits : ∀ j, _)
    (stands : ∀ j, StandsAt (node j) (Z j) (tells j) (fits j)) (links : ∀ j, (node j).budget.links ≤ 2 ^ 15) :
    Star.At.Below (Compiler.Joint.court (Other := fun j => (node j).T.Mode) Note K (member Note s Z) lines).world
      ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told (Other := fun j => (node j).T.Mode) told (none, none) tells))
      (Limits.all (fun i => (who i).admits (Other := fun j => (node j).T.Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  choose parts y sits a b using stands
  obtain rfl := funext a
  obtain rfl := funext b
  exact k.joined fewer Note searches lines most node parts y fits sits links

open Compiler.Joint hiding Seat court in
theorem refilled_benchAt [Star.At.Given] [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits ε} (k : Proofs.Blind.Seated s P told admits ε) (Note : Type) {n r} {K : Fin r → Star.Stock}
    (searches : Searches K) (lines) (most : n ≤ 16) (trees : ℕ) {I : Fin n → Type} (C : ∀ j, Troupe p128 (I j)) (f : ∀ j, (C j).Filling) (L : Fin n → PairLinks)
    (first : ∀ j, (C j).Mode) (budget : Fin n → LinkBudget) (blank₀ blank y : ∀ j, (C j).Secrets) (fits : ∀ j, (C j).Mode → List ClientRequest → Prop)
    (sits : ∀ j, Proofs.Blind.SitsAt ((C j).node (L j) (first j) (blank₀ j) trees (budget j)) (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).parts (y j) (fits j))
    (links : ∀ j, (budget j).links ≤ 2 ^ 15) :
    Star.At.Below (Compiler.Joint.court (Other := fun j => (C j).Mode) Note K (member Note s fun j => (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).service (y j)) lines).world
      ((courtProgram Note K P fun j => (C j).node (L j) (first j) (blank₀ j) trees (budget j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (C j).Mode) told (none, none) fun j => (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (C j).Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  have := k.stands fewer Note searches lines most (fun j => (C j).node (L j) (first j) (blank₀ j) trees (budget j))
    (fun j => refilledService (C j) (f j) (L j) (first j) (blank j) trees (budget j) (y j)) (fun j => refilledTells (C j) (f j) (L j) (first j) (blank j) trees (budget j) (y j)) fits
    (fun j => standsAt_of (C j) (f j) (L j) (first j) (blank₀ j) (blank j) trees (budget j) (y j) (sits j)) links
  exact same% this

open Compiler.Joint hiding Seat court in
theorem troupe_benchAt [Star.At.Given] [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits ε} (k : Proofs.Blind.Seated s P told admits ε) (Note : Type) {n r} {K : Fin r → Star.Stock}
    (searches : Searches K) (lines) (most : n ≤ 16) {trees : ℕ} (big : 2 ^ 24 + 2 ^ 24 + 2 ≤ trees) {I : Fin n → Type} (C₀ : ∀ j, Troupe p128 (I j)) (f : ∀ j, (C₀ j).Filling) (plans : ∀ j, I j → PairPlans)
    (same : plans = fun j => (C₀ j).plans) (L : Fin n → PairLinks) (at' : ∀ j, I j → PairLinks) (first : ∀ j, (C₀ j).Mode) (budget : Fin n → LinkBudget)
    (blank₀ blank y : ∀ j, (C₀ j).Secrets) (fits : ∀ j, (C₀ j).Mode → List ClientRequest → Prop) :
    let C j : Troupe p128 (I j) := { (C₀ j).refilled (f j) with plans := plans j }
    let Steady j (C : Troupe p128 (I j)) := (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink (L j) (at' j)).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
      (L j).passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48
    let node j := (C j).node (L j) (first j) (blank j) trees (budget j)
    (∀ j, Steady j (C₀ j)) → (∀ j, Steady j (C j)) → (∀ j m, (C₀ j).Met (blank₀ j) m []) → (∀ j m, (C j).Met (blank j) m []) → (∀ j m l, fits j m l → (C j).Met (y j) m l) →
    (∀ j, let C := C₀ j; Nonempty C.S.Mode ∧ ((budget j).batches ≤ C.H.serves ∧ (budget j).links * (L j).opens ≤ C.H.spare) ∧
      ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) → (∀ j, (budget j).links ≤ 2 ^ 15) →
    Star.At.Below (Compiler.Joint.court (Other := fun j => (C₀ j).Mode) Note K (member Note s fun j => (node j).service (y j)) lines).world
      ((courtProgram Note K P fun j => (C₀ j).node (L j) (first j) (blank₀ j) trees (budget j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (C₀ j).Mode) told (none, none) fun j => (node j).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (C₀ j).Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  subst same
  intro C Steady node r₀ r idle₀ idle met facts links
  have sits j := troupe_sitsAt (C := C₀ j) (f := f j) (L := L j) (K := at' j) (first := first j) (blank₀ := blank₀ j) (blank := blank j) (trees := trees)
    (budget := budget j) (y := y j) (fits := fits j) (r₀ j) (same% (r j).1) (idle₀ j) (same% (idle j)) (same% (met j)) big (facts j)
  have := refilled_benchAt fewer k Note searches lines most trees C₀ f L first budget blank₀ blank y fits sits links
  exact same% this

set_option maxHeartbeats 3000000 in
open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Seated.bench [Star.At.Given] [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits ε} (k : Proofs.Blind.Seated s P told admits ε) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (other : Fin n → Chair) (T₀ T : ∀ j, (other j).Tables) (u : Fin n → Stamps) (most : n ≤ 16)
    (renews : ∀ j, (other j).Formed ∧ (other j).Renews ∧ ∀ y, (other j).Quiet y) (lines) (y : ∀ j, (other j).Secrets) :
    Star.At.Below (Compiler.Joint.court (Other := fun j => (other j).Tagged) Note K (member Note s fun j => ((other j).stampedNode (T j) (u j)).service ((other j).hold (T j) (u j) (y j))) lines).world
      ((courtProgram Note K P fun j => (other j).stampedNode (T₀ j) (u j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (other j).Tagged) told (none, none) fun j => ((other j).stampedNode (T j) (u j)).tells ((other j).hold (T j) (u j) (y j))))
      (Limits.all (fun i => (who i).admits (Other := fun j => (other j).Tagged) admits fun j => (other j).takesTagged (T j) (y j)) Lifetime.turns asked (2 ^ 64))
      (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  let C j := (other j).stampedTroupe (T j) (u j)
  have steady j T := let k := Chair.steadyTagged (s := other j) T (renews j).1; let N := (other j).stampedNames (u j)
    And.intro (And.intro (k.1.1.named N) (k.1.2.namedLink N)) (And.intro (PairLinks.passes_named N.bound N.guardBound k.2.1) k.2.2)
  have f j T y := (other j).factsStamped T y (u j) (renews j).1 (renews j).2.1
  have := troupe_benchAt fewer k Note searches lines most (trees := 2 ^ 26) (by norm_num) (fun j => (other j).stampedTroupe (T₀ j) (u j)) (fun j => ⟨(C j).W, (C j).tables, (C j).verdict⟩) (fun j => (C j).plans)
    (funext fun j => (other j).samePlans _ _ _) (fun j => (other j).plans.links (other j).papers.pair) (fun j => (other j).linksAt) (fun j => (other j).someTagged) (fun j => (other j).budget)
    (fun j => (other j).hold _ _ ((other j).blank (T₀ j))) (fun j => (other j).hold _ _ ((other j).blank (T j))) (fun j => (other j).hold _ _ (y j)) (fun j => (other j).FitsTagged (T j) (y j))
    (fun j => steady j (T₀ j)) (fun j => steady j (T j)) (fun j => (f j (T₀ j) _).2.1 ((renews j).2.2 _)) (fun j => (f j (T j) _).2.1 ((renews j).2.2 _))
    (fun j => (f j (T j) (y j)).1) (fun j => (f j (T₀ j) (y j)).2.2) fun j => (other j).few_links (renews j).2.1
  exact same% this
end KL.Final
