-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Handed
import Proofs.Blind.Kernel
import Proofs.Blind.Rings

/-! One seat under two choices of tables. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 400000
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proofs.Blind
open scoped Proofs.Blind.Kernel
attribute [local irreducible] FlashProve.Compiler.withSalts

namespace JoinedBy
variable {setup : Setup} {F : Footing setup} {g : Bool}

abbrev rig (t : JoinedBy F g) {x y} (k : t.Matches x y) {R : Type} (draws : R → setup.kernel.Both F.planned) : Rig R :=
  ⟨_, _, t.free, t.blank, t.secret k, (fun _ _ => 0, fun _ _ => 0), draws, [t.told.1.tail - 1, t.told.1.rows - 1]⟩

theorem kin_sum {R X' : Type} (a : Rig R) (once root W mix) (u v : X') {S S' certs tails} (each : a.D.Each S certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    (each' : Ridden.Each (Secrets := X') { a.D with once, root, W, mix } S' certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    (big : a.D.B.forest ≤ 2 ^ 26) (small : a.D.B.guess a.D.H ≤ 1 / 2 ^ 381) (light : a.D.B.toils false 32) :
    a.Kin ⟨X', a.Y, { a.D with once, root, W, mix }, u, v, a.any, a.draws, a.shape⟩ :=
  ⟨⟨a.X ⊕ X', a.Y, { a.D with once := Sum.elim a.D.once once, root := Sum.elim a.D.root root, W := Sum.elim a.D.W W, mix := Sum.elim a.D.mix mix },
    .inr u, .inr v, a.any, a.draws, a.shape⟩, a.X, X', .inl, .inr, a.blank, a.secret, u, v,
    ⟨⟨Sum.elim S S', certs, tails, fun | .inl x => each x | .inr x => each' x⟩, big, small, light⟩, rfl, rfl⟩

theorem rig_kin {W meets} (t₀ : JoinedBy F g) (t : JoinedBy ⟨F.plans, W, meets, F.passes⟩ g) (same : t.root = t₀.root ∧ t.plans = t₀.plans ∧ t.request = t₀.request ∧ t.labels = t₀.labels)
    {x₀ y₀ x y} (k₀ : t₀.Matches x₀ y₀) (k : t.Matches x y) {R : Type} (draws : R → setup.kernel.Both F.planned) : (t₀.rig k₀ draws).Kin (t.rig k draws) := by
  let b := t.rig k draws
  have e := each t
  obtain ⟨root, plans, request, _, _, _, _, _, _, _, labels, _⟩ := t
  obtain ⟨rfl, rfl, rfl, rfl⟩ : root = _ ∧ plans = _ ∧ request = _ ∧ labels = _ := same
  cases g <;> exact kin_sum (t₀.rig k₀ draws) b.D.once b.D.root b.D.W b.D.mix b.blank b.secret (each t₀) e (forest_le t₀) (freeFacts t₀).2.1 (freeFacts t₀).2.2.1
end JoinedBy

namespace Chair
theorem samePlans (s : Chair) (T T' : s.Tables) (made) : (s.stampedTroupe T made).plans = (s.stampedTroupe T' made).plans := by cases s <;> rfl

abbrev TieBy.rig {s : Chair} {T g} (t : s.TieBy T g) {x y} (k : t.joined.Matches x y) : Rig (s.cast.S.Both s.planned × Salts) := t.joined.rig k fun r => t.draws r.1

theorem TieBy.kin {s : Chair} {T₀ T g} (t₀ : s.TieBy T₀ g) (t : s.TieBy T g)
    (same : t.joined.root = t₀.joined.root ∧ t.joined.plans = t₀.joined.plans ∧ t.joined.request = t₀.joined.request ∧ t.joined.labels = t₀.joined.labels)
    {x₀ y₀ x y} (k₀ : t₀.joined.Matches x₀ y₀) (k : t.joined.Matches x y) : (t₀.rig k₀).Kin (t.rig k) := by
  obtain ⟨s, b, T₀, g, t₀⟩ := t₀
  cases t with
  | mk _ _ _ _ t => exact JoinedBy.rig_kin (F := s.member.footing T₀) (W := (s.member.footing T).tables) (meets := (s.member.footing T).meets) t₀ t same k₀ k _
end Chair

open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Staged.joined [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (lines) (most : n ≤ 16) (node : Fin n → Star.Node ℕ) (parts : ∀ j, PartsAt (node j))
    (y : ∀ j, (node j).Secrets) (fits : ∀ j, (node j).T.Mode → List ClientRequest → Prop) (sits : ∀ j, Proofs.Blind.Sits (node j) (parts j) (y j) (fits j)) (links : ∀ j, (node j).budget.links ≤ 2 ^ 15) :
    let real j := (parts j).node (node j).budget
    Star.Below (Compiler.Joint.court (Other := fun j => (node j).T.Mode) Note K (member Note s fun j => (real j).service (y j)) lines).world
      ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told (Other := fun j => (node j).T.Mode) told (none, none) fun j => (real j).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (node j).T.Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  choose h V blank e good using sits
  obtain rfl := funext e
  have near := k.court fewer Note searches lines (node := fun j => Proofs.Blind.joined (node j) (h j) (· = y j) (fits j)) (y := fun j => some (y j)) (fun _ => rfl) most fun j =>
    let ⟨a, b, o, g⟩ := good j; ⟨a, b, _, o, g, links j, by norm_num⟩
  have := unjoin_below node h y blank (fun j => (· = y j)) V fits (fun _ _ _ => True) near
  exact same% this

/-- The service and its leak are those of other hands for the node. -/
def Stands (B : Star.Node ℕ) (Z : Service (Ride.Linked B.T.Mode ℕ)) (tells : VerifiableInference.Batch (Option B.T.Mode) → Option (List Bool × List ℕ) × Option (List ℕ))
    (fits : B.T.Mode → List ClientRequest → Prop) : Prop := ∃ P y, Proofs.Blind.Sits B P y fits ∧ Z = (P.node B.budget).service y ∧ tells = (P.node B.budget).tells y

section
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (f : C.Filling) (L : PairLinks) (first : C.Mode) (blank₀ blank : C.Secrets) (trees : ℕ) (budget : LinkBudget) (y : C.Secrets)
def refilledService : Service (Ride.Linked C.Mode ℕ) := ((C.refilled f).node L first blank trees budget).service y
def refilledTells : VerifiableInference.Batch (Option C.Mode) → Option (List Bool × List ℕ) × Option (List ℕ) := ((C.refilled f).node L first blank trees budget).tells y

theorem stands_of {fits : C.Mode → List ClientRequest → Prop} (k : Proofs.Blind.Sits (C.node L first blank₀ trees budget) ((C.refilled f).node L first blank trees budget).parts y fits) :
    Stands (C.node L first blank₀ trees budget) (refilledService C f L first blank trees budget y) (refilledTells C f L first blank trees budget y) fits :=
  ⟨_, _, k, rfl, funext fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl⟩
end

open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Staged.stands [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (lines) (most : n ≤ 16) (node : Fin n → Star.Node ℕ) (Z : ∀ j, Service (Ride.Linked (node j).T.Mode ℕ)) (tells : ∀ j, _) (fits : ∀ j, _)
    (stands : ∀ j, Stands (node j) (Z j) (tells j) (fits j)) (links : ∀ j, (node j).budget.links ≤ 2 ^ 15) :
    Star.Below (Compiler.Joint.court (Other := fun j => (node j).T.Mode) Note K (member Note s Z) lines).world
      ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told (Other := fun j => (node j).T.Mode) told (none, none) tells))
      (Limits.all (fun i => (who i).admits (Other := fun j => (node j).T.Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  choose parts y sits a b using stands
  obtain rfl := funext a
  obtain rfl := funext b
  exact k.joined fewer Note searches lines most node parts y fits sits links

open Compiler.Joint hiding Seat court in
theorem refilled_bench [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type) {n r} {K : Fin r → Star.Stock}
    (searches : Searches K) (lines) (most : n ≤ 16) (trees : ℕ) {I : Fin n → Type} (C : ∀ j, Troupe p128 (I j)) (f : ∀ j, (C j).Filling) (L : Fin n → PairLinks)
    (first : ∀ j, (C j).Mode) (budget : Fin n → LinkBudget) (blank₀ blank y : ∀ j, (C j).Secrets) (fits : ∀ j, (C j).Mode → List ClientRequest → Prop)
    (sits : ∀ j, Proofs.Blind.Sits ((C j).node (L j) (first j) (blank₀ j) trees (budget j)) (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).parts (y j) (fits j))
    (links : ∀ j, (budget j).links ≤ 2 ^ 15) :
    Star.Below (Compiler.Joint.court (Other := fun j => (C j).Mode) Note K (member Note s fun j => (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).service (y j)) lines).world
      ((courtProgram Note K P fun j => (C j).node (L j) (first j) (blank₀ j) trees (budget j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (C j).Mode) told (none, none) fun j => (((C j).refilled (f j)).node (L j) (first j) (blank j) trees (budget j)).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (C j).Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  have := k.stands fewer Note searches lines most (fun j => (C j).node (L j) (first j) (blank₀ j) trees (budget j))
    (fun j => refilledService (C j) (f j) (L j) (first j) (blank j) trees (budget j) (y j)) (fun j => refilledTells (C j) (f j) (L j) (first j) (blank j) trees (budget j) (y j)) fits
    (fun j => stands_of (C j) (f j) (L j) (first j) (blank₀ j) (blank j) trees (budget j) (y j) (sits j)) links
  exact same% this

open Compiler.Joint hiding Seat court in
theorem troupe_bench [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type) {n r} {K : Fin r → Star.Stock}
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
    Star.Below (Compiler.Joint.court (Other := fun j => (C₀ j).Mode) Note K (member Note s fun j => (node j).service (y j)) lines).world
      ((courtProgram Note K P fun j => (C₀ j).node (L j) (first j) (blank₀ j) trees (budget j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (C₀ j).Mode) told (none, none) fun j => (node j).tells (y j)))
      (Limits.all (fun i => (who i).admits (Other := fun j => (C₀ j).Mode) admits fun j => (Limits.withLinks ⟨fits j, 0, 0, 0⟩).admits) Lifetime.turns asked (2 ^ 64))
      (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  subst same
  intro C Steady node r₀ r idle₀ idle met facts links
  have sits j := troupe_sits (C := C₀ j) (f := f j) (L := L j) (K := at' j) (first := first j) (blank₀ := blank₀ j) (blank := blank j) (trees := trees)
    (budget := budget j) (y := y j) (fits := fits j) (r₀ j) (same% (r j).1) (idle₀ j) (same% (idle j)) (same% (met j)) big (facts j)
  have := refilled_bench fewer k Note searches lines most trees C₀ f L first budget blank₀ blank y fits sits links
  exact same% this

set_option maxHeartbeats 3000000 in
open Compiler.Joint hiding Seat court in
theorem _root_.Proofs.Blind.Staged.bench [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type)
    {n r} {K : Fin r → Star.Stock} (searches : Searches K) (other : Fin n → Chair) (T₀ T : ∀ j, (other j).Tables) (u : Fin n → Stamps) (most : n ≤ 16)
    (renews : ∀ j, (other j).Formed ∧ (other j).Renews ∧ ∀ y, (other j).Quiet y) (lines) (y : ∀ j, (other j).Secrets) :
    Star.Below (Compiler.Joint.court (Other := fun j => (other j).Tagged) Note K (member Note s fun j => ((other j).stampedNode (T j) (u j)).service ((other j).hold (T j) (u j) (y j))) lines).world
      ((courtProgram Note K P fun j => (other j).stampedNode (T₀ j) (u j)).world
        (leakOfAll fun i => (who i).told (Other := fun j => (other j).Tagged) told (none, none) fun j => ((other j).stampedNode (T j) (u j)).tells ((other j).hold (T j) (u j) (y j))))
      (Limits.all (fun i => (who i).admits (Other := fun j => (other j).Tagged) admits fun j => (other j).takesTagged (T j) (y j)) Lifetime.turns asked (2 ^ 64))
      (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  let C j := (other j).stampedTroupe (T j) (u j)
  have steady j T := let k := Chair.steadyTagged (s := other j) T (renews j).1; let N := (other j).stampedNames (u j)
    And.intro (And.intro (k.1.1.named N) (k.1.2.namedLink N)) (And.intro (PairLinks.passes_named N.bound N.guardBound k.2.1) k.2.2)
  have f j T y := (other j).factsStamped T y (u j) (renews j).1 (renews j).2.1
  have := troupe_bench fewer k Note searches lines most (trees := 2 ^ 26) (by norm_num) (fun j => (other j).stampedTroupe (T₀ j) (u j)) (fun j => ⟨(C j).W, (C j).tables, (C j).verdict⟩) (fun j => (C j).plans)
    (funext fun j => (other j).samePlans _ _ _) (fun j => (other j).plans.links (other j).papers.pair) (fun j => (other j).linksAt) (fun j => (other j).someTagged) (fun j => (other j).budget)
    (fun j => (other j).hold _ _ ((other j).blank (T₀ j))) (fun j => (other j).hold _ _ ((other j).blank (T j))) (fun j => (other j).hold _ _ (y j)) (fun j => (other j).FitsTagged (T j) (y j))
    (fun j => steady j (T₀ j)) (fun j => steady j (T j)) (fun j => (f j (T₀ j) _).2.1 ((renews j).2.2 _)) (fun j => (f j (T j) _).2.1 ((renews j).2.2 _))
    (fun j => (f j (T j) (y j)).1) (fun j => (f j (T₀ j) (y j)).2.2) fun j => (other j).few_links (renews j).2.1
  exact same% this
end KL.Final
