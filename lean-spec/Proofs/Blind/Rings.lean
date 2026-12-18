-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Hands
import Proofs.Blind.RingBelow
import Proofs.JointSource.Court

/-! Sites with ties, and courts, whose simulator runs other provers than the service does. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open KL HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Star VerifiableInference Counted
open FlashProve.Compiler.Kits (Sites)
open FlashProve.Compiler.Joint (ownFace)
attribute [local irreducible] FlashProve.Compiler.withSalts

/-- The prover of a tie with its secret, at a node whose randomness is `R`. -/
structure Rig (R : Type) where
  (X Y : Type)
  D : Ridden p128 X Y
  (blank secret : X)
  any : Y
  draws : R → Y
  shape : List ℕ

namespace Rig
variable {R : Type}

abbrev along (a : Rig R) {X : Type} (f : X → a.X) (blank secret : X) : Rig R :=
  ⟨X, a.Y, { a.D with once x := a.D.once (f x), root x := a.D.root (f x), W x := a.D.W (f x), mix x := a.D.mix (f x) }, blank, secret, a.any, a.draws, a.shape⟩

/-- What the implementation asks of the prover. -/
structure Sound (a : Rig R) : Prop where
  each : ∃ S certs tails, a.D.Each S certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)
  big : a.D.B.forest ≤ 2 ^ 26
  small : a.D.B.guess a.D.H ≤ 1 / 2 ^ 381
  light : a.D.B.toils false 32

/-- Both provers are parts of one. -/
def Kin (a b : Rig R) : Prop := ∃ (c : Rig R) (X X' : Type) (f : X → c.X) (f' : X' → c.X) (u v u' v' : _), c.Sound ∧ c.along f u v = a ∧ c.along f' u' v' = b

variable {n m k : ℕ} (node : Fin n → Node ℕ) (nodeOf : Fin k → Fin n) (stockOf : Fin k → Fin m) (maker : Fin m → Fin k) (a : ∀ e, Rig (node (nodeOf e)).T.Randomness)

abbrev star : Compiler.Star ℕ :=
  ⟨n, m, k, node, fun j => (a (maker j)).D.stockBy (a _).blank, fun e => (a e).D.bondBy ((a e).blank, (a e).any), nodeOf, stockOf⟩

abbrev hands (own : ∀ i, (node i).Secrets) : (star node nodeOf stockOf maker a).Secrets :=
  ⟨own, fun j => (a (maker j)).secret, fun e r d => ((a e).secret, (a e).draws r, KL.Final.Tied.retape (a e).shape d)⟩

abbrev files (own : ∀ i, (node i).Secrets) : (∀ i, (node i).T.Randomness) → RandomizedOracleAlgorithm ((Fin m → Posted) × (Fin k → List Bytes)) :=
  (star node nodeOf stockOf maker a).files (hands node nodeOf stockOf maker a own)
end Rig

variable {Tail : Type} [Fintype Tail] [Nonempty Tail]

abbrev handedSites (S : Sites ℕ Tail) (h : ∀ i, (S.node i).Secrets → Hand (S.node i)) (x blank : ∀ i, (S.node i).Secrets)
    (admits : ∀ i, (S.node i).T.Mode → List ClientRequest → Prop) : Sites ℕ Tail :=
  { S with node i := handed (S.node i) (h i) (· = x i) (blank i) (admits i) }

open Compiler.Joint in
theorem ring_two (S : Sites ℕ Tail) (h x blank admits) {y} (L : (handedSites S h x blank admits).Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks)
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
      Below (Compiler.Joint.above (K := S.toKits) (Kits.real y) y shows lists more) (Compiler.Joint.above (K := S.toKits) (Kits.feigned y) S.blank shows lists more)
        (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    let A := handedSites S h x blank admits
    Below (I := (nodes S.node).also ((Fin m → Posted) × (Fin k → List Bytes))) (Compiler.Joint.service A (Rig.files A.node nodeOf stockOf maker a x) x).world
      ((Compiler.Joint.program S L.first (Rig.files S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank)).world (leakOfAll fun i => (A.node i).tells (x i)))
      (Limits.all (fun i => (A.node i).takes) b q p)
      (ε + 2 * Compiler.Joint.bondError (Rig.star S.node nodeOf stockOf maker a₀) (2 ^ 25) (1 / 2 ^ 180) (1 / 2 ^ 381)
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
  have key := ring_below (S := B) (T := T) (nodeOf := nodeOf) (z := z) (z' := z₀) (y := y) ⟨L.first, L.fresh, L.counts, L.only, L.each⟩ good
    ⟨fun j => Ridden.stockGoodBy (each (maker j)) (sound _).big _, fun e => Ridden.bondGoodBy (each e) (sound e).big _ (sound e).small (sound e).light,
      roots.shapes, roots.few, roots.apart, roots.form⟩ sided sided₀ ready ready₀ shown first near
  rw [show (fun i => (A.node i).tells (x i)) = fun i => (B.node i).tells (some (x i)) from funext₂ fun _ => fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl]
  exact key

open Compiler.Joint in
theorem unjoin_below {Note Mode Files : Type} {n r} {K : Fin r → Stock} {s : Service (ownFace Mode Files ℕ)} {P : Program (ownFace Mode Files ℕ) _ _}
    (node : Fin n → Node ℕ) (h : ∀ j, (node j).Secrets → Hand (node j)) (y blank : ∀ j, (node j).Secrets)
    (V V' : ∀ j, (node j).Secrets → Prop) (a a' : ∀ j, (node j).T.Mode → List ClientRequest → Prop) {lines told limits ε}
    (near : Below (Compiler.Joint.court Note K (member Note s fun j => (joined (node j) (h j) (V j) (a j)).service (some (y j))) lines).world
      ((courtProgram Note K P fun j => joined (node j) (h j) (V j) (a j)).world
        (leakOfAll fun i => (who i).told told (none, none) fun j => (joined (node j) (h j) (V j) (a j)).tells (some (y j)))) limits ε) :
    Below (Compiler.Joint.court Note K (member Note s fun j => (handed (node j) (h j) (V' j) (blank j) (a' j)).service (y j)) lines).world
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

/-- What a court asks of its first member and of the program that stands for it. -/
structure Staged [Lifetime] {Mode Files : Type} (s : Service (ownFace Mode Files ℕ)) (P : Star.Program (ownFace Mode Files ℕ) (Option (List Bool × List ℕ)) (Option (List ℕ)))
    (told : VerifiableInference.Batch Mode → Option (List Bool × List ℕ) × Option (List ℕ)) (admits : Mode → List ClientRequest → Prop) (copies : ℕ) : Prop where
  meet : Nonempty (Star.Meet s P (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns)
  turns : (∀ σ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, (P.batch σ m r a).QueryBound (3 * 2 ^ 53)
  near : ∀ q ≤ Lifetime.turns * 2 ^ 56, Star.Below s.world (P.world told) ⟨admits, Lifetime.turns, q, 2 ^ 64⟩ (copies * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157)

open Compiler.Joint in
theorem Staged.court [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (k : Proofs.Blind.Staged s P told admits copies) (Note : Type) {n r} {K : Fin r → Stock}
    (searches : KL.Final.Searches K) (lines) {node : Fin n → Node ℕ} {y : ∀ j, (node j).Secrets} (valid : ∀ j, (node j).honest.Valid (y j)) (most : n ≤ 16)
    (good : ∀ j, ∃ a b z o, Nonempty ((node j).Good ⟨a, (node j).budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z o (2 ^ 54)) ∧ (node j).budget.links ≤ 2 ^ 15 ∧
      z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51) :
    Below (Compiler.Joint.court Note K (member Note s fun j => (node j).service (y j)) lines).world
      ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told told (none, none) fun j => (node j).tells (y j)))
      (Limits.all (fun i => (who i).admits admits fun j => (node j).takes) Lifetime.turns asked (2 ^ 64)) (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) :=
  (court_upTo fewer (Note := Note) (K := K) (node := node) (ε := copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157) k.meet.some k.turns
    (fun q le run E => (k.near q le run E).trans (add_le_add le_rfl (by gcongr <;> first | (split <;> norm_num) | norm_num))) valid ⟨most, searches.few⟩ good searches.good lines).1

end Proofs.Blind
