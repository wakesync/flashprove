-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Plans
import Proofs.Sites.Main

open scoped Proofs.Conditions

/-! Sites with framings serve, and make few queries. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
abbrev Statements.CoServices.Labellings (J : Statements.CoServices) : Type := J.publicPart.Labellings
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open Proofs.Witnesses (src)
open Proofs.Wrapper (SameViews)
open FlashProve.Compiler (Kits.outset endRule)
variable {J : CoServices} (x : J.Labellings) (secrets : J.Secrets) (c : Fin (J.last + 1))

def framesOf : Frames J := ⟨fun i => .framed (x.own i), fun i j g e => by have := x.same i j g e; cases g <;> exact this⟩

abbrev innerWith : Service (jointInterface J.iop) := innerBy c (framesOf x) secrets

theorem inner_serves_with [J.Total] (t asks) : HoldsInEveryRun (innerWith x secrets c) { J.limits secrets t with asks } (J.ServesWithBelow secrets x) :=
  byKernel% (serves_by (framesOf x) secrets c t asks)

attribute [local irreducible] drawSalts withWorkFallback CoServices.draw HonestProvers.startWith inOrder RandomizedAlgorithm.QueryBound in
omit x secrets in
theorem asks_started {P : Fin J.count → HolographicProtocol} (H : ∀ i, HonestProvers (P i)) {links : Fin J.count → Prop} (cheap : ∀ i, Keys.Cheap (H i) (links i))
    (linked : ∀ i, links i) (fit : J.Fit) (budget : Fin J.count → ChosenProofBound) (secrets : ∀ i, (P i).Secrets) (f : _ → ∀ i, (H i).Tape × Salts → (H i).Tape × Salts) :
    Keys.Asks (Service.together (fun i => (H i).renewingService (budget i) (secrets i)) (J.draw >>= fun shared => inOrder fun i => (H i).startWith (secrets i) (f shared i)))
      (2 ^ 70) (5 * 2 ^ 53) := by
  have start := Keys.bound_bind (bound_draw J) fun shared => bound_inOrder fun i => bound_startWith (cheap i) (secrets i) (f shared i)
  exact asks_together (Z := fun i => (H i).renewingService (budget i) (secrets i)) (Keys.bound_mono start (by have := count_le fit; omega))
    fun i => (cheap i).renewing (linked i) _ _

theorem inner_asks_with (fit : J.Fit) (c) : Keys.Asks (innerWith x secrets c) (2 ^ 70) (5 * 2 ^ 53) :=
  byKernel% (asks_started (fun i => (J.provers secrets c i).labelled (x.own i)) (links := fun i => KL.Klv.honestLinks ((J.member i).verifierDescription.contents 0).schedules ((J.member i).proverDescription.contents 0))
    (fun i => byKernel% (cheap_framed (J.tables c i) (.inr (J.member i).proverDescription.accepted) (J.member i).alone (secrets.scoresToTry i) (x.own i)))
    (fun i => (J.member i).renews.1) fit (fun i => (J.member i).bound) secrets.own
    fun shared i => withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i))

end Proofs.Framing
