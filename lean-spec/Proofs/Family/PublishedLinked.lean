-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.LinkedRows
import Proofs.Stated.PublishedLinked

/-! The published protocols run under one reference commitment. -/
noncomputable section
set_option maxRecDepth 100000
namespace Proofs
open Statements Readable Proofs.Front
theorem underRoot (c) : Readable.UnderRoot (fun n : {n : Published // n.family.weights = c} => n.1.family.toRoster) (·.1.family.root) (·.1.family.proofs) :=
  ⟨fun n => ⟨n.1.hasRoot, fun n' => n.1.rootedLike _ (n.2.trans n'.2.symm)⟩, fun n => (n.1.numbers n.1).2.2.2.2.1⟩
variable [Aux]
theorem linkable (n n' : Published) (e : n.number false = n'.number false) : (realizedTwins.seated n).Linkable (realizedTwins.seated n') := by
  have u := underRoot n'.family.weights; have e' : n.family.weights = n'.family.weights := by rwa [n.number_eq, n'.number_eq] at e
  have root := u.oneRoot (·.1.built Aux.files) ⟨n, e'⟩ ⟨n', rfl⟩; have p := u.places (·.1.built Aux.files) ⟨n, e'⟩ ⟨n', rfl⟩
  obtain ⟨⟨_, k, le⟩, -⟩ := realizedTwins.plans n'; cases (Option.ite_none_right_eq_some.1 k).2
  exact ⟨(realized.forms n n' false e).2.1, ⟨root.1, congrArg (drawnKinds listedKinds <| oneTimeScripts ·) root.1, root.2⟩, u.far (·.1.built Aux.files) ⟨n, e'⟩ ⟨n', rfl⟩,
    p.1, p.2.trans (Nat.mul_le_mul_left _ (.trans ((n'.numbers n').2.2.2.2.2.1.trans_eq (congrArg (·.proofs) n'.twin_eq').symm) ((le_min_iff.1 le).1.trans_eq (Counts.serves_eq ..).symm)))⟩
theorem validAt (n : Published) : let c := realized.closed n
    (⟨_, ((publishedProtocols Aux.files).protocol n).IsValid⟩ : Σ P : HolographicProtocol, P.Secrets → ProofRequest → Prop) =
      ⟨(realizedTwins.seated n).iop, fun x => c.onTensors.IsValid (weightsOf c.V x.1) (safeguardOf c.V x.2)⟩ := by
  intro c; classical
  let f {D} (I : KeyedIOP D) : Σ P : HolographicProtocol, P.Secrets → ProofRequest → Prop := ⟨I.iop, fun x => c.onTensors.IsValid (I.weights x.1) (I.safeguard x.2)⟩
  refine .trans ?_ (congrArg f c.separated_eq)
  have sets u : Family.Members (c.explicit (c.claim u) (n ∉ Published.restricted)) False := by
    by_cases m : n ∈ Published.restricted
    exacts [by rw [decide_eq_false (not_not.2 m)]; exact c.bareMembers u not_false (realized.restricted n m), by rw [decide_eq_true m]; exact haveI := realized.whole n m; c.saysMembers u]
  rw [realized.protocol]; generalize n.claim.commitments = u, (realized.claim n).1 = e; generalize n.claim = x at e; subst e
  exact congrArg (Sigma.mk _) (funext₂ fun x r => propext (exists_congr fun y => and_congr_right'
    (@Family.valid_iff (Closed.intake fun _ => c) _ _ _ (Closed.passes (fun _ => c) 0) _ _ _ ((sets u).1.2 x.2)).symm))
theorem ready (n : Published) : (realizedTwins.seated n).Ready := by
  by_cases m : n ∈ Published.restricted; swap; · exact @Seated.ready _ (realized.whole n m) (n.kind.1 m)
  have p := (n.kind.2 m).shown (n.built Aux.files)
  exact Seated.partly _ ((Option.all_eq_true ..).1 ((n.built Aux.files).suite.tied 0).free.1) p.1 p.2
theorem facts {last name chosen number} (k : PublishedSameWeights.RunTogether (last := last) name chosen number) : Linked.Facts (realizedTwins.seated <| name ·) number chosen := by
  have bound i : (realized.closed (name i)).bound = _ := (congrArg (·.bound) (realized.claim (name i)).1).symm
  refine ⟨k.1, (ready <| name ·), fun _ i _ _ _ a b => b a, fun i => ⟨(realized.claim _).2, (bound i ▸ (k.2.1 i).2 :)⟩, fun i j => linkable _ _ (Published.refers _ _ ((k.2.1 i).1.trans (k.2.1 j).1.symm)).2, fun i j g e => ?_⟩
  have e : Published.number (name i) g = Published.number (name j) g := by cases g; exacts [(k.2.2 i j).1 e, (k.2.2 i j).2 e]
  exact ⟨(realized.forms _ _ g e).1, ⟨(Published.built _ _).only g, Published.tails _ _ _ g e⟩, fun u => Published.near _ _ _ (u ▸ e)⟩
omit [Aux] in
theorem Linked.Says.moved {n} {P P' : Fin (n + 1) → Σ P : HolographicProtocol, P.Secrets → ProofRequest → Prop} (e : P = P') {T T' a} {b : T = T'} {chosen number f}
    (k : Says (P' · |>.1) T' (P' · |>.2) chosen number f) : Says (P · |>.1) T (P · |>.2) chosen number (Linked.moved a b f) := by subst e b; exact k
end Proofs

open Proofs Statements
attribute [local irreducible] publishedProtocols sameWeightsProtocols StatefulProver.Hides StatefulProver.QueryBound decides HolographicProtocol.checkAll DeterministicAlgorithm.evaluate HolographicProtocol.DisclosedPass linkedProvers in
theorem Bridged.publishedLinkedProversAreCompleteAndHide : delta% Stated.publishedLinkedProversAreCompleteAndHide := fun files last name chosen number k => by
  letI : Aux := ⟨files⟩
  let P i := (publishedProtocols files).protocol (name i).claim.served
  let T i := sameWeightsProtocols files (name i)
  show Linked.Frugal (P · |>.iop) (T · |>.iop) (linkedProvers files name number).on ∧ (∀ y ∈ (T 0).domain, ∃ x, ((linkedProvers files name number).on {(x, y.safeguard)}).Nonempty) ∧
    Linked.Says (P · |>.iop) (T · |>.iop) (P · |>.IsValid) chosen number (linkedProvers files name number).on
  unfold linkedProvers linkedAt RealizedTwins.linked; dsimp only
  have w := (realizedTwins.plans (name 0)).2
  exact ⟨(Linked.frugal (facts k)).moved, Linked.given_moved (funext (realizedTwins.protocol <| name ·)) fun y m => Linked.given (facts k) w.2 y (w.1 m),
    Linked.Says.moved (funext (validAt <| name ·)) (Linked.secure (facts k) fun _ _ _ => .rfl)⟩
