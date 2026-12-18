-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideLinkHides.lean: the wider honest side meets the premises of the compiler's theorem with links. -/
import KL.RideLink
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {R : ι → Rider (protocol honest.first).Name Secrets T.Randomness} {l : List ι} {later : LinkStrategies protocol Secrets Tape} {budget : LinkBudget}
  {G has leak admits bounds sizes abort moves asks opens} {g : Given honest R G has leak admits bounds sizes abort moves asks}
variable {links} (k : GivenLinks later g links opens)
theorem empty {n i x s members coins r} (run : ((wider honest R).atLink (widerLater honest R later) n).Runs ⟨x, s, ⟨.inr i, members⟩, coins, r⟩ (widerAdmits admits)) : members = [] :=
  run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
variable (g) in
def afterHides {n} (h : (honest.atLink later n).Hides leak admits { bounds with spare := 0 }) :
    ((wider honest R).atLink (widerLater honest R later) n).Hides (widerLeak leak) (widerAdmits admits) { widerBounds bounds abort with spare := 0 } where
  offline := h.offline
  places | .inl m => h.places m | .inr _ => fun _ _ _ => ∅
  online | .inl m => h.online m | .inr _ => fun _ _ _ _ _ => PMF.pure (zeros, [0, 0], [], ())
  abort s := h.abort s + 2 * abort
  commitments := h.commitments
  batch
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.batch ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => by
    obtain rfl := empty run
    have one : (PMF.uniformOfFintype (Fin ((protocol honest.first).model.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
      (congrArg (PMF.map · _) (funext fun j => by have := j.2; have := g.one.1; show _ = 1; omega)).trans (PMF.map_const _ 1)
    intro shown seen
    erw [one]
    simp only [bind, pure, PMF.pure_bind, widerLeak, PMF.pure_apply]
    split
    · exact event_le_one ..
    · next ne => exact event_none fun t _ m => ne m.2.symm
  few | .inl m => h.few m | .inr _ => fun _ _ _ => Nat.zero_le _
  masks
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.masks ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => by
    obtain rfl := empty run
    exact fun _ _ _ _ => ⟨nofun, fun _ _ _ => rfl⟩
  rare := by rw [mean_add', mean_const']; exact add_le_add h.rare le_rfl
  abortOffline x s c k := (h.abortOffline x s c k).trans le_self_add
  abortOnline
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run => (h.abortOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ run).trans le_self_add
  | ⟨_, _, ⟨.inr _, _⟩, _, _⟩, _ => (le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (if_pos rfl))).trans zero_le
  leavesOffline := h.leavesOffline
  leavesOnline
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.leavesOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => KL.unguessable_none fun _ _ => rfl
def widerHidesLinks : (wider honest R).HidesLinks (widerLater honest R later) (widerHides g) links opens where
  after n m := afterHides g (k.hides.after n m)
  abort n m s := add_le_add_left (k.hides.abort n m s) _
  places := k.hides.places
  few := k.hides.few
  law := k.hides.law
  link n m x s a b r shown before := k.hides.link n m x s a b r shown ⟨before.1, before.2, before.3, before.4⟩
  leaves n m x s a b r before := k.hides.leaves n m x s a b r ⟨before.1, before.2, before.3, before.4⟩
include g in
theorem afterForm {n} (f : (honest.atLink later n).Form admits sizes) : ((wider honest R).atLink (widerLater honest R later) n).Form (widerAdmits admits) (widerSizes sizes moves asks) :=
  have more {α : Type} {N : Type} [DecidableEq N] {a : Attempts N α} {o} (h : a.Small o sizes) : a.Small o (widerSizes sizes moves asks) :=
    ⟨h.1, h.2.1, fun τ => ⟨(h.2.2 τ).1.trans (Nat.le_add_right ..), (h.2.2 τ).2.1.trans (Nat.le_add_right ..), (h.2.2 τ).2.2.trans (Nat.le_add_right ..)⟩⟩
  { draws := ⟨f.draws.1, (widerForm g).draws.2⟩
    oneRelease := fun | .inl m => f.oneRelease m | .inr _ => fun _ _ => rfl
    slots := fun | .inl m => (widerForm g).slots (.inl m) | .inr i => (widerForm g).slots (.inr i)
    offline := fun x s c k r m => ⟨(f.offline x s c k r m).1, fun h e => ((f.offline x s c k r m).2 h e).imp_left more⟩
    online := fun
      | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run, t, e => (f.online ⟨x, s, ⟨m, members⟩, coins, r⟩ run t e).imp more fun h a b => qb_mono _ (h a b) (Nat.le_add_right ..)
      | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, run, t, _ => by
        refine ⟨⟨rfl, trivial, fun τ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩, fun _ _ => ?_⟩
        refine FewAlg.queryBound (Q := Any) (step (m := DeterministicOracleAlgorithm) (a := 4 * asks + 12) (P := Any) (step (few_chain ..) (fun _ _ => done trivial) (by omega))
            (fun _ _ => ?_) (Nat.le_add_left ..))
        rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial
    saltsOffline := fun x s coins j replace kind => fresh_to (f.saltsOffline x s coins j replace kind) (fun v => (v.1, fun m : T.Mode ⊕ ι => match m with
      | .inl m => v.2 m
      | .inr i => fun t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩))
      (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl
    saltsOnline := fun
      | .inl m => f.saltsOnline m
      | .inr i => fun x r _ length replace kind => by
        cases kind with
        | seat slot low _ put mem =>
          have := fresh_reel g i x r.1 _ _ (.seat (protocol := oneSlot (protocol honest.first)) slot low _ put mem)
          exact fresh_to this (fun v => (⟨1, zeros, v.1.seat, fun _ _ _ _ => ([0, 0], .done ((), true))⟩, v.2)) (fun _ => rfl) fun _ _ => rfl
        | proof oracle place =>
          refine fresh_to (fresh_reel g i x r.1 _ _ (.proof oracle place)) (fun v => (⟨1, zeros, v.1.seat, fun _ _ _ _ => ([0, 0], .done ((), true))⟩, v.2)) (fun _ => rfl) fun _ _ => Prod.ext (congrArg (Protocol.Prover.mk _ _ _) ?_) rfl
          funext _ _ _ second; cases second <;> rfl }
include k in
theorem widerFormLinks : (wider honest R).FormLinks (widerLater honest R later) links (widerAdmits admits) (widerSizes sizes moves asks) where
  after n m := afterForm (g := g) (k.form.after n m)
  saltsBefore x s coins j replace kind := fresh_to (k.salts x s coins j replace kind) (fun v => (v.1, (fun m : T.Mode ⊕ ι => match m with
      | .inl m => v.2.1.1 m
      | .inr i => fun t _ => wideProver honest (fun i => { R i with attempts := fun _ _ => v.2.1.2 i }) i x (lawOf honest.sample).support_nonempty.choose t), (fun m : T.Mode ⊕ ι => match m with
      | .inl m => v.2.2.1 m
      | .inr i => fun _ t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩), v.2.2.2))
      (fun r => Prod.ext rfl (Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl) (Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl) rfl))) fun _ _ => rfl
  saltsOfLink n m x s coins r j replace kind keeps := fresh_to (k.form.saltsOfLink n m x s coins r j replace kind keeps) (fun v => (v.1, fun m : T.Mode ⊕ ι => match m with
      | .inl m => v.2 m
      | .inr i => fun t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩))
      (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl
end FlashProve.Compiler.Ride
