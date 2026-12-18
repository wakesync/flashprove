-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysFixed.lean: a step at a fixed hash function, and the steps of the kits' drawn service written out. -/
import KL.KeyedGRunKitsKeys
import KL.KeyedGRunBelow
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
section
variable {α β : Type} (h : Hash)
/-- The draws alone, with the hash function's answers put in. -/
def fixed : RA α → RA α
  | .done a => .done a
  | .query x k => fixed (k (h x))
  | .sample b k => .sample b fun r => fixed (k r)
theorem fixed_bind (f : α → RA β) : ∀ a : RA α, fixed h (a.bind f) = (fixed h a).bind fun y => fixed h (f y)
  | .done _ => rfl
  | .query _ k => fixed_bind f (k _)
  | .sample _ k => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun r => fixed_bind f (k r))
theorem fixed_step : ∀ d : DeterministicOracleAlgorithm α, fixed h d.asExperimentStep = .done (d.evaluate h)
  | .done _ => rfl
  | .query _ k => fixed_step (k _)
theorem fixed_quiet : ∀ a : RA α, a.QueryBound 0 → fixed h a = a
  | .done _, _ => rfl
  | .query _ _, q => absurd q (by simp [RandomizedOracleAlgorithm.QueryBound])
  | .sample _ k, q => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun r => fixed_quiet (k r) (q r))
theorem fixed_each : ∀ {n} {α : Fin n → Type} (a : ∀ i, RA (α i)), fixed h (each a) = each fun i => fixed h (a i)
  | 0, _, _ => rfl
  | _ + 1, _, a => by simp only [each, fixed_bind, fixed_each, fixed]
theorem each_then : ∀ {n} {α β : Fin n → Type} (a : ∀ i, RA (α i)) (g : ∀ i, α i → β i), (each fun i => (a i).bind fun y => .done (g i y)) = (each a).bind fun y => .done fun i => g i (y i)
  | 0, _, _, _, _ => congrArg RandomizedOracleAlgorithm.done (funext (·.elim0))
  | _ + 1, _, _, a, g => by
    simp only [each, Ride.assoc, RandomizedOracleAlgorithm.bind]
    rw [each_then (fun i => a (Fin.succ i)) fun i => g (Fin.succ i)]
    simp only [Ride.assoc, RandomizedOracleAlgorithm.bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext (Fin.cases rfl fun _ => rfl))))
end
open AsRun.Proof Keyed.Proof.Hides in
theorem derive_fixed {A A' B α β : Type} {t : A → A'} {D : Derivation (A' ⊕ Empty)} (h : Hash) (G : β → α) : ∀ (a : RA α) (b : RA β) kept (n : (blind B t D).Notes), n.any isTurn = false → (fixed h a = b.bind fun z => .done (G z)) →
    Coupled (((blind B t D).derive a kept n).run h) ((D.derive b kept (seen t n)).run h) fun y z => y.1 = G z.1 ∧ z.2 = (y.2.1, seen t y.2.2)
  | .done a, .done b, kept, n, _, e => fun _ f g k => (PMF.pure_bind ..).trans ((k (a, kept, n) (b, kept, seen t n) ⟨RandomizedOracleAlgorithm.done.inj e, rfl⟩).trans (PMF.pure_bind ..).symm)
  | .done _, .query .., _, _, _, e | .done _, .sample .., _, _, _, e | .sample .., .done _, _, _, _, e | .sample .., .query .., _, _, _, e => nomatch e
  | .query x next, b, kept, n, c, e => by
    have := derive_fixed (t := t) (D := D) h G (next (h x)) b kept (.asked x (h x) :: n) c e
    erw [show seen t (.asked x (h x) :: n) = seen t n from if_neg (by simp [c])] at this; exact this
  | .sample m next, .sample m' next', kept, n, c, e => fun _ f g k => by
    obtain ⟨rfl, e⟩ := RandomizedOracleAlgorithm.sample.inj e
    simp only [Derivation.derive, Ride.run_bind, PMF.bind_bind]
    refine follow_seen h m _ kept n _ _ _ ?_
    rintro y _ ⟨rfl, u⟩
    exact derive_fixed h G (next y.1) _ _ _ (u.trans c) (congrFun (eq_of_heq e) y.1) _ f g k
namespace Kits
variable {K : Kits} {Drawn : Type}
/-- As Kits.Starts, draw by draw. -/
def Begun (P : K.Provider) (budget : K.Kit → LinkBudget) (draw : RA Drawn) (outset : ∀ model safeguards kit, Drawn → RA (Commitment × List ProofFiles × ((P.service model safeguards kit).within (budget kit)).State)) : Prop :=
  ∀ w s h, ∃ g : P.Randomness → Commitment × K.wholeFace.Published, fixed h (P.whole budget draw outset w s).start = (P.sample.bind fun r => .done ((g r).1, (g r).2, fun kit => ([], P.begin w s r kit), [])) ∧
    ∀ r kit, let one := ((g r).2 kit).2.headD CodeToy.Argument.noFiles
      (P.releaseModel w r kit).evaluate h = (((g r).2 kit).1, one.weights) ∧ (P.releaseSafeguard w s r kit).evaluate h = (one.safeguardCommitment, one.safeguardWeights)
variable {X : Type} {first : DeterministicOracleAlgorithm X} {p : X → K.Provider} {budget : K.Kit → LinkBudget} {draw : RA Drawn}
  {outset : ∀ x model safeguards kit, Drawn → RA (Commitment × List ProofFiles × (((p x).service model safeguards kit).within (budget kit)).State)} {w : K.Model} {s : K.Safeguards}
variable (first p budget draw outset w s) in
abbrev wholeBehind := (Provider.behind first p).whole budget (drawBehind first draw) (outsetBehind first p budget outset) w s
variable (first) in
def lift (x) (σ : ((p x).whole budget draw (outset x) w s).State) : (wholeBehind first p budget draw outset w s).State := (fun kit => ((σ.1 kit).1, ⟨x, (σ.1 kit).2⟩), σ.2)
theorem start_lift : (wholeBehind first p budget draw outset w s).start = first.asExperimentStep.bind fun x => ((p x).whole budget draw (outset x) w s).start.bind fun y => .done (y.1, y.2.1, lift first x y.2.2) := by
  simp only [Provider.whole, Compiler.Kits.together, drawBehind, outsetBehind, Ride.assoc, RandomizedOracleAlgorithm.bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun ν => ?_))
  erw [each_then (outset x w s · ν), Ride.assoc]; rfl
theorem lift_update {x} (σ : ∀ kit, (((p x).service w s kit).within (budget kit)).State) (i a) : Function.update (β := fun kit => (((Provider.behind first p).service w s kit).within (budget kit)).State)
      (fun kit => ((σ kit).1, ⟨x, (σ kit).2⟩)) i (a.1, ⟨x, a.2⟩) = fun kit => ((Function.update σ i a kit).1, ⟨x, (Function.update σ i a kit).2⟩) := funext fun j => by
  by_cases e : j = i
  · subst e; simp only [Function.update_self]
  · simp only [Function.update_of_ne e]
theorem batch_lift (x σ m l) : (wholeBehind first p budget draw outset w s).batch (lift first x σ) m l = (((p x).whole budget draw (outset x) w s).batch σ m l).bind fun y => .done (y.1, y.2.1, lift first x y.2.2) := by
  obtain ⟨kit, m⟩ := m
  simp only [lift, Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Provider.behind, LinkingService.behind]
  split; swap
  · exact congrArg (fun z => RandomizedOracleAlgorithm.done (_, _, z, _)) (lift_update (first := first) σ.1 kit (_, _))
  cases m <;> simp only [bind, pure, Ride.assoc, RandomizedOracleAlgorithm.bind] <;> exact congrArg _ (funext fun _ => congrArg (fun z => RandomizedOracleAlgorithm.done (_, _, z, _)) (lift_update (first := first) σ.1 kit (_, _)))
theorem part_lift (x σ i a) : (wholeBehind first p budget draw outset w s).part (lift first x σ) i a = (((p x).whole budget draw (outset x) w s).part σ i a).bind fun y => .done (y.1, lift first x y.2) := by
  simp only [lift, Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Provider.behind, LinkingService.behind]
  obtain _ | kit := σ.2[i]?; · rfl
  simp only [Option.elim_some]
  cases batchAt (σ.1 kit).1 _ <;> simp only [Option.elim, bind, pure, Ride.assoc, RandomizedOracleAlgorithm.bind]
  · exact congrArg (fun z => RandomizedOracleAlgorithm.done (_, z, _)) (lift_update (first := first) σ.1 kit (_, _))
  · exact congrArg _ (funext fun y => congrArg (fun z => RandomizedOracleAlgorithm.done (_, z, _)) (lift_update (first := first) σ.1 kit ((σ.1 kit).1, y.2)))
theorem asks_behind {n a b Ask ask} {cut : Ask → K.wholeFace.Part → K.wholeFace.Part} (few : first.asExperimentStep.QueryBound n) (k : ∀ x, ((p x).whole budget draw (outset x) w s).AsksAtMost a b 0) :
    ((wholeBehind first p budget draw outset w s).asking ask cut).AsksAtMost (n + a) b 0 := by
  have go {α β : Type} {c : RA α} {f : α → RA β} {P Q} (u : c.Always P) (v : ∀ z, P z → (f z).Always Q) : (c.bind f).Always Q := by
    induction c with
    | done => exact v _ u
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (u d)
  have all {α : Type} (c : RA α) : c.Always fun _ => True := by induction c <;> trivial
  choose Q u v z using k
  refine ⟨fun σ => ∃ x τ, σ = lift first x τ ∧ Q x τ, ?_, ?_, ?_⟩
  · simp only [Service.asking, start_lift]; exact ManyProofsKit.qb_bind few fun x => qb_done (u x) _
  · simp only [Service.asking, start_lift]; exact go (all _) fun x _ => go (v x) fun _ y => ⟨x, _, rfl, y⟩
  rintro _ ⟨x, τ, rfl, q⟩
  simp only [Service.asking, batch_lift, part_lift]
  exact ⟨fun _ _ => ⟨qb_done ((z _ _ q).1 ..).1 _, go ((z _ _ q).1 ..).2 fun _ y => ⟨x, _, rfl, y⟩⟩, fun _ _ => ⟨qb_done (qb_done ((z _ _ q).2 ..).1 _) _,
    go (go (Q := fun y : Option K.wholeFace.Part × (wholeBehind first p budget draw outset w s).State => ∃ x τ, y.2 = lift first x τ ∧ Q x τ) ((z _ _ q).2 ..).2 fun _ y => ⟨x, _, rfl, y⟩) fun _ y => y⟩⟩
end Kits
end KL.Keyed
