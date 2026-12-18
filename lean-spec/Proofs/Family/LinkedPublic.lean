-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.PublicMasters
import Proofs.Family.LinkedLater

/-! Linked provers under reference weights that are committed with published randomness. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Linked
open Statements Proofs.Front Proofs.Core Proofs.Core.At Proofs.Core.Shared Proofs.Extra Proofs.Extra.Deploy Proofs.Extra.Public Proofs.Joint
open Lift.Deployed (eager front rescored)
variable {n : ℕ}
section
variable {P T : Fin (n + 1) → HolographicProtocol} {IsValid chosen} (H : LinkedProvers P T) (secrets) (coins : PublishedRandomness)
theorem outcomes (h keys x) : (linkedProver P T IsValid chosen H secrets coins.run).possibleRuns h keys x ⊆ (linkedProver P T IsValid chosen H secrets).possibleRuns h keys x := by
  rintro _ ⟨n, k, session, rfl, view, m, rfl⟩
  refine ⟨n, k, { session with }, rfl, view, mem_then (fun _ => id) (fun _ => mem_steps ?_ _ _ _ _) _ m, rfl⟩
  rintro ⟨⟨x, a, b, c⟩, m, d⟩ (_ | e) u; · exact fun _ => id
  refine mem_then (fun _ => id) fun _ => mem_then ?_ fun _ _ => id
  cases d; exacts [mem_run _ _ _, fun _ => id]
theorem bounds (a b) (k : (linkedProver P T IsValid chosen H secrets).QueryBound a b) : (linkedProver P T IsValid chosen H secrets coins.run).QueryBound a (b + 2 ^ 45) := by
  refine ⟨k.1, fun keys ⟨⟨x, s, f, c⟩, m, d⟩ t u => ?_⟩
  have := k.2 keys ((x, s, f, c), m, d) t u
  obtain _ | e := t; · exact Keys.bound_mono this (Nat.le_add_right ..)
  refine bound_then (fun _ n => ?_) _ _ this
  cases d; exacts [bound_run _, (Keys.bound_mono · (Nat.le_add_right ..))]
end

attribute [local irreducible] Shared.Stand.Backs Under in
theorem eager_by {n S} {V : Installation n} {m : More V.publicPart S} {y M c secrets Fits run} (fit : Fitted m y M () Fits) {d T t q k ε keys} (near : Backs (classed y) c run M d T t (q + k) ε) (le : k ≤ t)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) : ∀ session : (eager (proversOf m y c) secrets Fits run).Session q k, session.secrets.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + opened q k) := by
  let φ (H : (partsOf m).Provers) (e : H.Tape = RandomTape) := ∀ session : (eager H secrets Fits (e ▸ run)).Session q k, session.secrets.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + opened q k)
  have main : φ (rescored (proversOf m (classed y) c)) rfl := classed_under (y := classed y) (records := ()) ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩ rfl near le made
  exact provers_ext (P := (rescored (proversOf m (classed y) c)).provers) (use := (rescored (proversOf m (classed y) c)).use) (online := (rescored (proversOf m (classed y) c)).onlineProver)
    (P' := (rescored (proversOf m y c)).provers) (use' := (rescored (proversOf m y c)).use) (online' := (rescored (proversOf m y c)).onlineProver) (funext fun | .inl _ | .inr _ => rfl) (Function.hfunext rfl fun _ _ e => by cases e; exact Function.hfunext rfl fun i _ e => by cases e; cases i <;> rfl) .rfl φ main

def Issues (P T : Fin (n + 1) → HolographicProtocol) (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop) (chosen : Fin (n + 1) → ChosenProofBound)
    (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) (coins : PublishedRandomness) : Prop :=
  ∀ given, ∀ H₀ ∈ provers given, ∀ m, ∃ simulator, ∀ secrets : Set _, let secrets := secrets ×ˢ ({m} : Set _); let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
    ((provers secrets).Nonempty → alike.Nonempty) ∧ ∀ H ∈ alike, ∀ t : StepCount, (linkedProver P T IsValid chosen H secrets coins.run).Hides (allIndexers fun i => (P i).generateKeys) simulator t
      fun n _ => if n ≤ 2 ^ 64 then ((∑ i, ((chosen i).links + 1) : ℕ) + 1) * (t : ℕ) / 2 ^ 156 else 1

variable {s : Fin (n + 1) → Seated} {number : Fin (n + 1) → ForBoth ℕ} {chosen} (k : Facts s number chosen) (f : Fill s)
def standing (d : Option (StandFor (install k f).publicPart ⟨0, rfl⟩)) : StatefulSimulator (∀ i, (s i).iop.Keys) Unit (StepOf (s · |>.iop)) (Publication × StepAnswer) :=
  d.elim ⟨Unit, fun _ => pure ((), ()), fun _ _ => none, fun _ _ => pure (((default, .empty), .empty, []), ())⟩ fun d => let S := (front (see (more k f))).simulator (Lift.Deployed.Keys (partsOf (more k f))) d
    ((showing (place number) (parts k f) (s · |>.comparison)).layer _).simulator { S with start u := S.start (both (β := fun i => (parts k f i).translated.iop.Keys) u) }
attribute [local irreducible] Shared.Stand.Backs Under in
theorem hidesBy (y secrets) {run d U t q ε keys} (near : Backs (classed y) 0 (fun _ => run) (·.elim0) d U t (q + t) ε) (got : ∀ h, (allIndexers fun i => (s i).iop.generateKeys).evaluate (HashCore.ZK.ovr U h) = some keys)
    (session : (above (number := place number) (A := parts k f) (T := (s · |>.comparison)) (proversOf (more k f) y 0) f.able secrets run).Session q t) (e : lifted (place number) session.secrets.1 = secretsOf (more k f) y ()) :
    Under U (session.real keys).run (ideal (standing k f (some d)) session keys).run (ε + opened q t) :=
  under session fun low u => eager_by (keys := both keys) (fitted k f y) near le_rfl (fun a => index_both k f (got a)) { low with } (u.trans e)
set_option smartUnfolding false in
theorem standing_eq (f' : Fill s) (D : ∀ K : PublicInstallation _, (∀ j, (K.ties.tie (K.ties.maker j)).sameWeights.reference.Secret) → (Fin K.ties.masters → Arrays Scalar) →
    (Fin K.ties.masters → PublishedRandomness) → Option (StandFor K ⟨0, rfl⟩)) (a b c) : standing k f (D _ a b c) = standing k f' (D _ a b c) := rfl

omit f in
include k in
attribute [local irreducible] Shared.Stand.Backs Under in
theorem issues (coins) : Issues (s · |>.iop) (s · |>.comparison) (fun i x => (s i).c.onTensors.IsValid (weightsOf (s i).c.V x.1) (safeguardOf (s i).c.V x.2)) chosen (provers s number) coins := by
  rintro _ _ ⟨f₀, rfl, -⟩ m
  obtain ⟨D, backed⟩ := Published.published_backed (n := (names number).card) (S := ⟨0, rfl⟩) rfl
  refine ⟨standing k f₀ (D _ (fun _ => m.1) (fun _ => f₀.σ) fun _ => coins), fun secrets => ⟨fun ⟨_, f, _, u⟩ => ⟨_, ⟨{ f with σ := f₀.σ }, rfl, u⟩, .rfl⟩, ?_⟩⟩
  rintro H ⟨⟨g, e, ⟨x, mx⟩, holds⟩, same⟩ t
  let f : Fill s := { g with σ := f₀.σ }
  replace holds : ∀ x ∈ secrets ×ˢ ({m} : Set _), f.Holds number x := holds
  obtain rfl : H = down (number := place number) (A := parts k f) (proversOf (more k f) (held k f (holds x mx)) 0) f.able := by
    subst e; exact (congrArg (fun C => { g.provers number with committer := C }) (eq_of_heq same)).trans (down_eq k f (holds x mx))
  rw [standing_eq k f₀ f]
  refine Family.hides_one (picked 5 (ε := fun q m _ => bound (∑ i, ((chosen i).links + 1)) t (q + m)) (fun _ => index_short k) (fun _ q u j session keys Q short got => ?_) fun q m _ => ?_)
  · unfold bound; dsimp only; split; swap; · exact Under.one le_self_add
    have := t.2.2
    have h := holds _ session.secrets.2
    obtain ⟨d, (at' : _ = _), near⟩ := backed (install k f) ⟨consistent k f, fit k f⟩ (hasQuiet k f) (classed (held k f h)) fun _ => coins
    replace near := near t 0 (·.elim0) Q (q + t) (by omega)
    rw [Fintype.sum_sum_type, show ∑ j : Fin 0, _ = 0 from rfl] at near
    rw [(congrArg (fun z : (s 0).comparison.Safeguard => D (install k f).publicPart (fun _ => z.1) (fun _ => f₀.σ) fun _ => coins) session.secrets.2.2).symm.trans at']
    refine (hidesBy k f (held k f h) _ near got ⟨session.1, session.2, session.3.trans (min_le_right ..), session.4, session.5, session.6, session.7⟩ (lifted_eq ..)).mono ?_
    rw [add_right_comm]
    exact add_le_add (add_le_add le_rfl (opened_le t (by omega) le_rfl)) le_rfl
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [bound, if_pos (by omega)]; exact bound_le _ t)
end Proofs.Linked
