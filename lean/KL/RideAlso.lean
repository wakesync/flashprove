-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideAlso.lean: a service whose start shows more files keeps its runs, and a service that writes the compiled files out may show roots too. -/
import KL.RideGiven
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride
variable {I J : Interface} {X : Type}
abbrev Interface.also (I : Interface) (X : Type) : Interface := { I with Published := I.Published × X }
/-- The start also shows what is made from the first state. -/
def Service.also (s : Service I) (more : s.State → RandomizedOracleAlgorithm X) : Service (I.also X) :=
  { s with start := s.start.bind fun a => (more a.2.2).bind fun x => .done (a.1, (a.2.1, x), a.2.2) }
def ServiceView.without (v : ServiceView (I.also X)) : ServiceView I := { v with published := v.published.1 }
def Adversary.without : Adversary (I.also X) → Adversary I
  | .stop => .stop
  | .query x next => .query x fun d => (next d).without
  | .sample b next => .sample b fun d => (next d).without
  | .nextBatch next => .nextBatch fun d => (next d).without
  | .askPart i a next => .askPart i a fun d => (next d).without
theorem bounded_without : ∀ (A : Adversary (I.also X)) q p n, A.Bounded q p n → A.without.Bounded q p n
  | .stop, _, _, _, _ => trivial
  | .query _ next, _, _, _, h => ⟨h.1, fun d => bounded_without (next d) _ _ _ (h.2 d)⟩
  | .sample _ next, _, _, _, h | .nextBatch next, _, _, _, h => fun d => bounded_without (next d) _ _ _ (h d)
  | .askPart _ _ next, _, _, _, h => ⟨h.1, h.2.1, fun d => bounded_without (next d) _ _ _ (h.2.2 d)⟩
def Service.Begins (s : Service I) (h : Hash) (Q : Commitment → I.Published → Prop) : Prop := ∀ a ∈ (s.start.run h).support, Q a.1 a.2.1
theorem holds_also {s : Service I} {more : s.State → RandomizedOracleAlgorithm X} {limits P} {Q : Hash → Commitment → I.Published × X → Prop} (k : HoldsInEveryRun s limits P)
    (start : ∀ h, (s.also more).Begins h (Q h)) : HoldsInEveryRun (s.also more) limits fun h v => P h v.without ∧ Q h v.commitment v.published := fun run h view m => by
  obtain ⟨a, u, m⟩ := mem_bind m
  have steps (A : Adversary (I.also X)) : ∀ n (v : ServiceView (I.also X)) σ, v.published.2 = a.2.1.2 → ∀ w ∈ (((s.also more).world.steps run.scheduler A n v σ).run h).support, (w.commitment = v.commitment ∧ w.published = v.published) ∧
      w.without ∈ ((s.world.steps (fun v => run.scheduler { v with published := (v.published, a.2.1.2) }) A.without n v.without σ).run h).support := by
    have both {α β γ : Type} {x : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {g : α → RandomizedOracleAlgorithm γ} {w z} {K : Prop} (m : w ∈ ((x.bind f).run h).support)
        (k : ∀ y, w ∈ ((f y).run h).support → K ∧ z ∈ ((g y).run h).support) : K ∧ z ∈ ((x.bind g).run h).support :=
      let ⟨y, u, m⟩ := mem_bind m; (k y m).imp_right fun v => run_bind .. ▸ (PMF.mem_support_bind_iff ..).2 ⟨y, u, v⟩
    have stop {v w : ServiceView (I.also X)} (m : w ∈ ((pure v : RandomizedOracleAlgorithm _).run h).support) : (w.commitment = v.commitment ∧ w.published = v.published) ∧ w.without ∈ ((pure v.without : RandomizedOracleAlgorithm _).run h).support := by
      cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨⟨rfl, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩
    induction A with
    | «stop» => exact fun _ _ _ _ _ => stop
    | query _ _ ih => exact fun _ _ _ e w m => (ih _ _ _ _ (by exact e) w m :)
    | sample _ _ ih | askPart _ _ _ ih => exact fun _ _ _ e w m => both m fun _ m => (ih _ _ _ _ (by exact e) w m :)
    | nextBatch _ ih =>
      rintro (_ | n) v σ e w m; · exact stop m
      rw [Adversary.without, World.steps, show run.scheduler _ = run.scheduler v from congrArg _ (by rw [← e]; rfl)]
      rw [World.steps] at m
      revert m; cases run.scheduler v; · exact stop
      exact fun m => both m fun _ m => (ih _ _ _ _ (by exact e) w m :)
  obtain ⟨⟨c, p⟩, m'⟩ := steps _ _ _ _ rfl _ m
  refine ⟨?_, c ▸ p ▸ start h a u⟩
  obtain ⟨b, v, u⟩ := mem_bind u; obtain ⟨x, -, rfl⟩ := mem_map_run u
  exact k ⟨_, fun c p => (run.adversary c (p, x)).without, run.batchCount, fun _ => run.fits _, fun c p => bounded_without _ _ _ _ (run.bounded ..), run.few⟩ h _ (run_bind .. ▸ (PMF.mem_support_bind_iff ..).2 ⟨b, v, m'⟩)
end VerifiableInference
namespace FlashProve.Compiler.Ride
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (R : ι → Rider (protocol honest.first).Name Secrets T.Randomness) (l : List ι)
/-- The riders' draws and files. -/
def roots (x : Secrets) (r : T.Randomness) : RandomizedOracleAlgorithm (List Made) := (l.mapM fun i => (R i).own.bind fun o => .done ⟨i, o⟩).bind fun owns => (makeAll honest R x r owns).asExperimentStep
end FlashProve.Compiler.Ride
