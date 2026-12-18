-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Copyright (c) 2026 James Waters; Copyright (c) 2026 Emile; Apache-2.0) for a part.
Hide/Twin2/Traced.lean: experiments with their last state: Under step by step.
-/
import Hide.Twin2.Exchange
import Hide.Twin2.Overload

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {I : Interface}

/-- World.experiment with the last state. -/
def tracedExperiment {m : Type → Type} [Monad m] (world : World m I) (scheduler : ServiceView I → Option (Batch I.Mode))
    (adversary : Commitment → I.Published → Adversary I) (n : ℕ) : m (ServiceView I × world.State) :=
  world.start >>= fun x => traced world scheduler (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2

theorem tracedExperiment_fst {m : Type → Type} [Monad m] [LawfulMonad m] (world : World m I) (scheduler adversary n) :
    (·.1) <$> tracedExperiment world scheduler adversary n = world.experiment scheduler adversary n := by
  simp only [tracedExperiment, map_bind]
  exact bind_congr fun a => traced_fst world ..

theorem obind_map {α β γ : Type} (p : PMF (Option α)) (f : α → PMF (Option β)) (g : β → γ) :
    (obind p f).map (Option.map g) = obind p fun a => (f a).map (Option.map g) := by
  unfold obind
  rw [PMF.map_bind]
  refine congrArg (PMF.bind p) (funext fun o => ?_)
  cases o with
  | none => exact PMF.pure_map (Option.map g) none
  | some o => rfl

section
variable {below : World (OptionT PMF) I} {above : World PMF I} {φ : below.State → above.State} {inv : below.State → Prop} {ok : Batch I.Mode → Prop}

theorem WorldUnder.traced (h : WorldUnder below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Adversary I) : ∀ n view s, inv s →
      Under ((traced below scheduler adversary n view s).run.map (Option.map fun x => (x.1, φ x.2))) (traced above scheduler adversary n view (φ s)) := by
  have stop (view : ServiceView I) (s : below.State) : Under ((pure (view, s) : OptionT PMF _).run.map (Option.map fun x => (x.1, φ x.2))) (pure (view, φ s)) :=
    (PMF.pure_map (Option.map fun x : ServiceView I × below.State => (x.1, φ x.2)) (some (view, s))).symm ▸ Under.pure _
  induction adversary with
  | stop => exact fun _ view s _ => stop view s
  | query x next ih =>
    intro n view s hs
    simp only [Twin.traced, run_bind, obind_map]
    exact Under.via (h.query s hs x) fun y hy => ih y.1 n _ y.2 (h.queried s hs x y hy)
  | sample b next ih =>
    intro n view s hs
    simp only [Twin.traced, run_bind, obind_map]
    exact Under.bind (h.draw b) fun y _ => ih y n _ s hs
  | askPart i a next ih =>
    intro n view s hs
    simp only [Twin.traced, run_bind, obind_map]
    exact Under.via (h.part s hs i a) fun y hy => ih y.1 n _ y.2 (h.parted s hs i a y hy)
  | nextBatch next ih =>
    intro n view s hs
    cases n with
    | zero => exact stop view s
    | succ n =>
      simp only [Twin.traced]
      cases chosen : scheduler view with
      | none => exact stop view s
      | some b =>
        simp only [Option.elim, run_bind, obind_map]
        exact Under.via (h.batch s hs b (fits view b chosen)) fun y hy => ih y.1 n _ y.2 (h.batched s hs b (fits view b chosen) y hy)

theorem WorldUnder.tracedExperiment (h : WorldUnder below above φ inv ok) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary) (n : ℕ) :
    Under ((tracedExperiment below scheduler adversary n).run.map (Option.map fun x => (x.1, φ x.2))) (tracedExperiment above scheduler adversary n) := by
  simp only [Twin.tracedExperiment, run_bind, obind_map]
  exact Under.via (ψ := fun x : Commitment × I.Published × below.State => (x.1, x.2.1, φ x.2.2)) h.start fun x hx => h.traced fits _ n _ x.2.2 (h.started x hx)

end

end FlashProve.Compiler.Twin
