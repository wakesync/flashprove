-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.LongExactRequests
import Proofs.Keys.Restore

/-! A run in which the service chooses the mode is a function of a run in which the scheduler
asks for the chosen mode. The latter's view is replayed to find what was asked. -/

noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
namespace Proofs.Relabel
open Proofs.Keys (Extends next_of)
variable {I : Interface} {M F A B C : Type}

abbrev wider (I : Interface) (M F : Type) : Interface := { I with Mode := M, BatchString := F }

variable (down : Batch M → Batch I.Mode) (up : Batch M → Shown I → Shown (wider I M F)) (strip : Shown (wider I M F) → Shown I)
  (sch : ServiceView (wider I M F) → Option (Batch M))

def forget (v : ServiceView (wider I M F)) : ServiceView I := { v with batches := v.batches.map strip }

def below : Adversary (wider I M F) → ServiceView (wider I M F) → Adversary I
  | .stop, _ => .stop
  | .query x k, v => .query x fun d => below (k d) { v with trace := v.trace ++ [(x, d)] }
  | .sample b k, v => .sample b fun d => below (k d) { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch k, v => (sch v).elim .stop fun b => .nextBatch fun s => below (k (up b s)) { v with batches := v.batches ++ [up b s] }
  | .ask i a k, v => .ask i a fun e => below (k e) { v with asks := v.asks ++ [(i, a, e)] }

def replay (u : ServiceView I) : Adversary (wider I M F) → ServiceView (wider I M F) → ServiceView (wider I M F)
  | .stop, v => v
  | .query x k, v => u.trace[v.trace.length]?.elim v fun e => replay u (k e.2) { v with trace := v.trace ++ [(x, e.2)] }
  | .sample _ k, v => u.randomSamples[v.randomSamples.length]?.elim v fun d =>
    replay u (k (Fin.ofNat _ d)) { v with randomSamples := v.randomSamples ++ [d] }
  | .nextBatch k, v => (sch v).elim v fun b => u.batches[v.batches.length]?.elim v fun s =>
    replay u (k (up b s)) { v with batches := v.batches ++ [up b s] }
  | .ask i a k, v => u.asks[v.asks.length]?.elim v fun e => replay u (k e.2.2) { v with asks := v.asks ++ [(i, a, e.2.2)] }

theorem below_bounded (adv : Adversary (wider I M F)) : ∀ v q p s, adv.Bounded q p s → (below up sch adv v).Bounded q p s := by
  induction adv with
  | stop => intros; trivial
  | query x k ih => exact fun v q p s b => ⟨b.1, fun d => ih d _ _ _ _ (b.2 d)⟩
  | sample x k ih => exact fun v q p s b d => ih d _ _ _ _ (b d)
  | ask x what k ih => exact fun v q p s b => ⟨b.1, b.2.1, fun d => ih _ _ _ _ _ (b.2.2 _)⟩
  | nextBatch k ih =>
    intro v q p s b; rw [below]
    cases sch v
    exacts [trivial, fun d => ih _ _ _ _ _ (b _)]

theorem stuck (v adv) : replay up sch (forget strip v) adv v = v := by
  cases adv <;> simp [replay, forget]
  cases sch v <;> rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The world `W` answers as `V` does, at the chosen modes. -/
structure Under (V : World m (wider I M F)) (W : World m I) (φ : V.State → W.State) : Prop where
  start : W.start = (fun r => (r.1, r.2.1, φ r.2.2)) <$> V.start
  draw : W.draw = V.draw
  query : ∀ s x, W.query (φ s) x = (fun r => (r.1, φ r.2)) <$> V.query s x
  bitCheck : ∀ s x a, W.ask (φ s) x a = (fun r => (r.1, φ r.2)) <$> V.ask s x a
  batch : ∀ s b, ∃ z : m (Shown I × V.State), V.batch s b = (fun r => (up b r.1, r.2)) <$> z ∧ W.batch (φ s) (down b) = (fun r => (r.1, φ r.2)) <$> z ∧
    z = (fun r => (strip (up b r.1), r.2)) <$> z

def inner (back : ServiceView I → ServiceView (wider I M F)) (u : ServiceView I) : Option (Batch I.Mode) :=
  if forget strip (back u) = u then (sch (back u)).map down else none

variable {down up strip} (stable : ∀ b s, up b (strip (up b s)) = up b s)
include stable

theorem steps {V : World m (wider I M F)} {W φ} (h : Under down up strip V W φ) (back) (adv : Adversary (wider I M F)) :
    ∀ n v s, (∀ w, Extends (forget strip v) w → back w = replay up sch w adv v) →
    W.steps (inner down strip sch back) (below up sch adv v) n (forget strip v) (φ s) = forget strip <$> V.steps sch adv n v s ∧
      V.steps sch adv n v s = (fun v => back (forget strip v)) <$> V.steps sch adv n v s := by
  have here {v adv} (e : ∀ w, Extends (forget strip v) w → back w = replay up sch w adv v) : back (forget strip v) = v :=
    (e _ ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, rfl, rfl⟩).trans (stuck ..)
  induction adv with intro n v s e
  | stop => simp only [below, World.steps, map_pure, here e, and_self]
  | query x k ih =>
    have step (r : Digest × V.State) := ih r.1 n { v with trace := v.trace ++ [(x, r.1)] } r.2 fun w ⟨a, c⟩ => by
      rw [e w ⟨(next_of a).1, c⟩, replay, show w.trace[v.trace.length]? = _ from (next_of a).2]; rfl
    rw [below, World.steps, World.steps, h.query, bind_map_left, map_bind, map_bind]
    exact ⟨bind_congr fun r => (step r).1, bind_congr fun r => (step r).2⟩
  | sample x k ih =>
    have step (r) := ih r n { v with randomSamples := v.randomSamples ++ [r.val] } s fun w ⟨c, a, d⟩ => by
      rw [e w ⟨c, (next_of a).1, d⟩, replay, show w.randomSamples[v.randomSamples.length]? = _ from (next_of a).2, Option.elim_some, Fin.ofNat_val_eq_self]
    rw [below, World.steps, World.steps, h.draw, map_bind, map_bind]
    exact ⟨bind_congr fun r => (step r).1, bind_congr fun r => (step r).2⟩
  | ask x what k ih =>
    have step (r : Option I.Answer × V.State) := ih r.1 n { v with asks := v.asks ++ [(x, what, r.1)] } r.2 fun w ⟨c, d, g, a, same⟩ => by
      rw [e w ⟨c, d, g, (next_of a).1, same⟩, replay, show w.asks[v.asks.length]? = _ from (next_of a).2]; rfl
    rw [below, World.steps, World.steps, h.bitCheck, bind_map_left, map_bind, map_bind]
    exact ⟨bind_congr fun r => (step r).1, bind_congr fun r => (step r).2⟩
  | nextBatch k ih =>
    rw [below]
    obtain _ | n := n
    · cases sch v <;> simp only [Option.elim, World.steps, map_pure, here e, and_self]
    cases is : sch v with
    | none => simp only [Option.elim, World.steps, is, map_pure, here e, and_self]
    | some b =>
      obtain ⟨z, zV, zW, zz⟩ := h.batch s b
      have step (r : Shown I × V.State) := ih (up b r.1) n { v with batches := v.batches ++ [up b r.1] } r.2 fun w ⟨c, d, a, g⟩ => by
        replace a : (forget strip v).batches ++ [strip (up b r.1)] <+: w.batches := by simpa [forget] using a
        rw [e w ⟨c, d, (next_of a).1, g⟩, replay, is, Option.elim_some,
          show v.batches.length = (forget strip v).batches.length by simp [forget], (next_of a).2, Option.elim_some, stable]
      simp only [Option.elim, World.steps, is, inner, here e, if_true, Option.map_some, zV, zW, bind_map_left, map_bind]
      refine ⟨?_, bind_congr fun r => (step r).2⟩
      conv_lhs => rw [zz, bind_map_left]
      refine bind_congr fun r => Eq.trans ?_ (step r).1
      simp only [stable, forget, List.map_append, List.map_singleton]

omit m in
theorem runs {limits : Limits I.Mode} {admits} (fits : ∀ b : Batch M, admits b.mode (b.members.map (·.1)) → limits.admits (down b).mode ((down b).members.map (·.1)))
    (run : Run (wider I M F) { limits with admits }) :
    ∃ (plain : Run I limits) (back : ServiceView I → ServiceView (wider I M F)), plain.batchCount = run.batchCount ∧
      (∀ u, ∀ c ∈ plain.scheduler u, ∃ v, forget strip v = u ∧ ∃ b ∈ run.scheduler v, down b = c) ∧
      ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (V : World m (wider I M F)) W φ, Under down up strip V W φ →
        let x := V.experiment run.scheduler run.adversary run.batchCount
        let y := W.experiment plain.scheduler plain.adversary plain.batchCount
        y = forget strip <$> x ∧ x = back <$> y := by
  let back (u : ServiceView I) := replay up run.scheduler u (run.adversary u.commitment u.published) { commitment := u.commitment, published := u.published }
  have source u c (k : c ∈ inner down strip run.scheduler back u) : ∃ v, forget strip v = u ∧ ∃ b ∈ run.scheduler v, down b = c := by
    unfold inner at k; split at k
    exacts [⟨_, ‹_›, Option.mem_map.1 k⟩, nomatch k]
  refine ⟨⟨inner down strip run.scheduler back, fun c p => below up run.scheduler (run.adversary c p) { commitment := c, published := p }, run.batchCount,
    fun u c k => ?_, fun c p => below_bounded _ _ _ _ _ _ _ (run.bounded c p), run.few⟩, back, rfl, source, fun m _ _ V W φ h => ?_⟩
  · obtain ⟨v, -, b, t, rfl⟩ := source u c k
    exact fits b (run.fits v b t)
  intro x y
  have step (r : Commitment × I.Published × V.State) := steps run.scheduler stable h back (run.adversary r.1 r.2.1) run.batchCount
    { commitment := r.1, published := r.2.1 } r.2.2 fun w e => by simp only [back, ← e.2.2.2.2.1, ← e.2.2.2.2.2]; rfl
  have one : y = forget strip <$> x := by
    simp only [x, y, World.experiment, h.start, bind_map_left, map_bind]
    exact bind_congr fun r => (step r).1
  refine ⟨one, ?_⟩
  rw [one, Functor.map_map]
  simp only [x, World.experiment, map_bind]
  exact bind_congr fun r => (step r).2

end Proofs.Relabel
