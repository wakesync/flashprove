-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftLayer
import Proofs.Goals.ExtraRunning
import Proofs.Keys.Keyed

/-! Sessions that are sessions with another prover, and provers that are drawn at the start. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At
section
variable {Keys K X W W' Pf State State' : Type}

/-- Other states and witnesses. -/
theorem steps_map (φ : State → State') (ω : X → W' → W) {answer answer' make} {make' : State' → X → W' → PMF (Pf × State')} (a : ∀ s q, answer' (φ s) q = (answer s q).map fun r => (r.1, φ r.2))
    (b : ∀ s x u, make' (φ s) x u = (make s x (ω x u)).map fun r => (r.1, φ r.2)) (env : InstanceView K X Pf → Option (X × W')) (V : InstanceVerifier X Pf) :
    ∀ r v s, V.steps uniform answer' make' env r v (φ s) = V.steps uniform answer make (fun v => (env v).map fun y => (y.1, ω y.1 y.2)) r v s := by
  induction V with
  | stop => intros; simp only [InstanceVerifier.steps]
  | query _ _ ih => intro r v s; simp only [InstanceVerifier.steps, bind, a, PMF.bind_map]; exact congrArg _ (funext fun d => ih ..)
  | sample _ _ ih => intro r v s; simp only [InstanceVerifier.steps, bind]; exact congrArg _ (funext fun d => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v s <;> simp only [InstanceVerifier.steps]
    rcases env v with _ | ⟨y, u⟩; · rfl
    simp only [Option.map_some, bind, b, PMF.bind_map]; exact congrArg _ (funext fun d => ih ..)

def asTree (env : InstanceView K X Pf → Option (X × W)) : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → Tree X W Pf (InstanceView K X Pf)
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query x next, r, v => .query x fun a => asTree env (next a) r { v with trace := v.trace ++ [(x, a)] }
  | .sample b next, r, v => .sample b fun a => asTree env (next a) r { v with randomDraws := v.randomDraws ++ [a.val] }
  | .requestProof next, r + 1, v => (env v).elim (.stop v) fun y => .prove y.1 y.2 fun π => asTree env (next y.1 π) r { v with proofs := v.proofs ++ [(y.1, π)] }
theorem asTree_seen (answer) (make : State → X → W → PMF (Pf × State)) (env) (V : InstanceVerifier X Pf) : ∀ r (v w : InstanceView K X Pf) s,
    V.steps uniform answer make env r v s = ((asTree env V r v).seen answer make w s).map (·.1) := by
  induction V with
  | stop => intro r v w s; simp only [InstanceVerifier.steps, asTree, Tree.seen, PMF.pure_map]; rfl
  | query _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, asTree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | sample _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, asTree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v w s <;> simp only [InstanceVerifier.steps, asTree]; · exact Eq.symm (PMF.pure_map ..)
    rcases env v with _ | ⟨y, u⟩; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, bind, Tree.seen, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
theorem asTree_fine {Ok : List X → X → W → Prop} {env : InstanceView K X Pf → Option (X × W)} (ok : ∀ v y u, env v = some (y, u) → Ok (v.proofs.map (·.1)) y u) (V : InstanceVerifier X Pf) :
    ∀ n r k v, V.QueryBound n → r ≤ k → (asTree env V r v).Fine Ok n k (v.proofs.map (·.1)) := by
  induction V with
  | stop => exact fun _ _ _ _ _ _ => trivial
  | query x _ ih => exact fun n r k v a b => ⟨a.1, fun d => ih d _ r k { v with trace := v.trace ++ [(x, d)] } (a.2 d) b⟩
  | sample _ _ ih => exact fun n r k v a b d => ih d _ r k { v with randomDraws := v.randomDraws ++ [d.val] } (a d) b
  | requestProof _ ih =>
    rintro n (_ | r) k v a b; · trivial
    rw [asTree]
    rcases d : env v with _ | ⟨y, u⟩; · trivial
    exact ⟨by omega, ok _ _ _ d, fun π => by simpa using ih y π n r (k - 1) { v with proofs := v.proofs ++ [(y, π)] } (a _ _) (by omega)⟩

variable {Z : StatefulProver Keys K X Pf} {n k : ℕ} (session : Z.Session n k)
def asPlay : Play Z (InstanceView K X Pf) n k :=
  ⟨session.secrets, fun c => asTree session.environment (session.verifier c) session.proofs { key := c }, fun c => asTree_fine session.fair _ _ _ _ { key := c } (session.bounded c) session.few⟩
theorem asPlay_real (keys h) : (session.real keys).run h = ((asPlay session).real keys h).map (·.1) := by
  rw [run_real, Play.real, PMF.map_bind]; exact congrArg _ (funext fun _ => asTree_seen ..)
theorem asPlay_ideal (S keys h) : (ideal S session keys).run h = ((asPlay session).ideal S keys h).map (·.1) := by
  rw [run_ideal, Play.ideal, PMF.map_bind]; exact congrArg _ (funext fun _ => asTree_seen ..)

/-- The same verifier, with other secrets and witnesses. -/
def moved {Y : StatefulProver Keys K X Pf} (x : Y.Secrets) (ω : X → Z.Witness → Y.Witness) (ok : ∀ l y u, Z.Admits session.secrets l y u → Y.Admits x l y (ω y u)) : Y.Session n k :=
  ⟨x, session.proofs, session.few, session.verifier, session.bounded, fun v => (session.environment v).map fun y => (y.1, ω y.1 y.2), fun v _ _ e => by
    obtain ⟨y, d, ⟨⟩⟩ := Option.map_eq_some_iff.1 e; exact ok _ _ _ (session.fair v _ _ d)⟩
theorem moved_ideal {Y : StatefulProver Keys K X Pf} {x : Y.Secrets} {ω ok} (S keys h) : (ideal S session keys).run h = (ideal S (moved session x ω ok) keys).run h := by
  rw [run_ideal, run_ideal]; exact congrArg _ (funext fun _ => steps_map id ω (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => Eq.symm (PMF.map_id _)) ..)

omit session in
theorem drawn_real {m} {Z : Fin (m + 1) → StatefulProver Keys K X Pf} (session : (StatefulProver.mixed Z).Session n k) (keys h) :
    (session.real keys).run h = (uniform m).bind fun i => ((moved session (session.secrets i) (fun _ u => u i) fun _ _ _ a => a i).real keys).run h := by
  simp only [run_real]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun i => (congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ?_)))))
  exact steps_map (State' := Σ i, (Z i).State) (⟨i, ·⟩) (fun _ (u : ∀ i, (Z i).Witness) => u i) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => RandomizedAlgorithm.run_bind ..) ..
end

variable {P P' : Type} {Keys K X Pf : P → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))} {S : ∀ pp, StatefulSimulator (Keys pp) (K pp) (X pp) (Pf pp)} {N : P → ℕ} {ζ : ℕ → ℕ → ℝ≥0∞}

/-- **The same simulators serve**, if each session runs as one with the provers below. -/
theorem hides_same {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} (f : P' → P) {Z' : ∀ pp, StatefulProver (Keys (f pp)) (K (f pp)) (X (f pp)) (Pf (f pp))} (zk : StatefulProver.ZeroKnowledge index Z S N ζ)
    (each : ∀ pp n k (session : (Z' pp).Session n k) keys, ∃ x ω ok, ∀ h, (index (f pp)).evaluate h = some keys → (session.real keys).run h = ((moved (Y := Z (f pp)) session x ω ok).real keys).run h) :
    StatefulProver.ZeroKnowledge (fun pp => index (f pp)) Z' (fun pp => S (f pp)) (fun pp => N (f pp)) ζ :=
  hides_ofPlays f zk id (fun _ => 0) (fun _ _ => le_rfl) fun pp _ _ session keys => let ⟨_, _, _, e⟩ := each pp _ _ session keys
    ⟨asPlay _, fun h u => ⟨(e h u).trans (asPlay_real ..), (moved_ideal ..).trans (asPlay_ideal ..)⟩⟩

theorem hides_drawn {m : P → ℕ} {Z : ∀ pp, Fin (m pp + 1) → StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)}
    (zk : StatefulProver.ZeroKnowledge (Parameters := Σ pp, Fin (m pp + 1)) (index ·.1) (fun x => Z x.1 x.2) (S ·.1) (N ·.1) ζ) : StatefulProver.ZeroKnowledge index (fun pp => .mixed (Z pp)) S N ζ := by
  refine hides_iff.2 fun n₀ n₁ n₂ k picker => iSup_le fun E => ?_
  let below : ParameterAdversary (Parameters := Σ pp, Fin (m pp + 1)) (Keys ·.1) (fun x => (Z x.1 x.2).Session n₂ (min k (N x.1))) n₀ n₁ := ⟨picker.1 >>= fun x => .sample (m x.1) fun i => pure ⟨⟨x.1, i⟩, fun keys => ⟨(x.2 keys).1 >>= fun c =>
    pure ((asPlay (moved c (c.secrets i) (fun _ u => u i) fun _ _ _ a => a i)).pad {v | some ⟨x.1, keys, c, v⟩ ∈ E}).session, bound_bind (n := 0) (x.2 keys).2 fun _ => trivial⟩⟩, bound_bind (n := 0) picker.2 fun _ _ => trivial⟩
  have z := (le_iSup _ {y | y.elim (none ∈ E) (Odd ·.2.2.2.randomDraws.length)}).trans (hides_iff.1 zk n₀ n₁ _ k below)
  have event {α : Type} (p : PMF α) (E : Set α) : p.toOuterMeasure E = (p.map (· ∈ E)).toOuterMeasure {won | won} := by rw [PMF.toOuterMeasure_map_apply]; rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;>
    refine MeasureTheory.lintegral_congr fun h => (event ..).trans (.trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm) <;>
    erw [run_picker picker _ h (Option.elim · _ _), run_picker below _ h (Option.elim · _ _)] <;>
    simp only [below, RandomizedAlgorithm.run_bind, PMF.bind_bind, PMF.map_bind, Option.elim_none, Option.elim_some, pure, RandomizedAlgorithm.run, PMF.pure_bind] <;>
    refine congrArg _ (funext fun x => ?_) <;> rcases e : (index x.1).evaluate h with _ | keys <;>
    simp only [Option.elim_none, Option.elim_some, PMF.pure_map, PMF.map_bind, Set.mem_setOf_eq, PMF.bind_const] <;> rw [PMF.bind_comm (PMF.uniformOfFintype _)] <;> refine congrArg _ (funext fun c => ?_)
  · rw [drawn_real, PMF.bind_bind]
    exact congrArg _ (funext fun i => Eq.symm ((Play.real_pad ..).trans (by rw [asPlay_real, PMF.bind_map]; rfl)))
  · refine (PMF.bind_const (uniform (m x.1)) _).symm.trans (congrArg _ (funext fun i => Eq.symm ((Play.ideal_pad ..).trans ?_)))
    rw [moved_ideal c (x := c.secrets i) (ω := fun _ u => u i) (ok := fun _ _ _ a => a i), asPlay_ideal, PMF.bind_map]; rfl

theorem _root_.Proved.mixingPreservesGuarantees : delta% Statements.Goal.mixingPreservesGuarantees := by
  refine fun m Z => ⟨fun pp => ⟨?_, fun a b few => ⟨fun _ x => Keys.bound_sample.2 fun i => bound_bind (n := 0) ((few i).1 _ _) fun _ => trivial,
    fun _ ⟨i, _⟩ _ _ => bound_bind (n := 0) ((few i).2 ..) fun _ => trivial⟩⟩, fun _ _ _ _ => hides_drawn⟩
  rintro h keys _ _ ⟨n, k, session, rfl, v, seen, rfl⟩
  rw [drawn_real] at seen
  obtain ⟨i, -, seen⟩ := (PMF.mem_support_bind_iff ..).1 seen
  exact Set.mem_iUnion.2 ⟨i, n, k, _, rfl, v, seen, rfl⟩

end Proofs.Extra.Lift
