-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModesKit.lean: soundness moves along a map of prompts that reads the proof. -/
import FaceProof.AdaptiveEachMove
import Face.RoundCalls
import Face.WithoutWork
import Face.IopLayout
namespace KL
open VerifiableInference FlashProve FlashProve.Compiler MeasureTheory
open scoped ENNReal

variable {P P' : Type} (f : P → List Token → List Token) (g : P → P')
/-- The same prover at mapped prompts and proofs; the map of a prompt reads the proof. -/
def mapBy : AdaptiveProverEach P → AdaptiveProverEach P'
  | .stop => .stop
  | .query x next => .query x fun d => mapBy (next d)
  | .sample b next => .sample b fun d => mapBy (next d)
  | .send p o π next => .send (f π p) o (g π) fun d => mapBy (next d)
def mapOne : AdaptiveProver P → AdaptiveProver P'
  | .stop => .stop
  | .query x next => .query x fun d => mapOne (next d)
  | .sample b next => .sample b fun d => mapOne (next d)
  | .send p o π next => .send (f π p) o (g π) fun d => mapOne (next d)

open AdaptiveProverEach
theorem mapBy_bound : ∀ {a : AdaptiveProverEach P} {q n : ℕ}, a.Bound q n → (mapBy f g a).Bound q n
  | .stop, _, _, _ => by cases ‹ℕ› <;> trivial
  | .query _ _, _, _, h => let ⟨q', e, h⟩ := bound_query.1 h; bound_query.2 ⟨q', e, fun d => mapBy_bound (h d)⟩
  | .sample _ _, _, _, h => bound_sample.2 fun d => mapBy_bound (bound_sample.1 h d)
  | .send _ _ _ _, _, _, h => let ⟨n', e, h⟩ := bound_send.1 h; bound_send.2 ⟨n', e, fun d => mapBy_bound (h d)⟩

theorem sendAll_mapOne (o : List Token) (π : P) : ∀ (vs : List (List Token)) (rest : List Bool → AdaptiveProver P),
    mapOne f g (sendAll o π vs rest) = sendAll o (g π) (vs.map (f π)) fun bs => mapOne f g (rest bs)
  | [], _ => rfl
  | v :: vs, rest => congrArg (AdaptiveProver.send (f π v) o (g π)) (funext fun b => sendAll_mapOne o π vs fun bs => rest (b :: bs))

theorem flat_mapBy {vA vB : List Token → List (List Token)} (hvar : ∀ π p, vA (f π p) = (vB p).map (f π)) :
    ∀ a : AdaptiveProverEach P, mapOne f g (a.flat vB) = (mapBy f g a).flat vA
  | .stop => rfl
  | .query x next => congrArg (AdaptiveProver.query x) (funext fun d => flat_mapBy hvar (next d))
  | .sample b next => congrArg (AdaptiveProver.sample b) (funext fun d => flat_mapBy hvar (next d))
  | .send p o π next => by
    show mapOne f g (sendAll o π (vB p) fun bs => flat vB (next bs)) = sendAll o (g π) (vA (f π p)) fun bs => flat vA (mapBy f g (next bs))
    rw [sendAll_mapOne, hvar]
    exact congrArg _ (funext fun bs => flat_mapBy hvar (next bs))

variable {A B : ArgumentSystem} (prompt : B.Proof → List Token → List Token) (proof : B.Proof → A.Proof)
theorem interact_mapOne (h : Hash) (c : Commitment) (same : ∀ p o π, (B.verify c p o π).evaluate h = (A.verify c (prompt π p) o (proof π)).evaluate h) :
    ∀ (a : AdaptiveProver B.Proof) (E E' : Set (List (List Token × List Token × Bool))),
      (∀ r r', (∀ e ∈ r, ∃ π, (prompt π e.1, e.2) ∈ r') → r ∈ E → r' ∈ E') →
      eventProbability ((B.interact c a).run h) E ≤ eventProbability ((A.interact c (mapOne prompt proof a)).run h) E'
  | .stop, _, _, imp => ManyProofsKit.ep_pure_le (imp [] [] nofun)
  | .query x next, E, E', imp => interact_mapOne h c same (next (h x)) E E' imp
  | .sample _ next, E, E', imp => ManyProofsKit.ep_bind_le fun d => interact_mapOne h c same (next d) E E' imp
  | .send p o π next, E, E', imp => by
    show eventProbability (((B.verify c p o π).asExperimentStep.bind fun a => (B.interact c (next a)).bind fun r => .done ((p, o, a) :: r)).run h) E ≤
      eventProbability (((A.verify c (prompt π p) o (proof π)).asExperimentStep.bind fun a =>
        (A.interact c (mapOne prompt proof (next a))).bind fun r => .done ((prompt π p, o, a) :: r)).run h) E'
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_bind (a := (A.verify ..).asExperimentStep),
      ManyProofsKit.run_step, PMF.pure_bind, ← same, ep_map, ep_map]
    exact interact_mapOne h c same _ _ _ fun r r' all m => imp (_ :: r) (_ :: r') (List.forall_mem_cons.2
      ⟨⟨π, List.mem_cons_self⟩, fun e q => (all e q).imp fun _ => List.mem_cons_of_mem _⟩) m

/-- SoundAdaptiveAtEachWith.move, where the map of a prompt reads the proof. -/
theorem moveBy {cA cB vA vB} {ε : ℕ → ℕ → ℝ≥0∞}
    (hvar : ∀ π p, vA (prompt π p) = (vB p).map (prompt π))
    (same : ∀ h c p o π, (B.verify c p o π).evaluate h = (A.verify c (prompt π p) o (proof π)).evaluate h)
    {eA : Commitment → QueryLog → Option A.Weights} {eB : Commitment → QueryLog → Option B.Weights}
    (claim : ∀ c log p o π w, eA c log = some w → cA w (prompt π p) o → ∃ w', eB c log = some w' ∧ cB w' p o)
    (sound : SoundAdaptiveAtEachWith A eA cA vA ε) : SoundAdaptiveAtEachWith B eB cB vB ε := by
  intro cq pq n St com hc prover hp
  refine le_trans (lintegral_mono fun h => ?_) (sound cq pq n St com hc (fun s => mapBy prompt proof (prover s)) fun s => mapBy_bound _ _ (hp s))
  show eventProbability ((com.withQueryLog.bind fun x => (B.interactEach vB x.1.1 (prover x.1.2)).bind fun r => .done (eB x.1.1 x.2, r)).run h) _ ≤
    eventProbability ((com.withQueryLog.bind fun x => (A.interactEach vA x.1.1 (mapBy prompt proof (prover x.1.2))).bind fun r => .done (eA x.1.1 x.2, r)).run h) _
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ManyProofsKit.ep_bind_le fun x => ?_
  rw [ep_map, ep_map, interactEach_flat, interactEach_flat, ← flat_mapBy prompt proof hvar]
  refine interact_mapOne prompt proof h _ (same h _) _ _ _ ?_
  rintro r r' all ⟨p, o, mem, bad⟩
  obtain ⟨π, m⟩ := all _ mem
  exact ⟨prompt π p, o, m, fun ⟨w, hw, hc⟩ => bad (claim _ _ _ _ π w hw hc)⟩

/-! ## A layout without work -/

def idle (layout : Iop.Layout) : Iop.Layout := { layout with work := fun _ => 0 }
theorem dress_idle {Name α : Type} (layout : Iop.Layout) (v : Iop.Verifier Name α) : ∀ i j k, (v.dress layout i j k).withoutWork = v.dress (idle layout) i j k := by
  induction v with
  | accept | reject => exact fun _ _ _ => rfl
  | message _ _ ih => exact fun i j k => congrArg (Rounds.message _) (funext fun m => ih m i j k)
  | oracle _ _ _ ih => exact fun i j k => congrArg (Rounds.oracle _ _) (ih _ j k)
  | query _ _ _ ih => exact fun i j k => congrArg (Rounds.query _ _ _) (funext fun m => ih m i j _)
  | toss count next ih =>
    intro i j k
    have toss : Rounds.withoutWork ((layout.cells j).elim (.coins count fun c => (next c).dress layout i (j + 1) k)
        fun cell => .draw ((List.range count).map cell) fun c => (next c).dress layout i (j + 1) k) = (Iop.Verifier.toss count next).dress (idle layout) i j k := by
      show _ = (layout.cells j).elim (Rounds.coins count fun c => (next c).dress (idle layout) i (j + 1) k)
        fun cell => Rounds.draw ((List.range count).map cell) fun c => (next c).dress (idle layout) i (j + 1) k
      cases layout.cells j
      exacts [congrArg (Rounds.coins _) (funext fun c => ih c _ _ _), congrArg (Rounds.draw _) (funext fun c => ih c _ _ _)]
    rw [← toss]
    conv_lhs => unfold Iop.Verifier.dress
    dsimp only
    split <;> rfl

def idleScheme {Name : Type} (layout : Iop.SchemeLayout Name) : Iop.SchemeLayout Name := { layout with proof := fun linking second => idle (layout.proof linking second) }
variable {Weights Safeguard Verdict : Type} (iop : Iop.Protocol Weights Safeguard Verdict) (layout : Iop.ProtocolLayout iop.Name)
def idleAll : Iop.ProtocolLayout iop.Name :=
  { layout with model := idleScheme layout.model, safeguard := idleScheme layout.safeguard, online := fun options => idle (layout.online options) }

theorem scheme_idle {Name Secret : Type} (scheme : Iop.Scheme Name Secret) (layout : Iop.SchemeLayout Name) :
    (scheme.dress layout).salted.withoutWork = (scheme.dress (idleScheme layout)).salted := by
  have : (fun string options => ((scheme.dress layout).rounds string options).withoutWork) = (scheme.dress (idleScheme layout)).rounds := by
    funext string options
    show Rounds.withoutWork (ite _ _ _) = ite _ _ _
    split
    exacts [congrArg (Rounds.query _ _ _) (funext fun _ => dress_idle ..), rfl]
  exact congrArg (fun rounds => ({ (scheme.dress layout).salted with rounds } : Committed Name Secret)) this

theorem laidOut_idle : (iop.laidOut layout).withoutWork = iop.laidOut (idleAll iop layout) := by
  have a := scheme_idle iop.model layout.model
  have b : ((iop.safeguard.map (·.dress layout.safeguard)).map Committed.salted).map (·.withoutWork) =
      (iop.safeguard.map (·.dress (idleScheme layout.safeguard))).map Committed.salted := by
    cases iop.safeguard
    exacts [rfl, congrArg some (scheme_idle ..)]
  have c : (fun string options data data' => ((iop.online string options data data').dress (layout.online options) 0 0 0).withoutWork) =
      fun string options data data' => (iop.online string options data data').dress (idle (layout.online options)) 0 0 0 := by
    funext string options data data'
    exact dress_idle ..
  have := congr (congr (congrArg (fun model safeguard rounds => ({ iop.laidOut layout with model, safeguard, rounds } : Protocol Weights Safeguard Verdict)) a) b) c
  exact this
end KL
