-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwinsCompare
import Statements.Surface.Compare
import Proofs.Bridge.Sim
/-! The earlier notions don't depend on the form of proofs. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge.Recast
theorem distance_map {α β : Type} (f : α → β) (p q : Set α → ℝ≥0∞) : statisticalDistance (fun U => p (f ⁻¹' U)) (fun U => q (f ⁻¹' U)) ≤ statisticalDistance p q :=
  iSup_le fun U => le_iSup (fun U => max (p U - q U) (q U - p U)) (f ⁻¹' U)
section
variable {R Key Y Y' : _} {A : IndexedArgument R Key Y} {A' : IndexedArgument R Key Y'} (e : Y ≃ Y')
def view {X} (v : InstanceView Key X Y) : InstanceView Key X Y' := { v with proofs := v.proofs.map (Prod.map id e) }
def verifier {X} : InstanceVerifier X Y' → InstanceVerifier X Y
  | .stop => .stop
  | .query i n => .query i fun a => verifier (n a)
  | .sample b n => .sample b fun a => verifier (n a)
  | .requestProof n => .requestProof fun x y => verifier (n x (e y))
theorem verifier_bound {X} {V : InstanceVerifier X Y'} : ∀ {t}, V.QueryBound t → (verifier e V).QueryBound t := by
  induction V with
  | stop => exact id
  | query _ _ ih => exact fun h => ⟨h.1, fun a => ih a (h.2 a)⟩
  | sample _ _ ih => exact fun h a => ih a (h a)
  | requestProof _ ih => exact fun h x y => ih _ _ (h _ _)
theorem steps_eq {X W S : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {draw answer} {prove : S → X → W → m (Y × S)} {env} (V : InstanceVerifier X Y') :
    ∀ k (v : InstanceView Key X Y) s, V.steps draw answer (fun s x u => Prod.map e id <$> prove s x u) env k (view e v) s = view e <$> (verifier e V).steps draw answer prove (env ∘ view e) k v s := by
  induction V with
  | stop => exact fun _ _ _ => (map_pure ..).symm
  | query _ _ ih => exact fun k v s => by simp only [verifier, InstanceVerifier.steps, map_bind, ← ih]; rfl
  | sample _ _ ih => exact fun k v s => by simp only [verifier, InstanceVerifier.steps, map_bind, ← ih]; rfl
  | requestProof _ ih =>
    intro k v s; cases k; · exact (map_pure ..).symm
    simp only [verifier, InstanceVerifier.steps, Function.comp]
    rcases env (view e v) with _ | ⟨x, u⟩; · exact (map_pure ..).symm
    simp only [map_bind, bind_map_left, ← ih, view, List.map_append]; rfl
@[reducible] def argument (A : IndexedArgument R Key Y) : IndexedArgument R Key Y' := { A with prove k x u := e <$> A.prove k x u, verify k x y := A.verify k x (e.symm y) }
@[reducible] def simulator (S : IndexSimulator R Key Y) : IndexSimulator R Key Y' := { S with simulateProof s x := Prod.map e id <$> S.simulateProof s x }
theorem commitAndProve {index S α ε ζ} {w} (h : Surface.IsCommitAndProve A ⟨index, fun _ _ _ _ _ => w⟩ S α ε ζ) : Surface.IsCommitAndProve (argument e A) ⟨index, fun _ _ _ _ _ => w⟩ (simulator e S) α ε ζ := by
  refine ⟨fun i x u k => le_of_eq_of_le ?_ (h.1 i x u k), fun a b B => le_of_eq_of_le ?_ (h.2.1 a b ⟨_, B.firstStage, fun s => ⟨Prod.map id e.symm <$> (B.secondStage s).1, Proofs.bound_map' _ (B.secondStage s).2⟩⟩), fun i env fair t k V few => ?_⟩
  · simp only [bind_map_left, Equiv.symm_apply_apply]
  · simp only [trace_map, bind_map_left]; rfl
  obtain ⟨a, b⟩ := h.2.2 i (env ∘ view e) (fun _ => fair _) t k (fun c => verifier e (V c)) fun c => verifier_bound e (few c)
  have p {α β} (f : α → β) (x : RandomizedAlgorithm α) : Prob (f <$> x) = fun U => Prob x (f ⁻¹' U) :=
    funext fun U => MeasureTheory.lintegral_congr fun h => by rw [RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]
  have q {α β} (f : α → β) (x : PMF α) : ⇑(f <$> x).toOuterMeasure = fun U => x.toOuterMeasure (f ⁻¹' U) := funext fun U => PMF.toOuterMeasure_map_apply ..
  refine ⟨le_of_eq_of_le (congrArg₂ statisticalDistance ((congrArg Prob ?_).trans (p _ _)) ((congrArg (fun x : PMF _ => ⇑x.toOuterMeasure) ?_).trans (q _ _))) ((distance_map (view e) ..).trans a),
    ((congrArg (fun x : PMF _ => x.toOuterMeasure _) ?_).trans (congrFun (q (view e) _) _)).trans b⟩
  · rw [map_bind]; refine bind_congr fun (c, s) => Eq.trans ?_ (steps_eq e (V c) k { key := c } ())
    simp only [map_bind, bind_map_left, map_pure]; rfl
  all_goals rw [map_bind]; exact bind_congr fun (c, s) => steps_eq e (V c) k { key := c } s
theorem argument_back : argument e.symm (argument e A) = A := by
  cases A; simp only [argument, Functor.map_map, Equiv.symm_apply_apply, Equiv.symm_symm, id_map']
end
end Statements.Bridge.Recast
namespace FlashProve0160.Recast
abbrev F := FlashProve0160.RandomizedAlgorithm
instance : LawfulMonad F := LawfulMonad.mk' _
  (fun x => by induction x with | done => rfl | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih) | sample i n ih => exact congrArg (RandomizedAlgorithm.sample i) (funext ih)) (fun _ _ => rfl)
  fun x f g => by induction x with | done => rfl | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih) | sample i n ih => exact congrArg (RandomizedAlgorithm.sample i) (funext ih)
theorem run_map {α β} (f : α → β) (x : F α) (h) : (f <$> x).run h = (x.run h).map f := by
  induction x with
  | done => exact (PMF.pure_map ..).symm
  | query i n ih => exact ih _
  | sample i n ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
theorem bound_iff {α β} (f : α → β) (x : F α) : ∀ {t}, (f <$> x).QueryBound t ↔ x.QueryBound t := by
  induction x with
  | done => intro t; cases t <;> rfl
  | query i n ih => intro t; cases t; exacts [.rfl, forall_congr' fun a => ih a]
  | sample i n ih => intro t; cases t <;> exact forall_congr' fun a => ih a
variable {S : ArgumentSystem} {Y' : Type} (e : S.Proof ≃ Y')
@[reducible] def system : ArgumentSystem := { S with Proof := Y', prove w ρ x y := e <$> S.prove w ρ x y, verify C x y π := S.verify C x y (e.symm π) }
theorem sound {ε} (h : Sound S ε) : Sound (system e) ε := h.imp fun _ h a b _ c hc p hp =>
  le_of_eq_of_le (by simp only [bind_map_left]; rfl) (h a b _ c hc (fun s => Prod.map id (Prod.map id e.symm) <$> p s) fun s => (bound_iff ..).2 (hp s))
theorem binding {ε} (h : SoundAndBinding S ε) : SoundAndBinding (system e) ε := h.imp fun _ h a b _ c hc => (h a b _ c hc).imp_left fun h p hp =>
  le_of_eq_of_le (by simp only [bind_map_left]; rfl) (h (fun s => Prod.map id (Prod.map id e.symm) <$> p s) fun s => (bound_iff ..).2 (hp s))
theorem complete {D α} (h : CompleteOn S D α) : CompleteOn (system e) D α := fun w x y a b =>
  le_of_eq_of_le (by simp only [bind_map_left, Equiv.symm_apply_apply]) (h w x y a b)
theorem noProof {U N N'} (k : ∀ π, N π → N' (e π)) (h : HandsOutNoProof S U N) : HandsOutNoProof (system e) U N' := fun w ρ r hash π u m => by
  rw [run_map, ← PMF.mem_support_iff, PMF.mem_support_map_iff] at m
  obtain ⟨π, m, rfl⟩ := m; exact k _ (h w ρ r hash π u m)
theorem budget {b} (h : AtEveryRequest.WithinBudget S b) : AtEveryRequest.WithinBudget (system e) b :=
  let ⟨a, b, c, d, f, g, k⟩ := h; ⟨a, b, c, d, f, g, fun _ _ _ _ => (bound_iff ..).2 (k ..)⟩
def seen (v : View S.Proof) : View Y' := { v with proofs := v.proofs.map (Prod.map id e) }
def asker : MaliciousVerifier Y' → MaliciousVerifier S.Proof
  | .stop => .stop
  | .query i n => .query i fun a => asker (n a)
  | .sample b n => .sample b fun a => asker (n a)
  | .requestProof n => .requestProof fun x y => asker (n x (e y))
theorem asker_bound {V : MaliciousVerifier Y'} : ∀ {t}, V.QueryBound t → (asker e V).QueryBound t := by
  induction V with
  | stop => intro t; cases t <;> exact id
  | query _ _ ih => intro t; cases t; exacts [id, fun h a => ih a (h a)]
  | sample _ _ ih => intro t; cases t <;> exact fun h a => ih a (h a)
  | requestProof _ ih => intro t; cases t <;> exact fun h x y => ih _ _ (h _ _)
theorem real_eq {ch w ρ} (V : MaliciousVerifier Y') : ∀ k v, realSteps (system e) ch w ρ V k (seen e v) = seen e <$> realSteps S (ch ∘ seen e) w ρ (asker e V) k v := by
  induction V with
  | stop => intro k v; cases k <;> rfl
  | query i _ ih => intro k v; cases k <;> exact congrArg (RandomizedAlgorithm.query i) (funext fun a => ih a _ { v with queryLog := v.queryLog ++ [(i, a)] })
  | sample i _ ih => intro k v; cases k <;> exact congrArg (RandomizedAlgorithm.sample i) (funext fun a => ih a _ { v with randomDraws := v.randomDraws ++ [a.val] })
  | requestProof _ ih =>
    intro k v; cases k; · rfl
    rw [realSteps, asker, realSteps, Function.comp_apply]
    rcases ch (seen e v) with _ | r; · rfl
    show (e <$> S.prove w ρ r.1 r.2) >>= _ = seen e <$> (S.prove w ρ r.1 r.2 >>= _)
    rw [map_bind, bind_map_left]
    exact bind_congr fun y => Eq.trans (by simp only [seen, List.map_append]; rfl) (ih r (e y) _ { v with proofs := v.proofs ++ [(r, y)] })
theorem told_eq {T} {M : AtEveryRequest.Simulator S.PublicParameters T S.Proof} {told ch} (V : MaliciousVerifier Y') : ∀ k v s,
    AtEveryRequest.simulatedSteps { M with simulateProof s x t := (M.simulateProof s x t).map (Prod.map e id) } told ch V k (seen e v) s = (AtEveryRequest.simulatedSteps M told (ch ∘ seen e) (asker e V) k v s).map (seen e) := by
  induction V with
  | stop => intro k v s; cases k <;> exact (PMF.pure_map ..).symm
  | query i _ ih => intro k v s; cases k <;> simp only [asker, AtEveryRequest.simulatedSteps, PMF.map_bind, ← ih] <;> rfl
  | sample i _ ih => intro k v s; cases k <;> simp only [asker, AtEveryRequest.simulatedSteps, PMF.map_bind, ← ih] <;> rfl
  | requestProof _ ih =>
    intro k v s; cases k; · exact (PMF.pure_map ..).symm
    simp only [asker, AtEveryRequest.simulatedSteps, Function.comp]
    cases ch (seen e v); · exact (PMF.pure_map ..).symm
    simp only [PMF.map_bind, PMF.bind_map, ← ih, seen, List.map_append]; rfl
theorem simulated_eq {M : Simulator S.PublicParameters S.Proof} {ch} (V : MaliciousVerifier Y') : ∀ k v s,
    simulatedSteps { M with simulateProof s x := (M.simulateProof s x).map (Prod.map e id) } ch V k (seen e v) s = (simulatedSteps M (ch ∘ seen e) (asker e V) k v s).map (seen e) := by
  induction V with
  | stop => intro k v s; cases k <;> exact (PMF.pure_map ..).symm
  | query i _ ih => intro k v s; cases k <;> simp only [asker, simulatedSteps, PMF.map_bind, ← ih] <;> rfl
  | sample i _ ih => intro k v s; cases k <;> simp only [asker, simulatedSteps, PMF.map_bind, ← ih] <;> rfl
  | requestProof _ ih =>
    intro k v s; cases k; · exact (PMF.pure_map ..).symm
    simp only [asker, simulatedSteps, Function.comp]
    cases ch (seen e v); · exact (PMF.pure_map ..).symm
    simp only [PMF.map_bind, PMF.bind_map, ← ih, seen, List.map_append]; rfl
theorem close {ch w k V} {p : PMF (View S.Proof)} {ζ} (h : FlashProve0160.statisticalDistance (FlashProve0160.Prob (realExperiment S (fun c => asker e (V c)) (ch ∘ seen e) w k)) (eventProbability p) ≤ ζ ∧ eventProbability p {v | ¬ v.queryLog.Consistent} = 0) :
    FlashProve0160.statisticalDistance (FlashProve0160.Prob (realExperiment (system e) V ch w k)) (eventProbability (p.map (seen e))) ≤ ζ ∧ eventProbability (p.map (seen e)) {v | ¬ v.queryLog.Consistent} = 0 := by
  have a : realExperiment (system e) V ch w k = seen e <$> realExperiment S (fun c => asker e (V c)) (ch ∘ seen e) w k := by
    simp only [realExperiment, map_bind]; exact bind_congr fun _ => bind_congr fun c => real_eq e _ _ ⟨c, [], [], []⟩
  refine ⟨le_of_eq_of_le (congrArg₂ statisticalDistance (funext fun U => ?_) (funext fun U => PMF.toOuterMeasure_map_apply ..)) ((Statements.Bridge.Recast.distance_map (seen e) ..).trans h.1), (PMF.toOuterMeasure_map_apply ..).trans h.2⟩
  rw [a]; exact MeasureTheory.lintegral_congr fun h => by unfold eventProbability; rw [run_map, PMF.toOuterMeasure_map_apply]
theorem hidesWhere {T H} {told : S.Weights → _ → T} {ζ} (h : AtEveryRequest.ZeroKnowledgeWhere S H told ζ) : AtEveryRequest.ZeroKnowledgeWhere (system e) H told ζ :=
  let ⟨M, h⟩ := h; ⟨{ M with simulateProof s x t := (M.simulateProof s x t).map (Prod.map e id) }, fun w ch fair t V k few => by
    have := close e (h w (ch ∘ seen e) (fun _ => fair _) t _ k fun c => asker_bound e (few c))
    simp only [AtEveryRequest.simulatedExperiment, PMF.map_bind, ← told_eq] at this; exact this⟩
theorem hidesOn {D ζ} (h : ZeroKnowledgeOn S D ζ) : ZeroKnowledgeOn (system e) D ζ :=
  let ⟨M, h⟩ := h; ⟨{ M with simulateProof s x := (M.simulateProof s x).map (Prod.map e id) }, fun w ch fair t V k few => by
    have := close e (h w (ch ∘ seen e) (fun _ => fair _) t _ k fun c => asker_bound e (few c))
    simp only [simulatedExperiment, PMF.map_bind, ← simulated_eq] at this; exact this⟩
theorem system_back : system (S := system e) e.symm = S := by
  cases S; simp only [system, Functor.map_map, Equiv.symm_apply_apply, Equiv.symm_symm, id_map']
end FlashProve0160.Recast
