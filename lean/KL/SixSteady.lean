-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SixSteady.lean: services without memory, wrapper by wrapper, where each turn is followed by the ask for its openings. -/
import KL.SixCore
import KL.BitsGame
import KL.OnceCopies
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open Function FlashProve FlashProve.Compiler Ride Star Kits
variable {n : ℕ}
section
variable {S M O S' M' O' κ : Type} {step : S → M → List ClientRequest → PMF (O × S)} {step' : S' → M' → List ClientRequest → PMF (O' × S')} {who : M → Fin n} {renews : M → Bool} {budget : Fin n → LinkBudget} {first : S → Prop}
theorem Memoryless.mono {first' : S → Prop} (g : Memoryless step who renews budget first) (le : ∀ σ, first' σ → first σ) : Memoryless step who renews budget first' := let ⟨L, a, b⟩ := g; ⟨L, a, fun σ k => b σ (le σ k)⟩
theorem Memoryless.lift (g : Memoryless step who renews budget first) (π : S' → S) (known : S' → κ) (inv : S' → Prop) (mode : κ → M' → M) (out : κ → M' → O → O') (next : S' → M' → O × S → S') {who' renews'} {first' : S' → Prop}
    (eq : ∀ σ m l, inv σ → step' σ m l = (step (π σ) (mode (known σ) m) l).map fun y => (out (known σ) m y.1, next σ m y))
    (keeps : ∀ σ m l, inv σ → ∀ y ∈ (step (π σ) (mode (known σ) m) l).support, inv (next σ m y) ∧ π (next σ m y) = y.2 ∧ known (next σ m y) = known σ)
    (roles : ∀ c m, who (mode c m) = who' m ∧ renews (mode c m) = renews' m) (begins : ∀ σ, first' σ → inv σ ∧ first (π σ)) : Memoryless step' who' renews' budget first' := by
  obtain ⟨L, a, b⟩ := g
  refine ⟨fun k j c σ τ => inv σ ∧ inv τ ∧ known σ = known τ ∧ L k j c (π σ) (π τ), ⟨?_, ?_, ?_⟩, fun σ u k => ⟨(begins σ u).1, (begins σ u).1, rfl, b _ (begins σ u).2 k⟩⟩
  · rintro i j c σ τ m l ⟨u, v, e, k⟩ is lt r
    obtain ⟨x, y⟩ := a.same _ l k ((roles (known σ) m).1.trans is) lt ((roles ..).2.trans r)
    rw [eq σ m l u, eq τ m l v, ← e]
    refine ⟨?_, fun z p => ?_⟩
    · have := congrArg (PMF.map (out (known σ) m)) x
      simp only [PMF.map_comp] at this ⊢; exact this
    replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p; obtain ⟨p₁, p₂, p₃⟩ := keeps σ m l u z p
    exact ⟨p₁, v, p₃, p₂ ▸ y z p⟩
  · rintro k j c σ τ m l ⟨u, v, e, x⟩ ne z p
    rw [eq σ m l u] at p; replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p; obtain ⟨p₁, p₂, p₃⟩ := keeps σ m l u z p
    exact ⟨p₁, v, p₃.trans e, p₂ ▸ a.other _ l x ((roles ..).1 ▸ ne) z p⟩
  rintro i j c σ τ m ⟨u, v, e, k⟩ is lt r
  obtain ⟨F, μ, f, g, x, y, z⟩ := a.renew _ k ((roles (known σ) m).1.trans is) lt ((roles ..).2.trans r)
  refine ⟨F, μ, fun t => (out (known σ) m (f t).1, next σ m (f t)), fun t => (out (known τ) m (g t).1, next τ m (g t)), by rw [eq σ m _ u, x, PMF.map_comp]; rfl, by rw [eq τ m _ v, ← e, y, PMF.map_comp]; rfl, fun t p => ?_⟩
  obtain ⟨p₁, p₂, p₃⟩ := keeps σ m [] u (f t) (x ▸ (PMF.mem_support_map_iff ..).2 ⟨t, p, rfl⟩)
  obtain ⟨q₁, q₂, q₃⟩ := keeps τ m [] v (g t) (e ▸ y ▸ (PMF.mem_support_map_iff ..).2 ⟨t, p, rfl⟩)
  exact ⟨p₁, q₁, p₃.trans (e.trans q₃.symm), p₂ ▸ q₂ ▸ z t p⟩
end
variable {I : Interface}
/-- A turn, and the ask for its part. The number counts the turns. -/
def Service.turn (s : Service I) (ask : I.Ask) (h : Hash) (σ : s.State × ℕ) (m : I.Mode) (l : List ClientRequest) : PMF ((I.BatchFile × (ℕ → I.Package) × Option I.Part) × s.State × ℕ) :=
  ((s.batch σ.1 m l).run h).bind fun y => ((s.part y.2.2 σ.2 ask).run h).map fun p => ((y.1, y.2.1, p.1), p.2, σ.2 + 1)
def Service.EvenFrom (s : Service I) (ask : I.Ask) (who : I.Mode → Fin n) (renews : I.Mode → Bool) (budget : Fin n → LinkBudget) (first : Hash → s.State → Prop) : Prop :=
  ∀ h, Memoryless (s.turn ask h) who renews budget fun σ => σ.2 = 0 ∧ first h σ.1
/-- The same service with another start. -/
def Service.restart (s : Service I) (start : RandomizedOracleAlgorithm (Commitment × I.Published × s.State)) : Service I := { s with start }
def Service.started (s : Service I) (h : Hash) (σ : s.State) : Prop := ∃ y ∈ (s.start.run h).support, y.2.2 = σ
abbrev Service.Even (s : Service I) (ask : I.Ask) (who : I.Mode → Fin n) (renews : I.Mode → Bool) (budget : Fin n → LinkBudget) : Prop := s.EvenFrom ask who renews budget s.started
variable {ask : I.Ask} {s : Service I} {who : I.Mode → Fin n} {renews : I.Mode → Bool} {budget : Fin n → LinkBudget}
theorem Service.turn_count {h σ m l} : ∀ y ∈ (s.turn ask h σ m l).support, y.2.2 = σ.2 + 1 := fun y u => by
  obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; replace u := (PMF.mem_support_map_iff ..).1 u; obtain ⟨_, -, rfl⟩ := u; rfl
namespace Service.EvenFrom
theorem mono {first first'} (g : s.EvenFrom ask who renews budget first) (le : ∀ h σ, first' h σ → first h σ) : s.EvenFrom ask who renews budget first' := fun h => (g h).mono fun _ k => ⟨k.1, le _ _ k.2⟩
theorem withBits {X} (g : s.Even ask who renews budget) (piece : I.Part → ℕ → Option X) (seat) : (s.withBits ask piece seat).Calm who renews budget := fun h =>
  (g h).lift (fun σ : s.State × List (ℕ → Option X) => (σ.1, σ.2.length)) (fun _ => ()) (fun _ => True) (fun _ => id) (fun _ _ y => (y.1, fun i => (y.2.1 i, (seat (y.2.1 i)).bind fun slot => y.2.2.bind (piece · slot))))
    (fun σ _ y => (y.2.1, σ.2 ++ [fun slot => y.1.2.2.bind (piece · slot)]))
    (fun σ m l _ => by simp only [Service.withBits, Service.turn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.map_comp]; rfl)
    (fun σ m l _ y u => ⟨trivial, Prod.ext rfl ((List.length_append ..).trans (turn_count y u).symm), rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    fun σ ⟨y, u, e⟩ => by replace u := mem_map_run u; obtain ⟨y, u, rfl⟩ := u; subst e; exact ⟨trivial, rfl, y, u, rfl⟩
theorem underRule (g : s.Even ask who renews budget) (rule : HashRule) : (s.underRule rule).Even ask who renews budget := fun h => by
  have e : (s.underRule rule).turn ask h = s.turn ask (rule.on h) := by funext σ m l; simp only [Service.turn, Service.underRule, run_underRule]
  rw [e]; exact (g _).mono fun σ ⟨a, y, u, b⟩ => ⟨a, y, run_underRule h _ ▸ u, b⟩
theorem recast (g : s.Even ask who renews budget) {M P F} (R : Recast I M P F) {who' renews'} (roles : ∀ c m, who (R.mode c m) = who' m ∧ renews (R.mode c m) = renews' m) : (s.recast R).Even ask who' renews' budget := fun h =>
  (g h).lift (fun σ : (R.Known × List F × s.State) × ℕ => (σ.1.2.2, σ.2)) (·.1.1) (fun σ => σ.1.2.1.length = σ.2) R.mode
    (fun c m y => let z := (R.file c (R.mode c m) y.1).evaluate h; (z.1, z.2 ∘ y.2.1, y.2.2.map (R.part z.1)))
    (fun σ m y => ((σ.1.1, σ.1.2.1 ++ [((R.file σ.1.1 (R.mode σ.1.1 m) y.1.1).evaluate h).1], y.2.1), y.2.2))
    (fun ⟨⟨c, f, σ⟩, t⟩ m l e => by
      obtain rfl : f.length = t := e; simp only [Service.recast, Service.turn, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind, List.getElem?_concat_length, Option.bind_some]; rfl)
    (fun σ m l e y u => ⟨(List.length_append ..).trans ((congrArg (· + 1) e).trans (turn_count y u).symm), rfl, rfl⟩) roles
    fun σ ⟨a, y, u, e⟩ => by
      replace u := mem_bind u; obtain ⟨x, v, u⟩ := u; replace u := mem_map_run u; obtain ⟨k, -, rfl⟩ := u
      obtain ⟨σ, t⟩ := σ; cases a; cases e; exact ⟨rfl, rfl, x, v, rfl⟩
theorem also (g : s.Even ask who renews budget) {X} (more : s.State → RandomizedOracleAlgorithm X) : (s.also more).Even ask who renews budget := fun h => (g h).mono fun σ ⟨a, y, u, b⟩ => by
  replace u := mem_bind u; obtain ⟨x, v, u⟩ := u; replace u := mem_map_run u; obtain ⟨k, -, rfl⟩ := u; exact ⟨a, x, v, b⟩
theorem restart {Bt} {starts : Bt → RandomizedOracleAlgorithm (Commitment × I.Published × s.State)} (sealer : DeterministicOracleAlgorithm Bt) (g : ∀ b, (s.restart (starts b)).Even ask who renews budget) :
    (s.restart (sealer.asExperimentStep.bind starts)).Even ask who renews budget := fun h => (g (sealer.evaluate h) h).mono fun σ ⟨a, y, u, b⟩ => ⟨a, y, ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (run_step ..)).trans (PMF.pure_bind ..)) ▸ (show y ∈ ((sealer.asExperimentStep.bind starts).run h).support from u) :), b⟩
theorem after {X} {s : X → Service I} (g : ∀ x, (s x).Even ask who renews budget) (first : RandomizedOracleAlgorithm X) : (Service.after first s).Even ask who renews budget := fun h => by
  choose L a b using fun x => g x h
  have e x σ t m l : (Service.after first s).turn ask h (⟨x, σ⟩, t) m l = ((s x).turn ask h (σ, t) m l).map fun y => (y.1, ⟨x, y.2.1⟩, y.2.2) := by
    simp only [Service.after, Service.turn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind]; rfl
  refine ⟨fun k j c σ τ => ∃ x σ' τ', σ = (⟨x, σ'.1⟩, σ'.2) ∧ τ = (⟨x, τ'.1⟩, τ'.2) ∧ L x k j c σ' τ', ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro i j c _ _ m l ⟨x, σ, τ, rfl, rfl, k⟩ is lt r
    obtain ⟨u, v⟩ := (a x).same m l k is lt r
    rw [e, e, PMF.map_comp, PMF.map_comp]
    exact ⟨u, fun z p => by replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p; exact ⟨x, z.2, τ, rfl, rfl, v z p⟩⟩
  · rintro k j c _ _ m l ⟨x, σ, τ, rfl, rfl, u⟩ ne z p
    rw [e] at p; replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p; exact ⟨x, z.2, τ, rfl, rfl, (a x).other m l u ne z p⟩
  · rintro i j c _ _ m ⟨x, σ, τ, rfl, rfl, k⟩ is lt r
    obtain ⟨F, μ, f, g, u, v, w⟩ := (a x).renew m k is lt r
    exact ⟨F, μ, _, _, (e ..).trans ((congrArg _ u).trans (PMF.map_comp ..)), (e ..).trans ((congrArg _ v).trans (PMF.map_comp ..)), fun t p => ⟨x, _, _, rfl, rfl, w t p⟩⟩
  rintro ⟨σ, t⟩ ⟨rfl, y, u, rfl⟩ k
  replace u := mem_bind u; obtain ⟨x, -, u⟩ := u; replace u := mem_map_run u; obtain ⟨z, v, rfl⟩ := u
  exact ⟨x, (z.2.2, 0), (z.2.2, 0), rfl, rfl, b x _ ⟨rfl, z, v, rfl⟩ k⟩
theorem all {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} {renews : ∀ i, M i → Bool} {first : ∀ i, Hash → (s i).State → Prop} (g : ∀ i, (s i).EvenFrom ask (fun _ => (0 : Fin 1)) (renews i) (fun _ => budget i) (first i)) :
    (Service.all s).EvenFrom ask (·.1) (fun m => renews m.1 m.2) budget fun h σ => σ.2 = [] ∧ ∀ i, first i h (σ.1 i) := fun h => by
  choose L a b using fun i => g i h
  have e (σ : (Service.all s).State) i m l : (Service.all s).turn ask h (σ, σ.2.length) ⟨i, m⟩ l = ((s i).turn ask h (σ.1 i, σ.2.count i) m l).map fun y => (y.1, (update σ.1 i y.2.1, σ.2 ++ [i]), σ.2.length + 1) := by
    simp only [Service.all, Service.turn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind, List.getElem?_concat_length, Option.elim, List.take_left', update_self, update_idem]; rfl
  refine ⟨fun k j c σ τ => σ.1.2.length = σ.2 ∧ τ.1.2.length = τ.2 ∧ L k 0 j c (σ.1.1 k, σ.1.2.count k) (τ.1.1 k, τ.1.2.count k), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ j c ⟨σ, t⟩ ⟨τ, t'⟩ ⟨i, m⟩ l ⟨x, y, k⟩ rfl lt r; obtain rfl : σ.2.length = t := x; obtain rfl : τ.2.length = t' := y
    obtain ⟨u, v⟩ := (a i).same m l k rfl lt r
    rw [e, e]
    refine ⟨(PMF.map_comp ..).trans (u.trans (.symm (by exact PMF.map_comp ..))), fun z p => ?_⟩
    replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p
    refine ⟨List.length_append, rfl, ?_⟩
    simp only [update_self, List.count_append, List.count_singleton_self]; exact (show z.2 = (z.2.1, σ.2.count i + 1) from Prod.ext rfl (turn_count z p)) ▸ v z p
  · rintro k j c ⟨σ, t⟩ ⟨τ, t'⟩ ⟨i, m⟩ l ⟨x, y, u⟩ ne z p; obtain rfl : σ.2.length = t := x; obtain rfl : τ.2.length = t' := y
    rw [e] at p; replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, p, rfl⟩ := p
    refine ⟨List.length_append, rfl, ?_⟩
    simpa only [update_of_ne (Ne.symm ne), List.count_append, List.count_singleton, beq_iff_eq, if_neg ne, Nat.add_zero] using u
  · rintro _ j c ⟨σ, t⟩ ⟨τ, t'⟩ ⟨i, m⟩ ⟨x, y, k⟩ rfl lt r; obtain rfl : σ.2.length = t := x; obtain rfl : τ.2.length = t' := y
    obtain ⟨F, μ, f, g, u, v, w⟩ := (a i).renew m k rfl lt r
    refine ⟨F, μ, _, _, (e ..).trans ((congrArg _ u).trans (PMF.map_comp ..)), (e ..).trans ((congrArg _ v).trans (PMF.map_comp ..)), fun t p => ⟨List.length_append, List.length_append, ?_⟩⟩
    simp only [comp_def, update_self, List.count_append, List.count_singleton_self]
    exact (show (f t).2 = ((f t).2.1, σ.2.count i + 1) from Prod.ext rfl (turn_count _ (u ▸ (PMF.mem_support_map_iff ..).2 ⟨t, p, rfl⟩))) ▸
      (show (g t).2 = ((g t).2.1, τ.2.count i + 1) from Prod.ext rfl (turn_count _ (v ▸ (PMF.mem_support_map_iff ..).2 ⟨t, p, rfl⟩))) ▸ w t p
  rintro ⟨⟨σ, _⟩, _⟩ ⟨rfl, rfl, u⟩ k
  exact ⟨rfl, rfl, b k _ ⟨rfl, u k⟩ 0⟩
end Service.EvenFrom
theorem steps_restart {start} (sched) : ∀ (D : Adversary I) k v σ, (s.restart start).world.steps sched D k v σ = s.world.steps sched D k v σ
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun d => steps_restart sched (next d) ..)
  | .sample _ next, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun d => steps_restart sched (next d) ..)
  | .askPart _ _ next, _, _, _ => congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => steps_restart sched (next d.1) ..)
  | .nextBatch next, _ + 1, v, _ => by
    rw [World.steps, World.steps]; cases sched v; · rfl
    exact congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => steps_restart sched (next d.1) ..)
theorem holds_restart {Bt} {starts : Bt → RandomizedOracleAlgorithm (Commitment × I.Published × s.State)} (sealer : DeterministicOracleAlgorithm Bt) {limits} {Q : Bt → Hash → ServiceView I → Prop} {G : Bt → Prop}
    (good : ∀ h, G (sealer.evaluate h)) (k : ∀ b, G b → HoldsInEveryRun (s.restart (starts b)) limits (Q b)) : HoldsInEveryRun (s.restart (sealer.asExperimentStep.bind starts)) limits fun h => Q (sealer.evaluate h) h := fun run h v m => by
  refine k _ (good h) run h v ?_
  simp only [World.experiment, bind, Ride.run_bind, steps_restart] at m ⊢
  simpa only [Service.world, Service.restart, Ride.run_bind, run_step, PMF.pure_bind] using m
theorem hides_restart {A B} {sim : ServiceSimulator I A B} {leak limits ε δ} {rule : HashRule} (rare : rule.Rare δ) {start} (agree : ∀ h, rule.on h = h → RandomizedOracleAlgorithm.run h start = s.start.run h) (zk : ZeroKnowledgeBy sim s leak limits ε) :
    ZeroKnowledgeBy sim ((s.underRule rule).restart start) leak limits (ε + δ) := by
  refine Extending.nearServiceHides (fun run => ?_) (zk · |>.1) (zk · |>.2)
  have same h (e : rule.on h = h) : (Sealed.real ((s.underRule rule).restart start) run).run h = (Sealed.real s run).run h := by
    simp only [Ride.run_bind, Sealed.real, World.experiment, bind, steps_restart, steps_same _ e]
    rw [show RandomizedOracleAlgorithm.run h ((s.underRule rule).restart start).world.start = _ from agree h e]; rfl
  exact iSup_le fun E => max_le (tsub_le_iff_left.2 (rare.prob same E)) (tsub_le_iff_left.2 (rare.prob (fun h e => (same h e).symm) E))
section
variable {T : ServiceTypes} {G V Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V}
/-- On one copy. -/
theorem evenAlone (honest : Honest protocol Secrets Tape Report) (x budget) : (honest.service x).Even () (fun _ => (0 : Fin 1)) (fun _ => false) budget := fun h => by
  have e (r a m l) : (honest.service x).turn () h ((r, a), a.length) m l = ((serve (honest.seededTape m) (fun t => honest.prove m x r t (textsOf l) fun _ => littleEndian 32 0) (protocol m).slots honest.slot (honest.relation x m) (honest.reports x m l) (textsOf l)).run h).map
      fun y => ((y.1, y.2.1, some y.2.2), (r, a ++ [y.2.2]), a.length + 1) := by
    simp only [Honest.service, Service.turn, serve, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, List.getElem?_concat_length]
  refine ⟨fun _ _ _ σ τ => σ.1.1 = τ.1.1 ∧ σ.1.2.length = σ.2 ∧ τ.1.2.length = τ.2, ⟨?_, fun _ _ _ ne => absurd (Subsingleton.elim ..) ne, fun _ _ _ _ => nofun⟩, ?_⟩
  · rintro _ j c ⟨⟨r, a⟩, t⟩ ⟨⟨r', b⟩, t'⟩ m l ⟨u, v, w⟩ - - -; obtain rfl : r = r' := u; obtain rfl : a.length = t := v; obtain rfl : b.length = t' := w
    rw [e, e]
    exact ⟨(PMF.map_comp ..).trans (.symm (PMF.map_comp ..)), fun z p => by replace p := (PMF.mem_support_map_iff ..).1 p; obtain ⟨z, -, rfl⟩ := p; exact ⟨rfl, List.length_append, rfl⟩⟩
  rintro ⟨σ, _⟩ ⟨rfl, y, u, rfl⟩ -
  replace u := mem_bind u; obtain ⟨_, -, u⟩ := u; replace u := mem_map_run u; obtain ⟨_, -, rfl⟩ := u; exact ⟨rfl, rfl, rfl⟩
/-- With links. -/
theorem evenLinked (A : Node Report) (x) : (A.service x).EvenFrom () (fun _ => (0 : Fin 1)) Option.isNone (fun _ => A.budget) fun _ σ => σ.1 = [] ∧ σ.2.2.2 = [] := fun h => by
  let Fine (σ : (A.service x).State × ℕ) := σ.1.1.length = σ.2 ∧ σ.1.1.count .batch = σ.1.2.2.2.length
  have e (σ) (m l) (f : Fine σ) (y : A.budget.Allows σ.1.1 (some m)) : (A.service x).turn () h σ (some m) l = ((once A x σ.1.2.1 σ.1.2.2.1 m l).run h).map
      fun y => ((some (.inl y.1), fun i => some (y.2.1 i), some y.2.2), (σ.1.1 ++ [.batch], σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2 ++ [y.2.2]), σ.2 + 1) := by
    obtain ⟨⟨t, c, r, a⟩, k⟩ := σ; obtain ⟨g, f⟩ := f; obtain rfl : t.length = k := g
    rw [Service.turn, turn_eq, turnAt, if_pos y]; simp only [Option.elim, run_map]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun z => ?_))
    have b : batchAt (t ++ [.batch]) t.length = some a.length := by simp only [batchAt, List.getElem?_concat_length, if_true, List.take_left']; exact congrArg some f
    simp only [comp_def, Node.service, LinkingService.within, b, Option.elim, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map, List.getElem?_concat_length]
  have e' (σ) (f : Fine σ) (y : A.budget.Allows σ.1.1 (none : Option A.T.Mode)) : (A.service x).turn () h σ none [] = (A.later.draw.run h).map fun d => let k := σ.1.1.count .link + 1
      ((some (.inr ((renewal A x σ.1.2.2.1 k d).evaluate h).2), fun _ => none, none), (σ.1.1 ++ [.link], some (k, d), σ.1.2.2), σ.2 + 1) := by
    obtain ⟨⟨t, c, r, a⟩, k⟩ := σ; obtain ⟨g, f⟩ := f; obtain rfl : t.length = k := g
    rw [Service.turn, turn_eq, turnAt, if_pos y]; simp only [Option.elim, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    have b : batchAt (t ++ [.link]) t.length = none := by simp [batchAt]
    simp only [comp_def, Node.service, LinkingService.within, b, Option.elim, pure, RandomizedOracleAlgorithm.run, PMF.pure_map]; rfl
  refine ⟨fun _ j c σ τ => Fine σ ∧ Fine τ ∧ (σ.1.1.count .link = j ∧ τ.1.1.count .link = j) ∧ (OnCopies.since σ.1.1 = c ∧ OnCopies.since τ.1.1 = 0) ∧ σ.1.2.1 = τ.1.2.1 ∧ σ.1.2.2.1 = τ.1.2.2.1,
    ⟨?_, fun _ _ _ ne => absurd (Subsingleton.elim ..) ne, ?_⟩, ?_⟩
  · rintro _ j c σ τ (_ | m) l ⟨u, v, a, b, p, q⟩ - lt r; · cases r
    rw [e σ m l u (b.1.trans_lt lt), e τ m l v (b.2.trans_lt (Nat.zero_lt_of_lt lt)), p, q]
    refine ⟨(PMF.map_comp ..).trans (.symm (PMF.map_comp ..)), fun z k => ?_⟩
    replace k := (PMF.mem_support_map_iff ..).1 k; obtain ⟨z, -, rfl⟩ := k
    exact ⟨⟨by simpa using u.1, by simpa using u.2⟩, v, ⟨by simpa using a.1, a.2⟩, ⟨b.1 ▸ OnCopies.since_batch _, b.2⟩, rfl, rfl⟩
  · rintro _ j c σ τ (_ | m) ⟨u, v, a, b, p, q⟩ - lt r; swap; · cases r
    refine ⟨_, _, _, _, e' σ u (a.1.trans_lt lt), e' τ v (a.2.trans_lt lt), fun d _ => ⟨⟨by simpa using u.1, by simpa using u.2⟩, ⟨by simpa using v.1, by simpa using v.2⟩, ⟨by simpa using a.1, by simpa using a.2⟩,
      ⟨OnCopies.since_link _, OnCopies.since_link _⟩, by simp only [a.1, a.2], q⟩⟩
  rintro ⟨⟨_, _, _, _⟩, _⟩ ⟨rfl, rfl, rfl⟩ -
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem evenNode (A : Node Report) (x) : (A.service x).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => A.budget := (evenLinked A x).mono fun h σ ⟨y, u, e⟩ => by
  obtain ⟨_, a, rfl⟩ := mem_map_run u; obtain ⟨_, b, rfl⟩ := mem_map_run a; obtain ⟨_, -, c⟩ := mem_bind b; obtain ⟨_, -, rfl⟩ := mem_map_run c; subst e; exact ⟨rfl, rfl⟩
/-- Kits side by side. -/
theorem evenBeside {m : ℕ} {N : Type} (node : Fin m → Node Report) (draw : RandomizedOracleAlgorithm N) (write : ∀ i, N → (node i).T.Randomness → (node i).T.Randomness) (x : ∀ i, (node i).Secrets) :
    (together (I := Ride.Linked Unit Report) draw (fun i => (node i).service (x i)) fun i ν => outset (node i) (x i) (write i ν)).Even () (·.1) (·.2.isNone) fun i => (node i).budget := fun h =>
  (Service.EvenFrom.all (I := Ride.Linked Unit Report) (fun i => evenLinked (node i) (x i)) h).mono fun σ ⟨a, y, u, e⟩ => by
    replace u := mem_bind u; obtain ⟨ν, -, u⟩ := u; replace u := mem_map_run u; obtain ⟨b, v, rfl⟩ := u
    refine ⟨a, e ▸ ⟨rfl, fun i => ?_⟩⟩
    obtain ⟨_, -, w⟩ := mem_bind (mem_each v i); replace w := mem_map_run w; obtain ⟨_, -, w⟩ := w; dsimp only; rw [w]; exact ⟨rfl, rfl⟩
end
end VerifiableInference
