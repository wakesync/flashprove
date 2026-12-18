-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedHides.lean: zero knowledge with links, from that of the service. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedFacts
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
namespace Proof.Hides
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop realLoop)

/-! ## A watcher and an environment as a run of a service -/

/-- Whatever follows, the two laws lead to the same when related outcomes do. -/
def Coupled {α β : Type} (p : PMF α) (q : PMF β) (R : α → β → Prop) : Prop :=
  ∀ (γ : Type) (f : α → PMF γ) (g : β → PMF γ), (∀ a b, R a b → f a = g b) → p.bind f = q.bind g

/-- How a request is put to the service, and how its proof is read off the answers and the earlier sessions. -/
structure Reads (I : Interface) (X Pf : Type) where
  batch : X → VerifiableInference.Batch I.Mode
  ask : X → Option I.Ask
  proof : List (X × Pf) → X → Shown I → Option I.Part → Pf

section
variable {I : Interface} {IVK X Pf : Type} (D : Reads I X Pf) (Z : CommitAndProve.View 256 IVK X Pf → Option X)
abbrev served (v : CommitAndProve.View 256 IVK X Pf) (x : X) (π : Pf) : CommitAndProve.View 256 IVK X Pf := { v with sessions := v.sessions ++ [(x, π)] }
/-- The watcher as an adversary. It carries its view. -/
def adversary : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → Adversary I
  | .halt, _ => .stop
  | .query q k, v => .query q fun r => adversary (k r) { v with trace := v.trace ++ [(q, r)] }
  | .sample m k, v => .sample m fun r => adversary (k r) { v with coins := v.coins ++ [r.val] }
  | .request k, v => match Z v with
    | none => .stop
    | some x => .nextBatch fun shown => match D.ask x with
      | none => adversary (k x (D.proof v.sessions x shown none)) (served v x (D.proof v.sessions x shown none))
      | some a => .askPart v.sessions.length a fun p => adversary (k x (D.proof v.sessions x shown p)) (served v x (D.proof v.sessions x shown p))
/-- The watcher's view, rebuilt by running it again on the lists of the service's view. -/
def replay : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → QueryLog → List ℕ → CommitAndProve.View 256 IVK X Pf
  | .halt, v, _, _, _, _ => v
  | .query _ _, v, _, _, [], _ => v
  | .query q k, v, b, p, e :: l, c => replay (k e.2) { v with trace := v.trace ++ [(q, e.2)] } b p l c
  | .sample _ _, v, _, _, _, [] => v
  | .sample m k, v, b, p, l, r :: c => replay (k (Fin.ofNat _ r)) { v with coins := v.coins ++ [r] } b p l c
  | .request _, v, [], _, _, _ => v
  | .request k, v, shown :: b, p, l, c => match Z v with
    | none => v
    | some x => match D.ask x, p with
      | none, p => replay (k x (D.proof v.sessions x shown none)) (served v x (D.proof v.sessions x shown none)) b p l c
      | some _, [] => v
      | some _, e :: p => replay (k x (D.proof v.sessions x shown e.2.2)) (served v x (D.proof v.sessions x shown e.2.2)) b p l c

theorem bounded {turns : ℕ} (few : ∀ v x, Z v = some x → v.sessions.length < turns) (V : AdvVerifier 256 X Pf) :
    ∀ (v : CommitAndProve.View 256 IVK X Pf) t q p, V.QueryBound t → t ≤ q → turns ≤ p + v.sessions.length → (adversary D Z V v).Bounded q p v.sessions.length := by
  induction V with
  | halt => intros; trivial
  | query x k ih =>
    intro v t q p b le le'
    cases t with
    | zero => exact b.elim
    | succ t => exact ⟨by omega, fun r => ih r { v with trace := v.trace ++ [(x, r)] } t _ _ (b r) (by omega) le'⟩
  | sample m k ih => exact fun v t q p b le le' r => ih r { v with coins := v.coins ++ [r.val] } t q p (b r) le le'
  | request k ih =>
    intro v t q p b le le'
    have next : ∀ x π p, turns ≤ p + (v.sessions.length + 1) → (adversary D Z (k x π) (served v x π)).Bounded q p (v.sessions.length + 1) := fun x π p le' => by
      have := ih x π (served v x π) t q p (by cases t <;> exact b x π) le (by simpa using le')
      simpa using this
    rw [adversary]
    cases chosen : Z v with
    | none => trivial
    | some x =>
      have := few v x chosen
      intro shown
      cases D.ask x with
      | none => exact next _ _ _ (by omega)
      | some a => exact ⟨by omega, by omega, fun _ => next _ _ _ (by omega)⟩

/-- One request in a world: the batch, and the part if one is asked. -/
def turn (W : World PMF I) (number : ℕ) (x : X) (w : W.State) : PMF ((Shown I × Option I.Part) × W.State) :=
  (W.batch w (D.batch x)).bind fun made => match D.ask x with
    | none => PMF.pure ((made.1, none), made.2)
    | some a => (W.part made.2 number a).map fun p => ((made.1, p.1), p.2)
end

section
variable {I : Interface} {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} (D : Reads I (Key × Request) A.Proof) (Z : A.Environment)
/-- **The argument's loop is an image of the service's steps**, if each move is coupled. -/
theorem loop_eq (W : World PMF I) (S : Simulator A Told) (shown : Key × Request → Told) (Rel : List ((Key × Request) × A.Proof) → W.State → S.State → Prop) {turns : ℕ}
    (few : ∀ v x, Z v = some x → v.sessions.length < turns) (draw : ∀ m, W.draw m = PMF.uniformOfFintype _)
    (query : ∀ ss w s q, Rel ss w s → Coupled (W.query w q) (S.answer s q) fun a b => a.1 = b.1 ∧ Rel ss a.2 b.2)
    (prove : ∀ v w s x, Z v = some x → Rel v.sessions w s → Coupled (turn D W v.sessions.length x w) (S.prove s x (shown x))
      fun a b => b.1 = D.proof v.sessions x a.1.1 ((D.ask x).bind fun _ => a.1.2) ∧ Rel (v.sessions ++ [(x, b.1)]) a.2 b.2)
    (F : ServiceView I → A.View) (V : AdvVerifier 256 (Key × Request) A.Proof) : ∀ (v : A.View) (u : ServiceView I) n w s, v.sessions.length + n = turns → Rel v.sessions w s →
      (∀ b p l c, F ⟨u.commitment, u.published, u.batches ++ b, u.parts ++ p, u.queryLog ++ l, u.randomSamples ++ c⟩ = replay D Z V v b p l c) →
      (W.steps (fun u => (Z (F u)).map D.batch) (adversary D Z V v) n u w).map F = idealLoop A S shown Z V v s := by
  induction V with
  | halt =>
    intro v u n w s _ _ back
    have : F u = v := by simpa [replay] using back [] [] [] []
    exact (PMF.pure_map ..).trans (by rw [this]; rfl)
  | query q k ih =>
    intro v u n w s count rel back
    refine (PMF.map_bind ..).trans (query _ w s q rel _ _ _ ?_)
    rintro ⟨r, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
    refine ih r { v with trace := v.trace ++ [(q, r)] } { u with queryLog := u.queryLog ++ [(q, r)] } n w s count rel fun b p l c => ?_
    simpa [replay] using back b p ((q, r) :: l) c
  | sample m k ih =>
    intro v u n w s count rel back
    refine (PMF.map_bind ..).trans ?_
    rw [draw]
    refine congrArg _ (funext fun r => ?_)
    refine ih r { v with coins := v.coins ++ [r.val] } { u with randomSamples := u.randomSamples ++ [r.val] } n w s count rel fun b p l c => ?_
    simpa [replay] using back b p l (r.val :: c)
  | request k ih =>
    intro v u n w s count rel back
    have now : F u = v := by simpa [replay] using back [] [] [] []
    cases chosen : Z v with
    | none =>
      simp only [adversary, idealLoop, chosen]
      exact (PMF.pure_map ..).trans (by rw [now])
    | some x =>
      have lt := few v x chosen
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have step := fun parts : Option I.Part → List _ => prove v w s x chosen rel A.View (fun a => (W.steps (fun u => (Z (F u)).map D.batch)
        (let π := D.proof v.sessions x a.1.1 ((D.ask x).bind fun _ => a.1.2); adversary D Z (k x π) (served v x π)) n
          { u with batches := u.batches ++ [a.1.1], parts := u.parts ++ parts a.1.2 } a.2).map F)
        fun out => idealLoop A S shown Z (k x out.1) (served v x out.1) out.2
      simp only [adversary, idealLoop, World.steps, now, chosen, Option.map_some]
      simp only [turn, PMF.bind_bind] at step
      cases asked : D.ask x with
      | none =>
        simp only [asked, PMF.pure_bind] at step
        refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (step (fun _ => []) ?_))
        · simp only [List.append_nil, Option.bind_none]
        rintro ⟨⟨sh, part⟩, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
        refine ih _ _ _ _ n w s (by simp; omega) rel fun b p l c => ?_
        simpa [replay, chosen, asked] using back (sh :: b) p l c
      | some a =>
        simp only [asked, PMF.bind_map] at step
        refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (step (fun p => [(v.sessions.length, a, p)]) ?_))
        · exact congrArg _ (funext fun _ => PMF.map_bind ..)
        rintro ⟨⟨sh, part⟩, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
        refine ih _ _ _ _ n w s (by simp; omega) rel fun b p l c => ?_
        simpa [replay, chosen, asked] using back (sh :: b) ((v.sessions.length, a, part) :: p) l c
end

/-! ## The real loop at one hash function, and repeated answers -/

section
variable {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request}
/-- The honest provider at one hash function, in the form of a simulator. -/
def honestAt (keys : A.Keys) (hash : Hash) : Simulator A Unit where
  State := A.State
  start := PMF.pure none
  answer st q := PMF.pure (hash q, st)
  prove st x _ := (A.prove (keys.2 x.1).1 st x.2).run hash
theorem realLoop_run (hash : Hash) (Z : A.Environment) (V : AdvVerifier 256 (Key × Request) A.Proof) : ∀ (v : A.View) st,
    (realLoop A Z V v st).run hash = idealLoop A (honestAt v.ivk.1 hash) (fun _ => ()) Z V v st := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v st => (ih _ { v with trace := v.trace ++ [(q, hash q)] } st).trans (PMF.pure_bind (hash q, st) fun out =>
      idealLoop A (honestAt v.ivk.1 hash) (fun _ => ()) Z (k out.1) { v with trace := v.trace ++ [(q, out.1)] } out.2).symm
  | sample m k ih => exact fun v st => congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)
  | request k ih =>
    intro v st
    rw [realLoop, idealLoop]
    cases Z v with
    | none => rfl
    | some x => exact (CommitAndProve.run_bind ..).trans (congrArg (PMF.bind _) (funext fun out => ih x out.1 (served v x out.1) out.2))
/-- What answers and proofs keep holds of the last trace. -/
theorem idealLoop_keeps (S : Simulator A Told) (shown) (Z : A.Environment) (Keeps : QueryLog → S.State → Prop)
    (answer : ∀ log s q, Keeps log s → ∀ out ∈ (S.answer s q).support, Keeps (log ++ [(q, out.1)]) out.2)
    (prove : ∀ log s x t, Keeps log s → ∀ out ∈ (S.prove s x t).support, Keeps log out.2) (V : AdvVerifier 256 (Key × Request) A.Proof) :
    ∀ (v : A.View) s, Keeps v.trace s → ∀ final ∈ (idealLoop A S shown Z V v s).support, ∃ s, Keeps final.trace s := by
  induction V with
  | halt => exact fun v s k final m => (PMF.mem_support_pure_iff ..).1 m ▸ ⟨s, k⟩
  | query q next ih =>
    intro v s k final m
    obtain ⟨out, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ _ _ (answer _ s q k out made) final m
  | sample b next ih =>
    intro v s k final m
    obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih r { v with coins := v.coins ++ [r.val] } s k final m
  | request next ih =>
    intro v s k final m
    rw [idealLoop] at m
    cases chosen : Z v with
    | none => rw [chosen] at m; exact (PMF.mem_support_pure_iff ..).1 m ▸ ⟨s, k⟩
    | some x =>
      rw [chosen] at m
      obtain ⟨out, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ih x out.1 (served v x out.1) _ (prove _ s x _ k out made) final m
end

section
variable {I : Interface} (W : World PMF I)
/-- The world that repeats its first answer to a repeated query. -/
def repeating : World PMF I where
  State := W.State × QueryLog
  start := W.start.map fun started => (started.1, started.2.1, started.2.2, [])
  draw := W.draw
  query state input := (W.query state.1 input).map fun out => let answer := (ProofService.firstAnswer state.2 input).getD out.1
    (answer, out.2, state.2 ++ [(input, answer)])
  batch state batch := (W.batch state.1 batch).map fun out => (out.1, out.2, state.2)
  part state batch ask := (W.part state.1 batch ask).map fun out => (out.1, out.2, state.2)
theorem log_grows (scheduler) (adversary : Adversary I) : ∀ n (u : ServiceView I) w, ∀ final ∈ (W.steps scheduler adversary n u w).support, u.queryLog ⊆ final.queryLog := by
  induction adversary with
  | stop => exact fun n u w final m => (PMF.mem_support_pure_iff ..).1 m ▸ List.Subset.refl _
  | query q k ih =>
    intro n u w final m
    obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact fun _ e => ih _ _ _ _ final m (List.mem_append_left _ e)
  | sample b k ih =>
    intro n u w final m
    obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ _ { u with randomSamples := u.randomSamples ++ [out.val] } _ final m
  | askPart i a k ih =>
    intro n u w final m
    obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ _ { u with parts := u.parts ++ [(i, a, out.1)] } _ final m
  | nextBatch k ih =>
    intro n u w final m
    cases n with
    | zero => exact (PMF.mem_support_pure_iff ..).1 m ▸ List.Subset.refl _
    | succ n =>
      rw [World.steps] at m
      cases chosen : scheduler u with
      | none => rw [chosen] at m; exact (PMF.mem_support_pure_iff ..).1 m ▸ List.Subset.refl _
      | some b =>
        rw [chosen] at m
        obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        exact ih _ _ { u with batches := u.batches ++ [out.1] } _ final m
/-- Where every last log is consistent, repeating changes nothing. -/
theorem repeating_steps (scheduler) (adversary : Adversary I) : ∀ n (u : ServiceView I) w, (∀ final ∈ (W.steps scheduler adversary n u w).support, final.queryLog.Consistent) →
    (repeating W).steps scheduler adversary n u (w, u.queryLog) = W.steps scheduler adversary n u w := by
  induction adversary with
  | stop => exact fun _ _ _ _ => rfl
  | query q k ih =>
    intro n u w good
    refine (PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun out made => ?_)
    have onward : ∀ final ∈ (W.steps scheduler (k out.1) n { u with queryLog := u.queryLog ++ [(q, out.1)] } out.2).support, final.queryLog.Consistent :=
      fun final m => good final ((PMF.mem_support_bind_iff ..).2 ⟨out, made, m⟩)
    have same : (ProofService.firstAnswer u.queryLog q).getD out.1 = out.1 := by
      cases found : ProofService.firstAnswer u.queryLog q with
      | none => rfl
      | some old =>
        obtain ⟨final, m⟩ := (W.steps scheduler (k out.1) n { u with queryLog := u.queryLog ++ [(q, out.1)] } out.2).support_nonempty
        have grows := log_grows W scheduler _ n _ _ final m
        exact onward final m q old out.1 (grows (List.mem_append_left _ (ProofService.mem_of_firstAnswer found))) (grows (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    simp only [Function.comp, same]
    exact ih out.1 n { u with queryLog := u.queryLog ++ [(q, out.1)] } out.2 onward
  | sample b k ih =>
    exact fun n u w good => ProofService.bind_congr_support _ fun r made => ih r n { u with randomSamples := u.randomSamples ++ [r.val] } w
      fun final m => good final ((PMF.mem_support_bind_iff ..).2 ⟨r, made, m⟩)
  | askPart i a k ih =>
    exact fun n u w good => (PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun out made => ih out.1 n { u with parts := u.parts ++ [(i, a, out.1)] } out.2
      fun final m => good final ((PMF.mem_support_bind_iff ..).2 ⟨out, made, m⟩))
  | nextBatch k ih =>
    intro n u w good
    cases n with
    | zero => rfl
    | succ n =>
      rw [World.steps, World.steps] at *
      cases chosen : scheduler u with
      | none => rfl
      | some b =>
        rw [chosen] at good
        exact (PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun out made => ih out.1 n { u with batches := u.batches ++ [out.1] } out.2
          fun final m => good final ((PMF.mem_support_bind_iff ..).2 ⟨out, made, m⟩))
theorem repeating_experiment (scheduler adversary n) (good : eventProbability (W.experiment scheduler adversary n) {view | ¬ view.queryLog.Consistent} = 0) :
    (repeating W).experiment scheduler adversary n = W.experiment scheduler adversary n := by
  have good := Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 good)
  refine (PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun started made => ?_)
  exact repeating_steps W scheduler _ n { commitment := started.1, published := started.2.1 } started.2.2
    fun final m => not_not.1 (good ((PMF.mem_support_bind_iff ..).2 ⟨started, made, m⟩))
end
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}

/-! ## The keyed argument over its service -/

abbrev Link : Type := (Bytes × Bytes) × Bytes × Bytes
abbrev Sessions (Key : Type) : Type := List ((Key × Option Request) × (Link ⊕ Option Link × Proof))
/-- The latest link. -/
def last (sessions : Sessions Key) : Option Link := (sessions.filterMap (·.2.getLeft?)).getLast?
/-- The turns of the service. -/
def kinds (sessions : Sessions Key) : List Served := sessions.map fun one => if one.1.2.isSome then .batch else .link
variable (modes part key) in
def reads : Reads ((face Mode).withLinks (List ProofFiles)) (Key × Option Request) (Link ⊕ Option Link × Proof) where
  batch x := x.2.elim ⟨none, []⟩ fun request => ⟨some (key x.1).1, [(alone (key x.1).2 request, true)]⟩
  ask x := x.2.bind fun request => if request.bits.isSome then some () else none
  proof sessions _ shown bitCheck := match shown.2.1 with
    | some (.inr files) => .inl (linkOf modes part files)
    | some (.inl file) => .inr (last sessions, proofOf file.1 ((shown.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
    | none => .inr (none, proofOf CodeToy.Argument.noFiles none none)
theorem allows {budget : LinkBudget} {turns} {sessions : Sessions Key} {x : Key × Option Request} (within : CommitAndProve.Preprocessing.renewing budget.links budget.batches turns (sessions.map (·.1)) x) :
    budget.Allows (kinds sessions) (x.2.map fun _ => (key x.1).1) := by
  obtain ⟨name, _ | request⟩ := x
  · refine lt_of_eq_of_lt ?_ within.2
    rw [kinds, List.count_eq_countP, List.countP_map, List.countP_map]
    exact List.countP_congr fun one _ => by cases h : one.1.2 <;> simp [h]
  · refine lt_of_le_of_lt (List.count_le_length.trans (le_of_eq ?_)) within.2
    rw [kinds, ← List.map_reverse, ← List.map_reverse, List.takeWhile_map, List.takeWhile_map, List.length_map, List.length_map]
    congr 2; funext one; cases h : one.1.2 <;> simp [h]
theorem batchAt_last (sessions : Sessions Key) : batchAt (kinds sessions ++ [.batch]) sessions.length = some ((kinds sessions).count .batch) := by
  have : sessions.length = (kinds sessions).length := (List.length_map ..).symm
  simp [batchAt, this]
theorem kinds_link (sessions : Sessions Key) (name π) : kinds (sessions ++ [((name, none), π)]) = kinds sessions ++ [.link] := List.map_append
theorem kinds_batch (sessions : Sessions Key) (name request π) : kinds (sessions ++ [((name, some request), π)]) = kinds sessions ++ [.batch] := List.map_append
theorem last_link (sessions : Sessions Key) (x link) : last (sessions ++ [(x, .inl link)]) = some link := by simp [last]
theorem last_batch (sessions : Sessions Key) (x π) : last (sessions ++ [(x, .inr π)]) = last sessions := by simp [last]

variable (modes part Fits provider key) in
abbrev linked := (linking modes part Fits provider key).argument
variable (modes part Fits provider key) in
abbrev keys : (linked modes part Fits provider key).Keys := Argument.Keys.withCommitKeys (A := argument modes part Fits provider key) (((), ()), fun name => (key name, key name))
theorem run_ruled {α : Type} (hash : Hash) (step : RandomizedOracleAlgorithm α) : (ruled step).run hash = step.run (endRule.on hash) :=
  (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (run_underRule ..)
theorem run_pure {α : Type} (hash : Hash) (a : α) : (pure a : RandomizedOracleAlgorithm α).run hash = PMF.pure a := rfl

/-- The service, which hands out the first slot of a bit check alone, and what such a bit check tells. -/
abbrev firstOnly (provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness) (budget : LinkBudget) (weights : Weights) (safeguard : Safeguard) :=
  (running provider budget weights safeguard).trimming (I := (face Mode).withLinks (List ProofFiles)) (firstSlots 1)
abbrev firstTold (tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)) := trimmedLeak (Option.map (List.take 1)) (leakWithLinks tells)
theorem proofOf_first (files client bitCheck) : proofOf files client (Option.map (firstSlots 1) bitCheck) = proofOf files client bitCheck := by
  cases bitCheck <;> simp [proofOf, firstSlots, List.take_take]

/-- One honest turn. -/
theorem real_turn {budget : LinkBudget} {weights safeguard} (hash : Hash) (coins : provider.Randomness) (sessions : Sessions Key) (x : Key × Option Request) (state : (provider.service weights safeguard).State)
    (allowed : budget.Allows (kinds sessions) (x.2.map fun _ => (key x.1).1)) :
    Coupled (turn (reads modes part key) ((firstOnly provider budget weights safeguard).world.at hash) sessions.length x (kinds sessions, state))
      ((honestAt (keys modes part Fits provider key) hash).prove (last sessions, ⟨weights, safeguard, coins, state, (kinds sessions).count .batch, (kinds sessions).count .link⟩) x ())
      fun a b => b.1 = (reads modes part key).proof sessions x a.1.1 (((reads modes part key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions Key)
        a.2.1 = kinds now ∧ b.2 = (last now, ⟨weights, safeguard, coins, a.2.2, (kinds now).count .batch, (kinds now).count .link⟩) := by
  intro γ f g same
  obtain ⟨name, _ | request⟩ := x
  · replace allowed : budget.Allows (kinds sessions) (none : Option Mode) := allowed
    simp only [turn, reads, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, honestAt, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_underRule, Option.elim_none, Option.bind_none, if_pos allowed, run_pure, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, ?_⟩)
    simp [kinds_link, last_link]; rfl
  · replace allowed : budget.Allows (kinds sessions) (some (key name).1) := allowed
    by_cases bits : request.bits.isSome
    all_goals simp only [turn, reads, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, honestAt, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_underRule, Option.elim_some, Option.bind_some, if_pos allowed, run_pure, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false,
      Bool.false_eq_true, batchAt_last, PMF.bind_map]
    · refine congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => (PMF.pure_bind ..).trans (same _ _ ⟨by simp [reads, bits, proofOf_first], ?_⟩)))
      simp [kinds_batch, last_batch]; rfl
    · refine congrArg₂ _ rfl (funext fun made => same _ _ ⟨by simp [reads, bits], ?_⟩)
      simp [kinds_batch, last_batch]; rfl

/-- One simulated turn. -/
theorem ideal_turn {budget : LinkBudget} {turns} {inner : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)}
    {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} (sessions : Sessions Key) (x : Key × Option Request)
    (state : inner.State) (later) (log : QueryLog) (count : later.length = sessions.length) (allowed : budget.Allows (kinds sessions) (x.2.map fun _ => (key x.1).1))
    (told : ∀ request ∈ x.2, ∃ reports, tells ⟨(key x.1).1, [(alone (key x.1).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits]) :
    Coupled (turn (reads modes part key) (repeating ((inner.within budget).world (firstTold tells) turns)) sessions.length x (((kinds sessions, state), later), log))
      ((simulator modes part Fits provider key inner turns).linked.prove (last sessions, state, log, (kinds sessions).count .batch, (kinds sessions).count .link) x
        (x.2.map fun _ => ()))
      fun a b => b.1 = (reads modes part key).proof sessions x a.1.1 (((reads modes part key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions Key)
        a.2.1.1.1 = kinds now ∧ a.2.1.2.length = now.length ∧ b.2 = (last now, a.2.1.1.2, a.2.2, (kinds now).count .batch, (kinds now).count .link) := by
  intro γ f g same
  obtain ⟨name, _ | request⟩ := x
  · replace allowed : budget.Allows (kinds sessions) (none : Option Mode) := allowed
    simp only [turn, reads, repeating, ServiceSimulator.world, LinkingSimulator.within, trimmedLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, simulator,
      bind, pure, Option.elim_none, Option.bind_none, if_pos allowed, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, ?_⟩)
    simp [kinds_link, count]; exact congrArg (·, _) (last_link ..).symm
  · replace allowed : budget.Allows (kinds sessions) (some (key name).1) := allowed
    obtain ⟨reports, told, first⟩ : ∃ reports, tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits] := told request rfl
    replace first : request.bits.isSome → reports.take 1 = request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [first bits e, e]; rfl
    have kept : ∀ one, (later ++ [one])[sessions.length]? = some one := fun one => by simp [← count]
    by_cases bits : request.bits.isSome
    all_goals simp only [turn, reads, repeating, ServiceSimulator.world, LinkingSimulator.within, trimmedLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, simulator, told, kept,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, if_pos allowed, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false,
      Bool.false_eq_true, batchAt_last, Prod.map, id]
    · rw [← first bits]
      refine congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨by simp [reads, bits, Batch.corrupted]; rfl, ?_⟩))
      simp [kinds_batch, count]; exact congrArg (·, _) (last_batch ..).symm
    · refine congrArg₂ _ rfl (funext fun made => same _ _ ⟨by simp [reads, bits, Batch.corrupted]; rfl, ?_⟩)
      simp [kinds_batch, count]; exact congrArg (·, _) (last_batch ..).symm

variable (modes part Fits provider key) in
/-- What the argument publishes, from what the service publishes. -/
def opening (commitment : Commitment) (files : List ProofFiles) : (linked modes part Fits provider key).Keys × (linked modes part Fits provider key).Published :=
  let one := files.headD CodeToy.Argument.noFiles
  (keys modes part Fits provider key, cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights))
variable (V : (linked modes part Fits provider key).Watcher) (Z : (linked modes part Fits provider key).Environment)
/-- The argument's view, from the service's. -/
def rebuilt (u : ServiceView ((face Mode).withLinks (List ProofFiles))) : (linked modes part Fits provider key).View :=
  let start := opening modes part Fits provider key u.commitment u.published
  replay (reads modes part key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView ((face Mode).withLinks (List ProofFiles))) : Option (VerifiableInference.Batch (Option Mode)) := (Z (rebuilt V Z u)).map (reads modes part key).batch
def watching (commitment : Commitment) (files : List ProofFiles) : Adversary ((face Mode).withLinks (List ProofFiles)) :=
  let start := opening modes part Fits provider key commitment files
  adversary (reads modes part key) Z (V start) ⟨start, [], [], []⟩

variable {budget : LinkBudget} {turns : ℕ} {weights : Weights} {safeguard : Safeguard}
  (fair : CommitAndProve.Preprocessing.Fair (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key) (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) weights safeguard Z)
include fair
theorem fewer (v x) (chosen : Z v = some x) : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1

theorem real_eq (starts : Starts provider) (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) weights safeguard V Z).run hash =
    (((firstOnly provider budget weights safeguard).world.experiment (scheduler V Z) (watching V Z) turns).run hash).map fun u => some (rebuilt V Z u) := by
  have loop := fun coins commitment files state => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z ((firstOnly provider budget weights safeguard).world.at hash) (honestAt (keys modes part Fits provider key) hash) (fun _ => ())
    (fun now w s => w.1 = kinds now ∧ s = (last now, ⟨weights, safeguard, coins, w.2, (kinds now).count .batch, (kinds now).count .link⟩)) (fewer Z fair)
    (fun m => PMF.bind_pure _) (fun now w s q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, w) (hash q, s) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (by rintro v ⟨_, w⟩ _ x chosen ⟨rfl, rfl⟩; exact real_turn hash coins v.sessions x w (allows (fair v x chosen).2.2))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns ([], state) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  rw [World.experiment_at]
  obtain ⟨coins, -⟩ := (provider.sample.run hash).support_nonempty
  let go : (Commitment × Bytes) × (Commitment × Bytes) × (provider.service weights safeguard).State → PMF (Option (linked modes part Fits provider key).View) := fun (model, guard, state) =>
    let start := (keys modes part Fits provider key, cut (headLength modes.model) model, cut (headLength part) guard)
    (idealLoop (linked modes part Fits provider key) (honestAt (keys modes part Fits provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (none, ⟨weights, safeguard, coins, state, 0, 0⟩)).map some
  have both := congrArg (PMF.bind · go) (starts weights safeguard (endRule.on hash))
  simp only [PMF.bind_map] at both
  refine Eq.trans ?_ (both.symm.trans ?_)
  · simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, linked, Linking.argument, linking, argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
      run_ruled, through_run_bind, through_run_step, run_pure, PMF.bind_bind, realLoop_run, Option.map_some]
    refine congrArg _ (funext fun drawn => ?_)
    let model := (provider.releaseModel weights drawn).evaluate (endRule.on hash)
    let guard := (provider.releaseSafeguard weights safeguard drawn).evaluate (endRule.on hash)
    let files : List ProofFiles := [{ CodeToy.Argument.noFiles with weights := model.2, safeguardCommitment := guard.1, safeguardWeights := guard.2 }]
    exact congrArg (PMF.map some) ((loop drawn model.1 files (provider.begin weights safeguard drawn)).symm.trans (loop coins model.1 files _))
  · simp only [World.experiment, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, run_underRule, bind, through_run_bind, run_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun started => ?_)
    exact (congrArg (PMF.map some) (loop coins started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

variable {inner : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)}
theorem ideal_eq {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)}
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits]) :
    CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key) (simulator modes part Fits provider key inner turns).linked weights safeguard V Z =
      ((repeating ((inner.within budget).world (firstTold tells) turns)).experiment (scheduler V Z) (watching V Z) turns).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files state => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z (repeating ((inner.within budget).world (firstTold tells) turns))
    (simulator modes part Fits provider key inner turns).linked (fun x => (relation key Valid IsVerdict Admits).withLinks.shown x.1 weights safeguard x.2)
    (fun now w s => w.1.1.1 = kinds now ∧ w.1.2.length = now.length ∧ s = (last now, w.1.1.2, w.2, (kinds now).count .batch, (kinds now).count .link)) (fewer Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨⟨_, w⟩, later⟩, log⟩ _ q ⟨rfl, count, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, LinkingSimulator.within, Linking.Simulator.linked, simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨⟨_, w⟩, later⟩, log⟩ _ x chosen ⟨rfl, count, rfl⟩
      exact ideal_turn v.sessions x w later log count (allows (fair v x chosen).2.2)
        fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns ((([], state), []), []) _
    (Nat.zero_add _) ⟨rfl, rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..)))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

omit fair in
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key)
    (simulator modes part Fits provider key inner turns).linked weights safeguard V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (idealLoop_keeps (simulator modes part Fits provider key inner turns).linked _ Z (fun log s => s.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, batches, links⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    have renew : ∀ out ∈ (((simulator modes part Fits provider key inner turns).renew (state, log, batches, links)).map fun out =>
        ((.inl out.1, some out.1, out.2) : (linked modes part Fits provider key).Proof × (simulator modes part Fits provider key inner turns).linked.State)).support, out.2.2.2.1 = log := fun out made => by
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl
    rcases request with _ | request
    · exact renew out made
    rcases t with _ | t
    · exact renew out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
    by_cases bits : request.bits.isSome <;> simp only [bits, if_true, if_false, Bool.false_eq_true] at rest <;> obtain ⟨two, -, ends⟩ := (PMF.mem_support_bind_iff ..).1 rest <;>
      rw [(PMF.mem_support_pure_iff ..).1 ends]

/-- The distance, against a watcher within the limits of the service. -/
theorem near (starts : Starts provider) {admits : Mode → List ClientRequest → Prop} (takes : Takes key Valid Admits admits weights) {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)}
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    {most t : ℕ} {error} (few : turns ≤ most) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy (inner.within budget) (firstOnly provider budget weights safeguard) (firstTold tells) (Limits.withLinks ⟨admits, turns, most, most⟩) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) weights safeguard V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key)
        (simulator modes part Fits provider key inner turns).linked weights safeguard V Z) T) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact takes name request ((fair _ _ chosen).1 request rfl).1 ((fair _ _ chosen).2.1 request rfl),
    fun _ _ => bounded _ Z (fewer Z fair) _ ⟨_, [], [], []⟩ t _ _ (bound _) le few, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) weights safeguard V Z) (fun _ => T) =
      Prob ((firstOnly provider budget weights safeguard).world.experiment (scheduler V Z) (watching V Z) turns) ((fun u => some (rebuilt V Z u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair starts hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair told, repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.Hides
end KL.Keyed
