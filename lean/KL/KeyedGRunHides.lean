-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunHides.lean: zero knowledge with links for the provider as it runs, from that of a service whose reports are asked by slot. After KL/KeyedHides. -/
import KL.KeyedGRun
import KL.KeyedGRunKeys
import KL.KeyedGRunLoop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.AsRun
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation)
/-- The start of the service is a draw without questions, and then both releases. Parts change nothing. -/
def Begins {M W S A B : Type} (P : Provider M W S A B) : Prop := ∀ w s, P.sample.QueryBound 0 ∧ (P.service w s).Still ∧ ∃ release : P.Randomness → DeterministicOracleAlgorithm (Commitment × List ProofFiles),
  ((P.service w s).start = P.sample.bind fun r => (release r).asExperimentStep.bind fun y => .done (y.1, y.2, P.begin w s r)) ∧ ∀ r h, let y := (release r).evaluate h; let one := y.2.headD CodeToy.Argument.noFiles
    (P.releaseModel w r).evaluate h = (y.1, one.weights) ∧ (P.releaseSafeguard w s r).evaluate h = (one.safeguardCommitment, one.safeguardWeights)
/-- Service.after, which keeps the value to itself. -/
def keeping {I : Interface} {X : Type} (first : RandomizedOracleAlgorithm X) (s : X → Service I) : Service I :=
  ⟨Σ x, (s x).State, first.bind fun x => (s x).start.bind fun y => .done (y.1, y.2.1, ⟨x, y.2.2⟩), (Service.after first s).batch, (Service.after first s).part⟩
/-- Only the request at this slot is shown. -/
def marked (l : List ClientRequest) (slot : ℕ) : List (ClientRequest × Bool) := l.zipIdx.map fun y => (y.1, decide (y.2 = slot))
namespace Proof
open Keyed.Proof.Hides hiding Reads adversary replay bounded turn loop_eq reads rebuilt scheduler watching
theorem marked_all (l slot) : (marked l slot).map (·.1) = l := by simp [marked, Function.comp_def]
theorem marked_shown {l slot x} (e : l[slot]? = some x) : (marked l slot).zipIdx.filter (·.1.2) = [((x, true), slot)] := by
  have k : ∀ (l : List ClientRequest) n j, l[j]? = some x → ((l.zipIdx n).filter fun y => decide (y.2 = n + j)) = [(x, n + j)] := by
    intro l
    induction l with
    | nil => nofun
    | cons a l ih =>
      rintro n (_ | j) e
      · cases e; rw [List.zipIdx_cons, List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]; · rfl
        intro y m; have := List.le_snd_of_mem_zipIdx m; simp; omega
      · rw [List.zipIdx_cons, List.filter_cons_of_neg (by simp)]; have := ih (n + 1) j e; rwa [Nat.add_right_comm] at this
  have same : (marked l slot).zipIdx = l.zipIdx.map fun y => ((y.1, decide (y.2 = slot)), y.2) := List.ext_getElem (by simp [marked]) fun i _ _ => by simp [marked]
  have := k l 0 slot e; rw [Nat.zero_add] at this
  rw [same, List.filter_map, show ((fun y : (ClientRequest × Bool) × ℕ => y.1.2) ∘ _) = fun y : ClientRequest × ℕ => decide (y.2 = slot) from rfl, this]; simp
theorem marked_corrupted {M l slot x} {m : M} (e : l[slot]? = some x) : Batch.corrupted ⟨m, marked l slot⟩ = [x] := by
  have := congrArg (List.map (·.1.1)) (marked_shown e)
  rw [← List.zipIdx_map_fst 0 (marked l slot), Batch.corrupted, List.filter_map, List.map_map]; exact this
variable {M W S Key X : Type} {modes : Modes M W S ℕ} {part : Committed modes.Name S} {Fits : M → List Token → List Token → Prop} {key : Key → M × ℕ}
  {Valid : M → W → List Token → List Token → Prop} {IsVerdict : M → W → S → List Token → List Token → ℕ → Prop} {Admits : M → List ClientRequest → Prop}
  {count : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (count + 1) → X → Provider M W S modes.model.Randomness part.Randomness} {keys : KeyPlan (Turn M W S)} {seating : Seating M} {company : W → S → M → ClientRequest → ℕ → List ClientRequest}
abbrev slotTurns (M : Type) : Interface := ((face M).withLinks (List ProofFiles)).asking (Option ℕ)
variable (first p keys seating company) in
abbrev whole : Provider M W S modes.model.Randomness part.Randomness := .behind first fun x => .asRun (p · x) keys seating company
variable (first p) in
/-- The service with fresh draws. -/
abbrev below (budget : LinkBudget) (w : W) (s : S) : Service (slotTurns M) := drawnService fun i => keeping first.asExperimentStep fun x => (((p i x).service w s).within budget).asking () slotPart
variable (first p keys) in
abbrev derived (budget : LinkBudget) (w : W) (s : S) : Service (slotTurns M) := ((below first p budget w s).derived (blind _ ((w, s), ·) keys.derivation)).underRule endRule
variable (modes part key seating) in
def reads (company : M → ClientRequest → ℕ → List ClientRequest) : Reads (slotTurns M) (Key × Option Request) (Link ⊕ Option Link × Keyed.Proof) where
  bound x := x.2.elim 0 fun request => seating.bound (key x.1).1 (alone (key x.1).2 request)
  batch x r := x.2.elim ⟨none, []⟩ fun request => let m := (key x.1).1; let a := alone (key x.1).2 request; ⟨some m, marked (company m a r) (seating.slot m a r)⟩
  ask x r := x.2.bind fun request => if request.bits.isSome then some (some (seating.slot (key x.1).1 (alone (key x.1).2 request) r)) else none
  proof sessions shown bitCheck := match shown.1 with
    | none => .inl (linkOf modes part ((shown.2.1.bind (·.getRight?)).getD []))
    | some _ => .inr (last sessions, proofOf ((shown.2.1.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)) ((shown.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
variable {budget : LinkBudget} {w : W} {s : S}
variable (first p keys seating company budget w s) in
def Real (now : Sessions Key) (τ : (derived first p keys budget w s).State) (σ : Option Link × (whole first p keys seating company).State) : Prop :=
  ∃ i x st kept N slot coins, τ = (⟨i, x, kinds now, st⟩, kept, N) ∧ σ = (last now, ⟨w, s, coins, ⟨x, (⟨i, st⟩, kept, seen ((w, s), ·) N), slot⟩, (kinds now).count .batch, (kinds now).count .link⟩)
/-- One honest turn. -/
theorem real_turn (still : ∀ i x, ((p i x).service w s).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option Request) (τ σ) (rel : Real first p keys seating company budget w s now τ σ)
    (allowed : budget.Allows (kinds now) (x.2.map fun _ => (key x.1).1))
    (seats : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, (company w s m a r)[seating.slot m a r]? = some a) :
    let D := reads modes part key seating (company w s)
    Coupled (turn D ((derived first p keys budget w s).world.at hash) now.length x τ) ((honestAt (Keyed.Proof.Hides.keys modes part Fits (whole first p keys seating company) key) hash).prove σ x ())
      fun a b => b.1 = D.proof now a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ Real first p keys seating company budget w s (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨i, y, st, kept, N, slot, coins, rfl, rfl⟩ := rel
  obtain ⟨name, _ | request⟩ := x
  · replace allowed : budget.Allows (kinds now) (none : Option M) := allowed
    simp only [D, turn, reads, World.at, Service.world, Service.underRule, Service.derived, drawnService, keeping, Service.after, Service.asking, LinkingService.within, honestAt, Argument.Keys.withCommitKeys, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      Provider.behind, Provider.asRun, Provider.seated, Provider.fromKeys, Provider.drawn, LinkingService.behind, derive_bind, Derivation.derive, RandomizedOracleAlgorithm.run,
      bind, pure, Ride.run_bind, run_underRule, Option.elim_none, Option.bind_none, if_pos allowed, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const (PMF.uniformOfFintype (Fin (0 + 1))) _)
    refine derive_seen _ _ kept (.call (.inl (none, [])) :: N) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    exact same _ _ ⟨rfl, i, y, a.1.2, a.2.1, a.2.2, slot, coins, by rw [kinds_link]; rfl, by simp [kinds_link, last_link]; rfl⟩
  · replace allowed : budget.Allows (kinds now) (some (key name).1) := allowed
    have shown (r : Fin _) := marked_shown (seats request rfl r (Nat.lt_succ_iff.1 r.2))
    by_cases bits : request.bits.isSome
    all_goals simp only [D, turn, reads, World.at, Service.world, Service.underRule, Service.derived, drawnService, keeping, Service.after, Service.asking, LinkingService.within, honestAt, Argument.Keys.withCommitKeys, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      Provider.behind, Provider.asRun, Provider.seated, Provider.fromKeys, Provider.drawn, LinkingService.behind, derive_bind, Derivation.derive, RandomizedOracleAlgorithm.run, marked_all, shown, List.headD_cons,
      bind, pure, Ride.run_bind, run_underRule, Option.elim_some, Option.bind_some, if_pos allowed, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false, Bool.false_eq_true, batchAt_last, PMF.bind_map]
    all_goals refine congrArg _ (funext fun r => derive_seen _ _ kept (.call (.inl _) :: N) (.inl rfl) _ _ _ ?_); rintro a _ ⟨rfl, -⟩
    · obtain ⟨q, e⟩ := still i y a.1.2.2 ((kinds now).count .batch) ()
      simp only [e, Derivation.derive, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      exact same _ _ ⟨by simp [D, reads, bits], i, y, a.1.2.2, a.2.1, .call (.inr (now.length, some _)) :: a.2.2, _, coins, by rw [kinds_batch]; rfl, by simp [kinds_batch, last_batch]; rfl⟩
    · exact same _ _ ⟨by simp [D, reads, bits], i, y, a.1.2.2, a.2.1, a.2.2, _, coins, by rw [kinds_batch]; rfl, by simp [kinds_batch, last_batch]; rfl⟩
variable {P : Provider M W S modes.model.Randomness part.Randomness} {inner : BySlot M} {turns : ℕ} {tells : VerifiableInference.Batch M → PMF ((List Bool × List ℕ) × List ℕ)}
/-- The batch holds the request at the slot, and the leak tells its bit, the slot and the verdict there. -/
def Told (tells : VerifiableInference.Batch M → PMF ((List Bool × List ℕ) × List ℕ)) (m : M) (a : ClientRequest) (bits : Option ℕ) (l : List ClientRequest) (slot : ℕ) : Prop :=
  l[slot]? = some a ∧ ∃ reports, tells ⟨m, marked l slot⟩ = PMF.pure (([true], [slot]), reports) ∧ ∀ b ∈ bits, reports[slot]? = some b
/-- One simulated turn. -/
theorem ideal_turn {company : M → ClientRequest → ℕ → List ClientRequest} (now : Sessions Key) (x : Key × Option Request) (state : inner.State) (later) (log : QueryLog) (count : later.length = now.length)
    (told : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, Told tells m a request.bits (company m a r) (seating.slot m a r)) :
    let D := reads modes part key seating company
    Coupled (turn D (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)) now.length x ((state, later), log))
      ((seatedSimulator modes part Fits P key inner seating turns).linked.prove (last now, state, log, now.length) x (x.2.map fun _ => ()))
      fun a b => b.1 = D.proof now a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (last next, a.2.1.1, a.2.2, next.length) := by
  intro D γ f g same
  obtain ⟨name, _ | request⟩ := x
  · simp only [D, turn, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, seatedSimulator,
      bind, pure, Option.elim_none, Option.bind_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const (PMF.uniformOfFintype (Fin (0 + 1))) _)
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, by simp [count], ?_⟩)
    simp; exact congrArg (·, _) (last_link ..).symm
  · have kept : ∀ one, (later ++ [one])[now.length]? = some one := fun one => by simp [← count]
    simp only [D, turn, Linking.Simulator.linked, seatedSimulator, Option.map_some, PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨sits, reports, tell, own⟩ := told request rfl r (Nat.lt_succ_iff.1 r.2)
    replace own : request.bits.isSome → cutTo (some (seating.slot (key name).1 (alone (key name).2 request) r)) reports = request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [cutTo, Option.elim_some, own bits e, e]
    dsimp only at tell sits
    by_cases bits : request.bits.isSome
    all_goals simp only [reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, PMF.pure_map, tell, kept, marked_corrupted sits,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false, Bool.false_eq_true, Prod.map]
    · rw [← own bits]
      refine congrArg _ (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨by simp [D, reads, bits]; rfl, by simp [count], ?_⟩))
      simp; exact congrArg (·, _) (last_batch ..).symm
    · refine congrArg _ (funext fun made => same _ _ ⟨by simp [D, reads, bits]; rfl, by simp [count], ?_⟩)
      simp; exact congrArg (·, _) (last_batch ..).symm
section
variable (seating) (company : M → ClientRequest → ℕ → List ClientRequest) (V : (linked modes part Fits P key).Watcher) (Z : (linked modes part Fits P key).Environment)
def rebuilt (u : ServiceView (slotTurns M)) : (linked modes part Fits P key).View :=
  let start := opening modes part Fits P key u.commitment u.published
  replay (reads modes part key seating company) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView (slotTurns M)) : Option (VerifiableInference.Batch (Option M)) := (Z (rebuilt seating company V Z u)).map ((reads modes part key seating company).next · u.randomSamples)
def watching (commitment : Commitment) (files : List ProofFiles) : Adversary (slotTurns M) :=
  let start := opening modes part Fits P key commitment files
  adversary (reads modes part key seating company) Z (V start) ⟨start, [], [], []⟩
variable {seating company}
theorem ideal_eq (fair : CommitAndProve.Preprocessing.Fair (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits P key) (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) w s Z)
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name w s request → let m := (key name).1; let a := alone (key name).2 request
      Admits m [a] → ∀ r ≤ seating.bound m a, Told tells m a request.bits (company m a r) (seating.slot m a r)) :
    CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits P key) (seatedSimulator modes part Fits P key inner seating turns).linked w s V Z =
      ((repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)).experiment (scheduler seating company V Z) (watching seating company V Z) turns).map fun u => some (rebuilt seating company V Z u) := by
  have loop := fun commitment files state => loop_eq (A := linked modes part Fits P key) (reads modes part key seating company) Z (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns))
    (seatedSimulator modes part Fits P key inner seating turns).linked (fun x => (relation key Valid IsVerdict Admits).withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (last now, u.1.1, u.2, now.length)) (fewer Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨count, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, Linking.Simulator.linked, seatedSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨count, rfl⟩
      exact ideal_turn v.sessions x u later log count fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt seating company V Z) (V (opening modes part Fits P key commitment files)) ⟨opening modes part Fits P key commitment files, [], [], []⟩ { commitment, published := files } turns ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits P key)
    (seatedSimulator modes part Fits P key inner seating turns).linked w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (idealLoop_keeps (seatedSimulator modes part Fits P key inner seating turns).linked _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    have renew : ∀ out ∈ (((seatedSimulator modes part Fits P key inner seating turns).renew (state, log, turn)).map fun out =>
        ((.inl out.1, some out.1, out.2) : (linked modes part Fits P key).Proof × (seatedSimulator modes part Fits P key inner seating turns).linked.State)).support, out.2.2.2.1 = log := fun out made => by
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl
    rcases request with _ | request
    · exact renew out made
    rcases t with _ | t
    · exact renew out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨r, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
    obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 rest
    obtain ⟨two, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 rest
    rfl
end
theorem real_start (V : (linked modes part Fits P key).Watcher) (Z hash) : (CommitAndProve.Preprocessing.realExp (linked modes part Fits P key) w s V Z).run hash = (P.sample.run (endRule.on hash)).bind fun r =>
    let start := (Keyed.Proof.Hides.keys modes part Fits P key, cut (headLength modes.model) ((P.releaseModel w r).evaluate (endRule.on hash)), cut (headLength part) ((P.releaseSafeguard w s r).evaluate (endRule.on hash)))
    (CommitAndProve.Preprocessing.idealLoop (linked modes part Fits P key) (honestAt (Keyed.Proof.Hides.keys modes part Fits P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (none, ⟨w, s, r, P.begin w s r, 0, 0⟩)).map some := by
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, Linking.argument, linking, argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, through_run_step, run_pure, PMF.bind_bind, realLoop_run, Option.map_some]
  rfl
theorem started (begins : ∀ i x, Begins (p i x)) (hash : Hash) : let P := whole first p keys seating company; let h := endRule.on hash
    Coupled (((derived first p keys budget w s).world.at hash).start) (P.sample.run h) fun a r => let one := a.2.1.headD CodeToy.Argument.noFiles
      (P.releaseModel w r).evaluate h = (a.1, one.weights) ∧ (P.releaseSafeguard w s r).evaluate h = (one.safeguardCommitment, one.safeguardWeights) ∧
      Real first p keys seating company budget w s ([] : Sessions Key) a.2.2 (none, ⟨w, s, r, P.begin w s r, 0, 0⟩) := by
  intro P h γ f g same
  choose release start heads using fun i x => (begins i x w s).2.2
  simp only [P, World.at, Service.world, Service.underRule, Service.derived, drawnService, keeping, Service.asking, LinkingService.within, start, run_underRule, bind, pure, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
    PMF.bind_bind, PMF.pure_bind, Derivation.derive, derive_bind, Provider.behind, Provider.asRun, Provider.seated, Provider.fromKeys, Provider.drawn]
  refine follow_seen h count _ [] [] _ _ _ ?_
  rintro ⟨i, kept, N⟩ _ ⟨rfl, none⟩
  obtain ⟨N', e, sees, none⟩ := derive_step (t := ((w, s), ·)) (D := keys.derivation) h first kept N none
  erw [e, PMF.pure_bind, ← sees]
  refine derive_seen h _ kept N' (.inr (begins i _ w s).1) _ _ _ ?_
  rintro ⟨r, kept, N⟩ _ ⟨rfl, none'⟩
  obtain ⟨N', e, sees, -⟩ := derive_step (t := ((w, s), ·)) (D := keys.derivation) h (release i _ r) kept N (none'.trans none)
  erw [e, PMF.pure_bind]
  exact same _ _ ⟨(heads ..).1, (heads ..).2, i, _, _, kept, N', 0, _, rfl, by erw [sees]; rfl⟩
variable (V : (linked modes part Fits (whole first p keys seating company) key).Watcher) (Z : (linked modes part Fits (whole first p keys seating company) key).Environment)
  (fair : CommitAndProve.Preprocessing.Fair (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits (whole first p keys seating company) key) (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) w s Z)
  (begins : ∀ i x, Begins (p i x))
  (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name w s request → let m := (key name).1; let a := alone (key name).2 request
    Admits m [a] → ∀ r ≤ seating.bound m a, Told tells m a request.bits (company w s m a r) (seating.slot m a r))
include fair begins told
theorem real_eq (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked modes part Fits (whole first p keys seating company) key) w s V Z).run hash =
    (((derived first p keys budget w s).world.experiment (scheduler seating (company w s) V Z) (watching seating (company w s) V Z) turns).run hash).map fun u => some (rebuilt seating (company w s) V Z u) := by
  let P := whole first p keys seating company
  have loop := fun commitment files τ σ rel => loop_eq (A := linked modes part Fits P key) (reads modes part key seating (company w s)) Z ((derived first p keys budget w s).world.at hash) (honestAt (Keyed.Proof.Hides.keys modes part Fits P key) hash) (fun _ => ())
    (Real first p keys seating company budget w s) (fewer Z fair)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn (fun i x => (begins i x w s).2.1) hash v.sessions x τ σ rel (allows (fair v x chosen).2.2)
      fun request mem r le => (told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem) r le).1)
    (rebuilt seating (company w s) V Z) (V (opening modes part Fits P key commitment files)) ⟨opening modes part Fits P key commitment files, [], [], []⟩ { commitment, published := files } turns τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans (started (Key := Key) begins hash _ _ _ fun a r ⟨e, e', rel⟩ => ?_))
  rw [e, e']
  exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop a.1 a.2.1 a.2.2 _ rel))
/-- The distance, against a watcher within the limits of the service. -/
theorem near {admits : M → List ClientRequest → Prop} (fits : ∀ name request, (relation key Valid IsVerdict Admits).holds name w s request → let m := (key name).1; let a := alone (key name).2 request
      Admits m [a] → ∀ r ≤ seating.bound m a, admits m (company w s m a r)) {most t : ℕ} {error} (few : turns ≤ most) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk (derived first p keys budget w s) (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, most, most⟩) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits (whole first p keys seating company) key) w s V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits (whole first p keys seating company) key)
        (seatedSimulator modes part Fits (whole first p keys seating company) key inner seating turns).linked w s V Z) T) ≤ error := by
  let F := rebuilt seating (company w s) V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler seating (company w s) V Z, watching seating (company w s) V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((reads modes part key seating (company w s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg _ (marked_all ..)).mpr (fits name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)),
    fun _ _ => bounded _ Z (fewer Z fair) _ ⟨_, [], [], []⟩ t _ _ (bound _) le few, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits (whole first p keys seating company) key) w s V Z) (fun _ => T) =
      Prob ((derived first p keys budget w s).world.experiment (scheduler seating (company w s) V Z) (watching seating (company w s) V Z) turns) ((fun u => some (F u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair begins told hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair told, repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof
open KL.Keyed.AsRun.Proof in
/-- **Zero knowledge with links**, up to any bound on the queries. -/
theorem zeroKnowledge {M W S Key X : Type} {modes : Modes M W S ℕ} {part : Committed modes.Name S} {Fits} {key : Key → M × ℕ} {Valid IsVerdict Admits} {count : ℕ} {first : DeterministicOracleAlgorithm X}
    {p : Fin (count + 1) → X → Provider M W S modes.model.Randomness part.Randomness} {keys seating} {company : W → S → M → ClientRequest → ℕ → List ClientRequest} (begins : ∀ i x, Begins (p i x)) {budget : LinkBudget} {turns most : ℕ} (few : turns ≤ most)
    {admits : W → S → M → List ClientRequest → Prop} {inner : BySlot M} {tells : W → S → VerifiableInference.Batch M → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ w s name request, (relation key Valid IsVerdict Admits).holds name w s request → let m := (key name).1; let a := alone (key name).2 request
      Admits m [a] → ∀ r ≤ seating.bound m a, admits w s m (company w s m a r) ∧ Told (tells w s) m a request.bits (company w s m a r) (seating.slot m a r))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (derived first p keys budget w s) (slotLeak (leakWithLinks (tells w s))) (Limits.withLinks ⟨admits w s, turns, most, most⟩) error) :
    let P := Proof.whole first p keys seating company
    CommitAndProve.Preprocessing.ZeroKnowledge (relation key Valid IsVerdict Admits).withLinks (linking modes part Fits P key).argument
      (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) (seatedSimulator modes part Fits P key inner seating turns).linked fun queries => if queries ≤ most then error else 1 := by
  intro P w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair begins (fun n r a b i l => (told w s n r a b i l).2) (fun n r a b i l => (told w s n r a b i l).1) few le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed.AsRun
