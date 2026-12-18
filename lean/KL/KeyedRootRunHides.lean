-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootRunHides.lean: zero knowledge with links by kit under a root, for the provider that deals. After KL/KeyedGRunKitsHides, whose turns it reuses, and KL/KeyedRootHides. -/
import KL.KeyedRootRun
import KL.KeyedGRunKitsHides
import KL.KeyedRootHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup)
namespace Proof.DealingRooted
open CommitAndProve.Preprocessing (Simulator idealLoop LinkingByKey)
open Hides (Coupled served honestAt repeating run_ruled run_pure)
open ByKit (Link Sessions kitOf linksOf links recent)
open AsRun.Proof (adversary replay bounded loop_eq Told marked_all)
open Turns (each_done)
open Dealing (reads Counts low high Real real_turn leak ideal_turn)
open Kits.Root (noRoot noTwins)
def also {I : Interface} {X Pf : Type} (D : AsRun.Proof.Reads I X Pf) (Y : Type) : AsRun.Proof.Reads (I.also Y) X Pf := ⟨D.bound, D.batch, D.ask, D.proof⟩
/-- A request doesn't read the start. -/
theorem turn_also {I : Interface} {Y X Pf : Type} (D : AsRun.Proof.Reads I X Pf) (W : World PMF I) (start n x w) : AsRun.Proof.turn (also D Y) { W with start } n x w = AsRun.Proof.turn D W n x w := by
  unfold AsRun.Proof.turn
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun _ => ?_))
  rw [show (also D Y).ask x r = D.ask x r from rfl]; cases D.ask x r <;> rfl
variable {K : Kits} {T : K.Root} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {D : T.Several X n} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
  {more : ∀ i x rows safeguards, ((D.kits i x).whole budget draw (outset i x) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
  {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {w : T.Rows} {s : K.Safeguards}
variable (first D seating company) in
abbrev whole : T.Provider := (D.dealing seating company).behind first
variable (first D budget draw outset more w s) in
abbrev below : Service T.slotFace := (Kits.Root.slotService D first budget draw outset more w s).underRule endRule
variable (T key seating) in
abbrev rooted (company : K.Place → ClientRequest → ℕ → List ClientRequest) : AsRun.Proof.Reads T.slotFace (Key × Option Request) (Link ⊕ Option Link × Keyed.Proof) := also (reads key seating company) T.Files
section
variable (P : T.Provider) (key : Key → K.Place × ℕ)
abbrev linked := (Kits.Root.byKit P key).argument (kitOf key)
abbrev keys : (linked P key).Keys := Argument.Keys.withGroups (A := Kits.Root.argument P key) (kitOf key) (((), ()), fun name => (key name, key name))
def posted (model : K.Kit → Commitment × Bytes) (names : K.Kit → Bytes) (files : T.Files) (safeguard : K.Kit → Commitment × Bytes) : (linked P key).Keys × (linked P key).Published := (keys P key, (Turns.Rooted.posted P key model names files safeguard).2)
def opening (published : T.slotFace.Published) : (linked P key).Keys × (linked P key).Published := (keys P key, (Turns.Rooted.opening P key published).2)
end
theorem rootedTurn (hash : Hash) (now : Sessions Key) (x : Key × Option Request) (τ σ) (rel : Real first D.kits key budget draw outset seating company (D.weights w) s now τ σ)
    (allowed : let kit := kitOf key x.1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches)
    (seats : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, (company (D.weights w) s m a r)[seating.slot m a r]? = some a) : let E := rooted T key seating (company (D.weights w) s)
    Coupled (AsRun.Proof.turn E ((below first D budget draw outset more w s).world.at hash) now.length x τ) ((honestAt (keys (whole first D seating company) key) hash).prove σ x ())
      fun a b => b.1 = E.proof now a.1.1 ((E.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ Real first D.kits key budget draw outset seating company (D.weights w) s (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  refine (congrArg (Coupled · _ _) (turn_also (reads key seating (company (D.weights w) s)) ((Dealing.below first D.kits budget draw outset (D.weights w) s).world.at hash) ..)).mpr ?_
  have := real_turn hash now x τ σ rel allowed seats
  obtain ⟨_, _ | _⟩ := x <;> exact this
variable {P : T.Provider} {inner : T.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
section
variable (seating) (company : K.Place → ClientRequest → ℕ → List ClientRequest) (V : (linked P key).Watcher) (Z : (linked P key).Environment)
def rebuilt (u : ServiceView T.slotFace) : (linked P key).View := let start := opening P key u.published
  replay (rooted T key seating company) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView T.slotFace) : Option (VerifiableInference.Batch T.slotFace.Mode) := (Z (rebuilt seating company V Z u)).map ((rooted T key seating company).next · u.randomSamples)
def watching (_ : Commitment) (published : T.slotFace.Published) : Adversary T.slotFace := let start := opening P key published
  adversary (rooted T key seating company) Z (V start) ⟨start, [], [], []⟩
variable {seating company} {R : Relation Key T.Rows K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
theorem fewer (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count) (v x) (chosen : Z v = some x) : v.sessions.length < count := by
  have lt : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1
  exact lt.trans_le few
theorem ideal_eq (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company m a r) (seating.slot m a r)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler seating company V Z) (watching seating company V Z) count).map fun u => some (rebuilt seating company V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (rooted T key seating company) Z (repeating (inner.perAsk.world (leak tells) count))
    ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (kitOf key) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, Kits.Root.seatedByKit, Kits.seatedByKit, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (reads key seating company) (repeating (inner.without.perAsk.world (leak tells) count)) ..)).mpr ?_
      have := ideal_turn (P := P.kits) (inner := inner.without) (count := count) v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt seating company V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Hides.idealLoop_keeps ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, number⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request
    swap; rcases t with _ | t; swap
    · obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨r, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
      obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 rest
      obtain ⟨two, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 rest
      rfl
    all_goals
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl
end
theorem real_start (V : (linked P key).Watcher) (Z hash) : let h := endRule.on hash; let m := P.weights w
    (CommitAndProve.Preprocessing.realExp (linked P key) w s V Z).run hash = (P.kits.sample.run h).bind fun r => ((P.files w r).run h).bind fun made =>
    let start := posted P key (fun kit => (P.kits.releaseModel m r kit).evaluate h) (fun kit => (P.names m r kit).evaluate h) made.2 fun kit => (P.kits.releaseSafeguard m s r kit).evaluate h
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨m, s, r, P.kits.begin m s r, fun _ => 0, 0⟩)).map some := by
  have made {α : Type} (f : K.Kit → DeterministicOracleAlgorithm α) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Kits.Root.byKit, Kits.Root.argument, Kits.byKit, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
  rfl
theorem started (starts : ∀ i x, Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x)) (hash : Hash) {γ : Type} (f : _ → PMF γ)
    (g : (K.Kit → Commitment × Bytes) × (K.Kit → Bytes) × T.Files × (K.Kit → Commitment × Bytes) × (∀ kit, ((whole first D seating company).kits.service (D.weights w) s kit).State) → PMF γ) :
    let P := whole first D seating company; let h := endRule.on hash; let m := D.weights w
    (∀ c (published : T.slotFace.Published) i x st, let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
      f (c, published, low first budget draw outset i x (fun _ => []) st []) = g (fun kit => ((published.1 kit).1, (one kit).weights), fun kit => (one kit).names, published.2, fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights), high first seating company i x st fun _ => 0)) →
    (((below first D budget draw outset more w s).world.at hash).start).bind f = (P.kits.sample.run h).bind fun r => ((P.files w r).run h).bind fun made =>
      g (fun kit => (P.kits.releaseModel m r kit).evaluate h, fun kit => (P.names m r kit).evaluate h, made.2, fun kit => (P.kits.releaseSafeguard m s r kit).evaluate h, P.kits.begin m s r) := by
  intro P h m same
  let x := first.evaluate h
  have each i : ((((D.one i).at x).whole budget draw (outset i x) (more i x) w s).start.run h).bind (fun y => f (y.1, y.2.1, ⟨i, fun kit => ((y.2.2.1 kit).1, ⟨x, (y.2.2.1 kit).2⟩), y.2.2.2⟩)) =
      ((D.kits i x).sample.run h).bind fun r => ((D.files i x w r).run h).bind fun made => g (fun kit => ((D.kits i x).releaseModel m r kit).evaluate h, fun kit => (D.names i x m r kit).evaluate h, made.2,
        fun kit => ((D.kits i x).releaseSafeguard m s r kit).evaluate h, high first seating company i x ((D.kits i x).begin m s r) fun _ => 0) := by
    have both := congrArg (PMF.bind · fun y => g (y.1, y.2.1, y.2.2.1, y.2.2.2.1, high first seating company i x (fun kit => (y.2.2.2.2.1 kit).2) fun _ => 0)) (starts i x w s h)
    refine Eq.trans ?_ (((PMF.bind_map ..).symm.trans both).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))))
    refine ProofService.bind_congr_support _ fun y m => ?_
    obtain ⟨r, -, e⟩ := (PMF.mem_support_bind_iff ..).1 (starts i x w s h ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩ :)
    obtain ⟨made, -, e⟩ := (PMF.mem_support_map_iff ..).1 e
    obtain ⟨c, published, σ⟩ := y
    obtain rfl : _ = σ := congrArg (·.2.2.2.2) e
    exact same c published i x _
  have right : (P.kits.sample.run h) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => ((D.kits i x).sample.run h).map fun r => ⟨x, i, r⟩ := by
    simp only [P, Kits.Root.Providers.behind, Kits.Root.Several.dealing, Kits.Provider.behind, Kits.Provider.dealing, Kits.Provider.seated, Kits.Provider.drawn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Ride.run_step]; rfl
  rw [right]
  simp only [World.at, Service.world, Service.underRule, Kits.Root.slotService, drawnService, Service.asking, run_underRule, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun i => (congrArg (PMF.bind · _) (Kits.Root.start_behind (first := first) (P := D.one i) (outset := outset i) (more := more i) w s h)).trans ?_)
  rw [Ride.run_step, PMF.pure_bind]
  exact (PMF.bind_map ..).trans ((each i).trans (Eq.symm ((PMF.bind_map ..).trans rfl)))
variable (V : (linked (whole first D seating company) key).Watcher) (Z : (linked (whole first D seating company) key).Environment)
  {R : Relation Key T.Rows K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked (whole first D seating company) key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
  (starts : ∀ i x, Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x)) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
  (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
include fair few starts within told
theorem real_eq (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked (whole first D seating company) key) w s V Z).run hash =
    (((below first D budget draw outset more w s).world.experiment (scheduler seating (company (D.weights w) s) V Z) (watching seating (company (D.weights w) s) V Z) count).run hash).map fun u => some (rebuilt seating (company (D.weights w) s) V Z u) := by
  let P := whole first D seating company
  have loop := fun commitment published τ σ rel => loop_eq (A := linked P key) (rooted T key seating (company (D.weights w) s)) Z ((below first D budget draw outset more w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (Real first D.kits key budget draw outset seating company (D.weights w) s) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => rootedTurn hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2])
      fun request mem r le => (told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem) r le).1)
    (rebuilt seating (company (D.weights w) s) V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  obtain ⟨coins, -⟩ := (P.kits.sample.run hash).support_nonempty
  let go (coins : P.kits.Randomness) : (K.Kit → Commitment × Bytes) × (K.Kit → Bytes) × T.Files × (K.Kit → Commitment × Bytes) × (∀ kit, (P.kits.service (D.weights w) s kit).State) → PMF (Option (linked P key).View) := fun (one, names, files, other, st) =>
    let start := posted P key one names files other
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨D.weights w, s, coins, st, fun _ => 0, 0⟩)).map some
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ((started (company := company) (seating := seating) starts hash _ (go coins) fun c published i x st => ?_).trans ?_))
  · exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop c published _ _ ⟨i, x, _, st, [], _, coins, fresh, rfl, rfl⟩))
  refine congrArg _ (funext fun r => congrArg _ (funext fun made => ?_))
  let one kit := (P.kits.releaseModel (D.weights w) r kit).evaluate (endRule.on hash)
  let other kit := (P.kits.releaseSafeguard (D.weights w) s r kit).evaluate (endRule.on hash)
  let published : T.slotFace.Published := (fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with
    weights := (one kit).2, names := (P.names (D.weights w) r kit).evaluate (endRule.on hash), safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }]), made.2)
  let st := (D.kits r.2.1 r.1).begin (D.weights w) s r.2.2
  exact congrArg (PMF.map some) ((loop default published _ _ ⟨r.2.1, r.1, _, st, [], fun _ => 0, coins, fresh, rfl, rfl⟩).symm.trans (loop default published _ _ ⟨r.2.1, r.1, _, st, [], fun _ => 0, r, fresh, rfl, rfl⟩))
/-- The distance, against a watcher within the limits of the service. -/
theorem near {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} (fits : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits m.1 m.2 (company (D.weights w) s m a r)) {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk (below first D budget draw outset more w s) (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked (whole first D seating company) key) w s V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked (whole first D seating company) key)
        ((Kits.Root.seatedByKit (whole first D seating company) key inner seating count).linked (kitOf key)) w s V Z) T) ≤ error := by
  let F := rebuilt seating (company (D.weights w) s) V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler seating (company (D.weights w) s) V Z, watching seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (marked_all ..)).mpr (fits name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)),
    fun _ _ => bounded _ Z (fewer Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked (whole first D seating company) key) w s V Z) (fun _ => T) =
      Prob ((below first D budget draw outset more w s).world.experiment (scheduler seating (company (D.weights w) s) V Z) (watching seating (company (D.weights w) s) V Z) count) ((fun u => some (F u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few starts within told hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair few told, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
omit fair few starts within told
/-- **Zero knowledge with links by kit under a root**, up to any bound on the queries. -/
theorem zeroKnowledge (starts : ∀ i x, Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x)) {links N : K.Kit → ℕ} {most parts : ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
    (few : turns ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop} {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company (D.weights w) s m a r) ∧ Told (tells w s m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (below first D budget draw outset more w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let P := whole first D seating company
    ZeroKnowledge R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) fun queries => if queries ≤ most then error else 1 := by
  intro P w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 starts within (fun n r a b i l => (told w s n r a b i l).2) (fun n r a b i l => (told w s n r a b i l).1) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end Proof.DealingRooted
end KL.Keyed
