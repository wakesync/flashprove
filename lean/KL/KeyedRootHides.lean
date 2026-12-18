-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootHides.lean: zero knowledge with links for kits under a root, from that of their services as one. After KL/KeyedKitsHides, whose turns it reuses. -/
import KL.KeyedRootSystem
import KL.KeyedKitsHides
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation idealLoop)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
namespace Proof.Turns
open Hides (Coupled honestAt repeating run_ruled run_pure)
section
variable {I : Interface} {Y X Pf : Type}
def Reads.also (D : Reads I X Pf) (Y : Type) : Reads (I.also Y) X Pf := ⟨D.batches, D.ask, D.proof, D.some⟩
theorem inTurn_also (W : World PMF I) (start) : ∀ l w, inTurn (I := I.also Y) { W with start } l w = inTurn W l w
  | [], _ => rfl
  | _ :: l, _ => congrArg (PMF.bind _) (funext fun made => congrArg (PMF.map _) (inTurn_also W start l made.2))
/-- A request doesn't read the start. -/
theorem turn_also (D : Reads I X Pf) (W : World PMF I) (start n x w) : turn (D.also Y) { W with start } n x w = turn D W n x w := by
  rw [turn, turn, inTurn_also]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [show (D.also Y).ask x = D.ask x from rfl]; cases D.ask x <;> rfl
end
namespace Rooted
open Kits.Root (noRoot noTwins)
variable {K : Kits} {T : K.Root} {provider : T.Provider} {Key : Type} {key : Key → K.Place × ℕ}
variable (provider key) in
abbrev linked := (Kits.Root.linking provider key).argument
variable (provider key) in
abbrev keys : (linked provider key).Keys := Argument.Keys.withCommitKeys (A := Kits.Root.argument provider key) (((), ()), fun name => (key name, key name))
variable {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.kits.service model safeguards kit).within (budget kit)).State)}
  {more : ∀ rows safeguards, (provider.kits.whole budget draw outset (provider.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files} {rows : T.Rows} {safeguards : K.Safeguards}
variable (provider budget draw outset more rows safeguards) in
abbrev firstOnly := ((provider.whole budget draw outset more rows safeguards).underRule endRule).trimming (I := K.wholeFace.also T.Files) (firstSlots 1)
variable (provider key) in
/-- What the argument publishes, from the files of the start. -/
def posted (model : K.Kit → Commitment × Bytes) (names : K.Kit → Bytes) (files : T.Files) (safeguard : K.Kit → Commitment × Bytes) : (linked provider key).Keys × (linked provider key).Published :=
  let model kit := cut (headLength (K.modes kit).model) (model kit); let safeguard kit := cut (headLength (K.part kit)) (safeguard kit); let root := T.laid files names
  (keys provider key, ((root.1, (model · |>.1)), root.2, (model · |>.2)), (noRoot, (safeguard · |>.1)), noTwins, (safeguard · |>.2))
variable (provider key) in
def opening (published : (K.wholeFace.also T.Files).Published) : (linked provider key).Keys × (linked provider key).Published := let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
  posted provider key (fun kit => ((published.1 kit).1, (one kit).weights)) (fun kit => (one kit).names) published.2 fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights)
variable (key T) in
abbrev reads := (Turns.reads key).also T.Files
variable (V : (linked provider key).Watcher) (Z : (linked provider key).Environment)
/-- The argument's view, from the service's. -/
def rebuilt (u : ServiceView (K.wholeFace.also T.Files)) : (linked provider key).View × ℕ := let start := opening provider key u.published
  replay (reads T key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView (K.wholeFace.also T.Files)) : Option (VerifiableInference.Batch (K.wholeFace.also T.Files).Mode) := nextTurn (reads T key) Z (rebuilt V Z u)
def watching (_ : Commitment) (published : (K.wholeFace.also T.Files).Published) : Adversary (K.wholeFace.also T.Files) := let start := opening provider key published
  adversary (reads T key) Z (V start) ⟨start, [], [], []⟩
variable {inner : T.Inner} {leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))} {count : ℕ}
variable {R : Relation Key T.Rows K.Safeguards Request Unit} {most N turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked provider key) (CommitAndProve.Preprocessing.renewing most N turns) rows safeguards Z) (few : turns * (K.last + 1) ≤ count)
include fair few
theorem fewer (v x) (chosen : Z v = some x) : seen (reads T key) v.sessions + ((reads T key).batches x).length ≤ count := by
  have lt : v.sessions.length + 1 ≤ turns := by simpa using Nat.succ_le_of_lt (fair v x chosen).2.2.1
  exact ((add_le_add (seen_le (key := key) _) (short x)).trans_eq (Nat.succ_mul ..).symm).trans ((Nat.mul_le_mul_right _ lt).trans few)

theorem real_eq (starts : Kits.Root.Starts provider budget draw outset more) (within : ∀ kit, most ≤ (budget kit).links ∧ N ≤ (budget kit).batches) (hash : Hash) :
    (CommitAndProve.Preprocessing.realExp (linked provider key) rows safeguards V Z).run hash =
    (((firstOnly provider budget draw outset more rows safeguards).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u).1 := by
  let model := provider.weights rows
  have loop := fun coins commitment published w (fresh : Counts (key := key) [] w) => loop_eq (A := linked provider key) (reads T key) Z ((firstOnly provider budget draw outset more rows safeguards).world.at hash) (honestAt (keys provider key) hash) (fun _ => ())
    (fun now w s => Counts (key := key) now w ∧ s = held (key := key) coins now w.1) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now w s q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, w) (hash q, s) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (by
      rintro v w _ ⟨name, request⟩ chosen ⟨counts, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (Turns.reads key) ((Turns.firstOnly provider.kits budget draw outset model safeguards).world.at hash) ..)).mpr ?_
      have := (fair v _ chosen).2.2.2
      cases request <;> refine real_turn hash coins v.sessions _ w counts fun kit => ?_
      exacts [this.trans_le (within kit).1, this.trans_le (within kit).2])
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count w _
    (Nat.zero_add _) ⟨fresh, rfl⟩ fun _ _ _ _ => rfl
  rw [World.experiment_at]
  obtain ⟨coins, -⟩ := (provider.kits.sample.run hash).support_nonempty
  have fresh (state : ∀ kit, (provider.kits.service model safeguards kit).State) : Counts (key := key) [] (fun kit => ([], state kit), []) := ⟨rfl, fun _ => ⟨rfl, rfl, le_rfl⟩⟩
  let from' coins start (σ : Whole provider.kits model safeguards) := (idealLoop (linked provider key) (honestAt (keys provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (held (key := key) coins [] σ)).map some
  let go : (K.Kit → Commitment × Bytes) × (K.Kit → Bytes) × T.Files × (K.Kit → Commitment × Bytes) × Whole provider.kits model safeguards × List K.Kit → PMF (Option (linked provider key).View) :=
    fun (one, names, files, other, w) => from' coins (posted provider key one names files other) w.1
  have both := congrArg (PMF.bind · go) (starts rows safeguards (endRule.on hash))
  refine Eq.trans ?_ (both.symm.trans ((PMF.bind_map ..).trans ?_))
  · have made {α : Type} (f : K.Kit → DeterministicOracleAlgorithm α) : (each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
      (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
    simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, Linking.argument, Kits.Root.linking, Kits.Root.argument, Kits.linking, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
      run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Hides.realLoop_run, Option.map_some, PMF.bind_map]
    refine congrArg _ (funext fun drawn => congrArg _ (funext fun files => ?_))
    let one kit := (provider.kits.releaseModel model drawn kit).evaluate (endRule.on hash)
    let other kit := (provider.kits.releaseSafeguard model safeguards drawn kit).evaluate (endRule.on hash)
    let published : (K.wholeFace.also T.Files).Published := (fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with
      weights := (one kit).2, names := (provider.names model drawn kit).evaluate (endRule.on hash), safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }]), files.2)
    exact congrArg (PMF.map some) ((loop drawn default published _ (fresh (provider.kits.begin model safeguards drawn))).symm.trans (loop coins default published _ (fresh _)))
  · simp only [World.experiment, World.at, Service.world, Service.trimming, Service.underRule, run_underRule, bind, PMF.map_bind]
    refine ProofService.bind_congr_support _ fun started m => ?_
    obtain ⟨drawn, -, e⟩ := (PMF.mem_support_bind_iff ..).1 (starts rows safeguards (endRule.on hash) ▸ (PMF.mem_support_map_iff ..).2 ⟨started, m, rfl⟩ :)
    obtain ⟨files, -, e⟩ := (PMF.mem_support_map_iff ..).1 e
    have e : _ = started.2.2 := congrArg (·.2.2.2.2) e
    exact (congrArg (PMF.map some) (loop coins started.1 started.2.1 started.2.2 (e ▸ fresh _)).symm).trans (PMF.map_comp ..)

theorem ideal_eq (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (told : ∀ name request, R.holds name rows safeguards request → R.takes name request → Told leak (key name) request) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.Root.simulator provider key inner count).linked rows safeguards V Z =
      ((repeating (ServiceSimulator.world inner leak count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun commitment published state => loop_eq (A := linked provider key) (reads T key) Z (repeating (ServiceSimulator.world inner leak count))
    (Kits.Root.simulator provider key inner count).linked (fun x => R.withLinks.shown x.1 rows safeguards x.2)
    (fun now w s => w.1.2.length = seen (Turns.reads key) now ∧ s = (last now, w.1.1, w.2, seen (Turns.reads key) now)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, Linking.Simulator.linked, Kits.Root.simulator, Kits.simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (Turns.reads key) (repeating (inner.without.world leak count)) ..)).mpr ?_
      have := ideal_turn (provider := provider.kits) (inner := inner.without) (count := count) quiet v.sessions x w later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

omit fair few in
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.Root.simulator provider key inner count).linked rows safeguards V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Hides.idealLoop_keeps (Kits.Root.simulator provider key inner count).linked _ Z (fun log s => s.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, number⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    have renew : ∀ out ∈ (((Kits.Root.simulator provider key inner count).renew (state, log, number)).map fun out =>
        ((.inl out.1, some out.1, out.2) : (linked provider key).Proof × (Kits.Root.simulator provider key inner count).linked.State)).support, out.2.2.2.1 = log := fun out made => by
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
theorem near (starts : Kits.Root.Starts provider budget draw outset more) (within : ∀ kit, most ≤ (budget kit).links ∧ N ≤ (budget kit).batches) {admits : ∀ kit, Option (K.Mode kit) → List ClientRequest → Prop}
    (quiet : ∀ kit, admits kit none [] ∧ ∃ later, leak (linkTurn kit) = PMF.pure (none, later))
    (told : ∀ name request, R.holds name rows safeguards request → R.takes name request → admits (key name).1.1 (some (key name).1.2) [alone (key name).2 request] ∧ Told leak (key name) request)
    {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner (firstOnly provider budget draw outset more rows safeguards) leak (Limits.all admits count asks parts) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) rows safeguards V Z) fun _ => E)
      (fun E => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.Root.simulator provider key inner count).linked rows safeguards V Z) E) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((Turns.reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request
      · obtain ⟨kit, -, rfl⟩ := List.mem_map.1 found
        exact (quiet kit).1
      · obtain rfl := List.mem_singleton.1 found
        exact (told name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u).1) ⁻¹' E)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) rows safeguards V Z) (fun _ => E) =
      Prob ((firstOnly provider budget draw outset more rows safeguards).world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (rebuilt V Z u).1) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (real_eq V Z fair few starts within hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair few (fun kit => (quiet kit).2) fun name request a b => (told name request a b).2, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Rooted
end Proof.Turns
open Proof.Turns.Rooted in
/-- **Zero knowledge with links, for kits under a root.** As Kits.zeroKnowledge; the service's start also shows root and twins. -/
theorem Kits.Root.hides {K : Kits} {T : K.Root} {provider : T.Provider} {Key : Type} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more}
    (starts : Kits.Root.Starts provider budget draw outset more) {R : Relation Key T.Rows K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : T.Inner} {error}
    (told : ∀ rows safeguards name request, R.holds name rows safeguards request → R.takes name request → admits rows safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells rows safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ rows safeguards, ZeroKnowledgeBy inner (((provider.whole budget draw outset more rows safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells rows safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits rows safeguards kit · requests)) count most parts) error) :
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks (Kits.Root.linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) (Kits.Root.simulator provider key inner count).linked
      fun queries => if queries ≤ most then error else 1 := by
  intro rows safeguards t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · refine (near V Z fair few.1 starts within (fun _ => ⟨rfl, _, PMF.pure_map ..⟩) (fun name request a b => ?_) few.2 le bound (hides rows safeguards)).trans (if_pos le).ge
    obtain ⟨fits, reports, e, first⟩ := told rows safeguards name request a b
    refine ⟨fits, some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
    exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
  · exact le_trans (iSup_le fun E => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed
