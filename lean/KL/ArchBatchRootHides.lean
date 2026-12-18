-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootHides.lean: zero knowledge of batches under a root, from that of the service whose reports are asked by slot; with fresh draws and with draws from keys. After KL/KeyedRootRunHides, KeyedRootKeysHides and ArchBatchKitsHides, whose turns it reuses. -/
import KL.ArchBatchRootServes
import KL.ArchBatchKitsHides
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf OracleAlgorithm)
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup Batching Simulator idealLoop LinkingByKey realExp idealExp)
attribute [local irreducible] endRule
namespace Proof.Hides
open Keyed.Proof.Hides (Coupled honestAt repeating run_ruled run_pure)
open Keyed.Proof.ByKit (Link linksOf linksOf_link linksOf_batch)
open Keyed.Proof.Dealing (low leak)
open KL.Keyed.InBatches.Proof.Hides (Sessions asksOf owns_real members_eq marked_eq parts_cut asks_short)
open KL.Keyed.InBatches.Kits.Proof.Hides (reads links recent Counts ideal_turn Real real_turn high)
open KL.Keyed.InBatches.Loop (adversary replay bounded loop_eq)
open AsRun.Proof (blind seen derive_bind derive_seen)
def also {I : Interface} {X Pf : Type} (D : Loop.Reads I X Pf) (Y : Type) : Loop.Reads (I.also Y) X Pf := ⟨D.batch, D.asks, D.proof⟩
theorem parts_also {I : Interface} {Y : Type} (W : World PMF I) (start n) : ∀ l w, Loop.parts (I := I.also Y) { W with start } n l w = Loop.parts W n l w
  | [], _ => rfl
  | _ :: l, _ => congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.map _) (parts_also W start n l _))
/-- A request doesn't read the start. -/
theorem turn_also {I : Interface} {Y X Pf : Type} (D : Loop.Reads I X Pf) (W : World PMF I) (start n x w) : Loop.turn (also D Y) { W with start } n x w = Loop.turn D W n x w :=
  congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.map _) (parts_also ..))
variable {K : Keyed.Kits} {T : K.Root} {Key : Type} {key : Key → K.Place} {w : T.Rows} {s : K.Safeguards} {U : Steps T} {P : T.Provider}
variable (T key) in
abbrev rooted : Loop.Reads T.slotFace (Key × Option (BatchOf Asked)) (Link ⊕ Option Link × (Shared × List Own)) := also (reads key) T.Files
variable (U P key) in
abbrev keys : (directLinked U P key).Keys := Argument.Keys.withGroups (A := (directBatches U P key).argument) (fun name => (key name).1) (((), ()), fun name => (Kits.zero key name, Kits.zero key name))
variable (U P key) in
def posted (model : K.Kit → Commitment × Bytes) (names : K.Kit → Bytes) (files : T.Files) (safeguard : K.Kit → Commitment × Bytes) : (directLinked U P key).Keys × (directLinked U P key).Published :=
  (keys key U P, (Keyed.Proof.DealingRooted.posted P (Kits.zero key) model names files safeguard).2)
variable (U P key) in
def opening (published : T.slotFace.Published) : (directLinked U P key).Keys × (directLinked U P key).Published := (keys key U P, (Keyed.Proof.DealingRooted.opening P (Kits.zero key) published).2)

/-! ## The simulated side -/

section
variable {inner : T.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} (V : (directLinked U P key).Watcher) (Z : (directLinked U P key).Environment)
def rebuilt (u : ServiceView T.slotFace) : (directLinked U P key).View := let start := opening key U P u.published
  replay (rooted T key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView T.slotFace) : Option (VerifiableInference.Batch T.slotFace.Mode) := (Z (rebuilt V Z u)).map (rooted T key).batch
def watching (_ : Commitment) (published : T.slotFace.Published) : Adversary T.slotFace := let start := opening key U P published
  adversary (rooted T key) Z (V start) ⟨start, [], [], []⟩
variable {R : Relation Key T.Rows K.Safeguards (BatchOf Asked) Unit} {most N : K.Kit → ℕ} {turns : ℕ}
theorem consistent : CommitAndProve.prob (idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Keyed.Proof.Hides.idealLoop_keeps ((directSimulator U P key inner count).linked fun name => (key name).1) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
include fair few
theorem fewer (v x) (chosen : Z v = some x) : v.sessions.length < count := by
  have lt : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1
  exact lt.trans_le few
theorem ideal_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → InBatches.Told (tells (key name).1) (key name).2 batch) :
    idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment published state => loop_eq (A := directLinked U P key) (rooted T key) Z (repeating (inner.perAsk.world (leak tells) count))
    ((directSimulator U P key inner count).linked fun name => (key name).1) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (fun name => (key name).1) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, directSimulator, Kits.directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (reads key) (repeating (inner.without.perAsk.world (leak tells) count)) ..)).mpr ?_
      have := ideal_turn (P := P.kits) (inner := inner.without) (count := count) v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt V Z) (V (opening key U P published)) ⟨opening key U P published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
/-- The distance, if the real run is an image of the run of a service that hides. -/
theorem near {S : Service T.slotFace} (image : ∀ hash, (realExp (directLinked U P key) w s V Z).run hash = ((S.world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} {each asks parts t : ℕ} {error}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ InBatches.Told (tells (key name).1) (key name).2 batch)
    (small : count * each ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk S (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr (realExp (directLinked U P key) w s V Z) fun _ => E)
      (fun E => CommitAndProve.prob (idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z) E) ≤ error := by
  let F := rebuilt V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (rooted T key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (members_eq ..)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨fewer Z fair few v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (small.trans le_self_add), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' E)).trans near)
  have same : CommitAndProve.Pr (realExp (directLinked U P key) w s V Z) (fun _ => E) = Prob (S.world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (F u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (image hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [same, ideal_eq V Z fair few fun n b x y => (asked n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end

/-! ## Fresh draws -/

variable {X Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {D : T.Several X n} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
  {more : ∀ i x rows safeguards, ((D.kits i x).whole budget draw (outset i x) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
  {count turns : ℕ} {R : Relation Key T.Rows K.Safeguards (BatchOf Asked) Unit} {most N : K.Kit → ℕ}
theorem made {α : Type} (hash : Hash) (f : K.Kit → DeterministicOracleAlgorithm α) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
  (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (Keyed.Proof.Turns.each_done _))
theorem real_start (V : (directLinked (.of P) P key).Watcher) (Z hash) : let h := endRule.on hash; let m := P.weights w
    (realExp (directLinked (.of P) P key) w s V Z).run hash = (P.kits.sample.run h).bind fun r => ((P.files w r).run h).bind fun made =>
    let start := posted key (.of P) P (fun kit => (P.kits.releaseModel m r kit).evaluate h) (fun kit => (P.names m r kit).evaluate h) made.2 fun kit => (P.kits.releaseSafeguard m s r kit).evaluate h
    (idealLoop (directLinked (.of P) P key) (honestAt (keys key (.of P) P) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨m, s, r, P.kits.begin m s r, fun _ => 0, 0⟩)).map some := by
  simp only [realExp, Argument.withKeys, LinkingByKey.argument, Batching.argument, direct, Steps.of, Keyed.Kits.Root.argument, Keyed.Kits.argument, bind, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Keyed.Proof.Hides.realLoop_run, Option.map_some]
  rfl
theorem allowed {U : Steps T} {P : T.Provider} {Z : (directLinked U P key).Environment} (fair : CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z)
    (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (v x) (chosen : Z v = some x) : let kit := (key x.1).1; x.2.elim (links key v.sessions kit < (budget kit).links) fun _ => recent key v.sessions kit < (budget kit).batches := by
  have := (fair v _ chosen).2.2.2.2
  obtain ⟨name, _ | request⟩ := x
  exacts [this.trans_le (within _).1, this.trans_le (within _).2]
theorem real_eq (starts : ∀ i x, Keyed.Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ i x kit, ((D.kits i x).service (D.weights w) s kit).Still) (few : turns ≤ count)
    (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) : let P := (drawn D).behind first; ∀ (V : (directLinked (.of P) P key).Watcher) (Z : (directLinked (.of P) P key).Environment),
    CommitAndProve.Preprocessing.Fair R.withLinks (directLinked (.of P) P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z → ∀ hash,
    (realExp (directLinked (.of P) P key) w s V Z).run hash = (((Keyed.Proof.DealingRooted.below first D budget draw outset more w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u) := by
  intro P V Z fair hash
  let U := Steps.of P; let m := D.weights w
  have loop := fun commitment published τ σ rel => loop_eq (A := directLinked U P key) (rooted T key) Z ((Keyed.Proof.DealingRooted.below first D budget draw outset more w s).world.at hash) (honestAt (keys key U P) hash) (fun _ => ())
    (Real key m s first D.kits budget draw outset) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => by
      refine (congrArg (Coupled · _ _) (turn_also (reads key) ((Keyed.Proof.Dealing.below first D.kits budget draw outset m s).world.at hash) ..)).mpr ?_
      have := real_turn still hash v.sessions x τ σ rel (allowed fair within v x chosen)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt V Z) (V (opening key U P published)) ⟨opening key U P published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  obtain ⟨coins, -⟩ := (P.kits.sample.run hash).support_nonempty
  let seating : Seating K.Place := ⟨fun _ _ => 0, fun _ _ _ => 0⟩; let company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest := fun _ _ _ _ _ => []
  let go (coins : P.kits.Randomness) : (K.Kit → Commitment × Bytes) × (K.Kit → Bytes) × T.Files × (K.Kit → Commitment × Bytes) × (∀ kit, ((Keyed.Proof.DealingRooted.whole first D seating company).kits.service m s kit).State) → PMF (Option (directLinked U P key).View) :=
    fun (one, names, files, other, st) => let start := posted key U P one names files other
    (idealLoop (directLinked U P key) (honestAt (keys key U P) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨m, s, coins, fun kit => ⟨(st kit).1, (st kit).2.1⟩, fun _ => 0, 0⟩)).map some
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ((Keyed.Proof.DealingRooted.started (company := company) (seating := seating) starts hash _ (go coins) fun c published i x st => ?_).trans ?_))
  · exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop c published _ _ ⟨i, x, _, st, [], coins, fresh, rfl, rfl⟩))
  refine congrArg _ (funext fun r => congrArg _ (funext fun made => ?_))
  let one kit := (P.kits.releaseModel m r kit).evaluate (endRule.on hash)
  let other kit := (P.kits.releaseSafeguard m s r kit).evaluate (endRule.on hash)
  let published : T.slotFace.Published := (fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with
    weights := (one kit).2, names := (P.names m r kit).evaluate (endRule.on hash), safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }]), made.2)
  let st := (D.kits r.2.1 r.1).begin m s r.2.2
  exact congrArg (PMF.map some) ((loop default published _ _ ⟨r.2.1, r.1, _, st, [], coins, fresh, rfl, rfl⟩).symm.trans (loop default published _ _ ⟨r.2.1, r.1, _, st, [], r, fresh, rfl, rfl⟩))

/-! ## Draws from keys -/

variable {plan : KeyPlan K.Turn}
open Keyed.Proof.FromKeys (link_eq batch_eq part_eq)
variable (key w s first D budget draw outset plan P) in
def Held (now : Sessions Key) (τ : (Keyed.Proof.FromKeys.derived first D.kits budget draw outset plan (D.weights w) s).State) (σ : (directLinked (.fromKeys D first plan) P key).State) : Prop :=
  ∃ i x t st who coins kept notes, Counts key now t who ∧ τ = (low first budget draw outset i x t st who, kept, notes) ∧
    σ = (linksOf (fun name => (key name).1) now, ⟨x, i, ⟨D.weights w, s, coins, st, fun kit => (t kit).count .batch, 0⟩, kept, seen ((D.weights w, s), ·) notes⟩)
section
variable (hash : Hash) (L : K.Kit → List Link) {i : Fin (n + 1)} {x : X} (st : (D.kits i x).State) (held : List BitString × plan.derivation.Notes) (name : Key)
  {γ : Type} (g : (directLinked (.fromKeys D first plan) P key).Proof × (directLinked (.fromKeys D first plan) P key).State → PMF γ)
theorem renews : let kit := (key name).1
    ((honestAt (keys key (.fromKeys D first plan) P) hash).prove (L, ⟨x, i, st, held⟩) (name, none) ()).bind g =
    ((plan.derivation.derive (((D.kits i x).service st.model st.safeguards kit).link (st.state kit) ((L kit).length + 1)) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, none⟩, [])) :: held.2)).run (endRule.on hash)).bind fun y =>
      let link := linkOf (K.modes kit) (K.part kit) y.1.1; g (.inl link, Function.update L kit (link :: L kit), ⟨x, i, { st with state := Function.update st.state kit y.1.2 }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans (Ride.run_bind ..))))).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans ?_)))))
  exact congrArg (fun u => g (_, @Function.update _ (fun _ => List Link) u L _ _, _)) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _)
theorem proves (batch : BatchOf Asked) : let place := key name; let kit := place.1; let service := (D.kits i x).service st.model st.safeguards kit; let l := batch.requests.map Asked.client
    ((honestAt (keys key (.fromKeys D first plan) P) hash).prove (L, ⟨x, i, st, held⟩) (name, some batch) ()).bind g =
      ((plan.derivation.derive (service.batch (st.state kit) place.2 l) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, l)) :: held.2)).run (endRule.on hash)).bind fun y =>
        ((service.part y.1.2.2 (st.batches kit) ()).run (endRule.on hash)).bind fun z =>
          g (.inr ((L kit).head?, sharedOf y.1.1.1, batch.marked.map (ownAt batch.requests y.1.2.1 z.1 ·.2)), L, ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans (Ride.run_bind ..))))))).trans ?_
  refine (PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => ?_))))
  exact (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (PMF.pure_bind ..)))))
end
theorem held_turn (still : ∀ i x kit, ((D.kits i x).service (D.weights w) s kit).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (τ σ) (rel : Held key w s P first D budget draw outset plan now τ σ)
    (allowed : let kit := (key x.1).1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches) : let E := reads key
    Coupled (Loop.turn E ((Keyed.Proof.FromKeys.derived first D.kits budget draw outset plan (D.weights w) s).world.at hash) now.length x τ) ((honestAt (keys key (.fromKeys D first plan) P) hash).prove σ x ())
      fun a b => (a.1.2.length = (E.asks x).length ∧ b.1 = E.proof now x a.1.1 a.1.2) ∧ Held key w s P first D budget draw outset plan (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro E γ f g same
  obtain ⟨i, y, t, st, who, coins, kept, notes, counts, rfl, rfl⟩ := rel
  let W := (Keyed.Proof.FromKeys.derived first D.kits budget draw outset plan (D.weights w) s).world.at hash
  obtain ⟨name, _ | batch⟩ := x
  · let kit := (key name).1
    have step := link_eq (first := first) (draw := draw) (outset := outset) t st kit who [] ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (fun name => (key name).1) now kit).length = (t kit).count .link := (counts.2 kit).2.1.2
    dsimp only [kit] at step number
    refine Eq.trans ?_ (renews ..).symm
    simp only [E, Loop.turn, Loop.parts, reads, Option.elim_none, PMF.pure_map,
      World.at, Service.world, Service.underRule, Service.derived, run_underRule, List.map_nil, step, number, derive_bind, Derivation.derive,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine derive_seen _ _ kept (.call (.inl (⟨kit, none⟩, [])) :: notes) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    refine same _ _ ⟨⟨rfl, rfl⟩, i, y, _, _, _, coins, a.2.1, a.2.2, counts.link _, rfl, ?_⟩
    refine Prod.ext ((congrArg (@Function.update _ (fun _ => List Link) · _ _ _) (Subsingleton.elim _ fun _ _ => Classical.propDecidable _)).trans (linksOf_link (fun name => (key name).1) now (name, none) _).symm) ?_
    have e : (fun j => (t j).count .batch) = fun j => (Function.update t kit (t kit ++ [.link]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    rw [← e]; rfl
  · let kit := (key name).1
    have step l := batch_eq (first := first) (draw := draw) (outset := outset) t st kit who (key name).2 l ((counts.2 kit).2.2.trans_lt allowed)
    have e : Function.update (fun j => (t j).count .batch) kit ((t kit).count .batch + 1) = fun j => (Function.update t kit (t kit ++ [.batch]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    dsimp only [kit] at step
    refine Eq.trans (b := (W.batch _ ⟨⟨kit, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    refine Eq.trans ?_ (proves ..).symm
    generalize hp : Loop.parts W = parts
    simp only [W, kit, World.at, Service.world, Service.underRule, Service.derived, run_underRule, members_eq, marked_eq, step, derive_bind, Derivation.derive, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    subst hp
    refine derive_seen _ _ kept (.call (.inl _) :: notes) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    obtain ⟨all, one⟩ := still i y kit a.1.2.2 ((t kit).count .batch) ()
    let τ := low first budget draw outset i y (Function.update t kit (t kit ++ [.batch])) (Function.update st kit a.1.2.2) (who ++ [kit])
    have ask q := part_eq (first := first) (draw := draw) (outset := outset) (i := i) (x := y) (w := D.weights w) (s := s) (Function.update t kit (t kit ++ [.batch])) (Function.update st kit a.1.2.2) kit (who ++ [kit]) now.length ((t kit).count .batch) q all
      (by simp [← counts.1]) (by simp [← counts.1, (counts.2 kit).1, batchAt]) (by rw [Function.update_self]; exact one)
    obtain ⟨_, cuts, later, rfl, sees⟩ := parts_cut (W := W) (Rel := fun σ => ∃ later, σ = (τ, a.2.1, later) ∧ seen ((D.weights w, s), ·) later = seen ((D.weights w, s), ·) a.2.2) (number := now.length) (all := all) (by
      rintro _ q ⟨later, rfl, sees⟩
      refine ⟨(τ, a.2.1, .call (.inr (now.length, q)) :: later), ?_, _, rfl, sees⟩
      simp only [W, World.at, Service.world, Service.underRule, Service.derived, run_underRule]; erw [ask q]; rfl) (asksOf batch.marked) (τ, a.2.1, a.2.2) ⟨_, rfl, rfl⟩
    refine (congrArg (PMF.bind · _) cuts).trans ((PMF.pure_bind ..).trans ?_)
    refine Eq.trans ?_ (Eq.symm ((congrArg (fun a => PMF.bind (RandomizedOracleAlgorithm.run _ a) _) one).trans (PMF.pure_bind ..)))
    refine same _ _ ⟨⟨List.length_map _, congrArg (fun l => Sum.inr (_, _, l)) ((owns_real ..).symm.trans (congrArg (InBatches.Proof.Hides.owns _ · _) (List.map_map (f := fun m : Asked × ℕ => ((m.1.client, true), m.2)) (g := fun member => (member.1.1, some (a.1.2.1 member.2)))).symm))⟩, i, y, _, _, _, coins, a.2.1, later, counts.batch _ _, rfl, ?_⟩
    refine Prod.ext (linksOf_batch (fun name => (key name).1) now (name, some batch) _).symm ?_
    rw [← e]; erw [sees]; rfl
theorem held_start (V : (directLinked (.fromKeys D first plan) P key).Watcher) (Z hash) : let h := endRule.on hash; let x := first.evaluate h; let U := Steps.fromKeys D first plan; let m := D.weights w
    (realExp (directLinked U P key) w s V Z).run hash = ((plan.derivation.derive (fixed h (D.begin x w)) [] []).run h).bind fun y => let r := y.1.1; let Q := D.kits r.1 x
    let start := posted key U P (fun kit => (Q.releaseModel m r.2 kit).evaluate h) (fun kit => (D.names r.1 x m r.2 kit).evaluate h) y.1.2.2 fun kit => (Q.releaseSafeguard m s r.2 kit).evaluate h
    (idealLoop (directLinked U P key) (honestAt (keys key U P) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨x, r.1, ⟨m, s, r.2, Q.begin m s r.2, fun _ => 0, 0⟩, y.2⟩)).map some := by
  simp only [realExp, Argument.withKeys, LinkingByKey.argument, Batching.argument, direct, Steps.fromKeys, Keyed.Kits.Root.Several.fromKeys, Keyed.Kits.Steps.fromKeys, Keyed.Kits.Root.argument, Keyed.Kits.argument, bind, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, Ride.run_bind, Ride.run_step, Keyed.Proof.RootKeys.untold_run, RandomizedOracleAlgorithm.run, made, PMF.bind_bind, Keyed.Proof.Hides.realLoop_run, Option.map_some]
  rfl
theorem held_eq (begun : ∀ i x, Keyed.Kits.Root.Begun ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ i x kit, ((D.kits i x).service (D.weights w) s kit).Still) (few : turns ≤ count)
    (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) : let U := Steps.fromKeys D first plan; ∀ (V : (directLinked U P key).Watcher) (Z : (directLinked U P key).Environment),
    CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z → ∀ hash,
    (realExp (directLinked U P key) w s V Z).run hash = (((Keyed.Proof.RootKeys.derived first D budget draw outset more plan w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u) := by
  intro U V Z fair hash
  have loop := fun commitment published τ σ rel => loop_eq (A := directLinked U P key) (rooted T key) Z ((Keyed.Proof.RootKeys.derived first D budget draw outset more plan w s).world.at hash) (honestAt (keys key U P) hash) (fun _ => ())
    (Held key w s P first D budget draw outset plan) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => (congrArg (Coupled · _ _) (turn_also (reads key) ((Keyed.Proof.FromKeys.derived first D.kits budget draw outset plan (D.weights w) s).world.at hash) ..)).mpr (held_turn still hash v.sessions x τ σ rel (allowed fair within v x chosen)))
    (rebuilt V Z) (V (opening key U P published)) ⟨opening key U P published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  let h := endRule.on hash; let x := first.evaluate h; let m := D.weights w
  choose g start heads using fun i => begun i x w s h
  have whole : fixed h (Keyed.Kits.Root.slotService D first budget draw outset more w s).start = (fixed h (D.begin x w)).bind fun y =>
      .done ((g y.1.1 y.1.2).1, ((g y.1.1 y.1.2).2, y.2.2), low first budget draw outset y.1.1 x (fun _ => []) ((D.kits y.1.1 x).begin m s y.1.2) []) := by
    rw [Keyed.Proof.RootKeys.begin_fixed]
    refine congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => ?_)
    refine (fixed_bind ..).trans ((congrArg (fun z => (fixed h z).bind _) (Keyed.Kits.Root.start_lift (P := D.one i))).trans ?_)
    erw [fixed_bind h _ first.asExperimentStep, fixed_step]
    refine (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_bind ..).trans (congrArg (RandomizedOracleAlgorithm.bind · _) (start i)))).trans ?_
    exact Keyed.Proof.RootKeys.three fun _ _ => rfl
  have k := derive_fixed (B := ℕ × Option ℕ) (t := ((m, s), ·)) (D := plan.derivation) h _ _ _ [] [] rfl whole
  rw [World.experiment_at, held_start]
  refine Eq.symm ((PMF.map_bind ..).trans ?_)
  simp only [World.at, Service.world, Service.underRule, Service.derived, run_underRule, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine k _ _ _ ?_
  rintro ⟨_, kept, notes⟩ ⟨⟨⟨i, r⟩, made⟩, held⟩ ⟨rfl, e⟩
  obtain rfl : held = (kept, seen ((m, s), ·) notes) := e
  dsimp only
  erw [funext fun kit => (heads i r kit).1, funext fun kit => (heads i r kit).2.1, funext fun kit => (heads i r kit).2.2]
  exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop _ _ _ _ ⟨i, x, _, _, [], r, kept, notes, fresh, rfl, rfl⟩))
end Proof.Hides
open Proof.Hides
variable {K : Keyed.Kits} {T : K.Root} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {D : T.Several X n} {key : Key → K.Place} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
  {more : ∀ i x rows safeguards, ((D.kits i x).whole budget draw (outset i x) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
  {R : Relation Key T.Rows K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns count most parts each : ℕ} {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
  {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : T.BySlot} {error}
theorem hidesBy {U : Steps T} {P : T.Provider} {S : T.Rows → K.Safeguards → Service T.slotFace} (few : turns ≤ count ∧ count * each ≤ parts)
    (image : ∀ w s V Z, CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (links kit) (N kit) turns) w s Z → ∀ hash,
      (realExp (directLinked U P key) w s V Z).run hash = (((S w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ InBatches.Told (tells w s (key name).1) (key name).2 batch)
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (S w s) (Keyed.Proof.Dealing.leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let kit name := (key name).1
    ZeroKnowledge R.withLinks (directLinked U P key) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((directSimulator U P key inner count).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro _ w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 (image w s V Z fair) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
open Keyed.Proof.Serving (mem_bind mem_pure mem_then mem_done run_ruled) in open AsRun.Proof (derive_support) in
/-- Hashed draws give no step that fresh draws can't give. -/
def nothingNew (plan : KeyPlan K.Turn) : (Steps.fromKeys D first plan).Within (.of ((drawn D).behind first)) :=
  let k := Keyed.Proof.RootKeys.nothingNew (first := first) (D := D) (key := Kits.zero id) (plan := plan) (seating := ⟨fun _ _ => 0, fun _ _ _ => 0⟩) (company := fun _ _ _ _ _ => [])
  { Begun a b := a.1 = b.1 ∧ b.2 = (a.2.1, ⟨a.2.2.1, a.2.2.2.1⟩)
    Rel a b := b = ⟨a.2.2.1.model, a.2.2.1.safeguards, ⟨a.1, a.2.1, a.2.2.1.randomness⟩, Kits.Proof.Hides.high first a.2.1 a.1 a.2.2.1.state, a.2.2.1.batches, a.2.2.1.links⟩
    model f w a m := k.model f () w a m
    safeguards := by
      rintro f ⟨c, w, x, ⟨i, r⟩, held⟩ ⟨_, _⟩ s ⟨-, rfl⟩ a m
      obtain ⟨b, m₀, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e
      obtain ⟨made, m₁, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
      clear m₀ m; obtain rfl := mem_pure.1 e
      exact ⟨_, mem_then.2 ⟨_, (congrArg (_ ∈ PMF.support ·) (run_ruled f _)).mpr (mem_bind.2 ⟨made, m₁, mem_pure.2 rfl⟩), mem_done.2 rfl⟩, rfl, rfl⟩
    prove := by
      rintro f ⟨kit, mode⟩ ⟨x, i, st, held⟩ _ l rfl a m₀
      obtain ⟨y, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :); obtain ⟨z, m₄, e⟩ := mem_bind.1 m₃
      clear m₀ m₃; obtain rfl := mem_pure.1 e
      refine ⟨_, (run_ruled f _).symm ▸ mem_bind.2 ⟨(y.1.1, y.1.2.1, ⟨x, i, y.1.2.2⟩), mem_bind.2 ⟨(y.1.1, y.1.2.1, ⟨i, y.1.2.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₂, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, ?_⟩, rfl⟩
      dsimp only; rw [← Kits.Proof.Hides.high_update]
      exact mem_bind.2 ⟨(z.1, ⟨x, i, z.2⟩), mem_bind.2 ⟨(z.1, ⟨i, z.2⟩), mem_bind.2 ⟨z, m₄, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩
    renew := by
      rintro f kit number ⟨x, i, st, held⟩ _ rfl a m₀
      obtain ⟨y, m₂, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
      clear m₀; obtain rfl := mem_pure.1 e
      refine ⟨_, (run_ruled f _).symm ▸ mem_bind.2 ⟨(y.1.1, ⟨x, i, y.1.2⟩), mem_bind.2 ⟨(y.1.1, ⟨i, y.1.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₂, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, ?_⟩, rfl⟩
      dsimp only; rw [← Kits.Proof.Hides.high_update]; exact mem_pure.2 rfl }
end KL.Keyed.InBatches.Rooted
