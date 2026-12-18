-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsHides.lean: zero knowledge of batches with links by kit, from that of the kits' service whose reports are asked by slot. After KL/KeyedGRunKitsHides and KL/ArchBatchHides. -/
import KL.ArchBatchKits
import KL.ArchBatchHides
import KL.KeyedGRunKitsKeysHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup Batching Simulator idealLoop LinkingByKey)
namespace Proof.Hides
open Keyed.Proof.Hides (Coupled honestAt repeating run_ruled run_pure)
open Keyed.Proof.ByKit (Link linksOf own_more linksOf_link linksOf_batch)
open Keyed.Proof.Dealing (low low_update link_step part_step leak)
open KL.Keyed.InBatches.Proof.Hides (Sessions asksOf owns owns_real owns_ideal members_eq marked_eq corrupted_eq parts_cut parts_openEach asks_short)
open KL.Keyed.InBatches.Loop (adversary replay bounded loop_eq)
variable {K : Keyed.Kits} {Key : Type} {key : Key → K.Place} {w : K.Model} {s : K.Safeguards}
abbrev linked (P : K.Provider) (key : Key → K.Place) := ((directBatches P key).linkingByKey (directLinks P key)).argument fun name => (key name).1
abbrev keys (P : K.Provider) (key : Key → K.Place) : (linked P key).Keys := Argument.Keys.withGroups (A := (directBatches P key).argument) (fun name => (key name).1) (((), ()), fun name => (zero key name, zero key name))
variable (key) in
def reads : Loop.Reads K.slotFace (Key × Option (BatchOf Asked)) (Link ⊕ Option Link × (Shared × List Own)) where
  batch x := x.2.elim ⟨⟨(key x.1).1, none⟩, []⟩ fun batch => ⟨⟨(key x.1).1, some (key x.1).2⟩, batch.map (Prod.map Asked.client id)⟩
  asks x := x.2.elim [] (asksOf ·.marked)
  proof sessions x shown ps := let kit := (key x.1).1; x.2.elim (.inl (linkOf (K.modes kit) (K.part kit) ((shown.2.1.bind Sum.getRight?).getD []))) fun batch =>
    .inr ((linksOf (fun name => (key name).1) sessions kit).head?, sharedOf ((shown.2.1.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)), owns batch.marked shown.2.2 ps)
variable (key) in
def links (now : Sessions Key) (kit : K.Kit) : ℕ := (Keyed.Proof.ByKit.own (fun name => (key name).1) (now.map (·.1)) kit).countP (·.2.isNone)
variable (key) in
def recent (now : Sessions Key) (kit : K.Kit) : ℕ := ((Keyed.Proof.ByKit.own (fun name => (key name).1) (now.map (·.1)) kit).reverse.takeWhile (·.2.isSome)).length
variable (key) in
def Counts (now : Sessions Key) (t : K.Kit → List Served) (who : List K.Kit) : Prop := who.length = now.length ∧
  ∀ kit, who.count kit = (t kit).length ∧ ((t kit).count .link = links key now kit ∧ (linksOf (fun name => (key name).1) now kit).length = (t kit).count .link) ∧ ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ recent key now kit
theorem Counts.link {now t who name} (counts : Counts key now t who) (l) : let kit := (key name).1
    Counts key (now ++ ([((name, none), .inl l)] : Sessions Key)) (Function.update t kit (t kit ++ [.link])) (who ++ [kit]) := by
  intro kit
  refine ⟨by simp [counts.1], fun j => ?_⟩
  have := counts.2 j
  rw [linksOf_link]
  by_cases u : j = kit
  · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
  · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this
theorem Counts.batch {now t who name} (counts : Counts key now t who) (request π) : let kit := (key name).1
    Counts key (now ++ ([((name, some request), .inr π)] : Sessions Key)) (Function.update t kit (t kit ++ [.batch])) (who ++ [kit]) := by
  intro kit
  refine ⟨by simp [counts.1], fun j => ?_⟩
  have := counts.2 j
  rw [linksOf_batch]
  by_cases u : j = kit
  · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
  · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this

/-! ## The simulated side -/

section
variable {P : K.Provider} {inner : K.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
theorem ideal_turn (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (state : inner.State) (later) (log : QueryLog) (long : later.length = now.length) (told : ∀ batch ∈ x.2, Told (tells (key x.1).1) (key x.1).2 batch) :
    let D := reads key; let kit name := (key name).1
    Coupled (Loop.turn D (repeating (inner.perAsk.world (leak tells) count)) now.length x ((state, later), log))
      (((directSimulator P key inner count).linked kit).prove (linksOf kit now, state, log, now.length) x (x.2.map fun _ => ()))
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (linksOf kit next, a.2.1.1, a.2.2, next.length) := by
  intro D kit γ f g same
  obtain ⟨name, _ | batch⟩ := x
  · simp only [D, Loop.turn, Loop.parts, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, PMF.pure_map, LinkingByKey.Simulator.linked, directSimulator,
      bind, pure, Option.elim_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨⟨rfl, rfl⟩, by simp [long], ?_⟩)
    exact Prod.ext (linksOf_link kit now (name, none) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
  · obtain ⟨reports, tell, mine⟩ := told batch rfl
    let W := repeating (inner.perAsk.world (leak tells) count)
    have asks := parts_openEach (W := W) (fun σ => ((σ, later ++ [fun ask => some (cutTo ask reports)]), log)) (opens := fun state place bits => inner.part state now.length (some place) (some bits)) (number := now.length) batch.marked fun m mem b σ => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 b
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, ← long, List.getElem?_concat_length, cutTo, Option.elim_some, mine m mem bits e, e, bind, pure]
      exact PMF.map_comp ..
    dsimp only at tell
    have step : W.batch ((state, later), log) ⟨⟨kit name, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩ =
        (inner.batch state ⟨kit name, some (key name).2⟩ (batch.marked.map (·.1.client)) (some (batch.marked.map fun _ => true, batch.marked.map (·.2)))).map fun made =>
        ((⟨kit name, some (key name).2⟩, made.1, (batch.marked.map (·.1.client)).zipIdx.map fun m => (m.1, made.2.1 m.2)), ((made.2.2, later ++ [fun ask => some (cutTo ask reports)]), log)) := by
      simp only [W, kit, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, tell, PMF.pure_map, bind, pure, PMF.pure_bind, Prod.map, corrupted_eq, Option.map_some, PMF.map_bind]
      rfl
    refine Eq.trans (b := (W.batch ((state, later), log) ⟨⟨kit name, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun made => ?_)) (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun made => PMF.bind_map ..)))))))
    simp only [Function.comp_def]
    refine asks made.2.2 _ _ _ ?_
    rintro ⟨ps, τ⟩ ⟨q, σ⟩ ⟨few, a, b⟩
    dsimp only at a b; subst a b
    refine same _ _ ⟨⟨few, congrArg (fun l => Sum.inr (_, _, l)) (owns_ideal ..).symm⟩, by simp [long], ?_⟩
    exact Prod.ext (linksOf_batch kit now (name, some batch) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
def posted (P : K.Provider) (key : Key → K.Place) (model safeguard : K.Kit → Commitment × Bytes) : (linked P key).Keys × (linked P key).Published := (keys P key, (Keyed.Proof.ByKit.posted P (zero key) model safeguard).2)
def opening (P : K.Provider) (key : Key → K.Place) (published : K.wholeFace.Published) : (linked P key).Keys × (linked P key).Published := (keys P key, (Keyed.Proof.ByKit.opening P (zero key) published).2)
variable (V : (linked P key).Watcher) (Z : (linked P key).Environment)
def rebuilt (u : ServiceView K.slotFace) : (linked P key).View := let start := opening P key u.published
  replay (reads key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView K.slotFace) : Option (VerifiableInference.Batch K.slotFace.Mode) := (Z (rebuilt V Z u)).map (reads key).batch
def watching (_ : Commitment) (published : K.slotFace.Published) : Adversary K.slotFace := let start := opening P key published
  adversary (reads key) Z (V start) ⟨start, [], [], []⟩
variable {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {most N : K.Kit → ℕ} {turns : ℕ}
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Keyed.Proof.Hides.idealLoop_keeps ((directSimulator P key inner count).linked fun name => (key name).1) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
include fair few
theorem fewer (v x) (chosen : Z v = some x) : v.sessions.length < count := by
  have lt : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1
  exact lt.trans_le few
theorem ideal_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → Told (tells (key name).1) (key name).2 batch) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (reads key) Z (repeating (inner.perAsk.world (leak tells) count))
    ((directSimulator P key inner count).linked fun name => (key name).1) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (fun name => (key name).1) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
/-- The distance, if the real run is an image of the run of a service that hides. -/
theorem near {T : Service K.slotFace} {real : CommitAndProve.OracleAlgorithm 256 (Option (linked P key).View)}
    (image : ∀ hash, real.run hash = ((T.world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} {each asks parts t : ℕ} {error}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Told (tells (key name).1) (key name).2 batch)
    (small : count * each ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk T (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr real fun _ => E)
      (fun E => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z) E) ≤ error := by
  let F := rebuilt V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (reads key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (members_eq ..)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨fewer Z fair few v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (small.trans le_self_add), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' E)).trans near)
  have same : CommitAndProve.Pr real (fun _ => E) = Prob (T.world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (F u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (image hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [same, ideal_eq V Z fair few fun n b x y => (asked n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end

/-! ## The honest side -/

variable {X Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i x).service model safeguards kit).within (budget kit)).State)}
variable (first p) in
abbrev whole : K.Provider := .behind first fun x => .drawn (p · x)
variable (first) in
def high (i x) (st : ∀ kit, ((p i x).service w s kit).State) (kit) : ((whole first p).service w s kit).State := ⟨x, i, st kit⟩
variable (first p key budget draw outset w s) in
def Real (now : Sessions Key) (τ : (Keyed.Proof.Dealing.below first p budget draw outset w s).State) (σ : (linked (whole first p) key).State) : Prop :=
  ∃ i x t st who coins, Counts key now t who ∧ τ = low first budget draw outset i x t st who ∧ σ = (linksOf (fun name => (key name).1) now, ⟨w, s, coins, high first i x st, fun kit => (t kit).count .batch, 0⟩)
section
variable {i : Fin (n + 1)} {x : X} (t : K.Kit → List Served) (st : ∀ kit, ((p i x).service w s kit).State) (kit : K.Kit)
theorem high_update (a) : Function.update (high first i x st) kit ⟨x, i, a⟩ = high first i x (Function.update st kit a) := funext fun j => by
  by_cases e : j = kit
  · subst e; simp only [high, Function.update_self]
  · simp only [high, Function.update_of_ne e]
theorem batch_step (hash : Hash) (who : List K.Kit) (mode) (batch : BatchOf Asked) (allowed : (budget kit).Allows (t kit) (some mode)) :
    ((Keyed.Proof.Dealing.below first p budget draw outset w s).world.at hash).batch (low first budget draw outset i x t st who) ⟨⟨kit, some mode⟩, batch.map (Prod.map Asked.client id)⟩ =
      ((((p i x).service w s kit).batch (st kit) mode (batch.requests.map Asked.client)).run (endRule.on hash)).map fun made =>
        ((⟨kit, some mode⟩, some (.inl made.1), batch.marked.map fun m => (m.1.client, some (made.2.1 m.2))), low first budget draw outset i x (Function.update t kit (t kit ++ [.batch])) (Function.update st kit made.2.2) (who ++ [kit])) := by
  simp only [World.at, Service.world, Service.underRule, members_eq, marked_eq, Keyed.Proof.FromKeys.batch_eq t st kit who mode _ allowed, bind, pure, Ride.run_bind, run_underRule, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, List.map_map, Function.comp_def]
  rw [← members_eq, List.map_map]; rfl
end
section
variable (hash : Hash) (L : K.Kit → List Link) {i : Fin (n + 1)} {x : X} (st : ∀ kit, ((p i x).service w s kit).State) (coins : (whole first p).Randomness) (b : K.Kit → ℕ) (name : Key) {γ : Type} (g : (linked (whole first p) key).Proof × (linked (whole first p) key).State → PMF γ)
theorem renews : let kit := (key name).1
    ((honestAt (keys (whole first p) key) hash).prove (L, ⟨w, s, coins, high first i x st, b, 0⟩) (name, none) ()).bind g = ((((p i x).service w s kit).link (st kit) ((L kit).length + 1)).run (endRule.on hash)).bind fun y =>
      let link := linkOf (K.modes kit) (K.part kit) y.1; g (.inl link, Function.update L kit (link :: L kit), ⟨w, s, coins, high first i x (Function.update st kit y.2), b, 0⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (Ride.run_bind ..))))))))).trans ?_
  simp only [PMF.bind_bind, RandomizedOracleAlgorithm.run, pure, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, ← high_update]
  exact congrArg _ (funext fun y => congrArg (fun u => g (_, @Function.update _ (fun _ => List Link) u L _ _, _)) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _))
theorem proves (batch : BatchOf Asked) : let kit := (key name).1; let S := (p i x).service w s kit
    ((honestAt (keys (whole first p) key) hash).prove (L, ⟨w, s, coins, high first i x st, b, 0⟩) (name, some batch) ()).bind g = ((S.batch (st kit) (key name).2 (batch.requests.map Asked.client)).run (endRule.on hash)).bind fun y =>
      ((S.part y.2.2 (b kit) ()).run (endRule.on hash)).bind fun z => g (.inr ((L kit).head?, sharedOf y.1.1, batch.marked.map (ownAt batch.requests y.2.1 z.1 ·.2)), L,
        ⟨w, s, coins, high first i x (Function.update st kit z.2), Function.update b kit (b kit + 1), 0⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (Ride.run_bind ..))))))))))).trans ?_
  simp only [PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, ← high_update]
  refine congrArg _ (funext fun y => (congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (Ride.run_bind ..)))))).trans ?_)
  simp only [PMF.bind_bind, RandomizedOracleAlgorithm.run, pure, PMF.pure_bind]
  rfl
end
theorem real_turn (still : ∀ i x kit, ((p i x).service w s kit).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (τ σ) (rel : Real key w s first p budget draw outset now τ σ)
    (allowed : let kit := (key x.1).1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches) : let D := reads key
    Coupled (Loop.turn D ((Keyed.Proof.Dealing.below first p budget draw outset w s).world.at hash) now.length x τ) ((honestAt (keys (whole first p) key) hash).prove σ x ())
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ Real key w s first p budget draw outset (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨i, y, t, st, who, coins, counts, rfl, rfl⟩ := rel
  obtain ⟨name, _ | batch⟩ := x
  · let kit := (key name).1
    have step := link_step (first := first) (draw := draw) (outset := outset) t st kit hash who ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (fun name => (key name).1) now kit).length = (t kit).count .link := (counts.2 kit).2.1.2
    refine Eq.trans ?_ (renews ..).symm
    refine (PMF.bind_bind ..).trans ((congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans ?_))
    rw [number]
    refine congrArg _ (funext fun made => (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans (same _ _ ⟨⟨rfl, rfl⟩, i, y, _, _, _, coins, counts.link _, rfl, ?_⟩)))
    refine Prod.ext ((congrArg (@Function.update _ (fun _ => List Link) · _ _ _) (Subsingleton.elim _ fun _ _ => Classical.propDecidable _)).trans (linksOf_link (fun name => (key name).1) now (name, none) _).symm) ?_
    have e : (fun j => (t j).count .batch) = fun j => (Function.update t kit (t kit ++ [.link]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    rw [← e]
  · let kit := (key name).1; let W := (Keyed.Proof.Dealing.below first p budget draw outset w s).world.at hash
    have step := batch_step (first := first) (draw := draw) (outset := outset) t st kit hash who (key name).2 batch ((counts.2 kit).2.2.trans_lt allowed)
    have e : Function.update (fun j => (t j).count .batch) kit ((t kit).count .batch + 1) = fun j => (Function.update t kit (t kit ++ [.batch]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    refine Eq.trans (b := (W.batch _ ⟨⟨kit, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    refine Eq.trans ?_ (proves ..).symm
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun made => ?_)))
    obtain ⟨all, one⟩ := still i y kit made.2.2 ((t kit).count .batch) ()
    let τ := low first budget draw outset i y (Function.update t kit (t kit ++ [.batch])) (Function.update st kit made.2.2) (who ++ [kit])
    obtain ⟨_, cuts, rfl⟩ := parts_cut (W := W) (Rel := (· = τ)) (number := now.length) (all := all) (by
      rintro _ a rfl
      refine ⟨τ, (part_step (first := first) (draw := draw) (outset := outset) _ _ kit hash (who ++ [kit]) now.length ((t kit).count .batch) a (by simp [← counts.1]) (by simp [← counts.1, (counts.2 kit).1, batchAt])).trans ?_, rfl⟩
      rw [Function.update_self]; erw [one]; simp only [RandomizedOracleAlgorithm.run, PMF.pure_map, Function.update_idem, τ]; rfl) (asksOf batch.marked) τ rfl
    simp only [Function.comp_def]
    refine (congrArg (PMF.bind · _) cuts).trans ((PMF.pure_bind ..).trans ?_)
    refine Eq.trans ?_ (Eq.symm ((congrArg (fun a => PMF.bind (RandomizedOracleAlgorithm.run _ a) _) one).trans (PMF.pure_bind ..)))
    refine same _ _ ⟨⟨List.length_map _, congrArg (fun l => Sum.inr (_, _, l)) (owns_real ..).symm⟩, i, y, _, _, _, coins, counts.batch _ _, rfl, ?_⟩
    refine Prod.ext (linksOf_batch (fun name => (key name).1) now (name, some batch) _).symm ?_
    rw [← e]
theorem real_start {P : K.Provider} (V : (linked P key).Watcher) (Z hash) : (CommitAndProve.Preprocessing.realExp (linked P key) w s V Z).run hash = (P.sample.run (endRule.on hash)).bind fun r =>
    let start := posted P key (fun kit => (P.releaseModel w r kit).evaluate (endRule.on hash)) fun kit => (P.releaseSafeguard w s r kit).evaluate (endRule.on hash)
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨w, s, r, P.begin w s r, fun _ => 0, 0⟩)).map some := by
  have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (Keyed.Proof.Turns.each_done _))
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Batching.argument, direct, Keyed.Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Keyed.Proof.Hides.realLoop_run, Option.map_some]
  rfl
theorem real_eq {count turns : ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {most N : K.Kit → ℕ} (V : (linked (whole first p) key).Watcher) (Z : (linked (whole first p) key).Environment)
    (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked (whole first p) key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (starts : ∀ i x, Keyed.Kits.Starts (p i x) budget draw (outset i x)) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (still : ∀ i x kit, ((p i x).service w s kit).Still) (hash : Hash) :
    (CommitAndProve.Preprocessing.realExp (linked (whole first p) key) w s V Z).run hash = (((Keyed.Proof.Dealing.below first p budget draw outset w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u) := by
  let P := whole first p
  have loop := fun commitment published τ σ rel => loop_eq (A := linked P key) (reads key) Z ((Keyed.Proof.Dealing.below first p budget draw outset w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (Real key w s first p budget draw outset) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn still hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2]))
    (rebuilt V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  obtain ⟨coins, -⟩ := (P.sample.run hash).support_nonempty
  let seating : Seating K.Place := ⟨fun _ _ => 0, fun _ _ _ => 0⟩; let company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest := fun _ _ _ _ _ => []
  let go (coins : P.Randomness) : (K.Kit → Commitment × Bytes) × (K.Kit → Commitment × Bytes) × (∀ kit, ((Keyed.Proof.Dealing.whole first p seating company).service w s kit).State) → PMF (Option (linked P key).View) := fun (one, other, st) =>
    let start := posted P key one other
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨w, s, coins, fun kit => ⟨(st kit).1, (st kit).2.1⟩, fun _ => 0, 0⟩)).map some
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ((Keyed.Proof.Dealing.started (company := company) (seating := seating) starts hash _ (go coins) fun c published i x st => ?_).trans ?_))
  · exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop c published _ _ ⟨i, x, _, st, [], coins, fresh, rfl, rfl⟩))
  refine congrArg _ (funext fun r => ?_)
  let one kit := (P.releaseModel w r kit).evaluate (endRule.on hash)
  let other kit := (P.releaseSafeguard w s r kit).evaluate (endRule.on hash)
  let published : K.wholeFace.Published := fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with weights := (one kit).2, safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }])
  let st := (p r.2.1 r.1).begin w s r.2.2
  exact congrArg (PMF.map some) ((loop default published _ _ ⟨r.2.1, r.1, _, st, [], coins, fresh, rfl, rfl⟩).symm.trans (loop default published _ _ ⟨r.2.1, r.1, _, st, [], r, fresh, rfl, rfl⟩))
end Proof.Hides
open KL.Keyed.InBatches.Kits.Proof.Hides in
/-- **Zero knowledge with links by kit**, for a provider that hashes first and draws one of several, up to any bound on the queries. -/
theorem directHides {K : Keyed.Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : ∀ i x, Keyed.Kits.Starts (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns count most parts each : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count * each ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Told (tells w s (key name).1) (key name).2 batch)
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk ((Keyed.Kits.slotService first p budget draw outset w s).underRule endRule) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let P := Keyed.Kits.Provider.behind first fun x => .drawn (p · x); let kit name := (key name).1
    ZeroKnowledge R.withLinks (((directBatches P key).linkingByKey (directLinks P key)).argument kit) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((directSimulator P key inner count).linked kit)
      fun queries => if queries ≤ most then error else 1 := by
  intro P _ w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 (real_eq V Z fair few.1 starts within (still w s)) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed.InBatches.Kits
