-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsHides.lean: zero knowledge with links by kit, from that of the kits' services as one. After KL/KeyedKitsHides and KL/KeyedOnceKitsHidden; here a link takes one turn. -/
import KL.KeyedGKitsSteps
import KL.KeyedOnceKitsHidden
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup)
open scoped ENNReal Classical
namespace Proof.ByKit
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop LinkingByKey)
open Hides (Coupled served honestAt repeating run_ruled run_pure proofOf_first)
open Turns hiding Link Sessions reads linked keys Counts held real_turn ideal_turn posted opening rebuilt scheduler watching fewer real_eq ideal_eq consistent near
section
variable {Key Group X L P : Type} (group : Key → Group)
/-- What was served under the keys of a group, and the group's links, the latest first. -/
def own (served : List (Key × X)) (g : Group) : List (Key × X) := served.filter (group ·.1 = g)
def linksOf (sessions : List ((Key × X) × (L ⊕ P))) (g : Group) : List L := (sessions.filterMap fun s => if group s.1.1 = g then s.2.getLeft? else none).reverse
theorem own_more (served : List (Key × X)) (x g) : own group (served ++ [x]) g = if group x.1 = g then own group served g ++ [x] else own group served g := by
  unfold own; split <;> simp [*]
theorem linksOf_link (sessions : List ((Key × X) × (L ⊕ P))) (x link) : linksOf group (sessions ++ [(x, .inl link)]) = Function.update (linksOf group sessions) (group x.1) (link :: linksOf group sessions (group x.1)) := by
  funext g; by_cases e : g = group x.1
  · subst e; simp [linksOf]
  · simp [linksOf, e, Ne.symm e]
theorem linksOf_batch (sessions : List ((Key × X) × (L ⊕ P))) (x π) : linksOf group (sessions ++ [(x, .inr π)]) = linksOf group sessions := by
  funext g; simp [linksOf]
end
variable {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ}
abbrev Link : Type := (Bytes × Bytes) × Bytes × Bytes
abbrev Sessions (Key : Type) : Type := List ((Key × Option Request) × (Link ⊕ Option Link × Proof))
variable (key) in
abbrev kitOf (name : Key) : K.Kit := (key name).1.1
variable (key) in
def reads : Reads K.wholeFace (Key × Option Request) (Link ⊕ Option Link × Proof) where
  batches x := x.2.elim [linkTurn (kitOf key x.1)] fun request => [requestTurn (key x.1) request]
  ask x := x.2.bind fun request => if request.bits.isSome then some () else none
  proof sessions x shown bitCheck := let kit := kitOf key x.1
    x.2.elim (.inl (linkOf (K.modes kit) (K.part kit) ((shown.head?.bind fun one => one.2.1.bind Sum.getRight?).getD []))) fun _ => .inr ((linksOf (kitOf key) sessions kit).head?, shown.head?.elim (proofOf CodeToy.Argument.noFiles none none) fun one =>
      proofOf ((one.2.1.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((one.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
  some := fun | (_, none), k => nomatch k | (_, some _), _ => nofun
theorem single (x) : ((reads key).batches x).length = 1 := by obtain ⟨_, _ | _⟩ := x <;> rfl
theorem seen_eq (sessions : Sessions Key) : seen (reads key) sessions = sessions.length := by
  unfold seen; rw [show (fun one : (Key × Option Request) × (Link ⊕ Option Link × Proof) => ((reads key).batches one.1).length) = fun _ => 1 from funext fun one => single one.1]; simp
variable (provider key) in
abbrev linked := (Kits.byKit provider key).argument (kitOf key)
variable (provider key) in
abbrev keys : (linked provider key).Keys := Argument.Keys.withGroups (A := Kits.argument provider key) (kitOf key) (((), ()), fun name => (key name, key name))
variable {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State)}
  {model : K.Model} {safeguards : K.Safeguards}
variable (key) in
/-- A kit's links so far, and its requests since the latest. -/
def links (now : Sessions Key) (kit : K.Kit) : ℕ := (own (kitOf key) (now.map (·.1)) kit).countP (·.2.isNone)
variable (key) in
def recent (now : Sessions Key) (kit : K.Kit) : ℕ := ((own (kitOf key) (now.map (·.1)) kit).reverse.takeWhile (·.2.isSome)).length
/-- The counts of the whole service fit the sessions. -/
def Counts (now : Sessions Key) (w : Whole provider model safeguards × List K.Kit) : Prop := w.2.length = seen (reads key) now ∧
  ∀ kit, w.2.count kit = (w.1 kit).1.length ∧ ((w.1 kit).1.count .link = links key now kit ∧ (linksOf (kitOf key) now kit).length = (w.1 kit).1.count .link) ∧ ((w.1 kit).1.reverse.takeWhile (· ≠ .link)).count .batch ≤ recent key now kit
abbrev held (coins : provider.Randomness) (now : Sessions Key) (σ : Whole provider model safeguards) : (linked provider key).State :=
  (linksOf (kitOf key) now, ⟨model, safeguards, coins, (σ · |>.2), (σ · |>.1.count .batch), 0⟩)

/-- One honest request or link. -/
theorem real_turn (hash : Hash) (coins : provider.Randomness) (sessions : Sessions Key) (x : Key × Option Request) (w) (counts : Counts (key := key) sessions w)
    (allowed : let kit := kitOf key x.1; x.2.elim (links key sessions kit < (budget kit).links) fun _ => recent key sessions kit < (budget kit).batches) :
    Coupled (Turns.turn (reads key) ((firstOnly provider budget draw outset model safeguards).world.at hash) (seen (reads key) sessions) x w) ((honestAt (keys provider key) hash).prove (held coins sessions w.1) x ())
      fun a b => a.1.1.length = ((reads key).batches x).length ∧ b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions Key)
        Counts (key := key) now a.2 ∧ b.2 = held coins now a.2.1 := by
  intro γ f g same
  obtain ⟨σ, who⟩ := w
  obtain ⟨name, _ | request⟩ := x
  · let kit := kitOf key name
    have step := link_step (draw := draw) (outset := outset) hash σ who kit ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (kitOf key) sessions kit).length = (σ kit).1.count .link := (counts.2 kit).2.1.2
    simp only [Turns.turn, Turns.inTurn, reads, Option.elim_none, Option.bind_none, honestAt, LinkingByKey.argument, Kits.byKit, Kits.argument, Argument.Keys.withGroups, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, CommitAndProve.OracleAlgorithm.run]
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans ?_)
    erw [number]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, rfl, ⟨?_, fun j => ?_⟩, ?_⟩)
    · rw [seen_more, ← counts.1]; simp [reads]
    · have := counts.2 j
      rw [linksOf_link]
      by_cases u : j = kit
      · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
      · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this
    · refine Prod.ext (linksOf_link (kitOf key) sessions (name, none) _).symm ?_
      dsimp only [held]
      congr 1 <;> funext j <;> by_cases u : j = kit
      · subst u; simp [kit]
      · simp [u, kit]
      · subst u; simp [kit]
      · simp [u, kit]
  · let kit := (key name).1.1
    have within : (budget kit).Allows (σ kit).1 (some (key name).1.2) := (counts.2 kit).2.2.trans_lt allowed
    have place : (who ++ [kit])[seen (reads key) sessions]? = some kit := by simp [← counts.1]
    have number : batchAt ((σ kit).1 ++ [.batch]) (((who ++ [kit]).take (seen (reads key) sessions)).count kit) = some ((σ kit).1.count .batch) := by simp [← counts.1, (counts.2 kit).1, batchAt]
    have next (state π) : let now := sessions ++ ([((name, some request), .inr π)] : Sessions Key); let τ := Function.update σ kit ((σ kit).1 ++ [.batch], state)
        Counts (key := key) now (τ, who ++ [kit]) ∧ ((linksOf (kitOf key) sessions, ⟨model, safeguards, coins, Function.update (σ · |>.2) kit state, Function.update (σ · |>.1.count .batch) kit ((σ kit).1.count .batch + 1), 0⟩) : (linked provider key).State) = held coins now τ := by
      refine ⟨⟨by rw [seen_more, ← counts.1]; simp [reads], fun j => ?_⟩, ?_⟩
      · have := counts.2 j
        rw [linksOf_batch]
        by_cases u : j = kit
        · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
        · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this
      · refine Prod.ext (linksOf_batch (kitOf key) sessions (name, some request) π).symm ?_
        dsimp only [held]
        congr 1
        · funext j; by_cases u : j = kit
          · subst u; simp
          · simp [u]
        · funext j; by_cases u : j = kit
          · subst u; simp
          · simp [u]
    dsimp only [kit] at within place number
    generalize seen (reads key) sessions = turns at place number ⊢
    by_cases bits : request.bits.isSome
    all_goals simp only [Turns.turn, Turns.inTurn, reads, World.at, Service.world, Service.trimming, Service.underRule, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, honestAt, LinkingByKey.argument, Kits.byKit, Kits.argument,
      Argument.Keys.withGroups, CommitAndProve.run_bind, run_ruled, bind, through_run_bind, run_underRule, Option.elim_some, Option.bind_some, if_pos within, run_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false,
      Bool.false_eq_true, PMF.bind_map]
    · refine congrArg₂ _ rfl (funext fun made => (PMF.pure_bind ..).trans ?_)
      simp only [place, Option.elim_some, Function.update_self, number, through_run_bind, PMF.bind_bind, Function.update_idem]
      refine congrArg _ (funext fun bitCheck => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (same _ _ ⟨rfl, by simp [reads, bits, proofOf_first], next _ _⟩))))
    · exact congrArg₂ _ rfl (funext fun made => (PMF.pure_bind ..).trans (same _ _ ⟨rfl, by simp [reads, bits], next _ _⟩))

variable {inner : K.Inner} {leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))} {count : ℕ}
/-- One simulated request or link. -/
theorem ideal_turn (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (sessions : Sessions Key) (x : Key × Option Request)
    (state : inner.State) (later) (log : QueryLog) (long : later.length = seen (reads key) sessions) (told : ∀ request ∈ x.2, Told leak (key x.1) request) :
    Coupled (Turns.turn (reads key) (repeating (inner.world leak count)) (seen (reads key) sessions) x ((state, later), log))
      (((Kits.simulatorByKit provider key inner count).linked (kitOf key)).prove (linksOf (kitOf key) sessions, state, log, seen (reads key) sessions) x (x.2.map fun _ => ()))
      fun a b => a.1.1.length = ((reads key).batches x).length ∧ b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = seen (reads key) now ∧ b.2 = (linksOf (kitOf key) now, a.2.1.1, a.2.2, seen (reads key) now) := by
  intro γ f g same
  have more π : seen (reads key) (sessions ++ [(x, π)]) = seen (reads key) sessions + 1 := by rw [seen_more, single]
  obtain ⟨name, _ | request⟩ := x
  · obtain ⟨kept, e⟩ := quiet (kitOf key name)
    simp only [Turns.turn, Turns.inTurn, reads, repeating, ServiceSimulator.world, e, LinkingByKey.Simulator.linked, Kits.simulatorByKit, Option.elim_none, Option.bind_none, bind, pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, rfl, ?_, ?_⟩)
    · rw [more, ← long]; simp
    · exact Prod.ext (linksOf_link (kitOf key) sessions (name, none) _).symm (Prod.ext rfl (Prod.ext rfl (more _).symm))
  · obtain ⟨reports, told, first⟩ := told request rfl
    replace first : request.bits.isSome → reports = some request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [first bits e, e]; rfl
    have kept : ∀ one, (later ++ [one])[seen (reads key) sessions]? = some one := fun one => by simp [← long]
    have ends (state π) : let now := sessions ++ ([((name, some request), .inr π)] : Sessions Key); (later ++ [reports]).length = seen (reads key) now ∧
        (linksOf (kitOf key) sessions, (state : inner.State), log, seen (reads key) sessions + 1) = (linksOf (kitOf key) now, state, log, seen (reads key) now) := by simp [more, linksOf_batch, long]
    generalize seen (reads key) sessions = turns at kept ends ⊢
    by_cases bits : request.bits.isSome
    all_goals simp only [Turns.turn, Turns.inTurn, reads, repeating, ServiceSimulator.world, PMF.pure_map, LinkingByKey.Simulator.linked, Kits.simulatorByKit, Kits.simulator, told, kept,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false, Bool.false_eq_true]
    · rw [← first bits]
      exact congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨rfl, by simp [reads, bits, Batch.corrupted]; rfl, ends _ _⟩))
    · exact congrArg₂ _ rfl (funext fun made => same _ _ ⟨rfl, by simp [reads, bits, Batch.corrupted]; rfl, ends _ _⟩)

variable (provider key) in
/-- What the argument publishes, from each kit's two files. -/
def posted (model safeguard : K.Kit → Commitment × Bytes) : (linked provider key).Keys × (linked provider key).Published := (keys provider key, (Turns.posted provider key model safeguard).2)
variable (provider key) in
def opening (published : K.wholeFace.Published) : (linked provider key).Keys × (linked provider key).Published := (keys provider key, (Turns.opening provider key published).2)
variable (V : (linked provider key).Watcher) (Z : (linked provider key).Environment)
/-- The argument's view, from the service's. -/
def rebuilt (u : ServiceView K.wholeFace) : (linked provider key).View × ℕ := let start := opening provider key u.published
  replay (reads key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView K.wholeFace) : Option (VerifiableInference.Batch K.wholeFace.Mode) := nextTurn (reads key) Z (rebuilt V Z u)
def watching (_ : Commitment) (published : K.wholeFace.Published) : Adversary K.wholeFace := let start := opening provider key published
  adversary (reads key) Z (V start) ⟨start, [], [], []⟩

variable {R : Relation Key K.Model K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked provider key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) model safeguards Z) (few : turns ≤ count)
include fair few
theorem fewer (v x) (chosen : Z v = some x) : seen (reads key) v.sessions + ((reads key).batches x).length ≤ count := by
  have lt : v.sessions.length + 1 ≤ turns := by simpa using Nat.succ_le_of_lt (fair v x chosen).2.2.1
  exact (congrArg₂ _ (seen_eq _) (single x)).trans_le (lt.trans few)

theorem real_eq (starts : Kits.Starts provider budget draw outset) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (hash : Hash) :
    (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z).run hash =
    (((firstOnly provider budget draw outset model safeguards).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun coins commitment published w (fresh : Counts (key := key) [] w) => loop_eq (A := linked provider key) (reads key) Z ((firstOnly provider budget draw outset model safeguards).world.at hash) (honestAt (keys provider key) hash) (fun _ => ())
    (fun now w s => Counts (key := key) now w ∧ s = held coins now w.1) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now w s q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, w) (hash q, s) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (by
      rintro v w _ ⟨name, request⟩ chosen ⟨counts, rfl⟩
      refine real_turn hash coins v.sessions _ w counts ?_
      have := (fair v _ chosen).2.2.2.2
      cases request
      exacts [this.trans_le (within _).1, this.trans_le (within _).2])
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count w _
    (Nat.zero_add _) ⟨fresh, rfl⟩ fun _ _ _ _ => rfl
  rw [World.experiment_at]
  obtain ⟨coins, -⟩ := (provider.sample.run hash).support_nonempty
  have fresh (state : ∀ kit, (provider.service model safeguards kit).State) : Counts (key := key) [] (fun kit => ([], state kit), []) := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  let go : (K.Kit → Commitment × Bytes) × (K.Kit → Commitment × Bytes) × Whole provider model safeguards × List K.Kit → PMF (Option (linked provider key).View) := fun (one, other, w) =>
    let start := posted provider key one other
    (idealLoop (linked provider key) (honestAt (keys provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (held coins [] w.1)).map some
  have both := congrArg (PMF.bind · go) (starts model safeguards (endRule.on hash))
  refine Eq.trans ?_ (((PMF.bind_map ..).symm.trans (both.symm.trans (PMF.bind_map ..))).trans ?_)
  · have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
      (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
    simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Kits.byKit, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
      run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
    refine congrArg _ (funext fun drawn => ?_)
    let one kit := (provider.releaseModel model drawn kit).evaluate (endRule.on hash)
    let other kit := (provider.releaseSafeguard model safeguards drawn kit).evaluate (endRule.on hash)
    let published : K.wholeFace.Published := fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with weights := (one kit).2, safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }])
    exact congrArg (PMF.map some) ((loop drawn default published _ (fresh (provider.begin model safeguards drawn))).symm.trans (loop coins default published _ (fresh _)))
  · simp only [World.experiment, World.at, Service.world, Service.trimming, Service.underRule, run_underRule, bind, PMF.map_bind]
    refine ProofService.bind_congr_support _ fun started m => ?_
    obtain ⟨drawn, -, e⟩ := (PMF.mem_support_map_iff ..).1 (starts model safeguards (endRule.on hash) ▸ (PMF.mem_support_map_iff ..).2 ⟨started, m, rfl⟩ :)
    have e : _ = started.2.2 := congrArg (·.2.2) e
    exact (congrArg (PMF.map some) (loop coins started.1 started.2.1 started.2.2 (e ▸ fresh _)).symm).trans (PMF.map_comp ..)

theorem ideal_eq (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (told : ∀ name request, R.holds name model safeguards request → R.takes name request → Told leak (key name) request) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) ((Kits.simulatorByKit provider key inner count).linked (kitOf key)) model safeguards V Z =
      ((repeating (inner.world leak count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun commitment published state => loop_eq (A := linked provider key) (reads key) Z (repeating (inner.world leak count))
    ((Kits.simulatorByKit provider key inner count).linked (kitOf key)) (fun x => R.withLinks.shown x.1 model safeguards x.2)
    (fun now w s => w.1.2.length = seen (reads key) now ∧ s = (linksOf (kitOf key) now, w.1.1, w.2, seen (reads key) now)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, LinkingByKey.Simulator.linked, Kits.simulatorByKit, Kits.simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn quiet v.sessions x w later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

omit fair few in
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) ((Kits.simulatorByKit provider key inner count).linked (kitOf key)) model safeguards V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Hides.idealLoop_keeps ((Kits.simulatorByKit provider key inner count).linked (kitOf key)) _ Z (fun log s => s.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, number⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request
    swap; rcases t with _ | t; swap
    · obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
      by_cases bits : request.bits.isSome <;> simp only [bits, if_true, if_false, Bool.false_eq_true] at rest <;> obtain ⟨two, -, ends⟩ := (PMF.mem_support_bind_iff ..).1 rest <;>
        rw [(PMF.mem_support_pure_iff ..).1 ends]
    all_goals
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl

/-- The distance, against a watcher within the limits of the service. -/
theorem near (starts : Kits.Starts provider budget draw outset) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) {admits : ∀ kit, Option (K.Mode kit) → List ClientRequest → Prop}
    (quiet : ∀ kit, admits kit none [] ∧ ∃ later, leak (linkTurn kit) = PMF.pure (none, later))
    (told : ∀ name request, R.holds name model safeguards request → R.takes name request → admits (key name).1.1 (some (key name).1.2) [alone (key name).2 request] ∧ Told leak (key name) request)
    {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner (firstOnly provider budget draw outset model safeguards) leak (Limits.all admits count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) ((Kits.simulatorByKit provider key inner count).linked (kitOf key)) model safeguards V Z) T) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request <;> obtain rfl := List.mem_singleton.1 found
      · exact (quiet _).1
      · exact (told name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u).1) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z) (fun _ => T) =
      Prob ((firstOnly provider budget draw outset model safeguards).world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (rebuilt V Z u).1) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few starts within hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair few (fun kit => (quiet kit).2) fun name request a b => (told name request a b).2, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.ByKit
open Proof.ByKit in
/-- **Zero knowledge with links by kit.** -/
theorem Kits.zeroKnowledgeByKit {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : Kits.Starts provider budget draw outset) {R : Relation Key K.Model K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
    (few : turns ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.Inner} {error}
    (told : ∀ model safeguards name request, R.holds name model safeguards request → R.takes name request → admits model safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells model safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ model safeguards, ZeroKnowledgeBy inner (((provider.whole budget draw outset model safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits model safeguards kit · requests)) count most parts) error) :
    let kitOf name := (key name).1.1
    ZeroKnowledge R.withLinks ((Kits.byKit provider key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((Kits.simulatorByKit provider key inner count).linked kitOf)
      fun queries => if queries ≤ most then error else 1 := by
  intro _ model safeguards t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · refine (near V Z fair few.1 starts within (fun _ => ⟨rfl, _, PMF.pure_map ..⟩) (fun name request a b => ?_) few.2 le bound (hides model safeguards)).trans (if_pos le).ge
    obtain ⟨fits, reports, e, first⟩ := told model safeguards name request a b
    refine ⟨fits, some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
    exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
namespace Beside
open KL.Klv KL.Final
variable [Lifetime] {J : Final.Beside}
/-- **Zero knowledge with links by kit for kits whose keys name tags, behind the one-time indexes**, by a simulator that reads no rule. -/
theorem onceHiddenByKit {Key : Type} (key : Key → (tagged J).Place × ℕ) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (rule : Rule J)
    (starts : ∀ made, Kits.Starts (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made)) (kits : J.last + 1 ≤ 32) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ}
    (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (few : turns ≤ Lifetime.turns) : let P := (outers J).serving rule.onceProvider; let kitOf name := (key name).1.1
    ZeroKnowledge (taggedRelation J key).withLinks ((Kits.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((Kits.simulatorByKit P key (onceInner standIn) Lifetime.turns).linked kitOf)
      fun queries => if queries ≤ Indexed.Proof.most then onceError J else 1 := by
  have f := Final.Beside.Proof.formedOfOnce formed
  refine Kits.zeroKnowledgeByKit (K := tagged J) (admits := fun w s kit => (Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Kits.starts_behind (first := J.making) starts) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v ok => ?_) fun w s => Proof.onceHides rule w s formed room standIn kits
  have fits := Final.Rooms.Proof.fitted (Proof.staff rule w s _) (untagged J (key name).1).2 (w.1 _, s.1 _) _ (absurd · ok.1) ok.2
  exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩
end Beside
end KL.Keyed
