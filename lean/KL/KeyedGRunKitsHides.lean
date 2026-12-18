-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsHides.lean: zero knowledge with links by kit for the provider that deals, from that of the kits' service whose reports are asked by slot. After KL/KeyedGKitsHides and KL/KeyedGRunHides. -/
import KL.KeyedGRunKits
import KL.KeyedGKitsHides
import KL.KeyedGRunHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup)
namespace Proof.Dealing
open CommitAndProve.Preprocessing (Simulator idealLoop LinkingByKey)
open Hides (Coupled served honestAt repeating run_ruled run_pure)
open ByKit (Link Sessions kitOf linked keys own linksOf own_more linksOf_link linksOf_batch links recent posted opening)
open AsRun.Proof (Reads adversary replay bounded loop_eq Told marked_all marked_shown marked_corrupted)
open Turns (Whole each_done)
variable {K : Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i x).service model safeguards kit).within (budget kit)).State)}
  {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {w : K.Model} {s : K.Safeguards}
variable (first p seating company) in
abbrev whole : K.Provider := .behind first fun x => .dealing (p · x) seating company
variable (first p budget draw outset w s) in
abbrev below : Service K.slotFace := (Kits.slotService first p budget draw outset w s).underRule endRule
variable (key seating) in
def reads (company : K.Place → ClientRequest → ℕ → List ClientRequest) : Reads K.slotFace (Key × Option Request) (Link ⊕ Option Link × Keyed.Proof) where
  bound x := x.2.elim 0 fun request => seating.bound (key x.1).1 (alone (key x.1).2 request)
  batch x r := x.2.elim ⟨⟨kitOf key x.1, none⟩, []⟩ fun request => let m := (key x.1).1; let a := alone (key x.1).2 request; ⟨⟨m.1, some m.2⟩, AsRun.marked (company m a r) (seating.slot m a r)⟩
  ask x r := x.2.bind fun request => if request.bits.isSome then some (some (seating.slot (key x.1).1 (alone (key x.1).2 request) r)) else none
  proof sessions shown bitCheck := shown.1.2.elim (.inl (linkOf (K.modes shown.1.1) (K.part shown.1.1) ((shown.2.1.bind Sum.getRight?).getD []))) fun _ =>
    .inr ((linksOf (kitOf key) sessions shown.1.1).head?, proofOf ((shown.2.1.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((shown.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
variable (key) in
def Counts (now : Sessions Key) (t : K.Kit → List Served) (who : List K.Kit) : Prop := who.length = now.length ∧
  ∀ kit, who.count kit = (t kit).length ∧ ((t kit).count .link = links key now kit ∧ (linksOf (kitOf key) now kit).length = (t kit).count .link) ∧ ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ recent key now kit
theorem Counts.link {now t who name} (counts : Counts key now t who) (l) : let kit := kitOf key name
    Counts key (now ++ ([((name, none), .inl l)] : Sessions Key)) (Function.update t kit (t kit ++ [.link])) (who ++ [kit]) := by
  intro kit
  refine ⟨by simp [counts.1], fun j => ?_⟩
  have := counts.2 j
  rw [linksOf_link]
  by_cases u : j = kit
  · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
  · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this
theorem Counts.batch {now t who name} (counts : Counts key now t who) (request π) : let kit := kitOf key name
    Counts key (now ++ ([((name, some request), .inr π)] : Sessions Key)) (Function.update t kit (t kit ++ [.batch])) (who ++ [kit]) := by
  intro kit
  refine ⟨by simp [counts.1], fun j => ?_⟩
  have := counts.2 j
  rw [linksOf_batch]
  by_cases u : j = kit
  · subst u; simp [links, recent, own_more, kit] at this ⊢; omega
  · simp [links, recent, own_more, u, Ne.symm u, kit] at this ⊢; simpa [u, Ne.symm u] using this
variable (first budget draw outset) in
def low (i x) (t : K.Kit → List Served) (st : ∀ kit, ((p i x).service w s kit).State) (who : List K.Kit) : (below first p budget draw outset w s).State := ⟨i, fun kit => (t kit, ⟨x, st kit⟩), who⟩
variable (first seating company) in
def high (i x) (st : ∀ kit, ((p i x).service w s kit).State) (slot : K.Kit → ℕ) (kit) : ((whole first p seating company).service w s kit).State := ⟨x, ⟨i, st kit⟩, slot kit⟩
variable (first p key budget draw outset seating company w s) in
def Real (now : Sessions Key) (τ : (below first p budget draw outset w s).State) (σ : (linked (whole first p seating company) key).State) : Prop :=
  ∃ i x t st who slot coins, Counts key now t who ∧ τ = low first budget draw outset i x t st who ∧
    σ = (linksOf (kitOf key) now, ⟨w, s, coins, high first seating company i x st slot, fun kit => (t kit).count .batch, 0⟩)
section
variable {i : Fin (n + 1)} {x : X} (t : K.Kit → List Served) (st : ∀ kit, ((p i x).service w s kit).State) (kit : K.Kit)
theorem low_update (a b) : Function.update (β := fun kit => (((Kits.Provider.behind first (p i)).service w s kit).within (budget kit)).State) (fun kit => (t kit, ⟨x, st kit⟩)) kit (a, ⟨x, b⟩) =
    fun j => (Function.update t kit a j, ⟨x, Function.update st kit b j⟩) := funext fun j => by
  by_cases e : j = kit
  · subst e; simp only [Function.update_self]
  · simp only [Function.update_of_ne e]
theorem high_update (slot a b) : Function.update (high first seating company i x st slot) kit ⟨x, ⟨i, a⟩, b⟩ = high first seating company i x (Function.update st kit a) (Function.update slot kit b) := funext fun j => by
  by_cases e : j = kit
  · subst e; simp only [high, Function.update_self]
  · simp only [high, Function.update_of_ne e]
variable (hash : Hash) (who : List K.Kit)
theorem link_step (allowed : (budget kit).Allows (t kit) (none : Option (K.Mode kit))) :
    ((below first p budget draw outset w s).world.at hash).batch (low first budget draw outset i x t st who) ⟨⟨kit, none⟩, []⟩ =
      ((((p i x).service w s kit).link (st kit) ((t kit).count .link + 1)).run (endRule.on hash)).map fun made =>
        ((⟨kit, none⟩, some (.inr made.1), []), low first budget draw outset i x (Function.update t kit (t kit ++ [.link])) (Function.update st kit made.2) (who ++ [kit])) := by
  simp only [low, World.at, Service.world, Service.underRule, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind,
    bind, pure, Ride.run_bind, run_underRule, if_pos allowed, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  exact congrArg _ (funext fun made => congrArg PMF.pure (Prod.ext rfl (congrArg (Sigma.mk i) (Prod.ext (low_update (first := first) (budget := budget) t st kit ..) rfl))))
theorem batch_step (mode l slot a) (allowed : (budget kit).Allows (t kit) (some mode)) (sits : l[slot]? = some a) :
    ((below first p budget draw outset w s).world.at hash).batch (low first budget draw outset i x t st who) ⟨⟨kit, some mode⟩, AsRun.marked l slot⟩ =
      ((((p i x).service w s kit).batch (st kit) mode l).run (endRule.on hash)).map fun made =>
        ((⟨kit, some mode⟩, some (.inl made.1), [(a, some (made.2.1 slot))]), low first budget draw outset i x (Function.update t kit (t kit ++ [.batch])) (Function.update st kit made.2.2) (who ++ [kit])) := by
  simp only [low, World.at, Service.world, Service.underRule, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind,
    bind, pure, Ride.run_bind, run_underRule, if_pos allowed, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, marked_all, marked_shown sits]
  exact congrArg _ (funext fun made => congrArg PMF.pure (Prod.ext rfl (congrArg (Sigma.mk i) (Prod.ext (low_update (first := first) (budget := budget) t st kit ..) rfl))))
theorem part_step (number b ask) (place : who[number]? = some kit) (at' : batchAt (t kit) ((who.take number).count kit) = some b) :
    ((below first p budget draw outset w s).world.at hash).part (low first budget draw outset i x t st who) number ask =
      ((((p i x).service w s kit).part (st kit) b ()).run (endRule.on hash)).map fun made =>
        (made.1.map (slotPart ask), low first budget draw outset i x t (Function.update st kit made.2) who) := by
  simp only [low, World.at, Service.world, Service.underRule, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind,
    bind, pure, Ride.run_bind, run_underRule, place, at', Option.elim_some, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  exact congrArg _ (funext fun made => congrArg PMF.pure (Prod.ext rfl (congrArg (Sigma.mk i) (Prod.ext ((low_update (first := first) (budget := budget) t st kit ..).trans (by rw [Function.update_eq_self]; rfl)) rfl))))
end
/-- One honest request or link. -/
theorem real_turn (hash : Hash) (now : Sessions Key) (x : Key × Option Request) (τ σ) (rel : Real first p key budget draw outset seating company w s now τ σ)
    (allowed : let kit := kitOf key x.1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches)
    (seats : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, (company w s m a r)[seating.slot m a r]? = some a) :
    let D := reads key seating (company w s)
    Coupled (AsRun.Proof.turn D ((below first p budget draw outset w s).world.at hash) now.length x τ) ((honestAt (keys (whole first p seating company) key) hash).prove σ x ())
      fun a b => b.1 = D.proof now a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ Real first p key budget draw outset seating company w s (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨i, y, t, st, who, slot, coins, counts, rfl, rfl⟩ := rel
  obtain ⟨name, _ | request⟩ := x
  · let kit := kitOf key name
    have step := link_step (first := first) (draw := draw) (outset := outset) t st kit hash who ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (kitOf key) now kit).length = (t kit).count .link := (counts.2 kit).2.1.2
    simp only [D, AsRun.Proof.turn, reads, Option.elim_none, Option.bind_none, honestAt, LinkingByKey.argument, Kits.byKit, Kits.argument, Argument.Keys.withGroups, CommitAndProve.run_bind, run_ruled,
      Kits.Provider.behind, Kits.Provider.dealing, Kits.Provider.seated, Kits.Provider.drawn, LinkingService.behind, high,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const (PMF.uniformOfFintype (Fin (0 + 1))) _)
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans ?_)
    erw [number]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, i, y, _, _, _, Function.update slot kit (slot kit), coins, counts.link _, rfl, ?_⟩)
    refine Prod.ext (linksOf_link (kitOf key) now (name, none) _).symm ?_
    have e : (fun j => (t j).count .batch) = fun j => (Function.update t kit (t kit ++ [.link]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    rw [← e, ← high_update]; rfl
  · let kit := kitOf key name
    have within : (budget kit).Allows (t kit) (some (key name).1.2) := (counts.2 kit).2.2.trans_lt allowed
    have step (r : Fin _) := batch_step (first := first) (draw := draw) (outset := outset) t st kit hash who _ _ _ _ within (seats request rfl r (Nat.lt_succ_iff.1 r.2))
    have ask st' a := part_step (first := first) (draw := draw) (outset := outset) (i := i) (x := y) (w := w) (s := s) (Function.update t kit (t kit ++ [.batch])) st' kit hash (who ++ [kit]) now.length ((t kit).count .batch) a (by simp [← counts.1])
      (by simp [← counts.1, (counts.2 kit).1, batchAt])
    have e : Function.update (fun j => (t j).count .batch) kit ((t kit).count .batch + 1) = fun j => (Function.update t kit (t kit ++ [.batch]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    by_cases bits : request.bits.isSome
    all_goals simp only [D, AsRun.Proof.turn, reads, Option.elim_some, Option.bind_some, honestAt, LinkingByKey.argument, Kits.byKit, Kits.argument, Argument.Keys.withGroups, CommitAndProve.run_bind, run_ruled,
      Kits.Provider.behind, Kits.Provider.dealing, Kits.Provider.seated, Kits.Provider.drawn, LinkingService.behind, high, List.headD_cons,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false, Bool.false_eq_true]
    all_goals refine congrArg _ (funext fun r => (congrArg (PMF.bind · _) (step r)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun made => ?_))))
    · refine (congrArg (fun q => PMF.bind (PMF.map _ q) _) (ask _ _)).trans ?_
      erw [PMF.bind_map, PMF.bind_map, Function.update_self]
      refine congrArg _ (funext fun bitCheck => same _ _ ⟨by simp [D, reads, bits]; rfl, i, y, _, _, _, Function.update slot kit (seating.slot (key name).1 (alone (key name).2 request) r), coins, counts.batch _ _, rfl, ?_⟩)
      refine Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm ?_
      rw [← e, Function.update_idem, ← high_update]; rfl
    · refine same _ _ ⟨by simp [D, reads, bits]; rfl, i, y, _, _, _, Function.update slot kit (seating.slot (key name).1 (alone (key name).2 request) r), coins, counts.batch _ _, rfl, ?_⟩
      refine Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm ?_
      rw [← e, ← high_update]; rfl
variable {P : K.Provider} {inner : K.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
variable (tells) in
abbrev leak : VerifiableInference.Batch K.slotFace.Mode → PMF (Option (List Bool × List ℕ) × (Option ℕ → Option (List ℕ))) := slotLeak (leakOfAll fun kit => leakWithLinks (tells kit))
/-- One simulated request or link. -/
theorem ideal_turn {company : K.Place → ClientRequest → ℕ → List ClientRequest} (now : Sessions Key) (x : Key × Option Request) (state : inner.State) (later) (log : QueryLog) (long : later.length = now.length)
    (told : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company m a r) (seating.slot m a r)) :
    let D := reads key seating company
    Coupled (AsRun.Proof.turn D (repeating (inner.perAsk.world (leak tells) count)) now.length x ((state, later), log))
      (((Kits.seatedByKit P key inner seating count).linked (kitOf key)).prove (linksOf (kitOf key) now, state, log, now.length) x (x.2.map fun _ => ()))
      fun a b => b.1 = D.proof now a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (linksOf (kitOf key) next, a.2.1.1, a.2.2, next.length) := by
  intro D γ f g same
  obtain ⟨name, _ | request⟩ := x
  · simp only [D, AsRun.Proof.turn, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, PMF.pure_map, LinkingByKey.Simulator.linked, Kits.seatedByKit,
      bind, pure, Option.elim_none, Option.bind_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const (PMF.uniformOfFintype (Fin (0 + 1))) _)
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, by simp [long], ?_⟩)
    exact Prod.ext (linksOf_link (kitOf key) now (name, none) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
  · have kept : ∀ one, (later ++ [one])[now.length]? = some one := fun one => by simp [← long]
    simp only [D, AsRun.Proof.turn, LinkingByKey.Simulator.linked, Kits.seatedByKit, Option.map_some, PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨sits, reports, tell, own⟩ := told request rfl r (Nat.lt_succ_iff.1 r.2)
    replace own : request.bits.isSome → cutTo (some (seating.slot (key name).1 (alone (key name).2 request) r)) reports = request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [cutTo, Option.elim_some, own bits e, e]
    dsimp only at tell sits
    have seat : Batch.corrupted (⟨⟨kitOf key name, some (key name).1.2⟩, _⟩ : VerifiableInference.Batch K.slotFace.Mode) = _ := marked_corrupted sits
    by_cases bits : request.bits.isSome
    all_goals simp only [reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, PMF.pure_map, tell, kept, seat,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false, Bool.false_eq_true, Prod.map]
    · rw [← own bits]
      refine congrArg _ (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨by simp [D, reads, bits]; rfl, by simp [long], ?_⟩))
      exact Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
    · refine congrArg _ (funext fun made => same _ _ ⟨by simp [D, reads, bits]; rfl, by simp [long], ?_⟩)
      exact Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
section
variable (seating) (company : K.Place → ClientRequest → ℕ → List ClientRequest) (V : (linked P key).Watcher) (Z : (linked P key).Environment)
def rebuilt (u : ServiceView K.slotFace) : (linked P key).View := let start := opening P key u.published
  replay (reads key seating company) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView K.slotFace) : Option (VerifiableInference.Batch K.slotFace.Mode) := (Z (rebuilt seating company V Z u)).map ((reads key seating company).next · u.randomSamples)
def watching (_ : Commitment) (published : K.slotFace.Published) : Adversary K.slotFace := let start := opening P key published
  adversary (reads key seating company) Z (V start) ⟨start, [], [], []⟩
variable {seating company} {R : Relation Key K.Model K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
theorem fewer (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count) (v x) (chosen : Z v = some x) : v.sessions.length < count := by
  have lt : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1
  exact lt.trans_le few
theorem ideal_eq (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company m a r) (seating.slot m a r)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler seating company V Z) (watching seating company V Z) count).map fun u => some (rebuilt seating company V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (reads key seating company) Z (repeating (inner.perAsk.world (leak tells) count))
    ((Kits.seatedByKit P key inner seating count).linked (kitOf key)) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (kitOf key) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, Kits.seatedByKit, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt seating company V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Hides.idealLoop_keeps ((Kits.seatedByKit P key inner seating count).linked (kitOf key)) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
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
theorem real_start (V : (linked P key).Watcher) (Z hash) : (CommitAndProve.Preprocessing.realExp (linked P key) w s V Z).run hash = (P.sample.run (endRule.on hash)).bind fun r =>
    let start := posted P key (fun kit => (P.releaseModel w r kit).evaluate (endRule.on hash)) fun kit => (P.releaseSafeguard w s r kit).evaluate (endRule.on hash)
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨w, s, r, P.begin w s r, fun _ => 0, 0⟩)).map some := by
  have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Kits.byKit, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
  rfl
theorem started (starts : ∀ i x, Kits.Starts (p i x) budget draw (outset i x)) (hash : Hash) {γ : Type} (f : _ → PMF γ) (g : (K.Kit → Commitment × Bytes) × (K.Kit → Commitment × Bytes) × (∀ kit, ((whole first p seating company).service w s kit).State) → PMF γ) :
    let P := whole first p seating company; let h := endRule.on hash
    (∀ c published i x st, let one kit := (published kit).2.headD CodeToy.Argument.noFiles
      f (c, published, low first budget draw outset i x (fun _ => []) st []) = g (fun kit => ((published kit).1, (one kit).weights), fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights), high first seating company i x st fun _ => 0)) →
    (((below first p budget draw outset w s).world.at hash).start).bind f = (P.sample.run h).bind fun r => g (fun kit => (P.releaseModel w r kit).evaluate h, fun kit => (P.releaseSafeguard w s r kit).evaluate h, P.begin w s r) := by
  intro P h same
  let x := first.evaluate h
  have each i : (((p i x).whole budget draw (outset i x) w s).start.run h).bind (fun y => f (y.1, y.2.1, ⟨i, fun kit => ((y.2.2.1 kit).1, ⟨x, (y.2.2.1 kit).2⟩), y.2.2.2⟩)) =
      ((p i x).sample.run h).bind fun r => g (fun kit => ((p i x).releaseModel w r kit).evaluate h, fun kit => ((p i x).releaseSafeguard w s r kit).evaluate h, high first seating company i x ((p i x).begin w s r) fun _ => 0) := by
    have both := congrArg (PMF.bind · fun y => g (y.1, y.2.1, high first seating company i x (fun kit => (y.2.2.1 kit).2) fun _ => 0)) (starts i x w s h)
    refine Eq.trans ?_ (((PMF.bind_map ..).symm.trans both).trans (PMF.bind_map ..))
    refine ProofService.bind_congr_support _ fun y m => ?_
    obtain ⟨r, -, e⟩ := (PMF.mem_support_map_iff ..).1 (starts i x w s h ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩ :)
    obtain ⟨c, published, σ⟩ := y
    obtain rfl : _ = σ := congrArg (·.2.2) e
    exact same c published i x _
  have right : (P.sample.run h) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => ((p i x).sample.run h).map fun r => ⟨x, i, r⟩ := by
    simp only [P, Kits.Provider.behind, Kits.Provider.dealing, Kits.Provider.seated, Kits.Provider.drawn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Ride.run_step]; rfl
  rw [right]
  simp only [World.at, Service.world, Service.underRule, Kits.slotService, drawnService, Service.asking, run_underRule, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun i => (congrArg (PMF.bind · _) (Kits.start_behind (first := first) (provider := p i) (outset := outset i) w s h)).trans ?_)
  rw [Ride.run_step, PMF.pure_bind]
  exact (PMF.bind_map ..).trans ((each i).trans (Eq.symm ((PMF.bind_map ..).trans rfl)))
variable (V : (linked (whole first p seating company) key).Watcher) (Z : (linked (whole first p seating company) key).Environment)
  {R : Relation Key K.Model K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked (whole first p seating company) key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
  (starts : ∀ i x, Kits.Starts (p i x) budget draw (outset i x)) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
  (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
include fair few starts within told
theorem real_eq (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked (whole first p seating company) key) w s V Z).run hash =
    (((below first p budget draw outset w s).world.experiment (scheduler seating (company w s) V Z) (watching seating (company w s) V Z) count).run hash).map fun u => some (rebuilt seating (company w s) V Z u) := by
  let P := whole first p seating company
  have loop := fun commitment published τ σ rel => loop_eq (A := linked P key) (reads key seating (company w s)) Z ((below first p budget draw outset w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (Real first p key budget draw outset seating company w s) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2])
      fun request mem r le => (told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem) r le).1)
    (rebuilt seating (company w s) V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  obtain ⟨coins, -⟩ := (P.sample.run hash).support_nonempty
  let go (coins : P.Randomness) : (K.Kit → Commitment × Bytes) × (K.Kit → Commitment × Bytes) × (∀ kit, (P.service w s kit).State) → PMF (Option (linked P key).View) := fun (one, other, st) =>
    let start := posted P key one other
    (idealLoop (linked P key) (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨w, s, coins, st, fun _ => 0, 0⟩)).map some
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ((started (company := company) (seating := seating) starts hash _ (go coins) fun c published i x st => ?_).trans ?_))
  · exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop c published _ _ ⟨i, x, _, st, [], _, coins, fresh, rfl, rfl⟩))
  refine congrArg _ (funext fun r => ?_)
  let one kit := (P.releaseModel w r kit).evaluate (endRule.on hash)
  let other kit := (P.releaseSafeguard w s r kit).evaluate (endRule.on hash)
  let published : K.wholeFace.Published := fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with weights := (one kit).2, safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }])
  let st := (p r.2.1 r.1).begin w s r.2.2
  exact congrArg (PMF.map some) ((loop default published _ _ ⟨r.2.1, r.1, _, st, [], fun _ => 0, coins, fresh, rfl, rfl⟩).symm.trans (loop default published _ _ ⟨r.2.1, r.1, _, st, [], fun _ => 0, r, fresh, rfl, rfl⟩))
/-- The distance, against a watcher within the limits of the service. -/
theorem near {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} (fits : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits m.1 m.2 (company w s m a r)) {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk (below first p budget draw outset w s) (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked (whole first p seating company) key) w s V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked (whole first p seating company) key)
        ((Kits.seatedByKit (whole first p seating company) key inner seating count).linked (kitOf key)) w s V Z) T) ≤ error := by
  let F := rebuilt seating (company w s) V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler seating (company w s) V Z, watching seating (company w s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((reads key seating (company w s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (marked_all ..)).mpr (fits name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)),
    fun _ _ => bounded _ Z (fewer Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked (whole first p seating company) key) w s V Z) (fun _ => T) =
      Prob ((below first p budget draw outset w s).world.experiment (scheduler seating (company w s) V Z) (watching seating (company w s) V Z) count) ((fun u => some (F u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few starts within told hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair few told, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.Dealing
open Proof.Dealing in
/-- **Zero knowledge with links by kit**, up to any bound on the queries. -/
theorem Kits.zeroKnowledgeDealing {K : Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
    (starts : ∀ i x, Kits.Starts (p i x) budget draw (outset i x)) {R : Relation Key K.Model K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
    (few : turns ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company w s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk ((Kits.slotService first p budget draw outset w s).underRule endRule) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let P := Kits.Provider.behind first fun x => .dealing (p · x) seating company; let kitOf name := (key name).1.1
    ZeroKnowledge R.withLinks ((Kits.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((Kits.seatedByKit P key inner seating count).linked kitOf)
      fun queries => if queries ≤ most then error else 1 := by
  intro P _ w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 starts within (fun n r a b i l => (told w s n r a b i l).2) (fun n r a b i l => (told w s n r a b i l).1) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed
