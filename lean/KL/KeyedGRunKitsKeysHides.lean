-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysHides.lean: zero knowledge with links by kit for the prover whose draws come from keys, from that of the kits' service with derived draws; and its steps give nothing new. After KL/KeyedGRunKitsHides and KL/KeyedGRunHides. -/
import KL.KeyedGRunKitsKeysFixed
import KL.KeyedGRunKitsKeysWrap
import KL.KeyedGRunKitsHides
import KL.KeyedGRunServes
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup)
namespace Proof.FromKeys
open CommitAndProve.Preprocessing (Simulator idealLoop LinkingByKey)
open Hides (Coupled served honestAt repeating run_ruled run_pure)
open ByKit (Link Sessions kitOf keys linksOf linksOf_link linksOf_batch links recent posted opening)
open AsRun.Proof (bounded loop_eq Told marked_all marked_shown blind seen derive_bind derive_seen)
open Dealing (reads Counts low low_update rebuilt scheduler watching leak)
open Turns (each_done)
variable {K : Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i x).service model safeguards kit).within (budget kit)).State)}
  {plan : KeyPlan K.Turn} {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {w : K.Model} {s : K.Safeguards} {P : K.Provider}
variable (first p budget draw outset plan w s) in
abbrev derived : Service K.slotFace := ((Kits.slotService first p budget draw outset w s).derived (blind _ ((w, s), ·) plan.derivation)).underRule endRule
variable (first p plan seating company P key) in
abbrev linked := ((Kits.Steps.fromKeys first p plan seating company).byKit P key).argument (kitOf key)
variable (first p key budget draw outset plan seating company w s P) in
def Real (now : Sessions Key) (τ : (derived first p budget draw outset plan w s).State) (σ : (linked first p key plan seating company P).State) : Prop :=
  ∃ i x t st who coins kept N, Counts key now t who ∧ τ = (low first budget draw outset i x t st who, kept, N) ∧
    σ = (linksOf (kitOf key) now, ⟨x, i, ⟨w, s, coins, st, fun kit => (t kit).count .batch, 0⟩, kept, seen ((w, s), ·) N⟩)
section
variable {i : Fin (n + 1)} {x : X} (t : K.Kit → List Served) (st : ∀ kit, ((p i x).service w s kit).State) (kit : K.Kit) (who : List K.Kit)
theorem link_eq (l) (allowed : (budget kit).Allows (t kit) (none : Option (K.Mode kit))) : (Kits.slotService first p budget draw outset w s).batch (low first budget draw outset i x t st who) ⟨kit, none⟩ l =
    (((p i x).service w s kit).link (st kit) ((t kit).count .link + 1)).bind fun made => .done (some (.inr made.1), fun _ => none, low first budget draw outset i x (Function.update t kit (t kit ++ [.link])) (Function.update st kit made.2) (who ++ [kit])) := by
  simp only [low, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind, bind, pure, if_pos allowed, Ride.assoc, RandomizedOracleAlgorithm.bind]
  exact congrArg _ (funext fun made => congrArg RandomizedOracleAlgorithm.done (Prod.ext rfl (Prod.ext rfl (congrArg (Sigma.mk i) (Prod.ext (low_update (first := first) (budget := budget) t st kit ..) rfl)))))
theorem batch_eq (mode l) (allowed : (budget kit).Allows (t kit) (some mode)) : (Kits.slotService first p budget draw outset w s).batch (low first budget draw outset i x t st who) ⟨kit, some mode⟩ l =
    (((p i x).service w s kit).batch (st kit) mode l).bind fun made => .done (some (.inl made.1), fun j => some (made.2.1 j), low first budget draw outset i x (Function.update t kit (t kit ++ [.batch])) (Function.update st kit made.2.2) (who ++ [kit])) := by
  simp only [low, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind, bind, pure, if_pos allowed, Ride.assoc, RandomizedOracleAlgorithm.bind]
  exact congrArg _ (funext fun made => congrArg RandomizedOracleAlgorithm.done (Prod.ext rfl (Prod.ext rfl (congrArg (Sigma.mk i) (Prod.ext (low_update (first := first) (budget := budget) t st kit ..) rfl)))))
theorem part_eq (number b ask q) (place : who[number]? = some kit) (at' : batchAt (t kit) ((who.take number).count kit) = some b) (still : ((p i x).service w s kit).part (st kit) b () = .done (q, st kit)) :
    (Kits.slotService first p budget draw outset w s).part (low first budget draw outset i x t st who) number ask = .done (q.map (slotPart ask), low first budget draw outset i x t st who) := by
  simp only [low, Kits.slotService, drawnService, Service.asking, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind, bind, pure, place, at', still, Option.elim_some, RandomizedOracleAlgorithm.bind, Function.update_eq_self]
end
section
variable (hash : Hash) (L : K.Kit → List Link) {i : Fin (n + 1)} {x : X} (st : (p i x).State) (held : List BitString × plan.derivation.Notes) (name : Key)
  {γ : Type} (g : (linked first p key plan seating company P).Proof × (linked first p key plan seating company P).State → PMF γ)
theorem renews : let kit := kitOf key name
    ((honestAt (A := linked first p key plan seating company P) (keys P key) hash).prove (L, ⟨x, i, st, held⟩) (name, none) ()).bind g =
    ((plan.derivation.derive (((p i x).service st.model st.safeguards kit).link (st.state kit) ((L kit).length + 1)) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, none⟩, [])) :: held.2)).run (endRule.on hash)).bind fun y =>
      let link := linkOf (K.modes kit) (K.part kit) y.1.1; g (.inl link, Function.update L kit (link :: L kit), ⟨x, i, { st with state := Function.update st.state kit y.1.2 }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans (Ride.run_bind ..))))).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans ?_)))))
  exact congrArg (fun u => g (_, @Function.update _ (fun _ => List Link) u L _ _, _)) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _)
theorem proves (request : Request) : let place := (key name).1; let kit := place.1; let service := (p i x).service st.model st.safeguards kit; let a := alone (key name).2 request
    ((honestAt (A := linked first p key plan seating company P) (keys P key) hash).prove (L, ⟨x, i, st, held⟩) (name, some request) ()).bind g =
    (PMF.uniformOfFintype (Fin (seating.bound place a + 1))).bind fun r => let slot := seating.slot place a r; let batch := company st.model st.safeguards place a r
      ((plan.derivation.derive (service.batch (st.state kit) place.2 batch) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, batch)) :: held.2)).run (endRule.on hash)).bind fun y =>
        ((if request.bits.isSome then service.part y.1.2.2 (st.batches kit) () else .done (none, y.1.2.2)).run (endRule.on hash)).bind fun z =>
          g (.inr ((L kit).head?, proofOf y.1.1.1 (y.1.2.1 slot).2 (z.1.map (slotPart (some slot)))), L, ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) (run_ruled ..)))).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun r => ?_))))
  refine (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => ?_)))
  exact (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.pure_bind ..).trans (PMF.pure_bind ..))))
end
/-- One honest request or link. -/
theorem real_turn (still : ∀ i x kit, ((p i x).service w s kit).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option Request) (τ σ) (rel : Real first p key budget draw outset plan seating company w s P now τ σ)
    (allowed : let kit := kitOf key x.1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches)
    (seats : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, (company w s m a r)[seating.slot m a r]? = some a) :
    let D := reads key seating (company w s)
    Coupled (AsRun.Proof.turn D ((derived first p budget draw outset plan w s).world.at hash) now.length x τ) ((honestAt (A := linked first p key plan seating company P) (keys P key) hash).prove σ x ())
      fun a b => b.1 = D.proof now a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ Real first p key budget draw outset plan seating company w s P (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨i, y, t, st, who, coins, kept, N, counts, rfl, rfl⟩ := rel
  obtain ⟨name, _ | request⟩ := x
  · let kit := kitOf key name
    have step := link_eq (first := first) (draw := draw) (outset := outset) t st kit who [] ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (kitOf key) now kit).length = (t kit).count .link := (counts.2 kit).2.1.2
    dsimp only [kit] at step number
    refine Eq.trans ?_ (renews ..).symm
    simp only [D, AsRun.Proof.turn, reads, Option.elim_none, Option.bind_none,
      World.at, Service.world, Service.underRule, Service.derived, run_underRule, List.map_nil, step, number, derive_bind, Derivation.derive,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const (PMF.uniformOfFintype (Fin (0 + 1))) _)
    refine derive_seen _ _ kept (.call (.inl (⟨kit, none⟩, [])) :: N) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    refine same _ _ ⟨rfl, i, y, _, _, _, coins, a.2.1, a.2.2, counts.link _, rfl, ?_⟩
    refine Prod.ext ((congrArg (@Function.update _ (fun _ => List Link) · _ _ _) (Subsingleton.elim _ fun _ _ => Classical.propDecidable _)).trans (linksOf_link (kitOf key) now (name, none) _).symm) ?_
    have e : (fun j => (t j).count .batch) = fun j => (Function.update t kit (t kit ++ [.link]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    rw [← e]; rfl
  · let kit := kitOf key name
    have within : (budget kit).Allows (t kit) (some (key name).1.2) := (counts.2 kit).2.2.trans_lt allowed
    have step l := batch_eq (first := first) (draw := draw) (outset := outset) t st kit who _ l within
    have shown (r : Fin _) := marked_shown (seats request rfl r (Nat.lt_succ_iff.1 r.2))
    have ask st' a q := part_eq (first := first) (draw := draw) (outset := outset) (i := i) (x := y) (w := w) (s := s) (Function.update t kit (t kit ++ [.batch])) st' kit (who ++ [kit]) now.length ((t kit).count .batch) a q (by simp [← counts.1])
      (by simp [← counts.1, (counts.2 kit).1, batchAt])
    have e : Function.update (fun j => (t j).count .batch) kit ((t kit).count .batch + 1) = fun j => (Function.update t kit (t kit ++ [.batch]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    dsimp only [kit] at step
    refine Eq.trans ?_ (proves ..).symm
    by_cases bits : request.bits.isSome
    all_goals simp only [D, AsRun.Proof.turn, reads, Option.elim_some, Option.bind_some,
      World.at, Service.world, Service.underRule, Service.derived, run_underRule, marked_all, shown, step, derive_bind, Derivation.derive, PMF.bind_map,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, bits, if_true, if_false, Bool.false_eq_true]
    all_goals refine congrArg _ (funext fun r => derive_seen _ _ kept (.call (.inl _) :: N) (.inl rfl) _ _ _ ?_); rintro a _ ⟨rfl, -⟩
    · obtain ⟨q, u⟩ := still i y kit a.1.2.2 ((t kit).count .batch) ()
      erw [ask (Function.update st kit a.1.2.2) _ q (by rw [Function.update_self]; exact u), u]
      simp only [Derivation.derive, RandomizedOracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      refine same _ _ ⟨by simp [D, reads, bits]; rfl, i, y, _, _, _, coins, a.2.1, .call (.inr (now.length, some _)) :: a.2.2, counts.batch _ _, rfl, ?_⟩
      refine Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm ?_
      rw [← e]; rfl
    · refine same _ _ ⟨by simp [D, reads, bits]; rfl, i, y, _, _, _, coins, a.2.1, a.2.2, counts.batch _ _, rfl, ?_⟩
      refine Prod.ext (linksOf_batch (kitOf key) now (name, some request) _).symm ?_
      rw [← e]; rfl
variable {inner : K.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
variable (V : (linked first p key plan seating company P).Watcher) (Z : (linked first p key plan seating company P).Environment)
theorem real_start (hash) : let h := endRule.on hash; let x := first.evaluate h; let A := linked first p key plan seating company P
    (CommitAndProve.Preprocessing.realExp A w s V Z).run hash = ((plan.derivation.derive (Kits.Provider.drawn (p · x)).sample [] []).run h).bind fun y => let Q := p y.1.1 x
    let start := posted P key (fun kit => (Q.releaseModel w y.1.2 kit).evaluate h) fun kit => (Q.releaseSafeguard w s y.1.2 kit).evaluate h
    (idealLoop A (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨x, y.1.1, ⟨w, s, y.1.2, Q.begin w s y.1.2, fun _ => 0, 0⟩, y.2⟩)).map some := by
  have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Kits.Steps.byKit, Kits.Steps.argument, Kits.Steps.fromKeys, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run, made, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
  rfl
variable {R : Relation Key K.Model K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (ByKit.linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
  (begun : ∀ i x, Kits.Begun (p i x) budget draw (outset i x)) (still : ∀ i x kit, ((p i x).service w s kit).Still) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
  (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
include fair few begun still within told
theorem real_eq (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked first p key plan seating company P) w s V Z).run hash =
    (((derived first p budget draw outset plan w s).world.experiment (scheduler (P := P) (key := key) seating (company w s) V Z) (watching (P := P) (key := key) seating (company w s) V Z) count).run hash).map fun u => some (rebuilt (P := P) (key := key) seating (company w s) V Z u) := by
  have loop := fun commitment published τ σ rel => loop_eq (A := linked first p key plan seating company P) (reads key seating (company w s)) Z ((derived first p budget draw outset plan w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (Real first p key budget draw outset plan seating company w s P) (Dealing.fewer (P := P) (key := key) Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn still hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2])
      fun request mem r le => (told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem) r le).1)
    (rebuilt (P := P) (key := key) seating (company w s) V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  let h := endRule.on hash; let x := first.evaluate h
  choose g start heads using fun i => begun i x w s h
  have whole : fixed h (Kits.slotService first p budget draw outset w s).start = (Kits.Provider.drawn (p · x)).sample.bind fun y =>
      .done ((g y.1 y.2).1, (g y.1 y.2).2, low first budget draw outset y.1 x (fun _ => []) ((p y.1 x).begin w s y.2) []) := by
    refine congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => ?_)
    refine (fixed_bind ..).trans ((congrArg (fun z => (fixed h z).bind _) Kits.start_lift).trans ?_)
    simp only [fixed_bind, fixed_step, fixed, RandomizedOracleAlgorithm.bind, Ride.assoc]
    erw [start i]; exact (Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans rfl))
  have k := derive_fixed (B := ℕ × Option ℕ) (t := ((w, s), ·)) (D := plan.derivation) h _ _ _ [] [] rfl whole
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ?_)
  simp only [World.at, Service.world, Service.underRule, Service.derived, run_underRule, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine k _ _ _ ?_
  rintro ⟨_, kept, notes⟩ ⟨⟨i, r⟩, held⟩ ⟨rfl, e⟩
  obtain rfl : held = (kept, seen ((w, s), ·) notes) := e
  dsimp only
  rw [funext fun kit => (heads i r kit).1, funext fun kit => (heads i r kit).2]
  exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop _ _ _ _ ⟨i, x, _, _, [], r, kept, notes, fresh, rfl, rfl⟩))
/-- The distance, against a watcher within the limits of the service. -/
theorem near {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} (fits : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits m.1 m.2 (company w s m a r)) {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk (derived first p budget draw outset plan w s) (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked first p key plan seating company P) w s V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (ByKit.linked P key) ((Kits.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z) T) ≤ error := by
  let F := rebuilt (P := P) (key := key) seating (company w s) V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler (P := P) (key := key) seating (company w s) V Z, watching (P := P) (key := key) seating (company w s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((reads key seating (company w s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (marked_all ..)).mpr (fits name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)),
    fun _ _ => bounded _ Z (Dealing.fewer (P := P) (key := key) Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked first p key plan seating company P) w s V Z) (fun _ => T) =
      Prob ((derived first p budget draw outset plan w s).world.experiment (scheduler (P := P) (key := key) seating (company w s) V Z) (watching (P := P) (key := key) seating (company w s) V Z) count) ((fun u => some (F u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few begun still within told hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real]; erw [Dealing.ideal_eq (P := P) (key := key) V Z fair few told, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.FromKeys
namespace Kits
variable {K : Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place × ℕ} {plan : KeyPlan K.Turn}
  {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
open Proof.FromKeys in
/-- **Zero knowledge with links by kit**, up to any bound on the queries. -/
theorem zeroKnowledgeFromKeys {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (P : K.Provider)
    (begun : ∀ i x, Begun (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company w s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let T := Steps.fromKeys first p plan seating company; let kitOf name := (key name).1.1
    ZeroKnowledge R.withLinks ((T.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((T.under (seatedByKit P key inner seating count)).linked kitOf)
      fun queries => if queries ≤ most then error else 1 := by
  intro T kitOf w s t V Z fair bound
  have ideal : CommitAndProve.Preprocessing.idealExp R.withLinks ((T.byKit P key).argument kitOf) ((T.under (seatedByKit P key inner seating count)).linked kitOf) w s V Z =
      CommitAndProve.Preprocessing.idealExp R.withLinks (Keyed.Proof.ByKit.linked P key) ((seatedByKit P key inner seating count).linked kitOf) w s V Z := by
    simp only [CommitAndProve.Preprocessing.idealExp, CommitAndProve.Preprocessing.Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  refine ⟨?_, Keyed.Proof.Dealing.consistent (P := P) (key := key) V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 begun (still w s) within (fun n r a b i l => (told w s n r a b i l).2) (fun n r a b i l => (told w s n r a b i l).1) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
open Keyed.Proof.Serving (mem_bind mem_pure run_ruled) in open AsRun.Proof (derive_support mem_sample) in open Keyed.Proof.Dealing (high high_update) in
/-- Hashed draws give no step that fresh draws can't give. -/
def withinDealing : (Steps.fromKeys first p plan seating company).Within (.behind first fun x => .dealing (p · x) seating company) key where
  Begun a b := b = (a.1, ⟨a.2.1, a.2.2.1⟩)
  Rel a b := ∃ slot, b = ⟨a.2.2.1.model, a.2.2.1.safeguards, ⟨a.1, a.2.1, a.2.2.1.randomness⟩, high first seating company a.2.1 a.1 a.2.2.1.state slot, a.2.2.1.batches, a.2.2.1.links⟩
  model f w a m₀ := by
    obtain ⟨x, m₁, m₂⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :); obtain ⟨y, m₃, m₄⟩ := mem_bind.1 m₂; obtain ⟨made, m₅, e⟩ := mem_bind.1 m₄
    clear m₀ m₂ m₄; obtain rfl := mem_pure.1 e
    exact ⟨(w, ⟨x, y.1⟩), (run_ruled f _).symm ▸ mem_bind.2 ⟨⟨x, y.1⟩, mem_bind.2 ⟨x, m₁, mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₃, mem_pure.2 rfl⟩⟩, mem_bind.2 ⟨made, m₅, mem_pure.2 rfl⟩⟩, rfl, rfl⟩
  safeguards := by
    rintro f ⟨w, x, ⟨i, r⟩, held⟩ _ s rfl a m₀
    obtain ⟨made, m₁, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
    clear m₀; obtain rfl := mem_pure.1 e
    exact ⟨_, (run_ruled f _).symm ▸ mem_bind.2 ⟨made, m₁, mem_pure.2 rfl⟩, ⟨fun _ => 0, rfl⟩, rfl⟩
  prove := by
    rintro f ⟨⟨kit, mode⟩, c⟩ ⟨x, i, st, held⟩ _ request ⟨slot, rfl⟩ a m₀
    obtain ⟨r, m₁⟩ := mem_sample ((run_ruled f _) ▸ m₀ :); obtain ⟨y, m₂, m₃⟩ := mem_bind.1 m₁; obtain ⟨z, m₄, e⟩ := mem_bind.1 m₃
    clear m₀ m₁ m₃; obtain rfl := mem_pure.1 e
    let at' := seating.slot ⟨kit, mode⟩ (alone c request) r
    refine ⟨_, (run_ruled f _).symm ▸ mem_bind.2 ⟨(y.1.1, fun _ => y.1.2.1 at', ⟨x, ⟨i, y.1.2.2⟩, at'⟩), mem_bind.2 ⟨(y.1.1, fun _ => y.1.2.1 at', ⟨i, y.1.2.2⟩, at'), (PMF.mem_support_bind_iff ..).2 ⟨r, PMF.mem_support_uniformOfFintype _,
      mem_bind.2 ⟨(y.1.1, y.1.2.1, ⟨i, y.1.2.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₂, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩⟩, mem_pure.2 rfl⟩, ?_⟩, Function.update slot kit at', rfl⟩
    dsimp only; rw [← high_update]
    revert m₄; split <;> intro m₄
    · exact mem_bind.2 ⟨(z.1.map (slotPart (some at')), ⟨x, ⟨i, z.2⟩, at'⟩), mem_bind.2 ⟨(_, ⟨i, z.2⟩, at'), mem_bind.2 ⟨(z.1, ⟨i, z.2⟩), mem_bind.2 ⟨z, m₄, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩
    · obtain rfl := mem_pure.1 m₄; exact mem_bind.2 ⟨_, mem_pure.2 rfl, mem_pure.2 rfl⟩
  renew := by
    rintro f kit number ⟨x, i, st, held⟩ _ ⟨slot, rfl⟩ a m₀
    obtain ⟨y, m₁, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
    clear m₀; obtain rfl := mem_pure.1 e
    refine ⟨_, (run_ruled f _).symm ▸ ?_, Function.update slot kit (slot kit), rfl⟩
    dsimp only; rw [← high_update]
    exact mem_bind.2 ⟨(y.1.1, ⟨x, ⟨i, y.1.2⟩, slot kit⟩), mem_bind.2 ⟨(y.1.1, ⟨i, y.1.2⟩, slot kit), mem_bind.2 ⟨(y.1.1, ⟨i, y.1.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₁, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩
end Kits
end KL.Keyed
