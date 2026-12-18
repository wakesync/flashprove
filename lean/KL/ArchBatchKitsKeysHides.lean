-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsKeysHides.lean: zero knowledge of batches with links by kit for the prover whose draws come from keys; and its steps give nothing new. After KL/KeyedGRunKitsKeysHides. -/
import KL.ArchBatchKitsKeysWrap
import KL.ArchBatchKitsHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing (Argument Relation ZeroKnowledge renewing byGroup Batching Simulator idealLoop LinkingByKey)
variable {K : Keyed.Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place} {plan : KeyPlan K.Turn}
namespace Proof.FromKeys
open Keyed.Proof.Hides (Coupled honestAt repeating run_ruled run_pure)
open Keyed.Proof.ByKit (Link linksOf linksOf_link linksOf_batch)
open Keyed.Proof.Dealing (low leak)
open Keyed.Proof.FromKeys (derived link_eq batch_eq part_eq)
open AsRun.Proof (blind seen derive_bind derive_seen)
open KL.Keyed.InBatches.Proof.Hides (Sessions asksOf owns_real members_eq marked_eq parts_cut)
open KL.Keyed.InBatches.Kits.Proof.Hides (reads Counts links recent keys posted opening rebuilt scheduler watching fewer)
open KL.Keyed.InBatches.Loop (loop_eq)
variable {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i x).service model safeguards kit).within (budget kit)).State)} {w : K.Model} {s : K.Safeguards} {P : K.Provider}
variable (first p key plan P) in
abbrev linked := Steps.directLinked (Steps.fromKeys first p plan) P key
variable (first p key plan budget draw outset w s P) in
def Real (now : Sessions Key) (τ : (derived first p budget draw outset plan w s).State) (σ : (linked first p key plan P).State) : Prop :=
  ∃ i x t st who coins kept N, Counts key now t who ∧ τ = (low first budget draw outset i x t st who, kept, N) ∧
    σ = (linksOf (fun name => (key name).1) now, ⟨x, i, ⟨w, s, coins, st, fun kit => (t kit).count .batch, 0⟩, kept, seen ((w, s), ·) N⟩)
section
variable (hash : Hash) (L : K.Kit → List Link) {i : Fin (n + 1)} {x : X} (st : (p i x).State) (held : List BitString × plan.derivation.Notes) (name : Key)
  {γ : Type} (g : (linked first p key plan P).Proof × (linked first p key plan P).State → PMF γ)
theorem renews : let kit := (key name).1
    ((honestAt (A := linked first p key plan P) (keys P key) hash).prove (L, ⟨x, i, st, held⟩) (name, none) ()).bind g =
    ((plan.derivation.derive (((p i x).service st.model st.safeguards kit).link (st.state kit) ((L kit).length + 1)) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, none⟩, [])) :: held.2)).run (endRule.on hash)).bind fun y =>
      let link := linkOf (K.modes kit) (K.part kit) y.1.1; g (.inl link, Function.update L kit (link :: L kit), ⟨x, i, { st with state := Function.update st.state kit y.1.2 }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans (Ride.run_bind ..))))).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans ?_)))))
  exact congrArg (fun u => g (_, @Function.update _ (fun _ => List Link) u L _ _, _)) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _)
theorem proves (batch : BatchOf Asked) : let place := key name; let kit := place.1; let service := (p i x).service st.model st.safeguards kit; let l := batch.requests.map Asked.client
    ((honestAt (A := linked first p key plan P) (keys P key) hash).prove (L, ⟨x, i, st, held⟩) (name, some batch) ()).bind g =
      ((plan.derivation.derive (service.batch (st.state kit) place.2 l) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, l)) :: held.2)).run (endRule.on hash)).bind fun y =>
        ((service.part y.1.2.2 (st.batches kit) ()).run (endRule.on hash)).bind fun z => g (.inr ((L kit).head?, sharedOf y.1.1.1, batch.marked.map (ownAt batch.requests y.1.2.1 z.1 ·.2)), L,
          ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩) := by
  refine (congrArg (PMF.bind · g) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) ((run_ruled ..).trans (Ride.run_bind ..))))))).trans ?_
  simp only [PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
  exact congrArg _ (funext fun y => (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => PMF.pure_bind ..))))
end
theorem real_turn (still : ∀ i x kit, ((p i x).service w s kit).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (τ σ) (rel : Real first p key plan budget draw outset w s P now τ σ)
    (allowed : let kit := (key x.1).1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches) : let D := reads key
    Coupled (Loop.turn D ((derived first p budget draw outset plan w s).world.at hash) now.length x τ) ((honestAt (A := linked first p key plan P) (keys P key) hash).prove σ x ())
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ Real first p key plan budget draw outset w s P (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  intro D γ f g same
  obtain ⟨i, y, t, st, who, coins, kept, N, counts, rfl, rfl⟩ := rel
  obtain ⟨name, _ | batch⟩ := x
  · let kit := (key name).1
    have step := link_eq (first := first) (draw := draw) (outset := outset) t st kit who [] ((counts.2 kit).2.1.1.trans_lt allowed)
    have number : (linksOf (fun name => (key name).1) now kit).length = (t kit).count .link := (counts.2 kit).2.1.2
    dsimp only [kit] at step number
    refine Eq.trans ?_ (renews ..).symm
    simp only [D, Loop.turn, Loop.parts, reads, Option.elim_none, World.at, Service.world, Service.underRule, Service.derived, run_underRule, List.map_nil, step, number, derive_bind, Derivation.derive,
      bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    refine derive_seen _ _ kept (.call (.inl (⟨kit, none⟩, [])) :: N) (.inl rfl) _ _ _ ?_
    rintro a _ ⟨rfl, -⟩
    refine same _ _ ⟨⟨rfl, rfl⟩, i, y, _, _, _, coins, a.2.1, a.2.2, counts.link _, rfl, ?_⟩
    refine Prod.ext ((congrArg (@Function.update _ (fun _ => List Link) · _ _ _) (Subsingleton.elim _ fun _ _ => Classical.propDecidable _)).trans (linksOf_link (fun name => (key name).1) now (name, none) _).symm) ?_
    have e : (fun j => (t j).count .batch) = fun j => (Function.update t kit (t kit ++ [.link]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    rw [← e]; rfl
  · let kit := (key name).1; let W := (derived first p budget draw outset plan w s).world.at hash; let l := batch.requests.map Asked.client
    have e : Function.update (fun j => (t j).count .batch) kit ((t kit).count .batch + 1) = fun j => (Function.update t kit (t kit ++ [.batch]) j).count .batch := funext fun j => by by_cases u : j = kit <;> simp [u]
    have step : W.batch (low first budget draw outset i y t st who, kept, N) ⟨⟨kit, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩ =
        (((blind (ℕ × Option ℕ) ((w, s), ·) plan.derivation).derive (((p i y).service w s kit).batch (st kit) (key name).2 l) kept (.call (.inl (⟨kit, some (key name).2⟩, l)) :: N)).run (endRule.on hash)).map fun a =>
        ((⟨kit, some (key name).2⟩, some (.inl a.1.1), batch.marked.map fun m => (m.1.client, some (a.1.2.1 m.2))), low first budget draw outset i y (Function.update t kit (t kit ++ [.batch])) (Function.update st kit a.1.2.2) (who ++ [kit]), a.2) := by
      simp only [W, World.at, Service.world, Service.underRule, Service.derived, run_underRule, members_eq, marked_eq, batch_eq t st kit who _ _ ((counts.2 kit).2.2.trans_lt allowed), derive_bind, Derivation.derive,
        bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
      simp only [List.map_map (l := batch.marked), Function.comp_def]; rfl
    refine Eq.trans (b := (W.batch _ ⟨⟨kit, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) (Eq.trans ?_ (proves ..).symm)
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans (derive_seen _ _ kept (.call (.inl _) :: N) (.inl rfl) _ _ _ ?_))
    rintro a _ ⟨rfl, -⟩
    obtain ⟨all, one⟩ := still i y kit a.1.2.2 ((t kit).count .batch) ()
    let τ := low first budget draw outset i y (Function.update t kit (t kit ++ [.batch])) (Function.update st kit a.1.2.2) (who ++ [kit])
    obtain ⟨_, cuts, N', rfl, notes⟩ := parts_cut (W := W) (Rel := fun u => ∃ N', u = (τ, a.2.1, N') ∧ seen ((w, s), ·) N' = seen ((w, s), ·) a.2.2) (number := now.length) (all := all) (by
      rintro _ ask ⟨N', rfl, notes⟩
      refine ⟨(τ, a.2.1, .call (.inr (now.length, ask)) :: N'), ?_, _, rfl, notes⟩
      have part := part_eq (first := first) (draw := draw) (outset := outset) (i := i) (x := y) (w := w) (s := s) (Function.update t kit (t kit ++ [.batch])) (Function.update st kit a.1.2.2) kit (who ++ [kit]) now.length ((t kit).count .batch) ask all
        (by simp [← counts.1]) (by simp [← counts.1, (counts.2 kit).1, batchAt]) (by rw [Function.update_self]; exact one)
      simp only [W, τ, World.at, Service.world, Service.underRule, Service.derived, run_underRule, part, Derivation.derive, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, bind, pure]) (asksOf batch.marked) (τ, a.2) ⟨a.2.2, rfl, rfl⟩
    simp only [Function.comp_def]
    refine (congrArg (PMF.bind · _) cuts).trans ((PMF.pure_bind ..).trans ?_)
    refine Eq.trans ?_ (Eq.symm ((congrArg (fun a => PMF.bind (RandomizedOracleAlgorithm.run _ a) _) one).trans (PMF.pure_bind ..)))
    refine same _ _ ⟨⟨List.length_map _, congrArg (fun l => Sum.inr (_, _, l)) (owns_real ..).symm⟩, i, y, _, _, _, coins, a.2.1, N', counts.batch _ _, rfl, ?_⟩
    refine Prod.ext (linksOf_batch (fun name => (key name).1) now (name, some batch) _).symm ?_
    rw [← e]; erw [notes]; rfl
theorem any_start (T : Steps K) (V Z hash) : let A := T.directLinked P key
    (CommitAndProve.Preprocessing.realExp A w s V Z).run hash = ((T.commitModel w).run hash).bind fun a => ((T.commitSafeguards a.2.2 s).run hash).bind fun b => let start := (keys P key, (a.1, a.2.1), b.1, b.2.1)
      (idealLoop A (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], b.2.2)).map some := by
  simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, LinkingByKey.argument, Batching.argument, Steps.direct, Keyed.Kits.Steps.argument, Keyed.Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
    PMF.bind_bind, Keyed.Proof.Hides.realLoop_run, Option.map_some]
  rfl
variable (V : (linked first p key plan P).Watcher) (Z : (linked first p key plan P).Environment)
theorem real_start (hash) : let h := endRule.on hash; let x := first.evaluate h; let A := linked first p key plan P
    (CommitAndProve.Preprocessing.realExp A w s V Z).run hash = ((plan.derivation.derive (Keyed.Kits.Provider.drawn (p · x)).sample [] []).run h).bind fun y => let Q := p y.1.1 x
    let start := posted P key (fun kit => (Q.releaseModel w y.1.2 kit).evaluate h) fun kit => (Q.releaseSafeguard w s y.1.2 kit).evaluate h
    (idealLoop A (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨x, y.1.1, ⟨w, s, y.1.2, Q.begin w s y.1.2, fun _ => 0, 0⟩, y.2⟩)).map some := by
  have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (Keyed.Proof.Turns.each_done _))
  intro h x A
  let T := Steps.fromKeys first p plan
  have one : (T.commitModel w).run hash = ((plan.derivation.derive (Keyed.Kits.Provider.drawn (p · x)).sample [] []).run h).map fun y =>
      let made kit := cut (headLength (K.modes kit).model) (((p y.1.1 x).releaseModel w y.1.2 kit).evaluate h); ((made · |>.1), (made · |>.2), w, ⟨x, y⟩) := by
    refine (run_ruled ..).trans ?_
    erw [Ride.run_bind, Ride.run_step, PMF.pure_bind, Ride.run_bind]
    exact congrArg _ (funext fun y => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (made _)).trans (PMF.pure_bind ..)))
  have two i r held : (T.commitSafeguards (w, ⟨x, ⟨i, r⟩, held⟩) s).run hash = let made kit := cut (headLength (K.part kit)) (((p i x).releaseSafeguard w s r kit).evaluate h)
      .pure ((made · |>.1), (made · |>.2), ⟨x, i, ⟨w, s, r, (p i x).begin w s r, fun _ => 0, 0⟩, held⟩) :=
    (run_ruled ..).trans ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (made _)).trans (PMF.pure_bind ..)))
  refine (any_start T V Z hash).trans ((congrArg (PMF.bind · _) one).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_))))
  simp only [Function.comp_def]
  exact (congrArg (PMF.bind · _) (two y.1.1 y.1.2 y.2)).trans ((PMF.pure_bind ..).trans rfl)
theorem real_eq {count turns : ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {most N : K.Kit → ℕ}
    (fair : CommitAndProve.Preprocessing.Fair R.withLinks (Proof.Hides.linked P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (begun : ∀ i x, Keyed.Kits.Begun (p i x) budget draw (outset i x)) (still : ∀ i x kit, ((p i x).service w s kit).Still) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (hash : Hash) :
    (CommitAndProve.Preprocessing.realExp (linked first p key plan P) w s V Z).run hash =
    (((derived first p budget draw outset plan w s).world.experiment (scheduler (P := P) (key := key) V Z) (watching (P := P) (key := key) V Z) count).run hash).map fun u => some (rebuilt (P := P) (key := key) V Z u) := by
  have loop := fun commitment published τ σ rel => loop_eq (A := linked first p key plan P) (reads key) Z ((derived first p budget draw outset plan w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (Real first p key plan budget draw outset w s P) (fewer (P := P) (key := key) Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => real_turn still hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2]))
    (rebuilt (P := P) (key := key) V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  let h := endRule.on hash; let x := first.evaluate h
  choose g start heads using fun i => begun i x w s h
  have whole : fixed h (Keyed.Kits.slotService first p budget draw outset w s).start = (Keyed.Kits.Provider.drawn (p · x)).sample.bind fun y =>
      .done ((g y.1 y.2).1, (g y.1 y.2).2, low first budget draw outset y.1 x (fun _ => []) ((p y.1 x).begin w s y.2) []) := by
    refine congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => ?_)
    refine (fixed_bind ..).trans ((congrArg (fun z => (fixed h z).bind _) Keyed.Kits.start_lift).trans ?_)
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
end Proof.FromKeys
open KL.Keyed.InBatches.Kits.Proof.FromKeys in
/-- **Zero knowledge with links by kit**, up to any bound on the queries. -/
theorem hidesFromKeys {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (P : K.Provider)
    (begun : ∀ i x, Keyed.Kits.Begun (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns count most parts each : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count * each ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Told (tells w s (key name).1) (key name).2 batch)
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let T := Steps.fromKeys first p plan; let kit name := (key name).1
    ZeroKnowledge R.withLinks (T.directLinked P key) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((T.under (directSimulator P key inner count)).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro T kit w s t V Z fair bound
  have ideal : CommitAndProve.Preprocessing.idealExp R.withLinks (T.directLinked P key) ((T.under (directSimulator P key inner count)).linked kit) w s V Z =
      CommitAndProve.Preprocessing.idealExp R.withLinks (Proof.Hides.linked P key) ((directSimulator P key inner count).linked kit) w s V Z := by
    simp only [CommitAndProve.Preprocessing.idealExp, CommitAndProve.Preprocessing.Wraps.ideal_loop]
    exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, σ) => congrArg (PMF.map some) (congrArg (fun g => CommitAndProve.Preprocessing.Wrap.loop ⟨_, _, g⟩ Z _ _ σ) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
  rw [ideal]
  refine ⟨?_, Proof.Hides.consistent (P := P) (key := key) V Z⟩
  by_cases le : t ≤ most
  · exact (Proof.Hides.near (P := P) (key := key) V Z fair few.1 (real_eq V Z fair few.1 begun (still w s) within) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
open Keyed.Proof.Serving (mem_bind mem_pure run_ruled) in open AsRun.Proof (derive_support) in open KL.Keyed.InBatches.Kits.Proof.Hides (high high_update) in
/-- Hashed draws give no step that fresh draws can't give. -/
def withinDrawn : (Steps.fromKeys first p plan).Within (.behind first fun x => .drawn (p · x)) where
  Begun a b := b = (a.1, ⟨a.2.1, a.2.2.1⟩)
  Rel a b := b = ⟨a.2.2.1.model, a.2.2.1.safeguards, ⟨a.1, a.2.1, a.2.2.1.randomness⟩, high first a.2.1 a.1 a.2.2.1.state, a.2.2.1.batches, a.2.2.1.links⟩
  model f w a m₀ := by
    obtain ⟨x, m₁, m₂⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :); obtain ⟨y, m₃, m₄⟩ := mem_bind.1 m₂; obtain ⟨made, m₅, e⟩ := mem_bind.1 m₄
    clear m₀ m₂ m₄; obtain rfl := mem_pure.1 e
    exact ⟨(w, ⟨x, y.1⟩), (run_ruled f _).symm ▸ mem_bind.2 ⟨⟨x, y.1⟩, mem_bind.2 ⟨x, m₁, mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₃, mem_pure.2 rfl⟩⟩, mem_bind.2 ⟨made, m₅, mem_pure.2 rfl⟩⟩, rfl⟩
  safeguards := by
    rintro f ⟨w, x, ⟨i, r⟩, held⟩ _ s rfl a m₀
    obtain ⟨made, m₁, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
    clear m₀; obtain rfl := mem_pure.1 e
    exact ⟨_, (run_ruled f _).symm ▸ mem_bind.2 ⟨made, m₁, mem_pure.2 rfl⟩, rfl⟩
  batch := by
    rintro f ⟨kit, mode⟩ ⟨x, i, st, held⟩ _ l rfl a m₀
    obtain ⟨y, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :); obtain ⟨z, m₄, e⟩ := mem_bind.1 m₃
    clear m₀ m₃; obtain rfl := mem_pure.1 e
    refine ⟨_, (run_ruled f _).symm ▸ ?_, rfl⟩
    dsimp only; rw [← high_update]
    exact mem_bind.2 ⟨(y.1.1, y.1.2.1, ⟨x, i, y.1.2.2⟩), mem_bind.2 ⟨(y.1.1, y.1.2.1, ⟨i, y.1.2.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₂, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩,
      mem_bind.2 ⟨(z.1, ⟨x, i, z.2⟩), mem_bind.2 ⟨(z.1, ⟨i, z.2⟩), mem_bind.2 ⟨z, m₄, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩⟩
  renew := by
    rintro f kit number ⟨x, i, st, held⟩ _ rfl a m₀
    obtain ⟨y, m₁, e⟩ := mem_bind.1 ((run_ruled f _) ▸ m₀ :)
    clear m₀; obtain rfl := mem_pure.1 e
    refine ⟨_, (run_ruled f _).symm ▸ ?_, rfl⟩
    dsimp only; rw [← high_update]
    exact mem_bind.2 ⟨(y.1.1, ⟨x, i, y.1.2⟩), mem_bind.2 ⟨(y.1.1, ⟨i, y.1.2⟩), mem_bind.2 ⟨y.1, derive_support _ _ _ _ _ _ m₁, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩, mem_pure.2 rfl⟩
end KL.Keyed.InBatches.Kits
