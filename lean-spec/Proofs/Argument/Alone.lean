-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.Refusals
import Proofs.Compiler.Requests
import Proofs.Earlier.FinalStatements
import Proofs.Steps.CompleteRuns
import Proofs.Steps.hidesFirst

/-! One request in a batch of its own: it passes, and it hides as the service that opens the first slot. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Argument
open Statements Proofs.Prover Proofs.Serves Proofs.Steps Proofs.Wrapper
variable {P : HolographicProtocol} {H : HonestProvers P} {s : P.Secrets}

abbrev Made (P : HolographicProtocol) := Steps.Made P
abbrev Own : Type := (IndexKey × ProofStrings) × Bytes
abbrev textOf (r : ProofRequest) : List Token × List Token := (r.score :: r.prompt, r.output)

theorem run_alone (h : Hash) (ρ : H.Tape × Salts) (p r) :
    let releases := (H.commitOutputs s ρ.1 none ρ.2 ρ.2).evaluate (ruledHash h)
    (H.proveAlone s ρ p r).run h = (salted (H.sampleBatchTape p) 40 h).map fun τ =>
      let index := P.indexer.evaluate (ruledHash h) p
      let made := (P.proveBatch p index releases [textOf r] (H.onlineProver p s ρ.1 none τ.1 [textOf r]) τ.2).evaluate (ruledHash h)
      ((index.key, { publishedStrings none releases with batch := made.1, slotString := (made.2 0).1 }), (made.2 0).2) := by
  simp only [HonestProvers.proveAlone, salted, withWorkFallback, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized,
    evaluate_workRuled, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
  generalize drawSalts 40 = d
  rfl

attribute [local irreducible] HolographicProtocol.verify HolographicProtocol.readOpenings decides in
theorem passes_first {h C f p r made} (k : Passes s h C f p [textOf r] made) (named : (made.2 0).2.take 4 = ((made.2 0).1.drop 1).take 4) (holds : P.Holds p s.1 s.2 r) :
    (decides (P.checkAll C.1 C.2 r (p, (P.indexer.evaluate (ruledHash h) p).key, { f with batch := made.1, slotString := (made.2 0).1 }) (made.2 0).2)).evaluate h = true := by
  refine checkAll_iff.2 ⟨holds.1, k.same, k.accepts 0 _ rfl holds.2.1, checkWithoutTexts_iff.2 ?_⟩
  have v := k.verdict 0 _ rfl holds.2.1
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt k.few)
  rw [reading, e, List.range_succ_eq_map, List.map_cons, ← holds.2.2] at v
  rw [read_client _ p _ { f with batch := made.1 }]
  exact read_first (congrArg number named) v

attribute [local irreducible] HolographicProtocol.proveBatch HonestProvers.commitOutputs HolographicProtocol.indexer decides in
theorem alone_passes {Good} (pass : BatchesPass H s Good) {h ρ p r π} (drawn : ρ ∈ (salted H.sampleTape 32 h).support) (good : Good p [textOf r])
    (holds : P.Holds p s.1 s.2 r) (m : π ∈ ((H.proveAlone s ρ p r).run h).support) :
    let made := (H.commitOutputs s ρ.1 none ρ.2 ρ.2).evaluate (ruledHash h)
    π.1.2.safeguardCommitment = made.2.commitment ∧ (decides (P.checkAll made.1.commitment made.2.commitment r (p, π.1) π.2)).evaluate h = true := by
  rw [run_alone] at m
  obtain ⟨τ, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine ⟨rfl, passes_first (pass h ρ drawn _ _ good τ u) ?_ holds⟩
  rw [evidence_slot, proveBatch_slot]

/-- The nonce codes the score and the instance. -/
def sent (code : ℕ) (r : Option ProofRequest) : ClientRequest := r.elim ⟨[], [], Nat.pair 0 code⟩ fun r => ⟨r.prompt, r.output, r.score.pair code⟩
def scoreIn (r : ClientRequest) : List ℕ := [r.nonce.unpair.1]
abbrev First (P : HolographicProtocol) := P.interface.also (Made P)
def ownOf (key : IndexKey) (f : ProofStrings) (e : Option (ProofStrings × List Bytes)) : Own := ((key, f), (e.elim [] (·.2)).headD [])

variable (sim : ServiceSimulator (First P) (List (Option ℕ × ℕ)) (List ℕ))
def simAnswer (z : sim.State × ℕ) (q : BitString) : PMF (Digest × sim.State × ℕ) := (sim.query z.1 q).map fun x => (x.1, x.2, z.2)
def simProve (z : sim.State × ℕ) (p : P.BatchLayout) (code : ℕ) (r : Option ProofRequest) : PMF (Option Own × sim.State × ℕ) :=
  r.elim (PMF.pure (none, z)) fun r => (sim.batch z.1 p [sent code r] [(r.score, 0)]).bind fun y =>
    (sim.ask y.2.2 z.2 () [r.bits]).map fun e => (some (ownOf y.1.1 (y.2.1 0) e.1), e.2, z.2 + 1)
def realProve (H : HonestProvers P) (s : P.Secrets) (h : Hash) (ρ : H.Tape × Salts) (p : P.BatchLayout) (r : Option ProofRequest) : PMF (Option Own) :=
  r.elim (PMF.pure none) fun r => ((H.proveAlone s ρ p r).run h).map some

structure Dress (P : HolographicProtocol) (Key X Pf : Type) where
  key : Commitment → Commitment → Key
  place : X → P.BatchLayout
  code : X → ℕ
  back : P.BatchLayout → ℕ → X
  back_code : ∀ x, back (place x) (code x) = x
  request : X → Option ProofRequest
  out : X → Option Own → Pf

variable {Key X Pf W : Type} (D : Dress P Key X Pf)
namespace Dress
def member (z : Shown (First P)) : ClientRequest × ProofStrings := z.2.2.headD (⟨[], [], 0⟩, .empty)
def asked (z : Shown (First P)) : X := D.back z.1 (member z).1.nonce.unpair.2
def proof (z : Shown (First P)) (e : Option (First P).Answer) : Pf := D.out (D.asked z) (some (ownOf z.2.1.1 (member z).2 e))
def batchOf (x : X) : Batch P.BatchLayout := ⟨D.place x, [(sent (D.code x) (D.request x), true)]⟩
def given (C : Commitment) (f : ProofStrings × Made P) : Key := D.key C f.1.safeguardCommitment
theorem asked_sent (x r file f) : D.asked (D.place x, file, [(sent (D.code x) r, f)]) = x := by
  cases r <;> simp [asked, member, sent, D.back_code]
def real (H : HonestProvers P) (s : P.Secrets) (V : Key → InstanceVerifier X Pf) (E : InstanceView Key X Pf → Option (X × W)) (k : ℕ) (h : Hash) : PMF (InstanceView Key X Pf) :=
  (salted H.sampleTape 32 h).bind fun ρ => let made := (H.commitOutputs s ρ.1 none ρ.2 ρ.2).evaluate (ruledHash h); let c := D.key made.1.commitment made.2.commitment
    (V c).steps (fun _ => PMF.uniformOfFintype _) (fun _ q => PMF.pure (h q, ())) (fun _ x _ => (realProve H s h ρ (D.place x) (D.request x)).map fun o => (D.out x o, ())) E k { key := c } ()
def ideal (V : Key → InstanceVerifier X Pf) (E : InstanceView Key X Pf → Option (X × W)) (k : ℕ) : PMF (InstanceView Key X Pf) :=
  (sim.start k).bind fun y => let c := D.key y.1 y.2.1.1.safeguardCommitment
    (V c).steps (fun _ => PMF.uniformOfFintype _) (simAnswer sim) (fun z x _ => (simProve sim z (D.place x) (D.code x) (D.request x)).map fun o => (D.out x o.1, o.2)) E k { key := c } (y.2.2, 0)
end Dress

variable (s) in
/-- What is asked of an instance. -/
def Right (p : P.BatchLayout) (x : ProofRequest) : Prop :=
  P.ValidOutput s.1 (textOf x).1 x.output ∧ 0 < P.maxBatchSize p ∧ x.bits = P.bitsAt p s.1 s.2 [textOf x] 0

variable (classes : H.scoresToTry = scoreIn)
include classes
theorem score_sent {p r} (c) (ok : Right s p r) : H.score s.1 (sent c r) = some r.score := by
  simp [HonestProvers.score, classes, scoreIn, sent, ok.1]

theorem scored_sent {p r} (c) (ok : Right s p r) : H.scored s.1 [sent c r] = [textOf r] := by
  simp only [HonestProvers.scored, List.map, score_sent classes c ok]; rfl

theorem real_turn (h ρ salts kept) {x r} (e : D.request x = some r) (ok : Right s (D.place x) r) : let made := (H.commitOutputs s ρ none salts salts).evaluate (ruledHash h)
    Lift (fun a b => D.asked a.1 = x ∧ D.proof a.1 a.2.1 = b.1 ∧
        ∃ l, a.2.2 = ⟨ρ, salts, none, made, publishedStrings none made, l⟩ ∧ l.length = kept.length + 1)
      (turn D.asked (fun _ => true) (atHash (firstService H s) h) (⟨ρ, salts, none, made, publishedStrings none made, kept⟩ : H.State) (D.batchOf x) kept.length)
      ((realProve H s h (ρ, salts) (D.place x) (D.request x)).map fun o => (D.out x o, ())) := by
  intro made
  simp only [turn, Dress.batchOf, e, realProve, Option.elim, HonestProvers.proveAlone, firstService, HonestProvers.service, List.map, scored_sent classes _ ok, RandomizedAlgorithm.run_bind, PMF.map_bind, PMF.bind_bind,
    RandomizedAlgorithm.run_pure, PMF.pure_map, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized, evaluate_workRuled, List.zipIdx_cons, List.zipIdx_nil, List.filter, if_true]
  refine .same fun τ => .same fun fresh => .pure ⟨D.asked_sent .., ?_, _, rfl, by simp⟩
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero ok.2.1.ne'
  have v := ok.1
  rw [Dress.proof, D.asked_sent]
  simp [ownOf, Dress.member, v, e, List.range_succ_eq_map, made]

theorem ideal_turn (k z later) {x r} (e : D.request x = some r) (ok : Right s (D.place x) r) :
    Lift (fun a b => D.asked a.1 = x ∧ D.proof a.1 a.2.1 = b.1 ∧ a.2.2.2.length = later.length + 1 ∧ b.2 = (a.2.2.1, later.length + 1))
      (turn D.asked (fun _ => true) (sim.world (firstLeak H s) k) (z, later) (D.batchOf x) later.length)
      ((simProve sim (z, later.length) (D.place x) (D.code x) (D.request x)).map fun o => (D.out x o.1, o.2)) := by
  have told : H.told s.1 (Mode := P.BatchLayout) ⟨D.place x, [(sent (D.code x) r, true)]⟩ = [(some r.score, 0)] := by simp [HonestProvers.told, score_sent classes _ ok]
  obtain ⟨n, m⟩ := Nat.exists_eq_add_one_of_ne_zero ok.2.1.ne'
  simp only [turn, Dress.batchOf, e, Option.elim, ServiceSimulator.world, firstLeak, PMF.pure_map, Prod.map, id, HonestProvers.leakWithBits, told, bind_is, pure_is, PMF.pure_bind, PMF.bind_bind, simProve,
    Batch.corrupted, List.filter, List.map, scored_sent classes _ ok, List.zipIdx_cons, List.zipIdx_nil, PMF.map_bind, if_true]
  refine .same fun y => ?_
  simp only [List.getElem?_concat_length, PMF.map_comp, m, List.range_succ_eq_map, List.map_cons, List.take_succ_cons, List.take_zero, ← ok.2.2]
  exact .maps fun _ => ⟨D.asked_sent .., congrArg (D.out · _) (D.asked_sent ..), by simp, rfl⟩

theorem Dress.served {admits n k ε} (zk : ZeroKnowledgeBy sim (firstService H s) (firstLeak H s) ⟨admits, k, n, k⟩ ε) (V : Key → InstanceVerifier X Pf) (E : InstanceView Key X Pf → Option (X × W))
    (bound : ∀ c, (V c).QueryBound n) (fair : ∀ v x u, E v = some (x, u) → ∃ r ∈ D.request x, admits (D.place x) [sent (D.code x) r] ∧ Right s (D.place x) r)
    {α} {real : RandomizedAlgorithm α} {σ} (runs : ∀ h, real.run h = (D.real H s V E k h).map σ) :
    statisticalDistance (Prob real) ((D.ideal sim V E k).map σ).toOuterMeasure ≤ ε ∧ (D.ideal sim V E k).toOuterMeasure {v | ¬ v.trace.Consistent} = 0 := by
  let sched := scheduler D.given D.asked D.proof D.batchOf E
  let adv (C : Commitment) (f : ProofStrings × Made P) := asAdversary D.asked D.proof (fun _ => true) (V (D.given C f)) 0 k
  obtain ⟨near, consistent⟩ := zk ⟨sched, adv, k, fun v b m => by obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨r, u, a, -⟩ := fair _ x.1 x.2 e; rwa [← u] at a,
    fun _ _ => bound_asAdversary _ _ _ _ _ _ _ (bound _), le_rfl⟩
  dsimp only at near consistent
  have a : Prob real = fun T => Prob ((firstService H s).world.experiment sched adv k) (seenView D.given D.asked D.proof ⁻¹' (σ ⁻¹' T)) := by
    suffices e : ∀ h, D.real H s V E k h = (((firstService H s).world.experiment sched adv k).run h).map (seenView D.given D.asked D.proof) by
      funext T; simp only [Prob, runs, e, PMF.toOuterMeasure_map_apply]
    intro h
    rw [run_experiment]
    simp only [Dress.real, salted, World.experiment, firstService, HonestProvers.service, RandomizedAlgorithm.run_bind,
      DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, bind_is, PMF.map_bind, PMF.bind_bind, PMF.bind_map, RandomizedAlgorithm.run_pure, withWorkFallback, evaluate_workRuled]
    refine congrArg _ (funext fun ρ => congrArg _ (funext fun salts => ?_))
    let made := (H.commitOutputs s ρ none salts salts).evaluate (ruledHash h)
    refine (steps_world D.given D.asked D.proof (fun _ => true) D.batchOf E (atHash (firstService H s) h) (State := Unit)
      (fun j (z : H.State) _ => ∃ l, z = ⟨ρ, salts, none, made, publishedStrings none made, l⟩ ∧ l.length = j) rfl (fun _ _ _ _ r => .pure ⟨rfl, r⟩) ?_ _ k
      ⟨made.1.commitment, (publishedStrings none made, P.indexer.evaluate (ruledHash h)), [], [], [], []⟩ _ () nofun ⟨[], rfl, rfl⟩).symm
    rintro _ _ _ v x u e ⟨l, rfl, rfl⟩
    obtain ⟨r, a, -, b⟩ := fair v x u e
    exact real_turn D classes h ρ salts l a b
  have b : ((sim.world (firstLeak H s) k).experiment sched adv k).map (seenView D.given D.asked D.proof) = D.ideal sim V E k := by
    refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun first => ?_)))
    refine steps_world D.given D.asked D.proof (fun _ => true) D.batchOf E (sim.world (firstLeak H s) k) (State := sim.State × ℕ)
      (fun j s t => s.2.length = j ∧ t = (s.1, j)) rfl ?_ ?_ _ k ⟨first.1, first.2.1, [], [], [], []⟩ _ _ nofun ⟨rfl, rfl⟩
    · rintro _ s _ q ⟨rfl, rfl⟩
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · rintro _ ⟨z, later⟩ _ v x u e ⟨rfl, rfl⟩
      obtain ⟨r, a, -, b⟩ := fair v x u e
      exact ideal_turn sim D classes k z later a b
  rw [← b, a]
  refine ⟨le_trans (iSup_le fun T => le_iSup_of_le (seenView D.given D.asked D.proof ⁻¹' (σ ⁻¹' T)) (le_of_eq ?_)) near, ?_⟩
  · simp only [PMF.toOuterMeasure_map_apply]
  · rw [PMF.toOuterMeasure_map_apply]; exact consistent

theorem Dress.hides {admits n k ε} (zk : ZeroKnowledgeBy sim (firstService H s) (firstLeak H s) ⟨admits, k, n, k⟩ ε) (V : Key → InstanceVerifier X Pf) (E : InstanceView Key X Pf → Option (X × W))
    (bound : ∀ c, (V c).QueryBound n) (fair : ∀ v x u, E v = some (x, u) → ∀ r ∈ D.request x, admits (D.place x) [sent (D.code x) r] ∧ Right s (D.place x) r)
    {α} {real : RandomizedAlgorithm α} {f} (runs : ∀ h, real.run h = (D.real H s V E k h).map f) :
    statisticalDistance (Prob real) ((D.ideal sim V E k).map f).toOuterMeasure ≤ ε ∧ (D.ideal sim V E k).toOuterMeasure {v | ¬ v.trace.Consistent} = 0 := by
  let refuse x := if D.request x = none then some (D.out x none) else none
  let σ (v : InstanceView Key X Pf) := replay E refuse (V v.key) k v.proofs v.trace v.randomDraws { key := v.key }
  let V' c := skipping E refuse (V c) k { key := c }
  have no {x π} (e : refuse x = some π) : D.request x = none ∧ π = D.out x none := (Option.ite_none_right_eq_some.1 e).imp_right fun k => (Option.some.inj k).symm
  have a h : (D.real H s V' (unrefused E refuse σ) k h).map σ = D.real H s V E k h :=
    (PMF.map_bind ..).trans (congrArg _ (funext fun ρ => steps_skipping E refuse σ
      (fun _ x _ π e => by obtain ⟨u, rfl⟩ := no e; rw [u]; exact PMF.pure_map ..) _ _ _ _ _ _ le_rfl fun _ _ _ => rfl))
  have b : (D.ideal sim V' (unrefused E refuse σ) k).map σ = D.ideal sim V E k :=
    (PMF.map_bind ..).trans (congrArg _ (funext fun ρ => steps_skipping E refuse σ
      (fun _ x _ π e => by obtain ⟨u, rfl⟩ := no e; rw [u]; exact PMF.pure_map ..) _ _ _ _ _ _ le_rfl fun _ _ _ => rfl))
  obtain ⟨near, c⟩ := D.served sim classes zk V' (unrefused E refuse σ) (fun c => bound_skipping _ _ _ _ _ _ (bound c)) (real := real) (σ := f ∘ σ) (fun v x u e => by
    obtain ⟨e, r⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨y, m⟩ := Option.ne_none_iff_exists'.1 fun z : D.request x = none => by simp [refuse, z] at r
    exact ⟨y, m, fair _ x u e y m⟩) fun h => by rw [runs, ← a, PMF.map_comp]
  rw [← b, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine ⟨near, MeasureTheory.measure_mono_null ?_ c⟩
  exact fun v bad good => bad fun q x y i j => good q x y (replay_log E refuse _ _ _ _ _ _ i) (replay_log E refuse _ _ _ _ _ _ j)

end Proofs.Argument
