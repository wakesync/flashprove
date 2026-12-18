-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployParts
import Proofs.Extra.LiftInstall
import Proofs.Extra.LiftJudge
import Proofs.Extra.LiftServed
import Proofs.Joint.Theorems

open scoped Proofs.Conditions

/-! The prover of an installation's parts has keys, serves, hides after given answers and makes few queries. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Deploy
open Statements Proofs.Serves Proofs.Prover Proofs.Sites Proofs.Joint Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Extra.Lift.Deployed
open Proofs.Keys (bound_pure bound_before bound_mono)

theorem all_some {h} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicAlgorithm (Option (α i))} {keys : ∀ i, α i}, (∀ i, (f i).evaluate h = some (keys i)) → (allIndexers f).evaluate h = some keys
  | 0, _, _, _, _ => congrArg some (Subsingleton.elim ..)
  | n + 1, _, f, keys, e => by
    simp only [allIndexers, DeterministicAlgorithm.evaluate_bind, e, all_some fun i : Fin n => e i.succ, DeterministicAlgorithm.evaluate_pure, Option.map_some]
    exact congrArg some (Fin.cons_self_tail keys)

theorem generated_keys (P : HolographicProtocol) (h) : P.generateKeys.evaluate h = some (keysAt P h) := by
  change (P.makeKeys >>= _).evaluate h = _
  simp only [HolographicProtocol.makeKeys, DeterministicAlgorithm.evaluate_bind, evaluate_workRuled, DeterministicAlgorithm.evaluate_pure]
  rfl

/-- **The indexer makes keys.** -/
theorem index_eq (D : KeyedSystem) (h) : D.index.evaluate h = some fun i => keysAt (D.iop i) h := by
  simp only [KeyedSystem.index, DeterministicAlgorithm.evaluate_bind]
  rw [all_some fun i => generated_keys ..]
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  rw [all_some fun i => generated_keys ..]
  exact congrArg some (funext fun | .inl _ | .inr _ => rfl)

variable {n : ℕ} {S : Statements.Searches}

def tieAnswer (C : Commitment) (π : EqualityProof) : Answer := (C, { π.strings with slotString := [] }, [(π.strings.slotString, π.openings.headD [])])
def see {K : PublicInstallation n} (m : More K S) (own : (jointInterface (partsOf m).iop).Published) (x : K.ties.Published × (Fin S.count → Commitment × IndexKey × Bytes × Bytes)) :
    (Fin (partsOf m).comparisons → Answer) × (Fin (partsOf m).searches → Answer) := (fun e => tieAnswer (own (.inl (K.ties.setupOf e))).1 (x.1.2 e), Fin.elim0)
/-- The simulator. -/
def sim {K : PublicInstallation n} (m : More K S) (d : StandFor K S) : StatefulSimulator (Keys (partsOf m)) Unit (partsOf m).Step Answer :=
  ((showing (partsOf m)).layer _).simulator ((front (see m)).simulator _ d)

variable {V : Installation n} (m : More V.publicPart S) (y : V.Secrets) (c : Fin (V.coServices.last + 1))
  {run : Fin V.ties.masters → RandomizedAlgorithm (CommitOutput × RandomTape) → RandomizedAlgorithm (CommitOutput × RandomTape)}

attribute [local irreducible] drawSalts withWorkFallback RandomTape.sample in
theorem released_eq (x j) : released (proversOf m y c) x j = (V.ties.tie (V.ties.maker j)).release (V.ties.separators (V.ties.maker j)) (x.reference j).1 (y.masters.masterArrays j) := by
  simp only [released, proversOf, SameWeightsProverDescription.release, bind_assoc, pure_bind]; rfl
attribute [local irreducible] drawSalts withWorkFallback RandomTape.sample in
theorem tied_eq (x e made master) (text : (V.ties.tie e).text = (.replicate 11 0, [0])) : Lift.Deployed.tied (proversOf m y c) x e made master =
    tieAnswer made.1.1 <$> (V.ties.tie e).proveUnder (V.ties.separators e) made.2.1.1 (arrayOf (x.reference (V.ties.masterOf e)).1) (y.masters.tieArrays e) (made.2.2.2.2.1.1, made.2.2.1.1 false) master := by
  simp only [Lift.Deployed.tied, proversOf, SameWeightsProverDescription.proveUnder, bind_assoc, pure_bind, map_bind, map_pure, text]; rfl

attribute [local irreducible] drawSalts withWorkFallback drawShared in
/-- **Few queries.** -/
theorem fewBy (secrets Fits) (runs : ∀ j A, A.QueryBound (2 ^ 50) → (run j A).QueryBound (2 ^ 51)) (texts : ∀ e, (V.ties.tie e).text = (.replicate 11 0, [0])) :
    ((partsOf m).prover (proversOf m y c) secrets Fits run).QueryBound 0 (2 ^ 56) := by
  choose links linked cheap using server_cheap c y
  have first {β : Type} {x : RandomizedAlgorithm β} {n} (k : x.QueryBound n) : ∀ made : Option β, (made.elim x pure).QueryBound n
    | none => k
    | some _ => bound_pure _ _
  refine ⟨fun _ _ => bound_before (bound_inOrder (q := 0) fun _ => bound_drawShared _) fun _ => bound_pure .., fun keys ⟨x, a, b, latest, r⟩ t u => ?_⟩
  rw [prove_eq]
  refine bound_before ?_ fun _ => bound_pure ..
  have start i := first (Hold.start_few (cheap i) (x.own i) (useOf y c a i)) (b i)
  obtain i | ⟨i, t⟩ | e := t
  · exact bound_before (bound_mono (start i) (by norm_num)) fun _ => bound_pure ..
  · exact bound_mono (bound_bind (start i) fun _ => bound_before (Hold.service_few (I := (m.face i).on) (valid := m.valid i) (bound := (V.server i).bound) (own := .univ) (cheap i) (linked i) _ _ _ _) fun _ => bound_pure ..) (by norm_num)
  · refine bound_mono (bound_bind (start _) fun z => bound_bind (first (runs _ _ ?_) _) fun w => bound_before (n := 3 * 2 ^ 53) ?_ fun _ => bound_pure ..) (by norm_num)
    · exact released_eq m y c x _ ▸ MasterRuns.bound_release _ _
    · exact (congrArg (RandomizedAlgorithm.QueryBound · _) (tied_eq m y c x e z w (texts e))).mpr (bound_before (MasterRuns.bound_under _ _ _ _ _ _ _) fun _ => bound_pure ..)
theorem few (secrets Fits) (texts : ∀ e, (V.ties.tie e).text = (.replicate 11 0, [0])) :
    ((partsOf m).prover (proversOf m y c) secrets Fits).QueryBound 0 (2 ^ 56) := fewBy m y c secrets Fits (fun _ _ k => bound_mono k (by norm_num)) texts

variable (run) (M : S.Secrets) (records : Unit)
omit m in
abbrev inner := V.service S y c (inOrder fun _ => drawShared V.cells) (S.prove M) run
def more (state : (servers (proversOf m y c) (secretsOf m y records)).State) := do
  let ties ← V.ties.prove y.masters (run := run) fun i => ((state.1 (.inl i)).2.releases.1, (state.1 (.inl i)).2.ρ false)
  pure (ties, ← S.prove M)
theorem inner_eq : inner y c run M = (servers (proversOf m y c) (secretsOf m y records)).publishing (more m y c run M records) := rfl

variable {m y run M records} {secrets : Set (partsOf m).Secrets} {Fits : ∀ i, ((partsOf m).iop i).Provability} (fit : Fitted m y M records Fits)
include fit
theorem beside (h) : Beside (proversOf m y c) (see m) run (secretsOf m y records) (more m y c run M records) h := fun g s kept => by
  obtain ⟨_, rfl⟩ := S
  simp only [more, Ties.prove, extras, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, released_eq m y c]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro masters - _ - rfl
  refine (inOrder_both (R := fun e a b => tieAnswer (g (.inl (V.ties.setupOf e))).1.1 a = b) fun e => ?_).bind fun _ _ _ _ u =>
    (inOrder_both (R := fun _ _ _ => True) fun k => k.elim0).bind fun _ _ _ _ _ => .pure (Prod.ext (funext u) (funext (·.elim0)))
  · rw [tied_eq m y c _ e _ _ (fit.texts e), RandomizedAlgorithm.run_map, (kept _).2.2]
    exact (Coupled.refl (R := Eq) fun _ _ => rfl).map_right fun _ _ e => e ▸ rfl

theorem begins {limits} (holds : HoldsInEveryRun (inner y c run M) limits (V.ServesBelow S y M)) {h a} (drawn : a ∈ ((inner y c run M).start.run h).support) : Begins (secretsOf m y records) h (a.2.1.1, see m a.2.1.1 a.2.1.2) := by
  obtain ⟨u, ⟨v, w⟩, z⟩ := holds ⟨fun _ => none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, Nat.zero_le _⟩ h { commitment := a.1, published := a.2.1 } (by
    rw [Wrapper.run_experiment]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, drawn, (PMF.mem_support_pure_iff ..).2 rfl⟩)
  refine ⟨fun k => V.value a.2.1.1 (V.number k), a.2.1.2.1.1, fun i => ⟨(u (.inl i)).2 false, (u (.inl i)).2 true⟩, w, fun e => ⟨rfl, _, _, rfl, fun () => fit.checks e h _ _ _ _ ?_⟩⟩
  refine .trans (congrArg (fun π => (((partsOf m).comparison e).checkEquality () _ _ π).evaluate h) ?_) (v e)
  rw [run_startBy] at drawn
  simp only [tiesOf, Ties.prove, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at drawn
  obtain ⟨_, -, _, -, _, -, _, ⟨_, -, π, k, rfl⟩, _, -, rfl⟩ := drawn
  have k := mem_inOrder k e
  simp only [SameWeightsProverDescription.proveUnder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, fit.texts e] at k
  obtain ⟨_, -, _, -, _, -, k⟩ := k
  simp only [see, tieAnswer, k]; rfl

omit fit in
variable (y) in
/-- The batches that a server can prove. -/
def Good : ∀ i, (V.server i).iop.BatchLayout → List (List Token × List Token) → Prop
  | .inl i => (V.coServices.member i).proverDescription.Fits (y.coServices.own i)
  | .inr j => admittedTexts (V.judge j).judge.iop.Admitted

omit fit in
variable (y) in
theorem ready {h shared} (drawn : shared ∈ ((proversOf m y c).draw.run h).support) : ∀ i, ∀ s ∈ (((V.provers y c i).startBatchProver (y.own i) (useOf y c shared i)).run h).support, Long.Ready (V.provers y c i) (y.own i) h (Good y i) s.1 s.2
  | .inl i => by
    let D := (V.coServices.member i).proverDescription
    have := D.faithful
    have pass := Long.passing (V.labelling i) D _ (V.coServices.member i).alone (y.coServices.scoresToTry i) _ (y.coServices.areWitnesses c i)
    obtain ⟨p, -⟩ := Front.served (V.coServices.member i).verifierDescription 0
    exact Long.ready_start pass.1 pass.2 ⟨⟨0, p⟩, Long.fits_nil D _ p, some_slots ((Witnesses.accepted_of_rooms D.accepted).sane _)⟩ fun _ => withShared_mem (plan := V.offline (.inl i)) _ fun _ => mem_inOrder drawn _
  | .inr j => by
    have pass := Judges.Framed.judge_pass_under _ (V.judgeLabelling j) ((V.judge j).proverSetup c) (V.judge j).batchLayout (fun _ => []) _ (y.witnesses c j)
    let plan g := oneTimeProgramOf ⟨(V.judge j).judge.contents, none, false⟩ ((V.judge j).proverSetup c).description g false (V.judge j).judge.conditions
    have same : V.offline (.inr j) = plan := funext fun g => by simp only [plan, Installation.offline, (V.judge j).same c]
    rw [useOf, same]
    exact Long.ready_start pass.1 (pass.2.1 ((V.judge j).same c ▸ (V.judge j).renews.1)) pass.2.2 fun _ => withShared_mem (plan := plan) _ fun _ => mem_inOrder drawn _

variable {c} {held : secretsOf m y records ∈ secrets}
theorem good {l t} {u : List ProofRequest} (a : (eager (proversOf m y c) secrets Fits run).Admits ⟨_, held⟩ l t u) : ∀ b ∈ t.2, Good y t.1 b.1 (u.map fun r => (r.score :: r.prompt, r.output)) := by
  obtain ⟨i | j, _ | t⟩ := t <;> rintro b ⟨⟩
  · exact fit.fits i _ _ (a.1.2.2 _ _ rfl).1 (a.2 _ rfl)
  · exact le_of_eq_of_le (by simp) (a.1.2.2 _ _ rfl).1

theorem fair {l t} {u : List ProofRequest} (a : (eager (proversOf m y c) secrets Fits run).Admits ⟨_, held⟩ l t u) : ∀ p s, t.2 = some (p, s) → Core.Hand.Fair (y.own t.1) p (s, []) u := by
  obtain ⟨i, t⟩ := t; dsimp only; rintro p shown rfl
  obtain ⟨a, b, d⟩ := a.1.2.2 p shown rfl
  have ok r (k : r ∈ u) (f : (V.server i).iop.WellFormed (0 :: r.prompt) r.output) := (fit.valid i p r ((if_pos f).mp (b r k)) f).2
  refine ⟨?_, fun r k => ?_, fun i r k => (d i r k).1, fun i r k => (ok r (List.mem_of_getElem? (d i r k).1) (d i r k).2).1, fun s z k => ?_⟩
  · obtain i | j := i; swap; · exact le_of_eq_of_le (by simp) a
    refine ⟨⟨(by simpa using a.1.1), fun i q k => ?_⟩, fun q k => ?_⟩
    · obtain ⟨r, e, rfl⟩ := Option.mem_map.1 (List.getElem?_map ▸ k)
      obtain ⟨r, d, rfl⟩ := Option.mem_map.1 (List.getElem?_zipIdx ▸ e)
      exact a.1.2 i ⟨r.prompt, r.output, 0⟩ (List.getElem?_map ▸ Option.mem_map_of_mem _ d)
    · obtain ⟨r, e, rfl⟩ := List.mem_map.1 k
      exact a.2 ⟨r.1.prompt, r.1.output, 0⟩ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx e))
  · by_cases f : (V.server i).iop.WellFormed (0 :: r.prompt) r.output; · exact .inl (ok r k f).1
    refine .inr ⟨(if_neg f).mp (b r k), fun _ v => f ?_⟩
    obtain i | j := i; exacts [⟨Nat.succ_pos _, v.1.2⟩, ⟨⟨Nat.succ_pos _, v.1.1.2⟩, v.1.2⟩]
  obtain ⟨⟨_, r⟩, v, ⟨⟩⟩ := List.mem_map.1 ((List.mem_append.1 k).resolve_right nofun)
  obtain ⟨e, f⟩ := d _ _ v
  have k := ok r (List.mem_of_getElem? e) f
  have text := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ e)
  obtain i | j := i
  · have := (V.coServices.member i).proverDescription.faithful
    exact (slot_verdict _ (by rw [List.map_map]; exact a) text k.1).imp_right (·.trans k.2.1.symm)
  · exact ⟨(List.getElem?_eq_some_iff.1 e).1.trans_le (le_of_eq_of_le (by simp) a), (congrArg (Option.elim · 0 _) text).trans k.2.1.symm⟩

/-- **Completeness.** -/
theorem servesBy {limits} (holds : HoldsInEveryRun (inner y c run M) limits (V.ServesBelow S y M)) {hash q k keys} (made : keys ∈ (partsOf m).index.evaluate hash) (session : ((partsOf m).prover (proversOf m y c) secrets Fits run).Session q k)
    (e : session.secrets.1 = secretsOf m y records) : ∀ view ∈ ((session.real keys).run hash).support, (partsOf m).AllPass session.secrets.1 hash keys view.proofs := by
  obtain rfl := Option.some.inj ((index_eq ..).symm.trans made)
  obtain ⟨⟨_, held⟩, _, _, _, _, _, _⟩ := session; obtain rfl := e
  refine Lift.Deployed.serves _ (Good := Good y) (fun i p r k => (fit.valid i p r k.1 k.2).imp_right (And.imp_right And.left)) (fun _ _ _ => good fit) fun b drawn => ⟨?_, ?_⟩
  · obtain ⟨a, u, v, -⟩ := (eager_start (x := ⟨_, held⟩) (Fits := Fits) (beside c fit hash)).right drawn
    exact v ▸ begins c fit holds u
  obtain ⟨shared, u, drawn⟩ := Hold.mem_then drawn
  obtain ⟨g, v, drawn⟩ := Hold.mem_then drawn
  iterate 3 obtain ⟨_, -, drawn⟩ := Hold.mem_then drawn
  cases Hold.mem_pure drawn
  obtain ⟨_, a, v⟩ := Hold.mem_then v
  obtain ⟨_, b, v⟩ := Hold.mem_then v
  cases Hold.mem_pure v
  exact fun | .inl i => ready y c u (.inl i) _ (mem_inOrder a i) | .inr j => ready y c u (.inr j) _ (mem_inOrder b j)
theorem serves (consistent : V.Consistent) {hash q k keys} (made : keys ∈ (partsOf m).index.evaluate hash) (session : ((partsOf m).prover (proversOf m y c) secrets Fits).Session q k)
    (e : session.secrets.1 = secretsOf m y records) : ∀ view ∈ ((session.real keys).run hash).support, (partsOf m).AllPass session.secrets.1 hash keys view.proofs :=
  servesBy fit (each_serves y consistent S M 0 0 c) made session e

omit fit in
theorem judge_scores {J : Judge} {x} (H : HonestProvers (J.iop.under x)) (none : H.scoresToTry = fun _ => []) : Scores H := funext₂ fun w r => by
  simp only [HonestProvers.score, none, classesOf, List.nil_append, List.cons_append, List.find?_cons]
  by_cases v : J.iop.ValidOutput w (r.nonce.unpair.1 :: r.prompt) r.output
  · have e : r.nonce.unpair.1 = 20 := v.2
    rw [e] at v ⊢; simp [v]
  · simp [v]

omit fit in
variable (y c run M) in
abbrev Backs (d : StandFor V.publicPart S) := d.Backs (inner y c run M) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y)

section
variable (classes : y.coServices.scoresToTry = fun _ => classesOf)
include classes
omit fit in
theorem scores (c) : ∀ i, Scores (V.provers y c i)
  | .inl i => congrArg (fun f => HonestProvers.score { V.provers y c (.inl i) with scoresToTry := f }) (congrFun classes i)
  | .inr j => judge_scores _ rfl
theorem classed_acts {h keys k} (made : (partsOf m).index.evaluate h = some keys) : Front.Acts (Z := eager (proversOf m y c) secrets Fits run) (front (see m)) (inner y c run M) ⟨_, held⟩ keys k h := by
  obtain rfl := Option.some.inj ((index_eq ..).symm.trans made)
  rw [inner_eq m y c run M records]
  exact eager_acts (H := proversOf m y c) (x := ⟨_, held⟩) (scores classes c) (fun i p => by rw [evaluate_workRuled]) (beside c fit h) fun _ _ _ => fair fit
theorem classed_fair {l u w} (a : (eager (proversOf m y c) secrets Fits run).Admits ⟨_, held⟩ l u w) : (V.limits y 0).admits ((front (see m)).mode u) (((front (see m)).batch u w).members.map (·.1)) ∧
    (front (see m)).Serves (fun m => scoreOf c y m.1) (fun x => x.2.map (V.server x.1).iop.maxBatchSize) (V.leak y) u w := by
  have k := fair fit a; have g := good fit a
  refine ⟨?_, eager_serves (H := proversOf m y c) (x := secretsOf m y records) (scores classes c) (fun b => (congrFun₂ (same_provers c y _).2 _ _).symm) k⟩
  obtain ⟨i, _ | ⟨p, shown⟩⟩ := u; · exact rfl
  obtain i | j := i
  · exact (congrArg (Good y (.inl i) p) ((congrArg ((V.provers y 0 (.inl i)).scored _) members_fst).trans ((scores classes 0 _).scored (k _ _ rfl)))).mpr (g _ rfl)
  · exact (congrArg ((V.server (.inr j)).iop.Admitted p) members_fst).mpr (k _ _ rfl).admitted

attribute [local irreducible] Stand.Backs Under in
theorem classed_under {d T t q k ε keys} (near : Backs y c run M d T t (q + k) ε) (le : k ≤ t)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) (session : (eager (proversOf m y c) secrets Fits run).Session q k) (e : session.secrets.1 = secretsOf m y records) :
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + opened q k) := by
  obtain ⟨⟨_, held⟩, _, _, _, _, _, _⟩ := session; obtain rfl := e
  exact Front.hides (Z := eager (proversOf m y c) secrets Fits run) (front (see m)) d near _ keys le le_rfl (fun f => classed_acts fit classes (made f)) fun _ _ _ => classed_fair fit classes
end

omit fit in
theorem provers_ext {D : KeyedSystem} {P P' A draw use use' T commit online online' place} (a : P = P') (b : use ≍ use') (c : online ≍ online') (φ : (H : D.Provers) → (H.Tape = T) → Prop) :
    φ ⟨P, A, draw, use, T, commit, online, place⟩ rfl → φ ⟨P', A, draw, use', T, commit, online', place⟩ rfl := by subst a; cases b; cases c; exact id
omit fit in
variable (y) in
/-- The same secrets, with the scores that the nonces name. -/
abbrev classed : V.Secrets := ⟨{ y.coServices with scoresToTry := fun _ => classesOf }, y.masters, y.judge, y.tied, y.witnesses⟩

attribute [local irreducible] Stand.Backs Under in
theorem hidesBy {d T t q k ε keys} (near : Backs (classed y) c run M d T t (q + k) ε) (le : k ≤ t)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) (session : ((partsOf m).prover (proversOf m y c) secrets Fits run).Session q k) (e : session.secrets.1 = secretsOf m y records) :
    Under T (session.real keys).run (ideal (sim m d) session keys).run (ε + opened q k) := by
  let φ (H : (partsOf m).Provers) (e : H.Tape = RandomTape) := ∀ session : (eager H secrets Fits (e ▸ run)).Session q k, session.secrets.1 = secretsOf m y records →
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + opened q k)
  have main : φ (rescored (proversOf m (classed y) c)) rfl := classed_under (y := classed y) (records := records) ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩ rfl near le made
  have main : φ (rescored (proversOf m y c)) rfl :=
    provers_ext (P := (rescored (proversOf m (classed y) c)).provers) (use := (rescored (proversOf m (classed y) c)).use) (online := (rescored (proversOf m (classed y) c)).onlineProver)
      (P' := (rescored (proversOf m y c)).provers) (use' := (rescored (proversOf m y c)).use) (online' := (rescored (proversOf m y c)).onlineProver) (funext fun | .inl _ | .inr _ => rfl) (Function.hfunext rfl fun _ _ e => by cases e; exact Function.hfunext rfl fun i _ e => by cases e; cases i <;> rfl) .rfl φ main
  exact under _ _ _ session fun below u => main below ((congrArg Subtype.val u).trans e)

/-- **Zero knowledge after given answers.** -/
theorem hides {d most ε stuck} (backed : Backed V d most ε stuck) (t : StepCount) {q k keys} {Q : Trace} (le : k ≤ t) (asks : q + k + Q.length ≤ most)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some keys) (session : ((partsOf m).prover (proversOf m y c) secrets Fits).Session q k) (e : session.secrets.1 = secretsOf m y records) :
    Under (Q.lookup ·) (session.real keys).run (ideal (sim m d) session keys).run (ε t + opened q k + stuck * stuckAt (Q.lookup ·)) :=
  (hidesBy fit (backed t c _ M Q (q + k) asks) le made session e).mono (add_right_comm ..).le

end Proofs.Extra.Deploy
