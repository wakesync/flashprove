-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootKeysHides.lean: zero knowledge for the prover of KL/KeyedRootKeys, from that of the service with derived draws; and its steps give nothing new. After KL/KeyedGRunKitsKeysWrap, -Fixed and -Hides, whose turns it reuses. -/
import KL.KeyedRootKeys
import KL.KeyedRootRunHides
import KL.KeyedGRunKitsKeysHides
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
namespace Kits.Root
namespace Proved
open Keyed.Proof.Sound Indexed.Proof
open Seals.ByKit (heads heads_link budget budgetBelow)
open ByKit (kits)
variable {K : Kits} {R : K.Root} {Key : Type} {X : K.Seals} {provider : R.Provider} {key : Key → X.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag)} {T : Prover (byKit provider (X.names key))}
variable (T) in
abbrev below := T.linking.argument fun name => (X.names key name).1.1
variable (T index) in
abbrev above (rule) := (sealedProver T index rule).linking.argument fun name => (key name).1.1
variable (T) in
def wraps {rule first each} (brief : Seals.Proof.Brief X index rule first each) (turns : ℕ) : Wraps (below T) (above index T rule) := let old := ByKit.wraps provider key brief turns
  { Held := Key → Paths.Indexed X.Tag
    names := old.names
    index := index.underRule rule
    keys := old.keys
    published := id
    up all name := (name, (all.2 name).1.2.2.tag)
    down := Prod.fst
    paste := old.paste
    state _ files st := (st.1, heads (kits files) fun kit => (st.1 kit).head?, st.2)
    first := first
    each := each
    turns := turns
    named := rfl
    indexed := old.indexed
    same _ _ := rfl
    few := old.few
    commits f made model guard := by
      simp only [Argument.commits, LinkingByKey.argument, sealedProver, Prover.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      rfl
    proves f made files st name request := by
      cases request
      · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)).trans ((PMF.bind_bind ..).trans (.trans ?_ ((congrArg (PMF.map _) (CommitAndProve.run_bind ..)).trans (PMF.map_bind ..)).symm)))
        refine congrArg _ (funext fun out => (PMF.pure_bind ..).trans (.trans ?_ (PMF.pure_map ..).symm))
        exact congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link (inst := fun _ _ => Classical.propDecidable _) (kits files) st.1 (key name).1.1 (out.1, out.2.1))
      · simp only [LinkingByKey.argument, sealedProver, Prover.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, old, ByKit.wraps]
        exact congrArg₂ _ rfl (funext fun a => congrArg (fun z => PMF.pure (z, _)) (Eq.symm ((through_evaluate_bind ..).trans (congrArg (fun z => Sum.inr (_, z)) (evaluate_underRule ..))))) }
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation (Key × X.Tag) R.Rows K.Safeguards Request Unit} {Q' : Relation Key R.Rows K.Safeguards Request Unit}
theorem real_same (brief : Seals.Proof.Brief X index rule first each) {first' each'} (brief' : Seals.Proof.Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (above index T endRule) model guard V Z).run h = (realExp (above index T rule) model guard V Z).run h := by
  have v : (wraps T brief' 0).index.evaluate h = (wraps T brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps T brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps T brief' 0) h), v]
  let A r := above index T r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, sealedProver, Prover.argument, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
set_option maxHeartbeats 800000 in
theorem sealedHides (same : ∀ name tag, Q.holds (name, tag) = Q'.holds name ∧ Q.takes (name, tag) = Q'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : (byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge Q.withLinks (below T) (budgetBelow X key turns links N) ((T.simulator S).linked _) ζ) :
    ZeroKnowledge Q'.withLinks (above index T endRule) (budget key turns links N) (((sealedProver T index endRule).simulator (simulatorByKit provider X key index S)).linked _) fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m := ByKit.simulates (provider := provider) (key := key) (turns := turns) brief S
  obtain ⟨near, once⟩ := (wraps T brief turns).zeroKnowledge (S := (T.simulator S).linked _) (S' := ((sealedProver T index plainly).simulator (simulatorByKit provider X key index S)).linked _) ⟨c.1, c.2, c.3, c.4⟩ ⟨m.state, m.start, m.answer, fun held p s x shown => by have := m.prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩ hidden model guard t V Z fair bound
  have ideal : idealExp Q'.withLinks (above index T endRule) (((sealedProver T index endRule).simulator (simulatorByKit provider X key index S)).linked _) model guard V Z =
      idealExp Q'.withLinks (above index T plainly) (((sealedProver T index plainly).simulator (simulatorByKit provider X key index S)).linked _) model guard V Z := by
    have a r V Z := Prover.sameIdeal (T := sealedProver T index r) (group := fun name => (key name).1.1) (R := Q'.withLinks) (simulatorByKit provider X key index S) model guard V Z
    have b : idealExp Q'.withLinks (ByKit.above X provider key index endRule) ((simulatorByKit provider X key index S).linked _) model guard V Z = idealExp Q'.withLinks (ByKit.above X provider key index plainly) ((simulatorByKit provider X key index S).linked _) model guard V Z := by
      simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
    exact (a endRule V Z).trans (b.trans (a plainly V Z).symm)
  have real h (e : endRule.on h = h) := real_same (T := T) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
open Keyed.Proof.Serving (mem_then mem_done) in
def within (k : T.Within) : (sealedProver T index rule).Within where
  Begun a b := a.1 = b.1 ∧ k.Begun a.2 b.2
  Rel a b := a.1 = b.1 ∧ k.Rel a.2 b.2
  model f ck w a m := by
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨st, v, r, c⟩ := k.model f _ w b m₁
    exact ⟨(_, st), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, ⟨rfl, r⟩, c⟩
  safeguards := by
    rintro f ck ⟨p, s'⟩ ⟨_, st⟩ s ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨σ, v, r, c⟩ := k.safeguards f _ _ _ s r b m₁
    exact ⟨(_, σ), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, ⟨rfl, r⟩, c⟩
  prove := by
    rintro f pk ⟨p, s'⟩ ⟨_, σ⟩ x ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, u⟩ := mem_then.1 m; obtain ⟨π, m₂, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.prove f _ _ _ x r b m₁
    exact ⟨(_, τ), mem_then.2 ⟨_, v, mem_then.2 ⟨π, m₂, mem_done.2 rfl⟩⟩, rfl, r⟩
  renew := by
    rintro f ck g n ⟨p, s'⟩ ⟨_, σ⟩ ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.renew f _ _ _ _ _ r b m₁
    exact ⟨(_, τ), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, rfl, r⟩
end Proved
variable {K : Kits} {R : K.Root} {Drawn : Type}
/-- As Starts, draw by draw. -/
def Begun (P : R.Provider) (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn) 
    (outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((P.kits.service model safeguards kit).within (budget kit)).State))
    (more : ∀ rows safeguards, (P.kits.whole budget draw outset (P.weights rows) safeguards).State → RandomizedOracleAlgorithm R.Files) : Prop := ∀ rows s h, let w := P.weights rows
  ∃ g : P.kits.Randomness → Commitment × K.wholeFace.Published, fixed h (P.whole budget draw outset more rows s).start =
    ((fixed h P.kits.sample).bind fun r => (fixed h (P.files rows r)).bind fun made => .done ((g r).1, ((g r).2, made.2), fun kit => ([], P.kits.begin w s r kit), [])) ∧
    ∀ r kit, let one := ((g r).2 kit).2.headD CodeToy.Argument.noFiles
      (P.kits.releaseModel w r kit).evaluate h = (((g r).2 kit).1, one.weights) ∧ (P.kits.releaseSafeguard w s r kit).evaluate h = (one.safeguardCommitment, one.safeguardWeights) ∧ (P.names w r kit).evaluate h = one.names
variable {X : Type} {first : DeterministicOracleAlgorithm X} {P : R.Providers X} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((P.kits x).service model safeguards kit).within (budget kit)).State)}
  {more : ∀ x rows safeguards, ((P.kits x).whole budget draw (outset x) (P.weights rows) safeguards).State → RandomizedOracleAlgorithm R.Files} {w : R.Rows} {s : K.Safeguards}
variable (first) in
abbrev up (x) (σ : ((P.at x).whole budget draw (outset x) (more x) w s).State) := lift (p := P.kits) (draw := draw) (outset := outset) (w := P.weights w) (s := s) first x σ
theorem start_lift : ((P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) w s).start =
    first.asExperimentStep.bind fun x => ((P.at x).whole budget draw (outset x) (more x) w s).start.bind fun y => .done (y.1, y.2.1, up first x y.2.2) := by
  refine (congrArg (RandomizedOracleAlgorithm.bind · _) (Kits.start_lift (first := first) (p := P.kits) (outset := outset) (w := P.weights w) (s := s))).trans ((Ride.assoc ..).trans (congrArg _ (funext fun x => ?_)))
  refine (Ride.assoc ..).trans (.trans (congrArg _ (funext fun y => ?_)) (Ride.assoc ..).symm)
  exact (congrArg (RandomizedOracleAlgorithm.bind · _) (more_behind x w s y.2.2)).trans (Eq.symm (Ride.assoc ..))
theorem asks_behind {n a b Ask ask} {cut : Ask → K.wholeFace.Part → K.wholeFace.Part} (few : first.asExperimentStep.QueryBound n) (k : ∀ x, ((P.at x).whole budget draw (outset x) (more x) w s).AsksAtMost a b 0) :
    (((P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) w s).asking ask cut).AsksAtMost (n + a) b 0 := by
  let t := (P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) w s
  have b x σ m l : t.batch (up first x σ) m l = (((P.at x).whole budget draw (outset x) (more x) w s).batch σ m l).bind fun y => .done (y.1, y.2.1, up first x y.2.2) := batch_lift x σ m l
  have p x σ i a : t.part (up first x σ) i a = (((P.at x).whole budget draw (outset x) (more x) w s).part σ i a).bind fun y => .done (y.1, up first x y.2) := part_lift x σ i a
  change (t.asking ask cut).AsksAtMost _ _ _
  have go {α β : Type} {c : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {P Q} (u : c.Always P) (v : ∀ z, P z → (f z).Always Q) : (c.bind f).Always Q := by
    induction c with
    | done => exact v _ u
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (u d)
  have all {α : Type} (c : RandomizedOracleAlgorithm α) : c.Always fun _ => True := by induction c <;> trivial
  choose Q u v z using k
  refine ⟨fun σ => ∃ x τ, σ = up first x τ ∧ Q x τ, ?_, ?_, ?_⟩
  · rw [show (t.asking ask cut).start = _ from start_lift]; exact ManyProofsKit.qb_bind few fun x => qb_done (u x) _
  · rw [show (t.asking ask cut).start = _ from start_lift]; exact go (all _) fun x _ => go (v x) fun _ y => ⟨x, _, rfl, y⟩
  rintro _ ⟨x, τ, rfl, q⟩
  simp only [Service.asking, b, p]
  exact ⟨fun _ _ => ⟨qb_done ((z _ _ q).1 ..).1 _, go ((z _ _ q).1 ..).2 fun _ y => ⟨x, _, rfl, y⟩⟩, fun _ _ => ⟨qb_done (qb_done ((z _ _ q).2 ..).1 _) _,
    go (go (Q := fun y : Option K.wholeFace.Part × t.State => ∃ x τ, y.2 = up first x τ ∧ Q x τ) ((z _ _ q).2 ..).2 fun _ y => ⟨x, _, rfl, y⟩) fun _ y => y⟩⟩
end Kits.Root
theorem done_bind {α : Type} : ∀ a : RandomizedOracleAlgorithm α, a = a.bind fun z => .done (id z)
  | .done _ => rfl
  | .query _ k => congrArg (RandomizedOracleAlgorithm.query _) (funext fun r => done_bind (k r))
  | .sample _ k => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun r => done_bind (k r))
namespace Proof.RootKeys
open Hides (Coupled served honestAt repeating run_ruled run_pure)
open ByKit (Link Sessions kitOf links recent)
open AsRun.Proof (bounded loop_eq Told marked_all blind seen)
open Dealing (reads Counts low leak)
open DealingRooted (rooted keys posted opening rebuilt scheduler watching turn_also)
open Turns (each_done)
variable {K : Kits} {T : K.Root} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {D : T.Several X n} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
  {more : ∀ i x rows safeguards, ((D.kits i x).whole budget draw (outset i x) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
  {plan : KeyPlan K.Turn} {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {w : T.Rows} {s : K.Safeguards} {P : T.Provider}
variable (first D budget draw outset more plan w s) in
abbrev derived : Service T.slotFace := ((Kits.Root.slotService D first budget draw outset more w s).derived (blind _ ((D.weights w, s), ·) plan.derivation)).underRule endRule
variable (first D plan seating company P key) in
abbrev linked := (D.fromKeys first plan seating company P key).linking.argument (kitOf key)
theorem rootedTurn (still : ∀ i x kit, ((D.kits i x).service (D.weights w) s kit).Still) (hash : Hash) (now : Sessions Key) (x : Key × Option Request) (τ σ) (rel : FromKeys.Real first D.kits key budget draw outset plan seating company (D.weights w) s P.kits now τ σ)
    (allowed : let kit := kitOf key x.1; x.2.elim (links key now kit < (budget kit).links) fun _ => recent key now kit < (budget kit).batches)
    (seats : ∀ request ∈ x.2, let m := (key x.1).1; let a := alone (key x.1).2 request; ∀ r ≤ seating.bound m a, (company (D.weights w) s m a r)[seating.slot m a r]? = some a) : let E := rooted T key seating (company (D.weights w) s)
    Coupled (AsRun.Proof.turn E ((derived first D budget draw outset more plan w s).world.at hash) now.length x τ) ((honestAt (A := linked first D key plan seating company P) (keys P key) hash).prove σ x ())
      fun a b => b.1 = E.proof now a.1.1 ((E.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ FromKeys.Real first D.kits key budget draw outset plan seating company (D.weights w) s P.kits (now ++ ([(x, b.1)] : Sessions Key)) a.2 b.2 := by
  refine (congrArg (Coupled · _ _) (turn_also (reads key seating (company (D.weights w) s)) ((FromKeys.derived first D.kits budget draw outset plan (D.weights w) s).world.at hash) ..)).mpr ?_
  have := FromKeys.real_turn still hash now x τ σ rel allowed seats
  obtain ⟨_, _ | _⟩ := x <;> exact this
theorem begin_fixed (h x) : fixed h (D.begin x w) = .sample n fun i => (fixed h (D.kits i x).sample).bind fun r => (fixed h (D.files i x w r)).bind fun made => .done (⟨i, r⟩, made) := by
  simp only [Kits.Root.Several.begin, Kits.Provider.drawn, fixed_bind, fixed, Ride.assoc, RandomizedOracleAlgorithm.bind]
theorem three {α β γ γ' δ ε : Type} {A : RandomizedOracleAlgorithm α} {B : α → RandomizedOracleAlgorithm β} {u : α → β → γ} {u' : α → β → γ'} {v : γ → δ} {z : δ → ε} {k : γ' → ε} (e : ∀ r m, z (v (u r m)) = k (u' r m)) :
    (((A.bind fun r => (B r).bind fun m => .done (u r m)).bind fun y => .done (v y)).bind fun y => .done (z y)) = (A.bind fun r => (B r).bind fun m => .done (u' r m)).bind fun y => .done (k y) := by
  simp only [Ride.assoc, RandomizedOracleAlgorithm.bind, e]
theorem untold_run {A α : Type} (E : Derivation (A ⊕ Empty)) (a : RandomizedOracleAlgorithm α) (h) : (Kits.Root.untold E a).run h = (E.derive (fixed h a) [] []).run h := by
  refine (Ride.run_bind ..).trans ((derive_fixed (B := Empty) (t := id) (D := E) h id a (fixed h a) [] [] rfl (done_bind _) _ _ PMF.pure ?_).trans (PMF.bind_pure _))
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl⟩; rfl
variable {inner : T.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
variable (V : (linked first D key plan seating company P).Watcher) (Z : (linked first D key plan seating company P).Environment)
theorem real_start (hash) : let h := endRule.on hash; let x := first.evaluate h; let A := linked first D key plan seating company P; let m := D.weights w
    (realExp A w s V Z).run hash = ((plan.derivation.derive (fixed h (D.begin x w)) [] []).run h).bind fun y => let r := y.1.1; let Q := D.kits r.1 x
    let start := posted P key (fun kit => (Q.releaseModel m r.2 kit).evaluate h) (fun kit => (D.names r.1 x m r.2 kit).evaluate h) y.1.2.2 fun kit => (Q.releaseSafeguard m s r.2 kit).evaluate h
    (idealLoop A (honestAt (keys P key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (fun _ => [], ⟨x, r.1, ⟨m, s, r.2, Q.begin m s r.2, fun _ => 0, 0⟩, y.2⟩)).map some := by
  have made {α : Type} (f : K.Kit → DeterministicOracleAlgorithm α) : (RandomizedOracleAlgorithm.each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
    (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
  simp only [realExp, Argument.withKeys, LinkingByKey.argument, Prover.argument, Prover.linking, Kits.Root.Several.fromKeys, Kits.Steps.fromKeys, Kits.Root.argument, Kits.argument, bind, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.pure_bind,
    run_ruled, Ride.run_bind, Ride.run_step, untold_run, RandomizedOracleAlgorithm.run, made, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
  rfl
variable {R : Relation Key T.Rows K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (DealingRooted.linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
  (begun : ∀ i x, Kits.Root.Begun ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ i x kit, ((D.kits i x).service (D.weights w) s kit).Still) (within : ∀ kit, most kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches)
  (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
include fair few begun still within told
theorem real_eq (hash : Hash) : (CommitAndProve.Preprocessing.realExp (linked first D key plan seating company P) w s V Z).run hash =
    (((derived first D budget draw outset more plan w s).world.experiment (scheduler (P := P) (key := key) seating (company (D.weights w) s) V Z) (watching (P := P) (key := key) seating (company (D.weights w) s) V Z) count).run hash).map fun u => some (rebuilt (P := P) (key := key) seating (company (D.weights w) s) V Z u) := by
  have loop := fun commitment published τ σ rel => loop_eq (A := linked first D key plan seating company P) (rooted T key seating (company (D.weights w) s)) Z ((derived first D budget draw outset more plan w s).world.at hash) (honestAt (keys P key) hash) (fun _ => ())
    (FromKeys.Real first D.kits key budget draw outset plan seating company (D.weights w) s P.kits) (DealingRooted.fewer (P := P) (key := key) Z fair few)
    (fun m => PMF.bind_pure _) (fun now u σ q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, u) (hash q, σ) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (fun v τ σ x chosen rel => rootedTurn still hash v.sessions x τ σ rel (by
        have := (fair v _ chosen).2.2.2.2
        obtain ⟨name, _ | request⟩ := x
        exacts [this.trans_le (within _).1, this.trans_le (within _).2])
      fun request mem r le => (told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem) r le).1)
    (rebuilt (P := P) (key := key) seating (company (D.weights w) s) V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count τ σ
    (Nat.zero_add _) rel fun _ _ _ _ => rfl
  have fresh : Counts key ([] : Sessions Key) (fun _ => []) [] := ⟨rfl, fun _ => ⟨rfl, ⟨rfl, rfl⟩, le_rfl⟩⟩
  let h := endRule.on hash; let x := first.evaluate h; let m := D.weights w
  choose g start heads using fun i => begun i x w s h
  have whole : fixed h (Kits.Root.slotService D first budget draw outset more w s).start = (fixed h (D.begin x w)).bind fun y =>
      .done ((g y.1.1 y.1.2).1, ((g y.1.1 y.1.2).2, y.2.2), low first budget draw outset y.1.1 x (fun _ => []) ((D.kits y.1.1 x).begin m s y.1.2) []) := by
    rw [begin_fixed]
    refine congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => ?_)
    refine (fixed_bind ..).trans ((congrArg (fun z => (fixed h z).bind _) (Kits.Root.start_lift (P := D.one i))).trans ?_)
    erw [fixed_bind h _ first.asExperimentStep, fixed_step]
    refine (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_bind ..).trans (congrArg (RandomizedOracleAlgorithm.bind · _) (start i)))).trans ?_
    exact three fun _ _ => rfl
  have k := derive_fixed (B := ℕ × Option ℕ) (t := ((m, s), ·)) (D := plan.derivation) h _ _ _ [] [] rfl whole
  rw [World.experiment_at, real_start]
  refine Eq.symm ((PMF.map_bind ..).trans ?_)
  simp only [World.at, Service.world, Service.underRule, Service.derived, run_underRule, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine k _ _ _ ?_
  rintro ⟨_, kept, notes⟩ ⟨⟨⟨i, r⟩, made⟩, held⟩ ⟨rfl, e⟩
  obtain rfl : held = (kept, seen ((m, s), ·) notes) := e
  dsimp only
  erw [funext fun kit => (heads i r kit).1, funext fun kit => (heads i r kit).2.1, funext fun kit => (heads i r kit).2.2]
  exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map some) (loop _ _ _ _ ⟨i, x, _, _, [], r, kept, notes, fresh, rfl, rfl⟩))
/-- The distance, against a watcher within the limits of the service. -/
theorem near {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} (fits : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits m.1 m.2 (company (D.weights w) s m a r)) {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk (derived first D budget draw outset more plan w s) (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked first D key plan seating company P) w s V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (DealingRooted.linked P key) ((Kits.Root.seatedByKit P key inner seating count).linked (kitOf key)) w s V Z) T) ≤ error := by
  let F := rebuilt (P := P) (key := key) seating (company (D.weights w) s) V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler (P := P) (key := key) seating (company (D.weights w) s) V Z, watching (P := P) (key := key) seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (marked_all ..)).mpr (fits name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)),
    fun _ _ => bounded _ Z (DealingRooted.fewer (P := P) (key := key) Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked first D key plan seating company P) w s V Z) (fun _ => T) =
      Prob ((derived first D budget draw outset more plan w s).world.experiment (scheduler (P := P) (key := key) seating (company (D.weights w) s) V Z) (watching (P := P) (key := key) seating (company (D.weights w) s) V Z) count) ((fun u => some (F u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few begun still within told hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real]; erw [DealingRooted.ideal_eq (P := P) (key := key) V Z fair few told, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
omit fair few begun still within told
theorem zeroKnowledge (begun : ∀ i x, Kits.Root.Begun ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ w s i x kit, ((D.kits i x).service w s kit).Still) {links N : K.Kit → ℕ} {most parts : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company (D.weights w) s m a r) ∧ Told (tells w s m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (derived first D budget draw outset more plan w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let U := D.fromKeys first plan seating company P key
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks (U.linking.argument (kitOf key)) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) ((U.simulator (Kits.Root.seatedByKit P key inner seating count)).linked (kitOf key))
      fun queries => if queries ≤ most then error else 1 := by
  intro U w s t V Z fair bound
  rw [Prover.sameIdeal]
  refine ⟨?_, DealingRooted.consistent (P := P) (key := key) V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 begun (still _ s) within (fun n r a b i l => (told w s n r a b i l).2) (fun n r a b i l => (told w s n r a b i l).1) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
open Keyed.Proof.Serving (mem_bind mem_pure mem_then mem_done) in
/-- Hashed draws give no step that fresh draws can't give. -/
def nothingNew : (D.fromKeys first plan seating company ((D.dealing seating company).behind first) key).Within := let k := Kits.withinDealing (first := first) (p := D.kits) (key := key) (plan := plan) (seating := seating) (company := company)
  { Begun a b := a.1 = b.1 ∧ k.Begun a.2 b.2
    Rel := k.Rel
    model f _ w a m₀ := by
      obtain ⟨x, m₁, m₂⟩ := mem_bind.1 ((congrArg (a ∈ PMF.support ·) (Serving.run_ruled f _)).mp m₀); obtain ⟨y, m₃, m₄⟩ := mem_bind.1 m₂; obtain ⟨made, m₅, m₆⟩ := mem_bind.1 m₄; obtain ⟨names, m₇, e⟩ := mem_bind.1 m₆
      obtain ⟨z, m₈, e'⟩ := mem_bind.1 m₃; obtain ⟨r, a₁, a₂⟩ := mem_bind.1 (AsRun.Proof.derive_support _ _ _ _ _ _ m₈); obtain ⟨files, a₃, e''⟩ := mem_bind.1 a₂
      clear m₀ m₂ m₃ m₄ m₆ m₈ a₂; obtain rfl := mem_pure.1 e; obtain rfl := mem_pure.1 e'; obtain ⟨_, z⟩ := z; obtain rfl := mem_pure.1 e''
      exact ⟨(files.1, D.weights w, ⟨x, r⟩), mem_then.2 ⟨_, (congrArg (_ ∈ PMF.support ·) (Serving.run_ruled f _)).mpr <| mem_bind.2 ⟨⟨x, r⟩, mem_bind.2 ⟨x, m₁, mem_bind.2 ⟨r, a₁, mem_pure.2 rfl⟩⟩, mem_bind.2 ⟨made, m₅, mem_pure.2 rfl⟩⟩,
        (congrArg (_ ∈ PMF.support ·) (Serving.run_ruled f _)).mpr <| mem_bind.2 ⟨names, m₇, mem_bind.2 ⟨files, a₃, mem_pure.2 rfl⟩⟩⟩, ⟨rfl, rfl⟩, rfl⟩
    safeguards f _ s' st s r a m := by
      obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨σ, v, r, c⟩ := k.safeguards f _ _ s r.2 b m₁
      exact ⟨σ, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, r, c⟩
    prove := k.prove
    renew f _ := k.renew f }
end Proof.RootKeys
end KL.Keyed
