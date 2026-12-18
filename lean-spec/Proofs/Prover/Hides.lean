-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.SealedSpun
import KL.TaggedTroupe
import Proofs.Prover.Leak
import Proofs.Wrapper.Wrap

/-! For any protocol, the page's services show what a public rewriting of the implementation's shows, and so hide as much. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Prover
open Statements
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm Served LinkBudget)
open FlashProve.Compiler (Protocol Strategies LinkStrategies Honest bitsOf besideSetup endRule proofsOnly)
open Proofs.Wrapper (Wrapper SameViews Couples)
open KL.Paths (sealedProofs Sealing Indexing)
open VerifiableInference (Recast)

theorem Coupled.map_right {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {μ ν} {g : β → γ} (c : Coupled R μ ν)
    (h : ∀ a b, R a b → S a (g b)) : Coupled S μ (ν.map g) := by
  simpa only [PMF.map_id] using c.map (S := S) (f := id) (g := g) fun a _ b _ => h a b

theorem Coupled.cast {α β : Type} {R : α → β → Prop} {μ μ' ν ν'} (c : Coupled R μ ν) (a : μ = μ') (b : ν = ν') : Coupled R μ' ν' := a ▸ b ▸ c

section
variable {I : Interface} {A B : Type}

@[reducible] def forClients (sim : ServiceSimulator I A B) : ServiceSimulator I A Unit :=
  { sim with ask := fun s _ _ _ => PMF.pure (none, s) }

/-- Without bit checks the simulator needn't be told the verdicts. -/
theorem zeroKnowledge_forClients {sim : ServiceSimulator I A B} {S : Service I} {a : Batch I.Mode → A} {b : Batch I.Mode → B} {limits ε}
    (z : ZeroKnowledgeBy sim S (fun x => PMF.pure (a x, b x)) limits ε) :
    ZeroKnowledgeBy (forClients sim) S (fun x => PMF.pure (a x, ())) { limits with asks := 0 } ε := by
  intro run
  have steps (N) (adv : Adversary I) : ∀ q seen n u s l l', adv.Bounded q 0 seen →
      ((forClients sim).world (fun x => PMF.pure (a x, ())) N).steps run.scheduler adv n u (s, l) =
        (sim.world (fun x => PMF.pure (a x, b x)) N).steps run.scheduler adv n u (s, l') := by
    induction adv with
    | stop => intros; rfl
    | query i next ih =>
      intro q seen n u s l l' k
      refine (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
      exact congrArg _ (funext fun x => ih _ _ _ _ _ _ _ _ (k.2 _))
    | sample m next ih =>
      intro q seen n u s l l' k
      exact congrArg (PMF.bind _) (funext fun x => ih _ _ _ _ _ _ _ _ (k _))
    | nextBatch next ih =>
      intro q seen n u s l l' k
      cases n with
      | zero => rfl
      | succ n =>
        simp only [World.steps]
        cases run.scheduler u with
        | none => rfl
        | some x =>
          simp only [ServiceSimulator.world, Proofs.Wrapper.bind_is, Proofs.Wrapper.pure_is, PMF.pure_bind, PMF.bind_bind]
          exact congrArg (PMF.bind _) (funext fun x => ih _ _ _ _ _ _ _ _ (k _))
    | ask => intro q seen n u s l l' k; exact absurd k.1 (lt_irrefl 0)
  have e : ((forClients sim).world (fun x => PMF.pure (a x, ())) run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (sim.world (fun x => PMF.pure (a x, b x)) run.batchCount).experiment run.scheduler run.adversary run.batchCount := by
    refine (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    exact congrArg _ (funext fun x => steps _ _ _ _ _ _ _ _ _ (run.bounded _ _))
  dsimp only
  rw [e]
  exact (Proofs.Wrapper.Within.noBitChecks limits).zeroKnowledgeBy z le_rfl run
end

variable {P : HolographicProtocol}

/-- The start also runs a public program and publishes its value. -/
def showing {I : VerifiableInference.Interface} {M Q F S : Type} (R : Recast I M Q F) (more : Commitment → I.Published → VerifiableInference.DeterministicOracleAlgorithm S) : Recast I M (Q × S) F where
  Known := R.Known × S
  start c p := do pure (← R.start c p, ← more c p)
  shows p k := (R.shows p k.1, k.2)
  mode k := R.mode k.1
  back := R.back
  back_mode k := R.back_mode k.1
  file k := R.file k.1
  part := R.part

abbrev shownProofs (Mode : Type) : VerifiableInference.Interface := { sealedProofs Mode KL.Tag ℕ with Published := List SrcFiles × Setups }
abbrev shownTurns (Mode : Type) : VerifiableInference.Interface := (shownProofs Mode).withLinks (List SrcFiles)

section
variable {Mode M W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} (X : Sealing modes) (N : Indexing Mode KL.Tag) (named : M ≃ Mode × KL.Tag) (more : Keyed.More)
/-- What the provider adds, on one copy and with links. -/
abbrev adds := showing (X.recast N named ℕ) fun c l => more c (firstFiles l)
abbrev addsLinked := showing ((X.recast N named ℕ).withLinks (List SrcFiles)) fun c l => more c (firstFiles l)
end

section
variable {I : Interface} {J : VerifiableInference.Interface} (W : Wrapper J I) {Y X : Type}
/-- Behind a first step, whose value is dropped, or shown in part. -/
@[reducible] def _root_.Proofs.Wrapper.Wrapper.under (Y : Type) : Wrapper (J.also Y) I :=
  ⟨W.State, W.mode, W.ask, fun p => W.start p.1, W.input, W.batch, W.part⟩

theorem after_start (first : RandomizedOracleAlgorithm Y) (s : Y → VerifiableInference.Service J) (h) : (VerifiableInference.Service.after first s).start.run h =
    (first.run h).bind fun y => ((s y).start.run h).map fun r => (r.1, (r.2.1, y), ⟨y, r.2.2⟩) := (run_bind' ..).trans (congrArg _ (funext fun _ => run_bind' ..))

theorem couples_under {S : Service I} {first : RandomizedOracleAlgorithm Y} {s : Y → VerifiableInference.Service J} {limits h y} (one : first.run h = PMF.pure y)
    (c : ∃ R, Couples S (W.service (s y)) limits h R) : ∃ R, Couples S ((W.under Y).service (.after first s)) limits h R := by
  obtain ⟨R, c⟩ := c
  refine ⟨fun n a t => ∃ b, t = (⟨y, b.1⟩, b.2) ∧ R n a b, ?_, ?_, ?_⟩
  · have := c.start; rw [Wrapper.Wrapper.run_start] at this ⊢
    erw [after_start, one, PMF.pure_bind, PMF.map_comp]
    exact (this.map (f := id) (g := fun r => (r.1, r.2.1, ⟨y, r.2.2.1⟩, r.2.2.2)) fun a _ b _ k => ⟨k.1, k.2.1, _, rfl, k.2.2⟩).cast (PMF.map_id _) (PMF.map_comp ..)
  · rintro n a _ m l ⟨b, rfl, r⟩ lt ok
    have := c.batch n a b m l r lt ok; rw [Wrapper.Wrapper.run_batch] at this ⊢
    erw [run_bind', PMF.map_bind]; simp only [run_done, PMF.pure_map]
    exact (this.map (f := id) (g := fun r => (r.1, r.2.1, ⟨y, r.2.2.1⟩, r.2.2.2)) fun a _ b _ k => ⟨k.1, k.2.1, _, rfl, k.2.2⟩).cast (PMF.map_id _) (PMF.map_comp ..)
  · rintro n a _ i what ⟨b, rfl, r⟩ lt
    have := c.bitCheck n a b i what r lt; rw [Wrapper.Wrapper.run_bitCheck] at this ⊢
    erw [run_bind', PMF.map_bind]; simp only [run_done, PMF.pure_map]
    exact (this.map (f := id) (g := fun r => (r.1, ⟨y, r.2.1⟩, r.2.2)) fun a _ b _ k => ⟨k.1, _, rfl, k.2⟩).cast (PMF.map_id _) (PMF.map_comp ..)
end

section
variable {Mode : Type} (μ : P.BatchLayout → Mode)

/-- The rewriting for the implementation's service of proofs alone. -/
@[reducible] def plainWrapper : Wrapper (shownProofs Mode) P.interface where
  State := Setups
  mode := μ
  ask _ := ()
  start l := (pageFiles l.2 (firstFiles l.1), l.2)
  input file := some (bitsOf (tagged 9 file.2.1.batch))
  batch setup _ file digest := ((.of file.1, file.2.1.batch), pagePackage setup file.2 digest, setup)
  part setup _ := pageEvidence setup

/-- The rewriting for the implementation's service with links. -/
@[reducible] def linkWrapper : Wrapper (shownTurns Mode) P.interface.withRenewals where
  State := Setups
  mode := Option.map μ
  ask _ := ()
  start l := (pageFiles l.2 (firstFiles l.1), l.2)
  input := turnInput
  batch setup move file digest := (pageTurnFile setup (move.elim 0 P.maxBatchSize) file, pageTurnPackage setup digest file, setup)
  part setup _ := pageEvidence setup

variable {Y : Type}
def plainSimulator (sim : VerifiableInference.ServiceSimulator ((shownProofs Mode).also Y) (List Bool × List ℕ) (List ℕ)) :
    ServiceSimulator P.interface (List (Option ℕ × ℕ)) (List ℕ) :=
  ((plainWrapper μ).under Y).simulator (sim.grading classes)
    (fun _ _ told => (told.map (·.1), told.map (·.1.isSome), told.map (·.2))) fun _ => id

def linkSimulator (sim : VerifiableInference.ServiceSimulator ((shownTurns Mode).also Y)
    (Option (List Bool × List ℕ)) (Option (List ℕ))) : ServiceSimulator P.interface.withRenewals (List (Option ℕ × ℕ)) (List ℕ) :=
  ((linkWrapper μ).under Y).simulator (sim.grading classes)
    (fun move _ told => (told.map (·.1), Option.map (fun _ => (told.map (·.1.isSome), told.map (·.2))) move))
    fun move verdicts => Option.map (fun _ => verdicts) move

end

section
variable {I : VerifiableInference.Interface} {M Q F : Type} (R : Recast I M Q F) (s : VerifiableInference.Service I) (h : Hash)

theorem recast_start : (s.recast R).start.run h = (s.start.run h).map fun y =>
    let k := (R.start y.1 y.2.1).evaluate h; (y.1, R.shows y.2.1 k, k, [], y.2.2) := by
  simp only [VerifiableInference.Service.recast, run_bind', Src.run_step, PMF.pure_bind, run_done]; rfl

theorem recast_batch (σ m l) : ((s.recast R).batch σ m l).run h = ((s.batch σ.2.2 (R.mode σ.1 m) l).run h).map fun y =>
    let z := (R.file σ.1 (R.mode σ.1 m) y.1).evaluate h; (z.1, z.2 ∘ y.2.1, σ.1, σ.2.1 ++ [z.1], y.2.2) := by
  simp only [VerifiableInference.Service.recast, run_bind', Src.run_step, PMF.pure_bind, run_done]; rfl

theorem recast_part (σ i a) : ((s.recast R).part σ i a).run h = ((s.part σ.2.2 i a).run h).map fun y =>
    (σ.2.1[i]?.bind fun f => y.1.map (R.part f), σ.1, σ.2.1, y.2) := by
  simp only [VerifiableInference.Service.recast, run_bind', run_done]; rfl
end

section
variable {Mode M W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} (X : Sealing modes) (N : Indexing Mode KL.Tag) (named : M ≃ Mode × KL.Tag)
  (μ : P.BatchLayout → Mode) (more : Keyed.More) (h : Hash) (c : Commitment) (first : SrcFiles)

theorem start_known (l) : ((adds X N named more).start c l).evaluate h = ((c, firstFiles l, N.run.evaluate h), (more c (firstFiles l)).evaluate h) :=
  (Src.evaluate_bind ..).trans ((Src.evaluate_bind ..).trans (congrArg (·, _) (Src.evaluate_bind ..)))

theorem file_added (p f) : let R := X.recast N named ℕ; let k : R.Known := (c, first, N.run.evaluate h)
    (R.file k (R.mode k (μ p)) f).evaluate h = (added (Keyed.adding X N named μ more h c first) p f, id) := by
  simp only [Sealing.recast, Equiv.apply_symm_apply, Src.evaluate_bind, Src.evaluate_pure, added, Keyed.adding, Sealing.pasted]

theorem file_addedTurn (move f) : let R := (X.recast N named ℕ).withLinks (List SrcFiles); let k : R.Known := (c, first, N.run.evaluate h)
    (R.file k (R.mode k (Option.map μ move)) f).evaluate h = (addedTurn (Keyed.adding X N named μ more h c first) move f, id) := by
  rcases move with _ | p
  · rfl
  rcases f with _ | f | f
  · rfl
  · refine (Src.evaluate_bind ..).trans ?_
    erw [file_added]; exact congrArg (_, ·) Option.map_id
  · rfl

theorem part_new : ((X.recast N named ℕ).withLinks (List SrcFiles)).part = newPart := funext fun | none | some (.inl _) | some (.inr _) => rfl
end

variable {H : HonestProvers P} {secrets : P.Secrets} {Safeguard Verdict Secrets : Type} {Good : P.BatchLayout → Texts → Prop} {x : Secrets}

section
variable {T : ServiceTypes} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {Mode W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} {X : Sealing modes} {N : Indexing Mode KL.Tag} {named : T.Mode ≃ Mode × KL.Tag} {μ : P.BatchLayout → Mode}
  {more : Keyed.More} {honest : Honest protocol Secrets Tape ℕ} {later : LinkStrategies protocol Secrets Tape}
  (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) {h : Hash}
include slot

theorem couples_plain (k : Keyed.RealizesAt H secrets Good x (Keyed.adding X N named μ more (ruledHash h)) honest.toStrategies honest.sample h) {limits : Limits P.BatchLayout}
    (suits : ∀ p requests, limits.admits p requests → ∀ tag, Suits H secrets Good (honest.relation x (named.symm (μ p, tag))) (protocol (named.symm (μ p, tag))).slots p requests) :
    ∃ R, Couples (H.service secrets)
      ((plainWrapper μ).service ((((honest.service x).recast (adds X N named more)).underRule endRule).grading (scoring H secrets.1))) limits h R := by
  refine ⟨fun _ s t => t.1.1.1.2.2 = N.run.evaluate (ruledHash h) ∧
    Related H secrets (Keyed.adding X N named μ more (ruledHash h) t.1.1.1.1 t.1.1.1.2.1) Good x honest.toStrategies h t.2 t.1.2.1 s t.1.2.2, ?_, ?_, ?_⟩
  · rw [Wrapper.Wrapper.run_start]; erw [run_endRuled, recast_start, PMF.map_comp]
    exact (start_coupled (add := Keyed.adding X N named μ more (ruledHash h)) (X := fun _ _ _ => True) (k.mono fun _ _ _ _ k => k.imp fun _ k => ⟨k, trivial⟩)).map_right
      fun a b r => by dsimp only [Function.comp]; erw [start_known X N named]; exact ⟨r.1, r.2.1, rfl, r.2.2.1⟩
  · rintro n s ⟨⟨⟨⟨c, first, _⟩, u⟩, news, t⟩, setup⟩ p requests ⟨⟨⟩, related⟩ _ admitted
    rw [Wrapper.Wrapper.run_batch]; erw [run_endRuled, recast_batch, PMF.map_comp]
    refine (related.batch slot (suits p requests admitted _) _ (by erw [tag_eq]; exact texts_classed ..)).map_right fun a b r => ?_
    dsimp only [Function.comp, showing]; erw [file_added (more := more)]
    exact ⟨r.1, r.2.1, rfl, r.2.2.1⟩
  · rintro n s ⟨⟨k, news, t⟩, setup⟩ i ⟨⟩ ⟨made, related⟩ _
    rw [Wrapper.Wrapper.run_bitCheck]; erw [run_endRuled, recast_part, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨?_, made, related⟩
    dsimp only; rw [related.bitChecks, List.getElem?_zipWith']
    cases news[i]? <;> cases t.2[i]? <;> rfl

/-- The implementation's requests may be scored by any labels that give the page's classes. -/
theorem couples_links (masked : Masked H secrets) (k : Keyed.RealizesLinksAt H secrets Good x (Keyed.adding X N named μ more (ruledHash h)) honest.toStrategies honest.sample later h) (budget)
    {limits : Limits (Option P.BatchLayout)}
    (suits : ∀ p requests, limits.admits (some p) requests → ∀ tag, Suits H secrets Good (honest.relation x (named.symm (μ p, tag))) (protocol (named.symm (μ p, tag))).slots p requests) :
    ∃ R, Couples (H.renewingService budget secrets)
      ((linkWrapper μ).service (((((honest.linkingService later x).within (srcBudget budget)).recast (addsLinked X N named more)).underRule endRule).grading (scoring H secrets.1))) limits h R := by
  refine ⟨fun _ s t => t.1.1.1.2.2 = N.run.evaluate (ruledHash h) ∧
    RelatedLinks H secrets (Keyed.adding X N named μ more (ruledHash h) t.1.1.1.1 t.1.1.1.2.1) Good x honest.toStrategies later h t.2 t.1.2.1 s t.1.2.2, ?_, ?_, ?_⟩
  · rw [Wrapper.Wrapper.run_start]; erw [run_endRuled, recast_start, PMF.map_comp]
    exact (startLinks_coupled budget (add := Keyed.adding X N named μ more (ruledHash h)) (X := fun _ _ _ => True) (k.mono fun _ _ _ _ k => k.imp fun _ k => ⟨k.1, k.2, trivial⟩)).map_right
      fun a b r => by dsimp only [Function.comp]; erw [start_known X N named]; exact ⟨r.1, r.2.1, rfl, r.2.2.1⟩
  · rintro n s ⟨⟨⟨⟨c, first, _⟩, u⟩, news, t⟩, setup⟩ move requests ⟨⟨⟩, related⟩ _ admitted
    rw [Wrapper.Wrapper.run_batch]; erw [run_endRuled, recast_batch, PMF.map_comp]
    have modes : (addsLinked X N named more).mode ((c, first, N.run.evaluate (ruledHash h)), u) (move.map μ) =
      move.map (Keyed.adding X N named μ more (ruledHash h) c first).mode := by cases move <;> rfl
    have := related.batch budget slot masked (move := move) (requests := requests) (fun p e => suits p requests (Option.mem_def.1 e ▸ admitted) _)
      ((requests.map srcRequest).map ((scoring H secrets.1).tag (move.map μ))) fun e => by erw [tag_eq]; exact texts_classed ..
    rw [← modes] at this
    refine this.map_right fun a b r => ?_
    dsimp only [Function.comp, showing]; erw [file_addedTurn (more := more)]
    exact ⟨r.1, r.2.1 _ fun i e => congrArg (Option.elim · _ h) (Option.mem_def.1 e), rfl, r.2.2⟩
  · rintro n s ⟨⟨k, news, t⟩, setup⟩ i ⟨⟩ ⟨made, related⟩ _
    obtain ⟨e, ours, theirs⟩ := related.bitCheck budget i
    rw [Wrapper.Wrapper.run_bitCheck, ours]; erw [run_endRuled, recast_part, theirs, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨?_, made, related⟩
    dsimp only [showing]; erw [part_new]
end

theorem gradedAfter {X : Type} {J : VerifiableInference.Interface} {A B C} {first : RandomizedOracleAlgorithm X} {s : X → VerifiableInference.Service J}
    {sim : VerifiableInference.ServiceSimulator (J.also X) A B} {leak error} {limits : VerifiableInference.Limits J.Mode} (labels : VerifiableInference.Labels J.Mode C)
    (zk : VerifiableInference.ZeroKnowledgeBy sim (.after first s) leak limits error) {admits}
    (keeps : ∀ mode requests, admits mode requests → limits.admits mode (requests.map (labels.tag mode))) (clean : ∀ m r, labels.Clean m r) :
    VerifiableInference.ZeroKnowledgeBy (sim.grading labels.toCarrier) (.after first fun x => (s x).grading labels) (labels.leak leak) { limits with admits } error :=
  Eq.mp (congrArg (VerifiableInference.ZeroKnowledgeBy _ · _ _ _) (show VerifiableInference.Service.onRequests (I := J.also X) labels.tag (.after first s) = .after first fun x => (s x).onRequests labels.tag from rfl))
    (FlashProve.Grading.zeroKnowledge (I := J.also X) labels (limits := limits) (grading := { limits with admits }) ⟨rfl, rfl, rfl, keeps⟩ (fun _ _ _ _ _ => clean ..) zk)

section
variable {Mode Y : Type} {μ : P.BatchLayout → Mode} {relation : Mode → List Token → List Token → Prop} {reports : Mode → List VerifiableInference.ClientRequest → List ℕ}
  {admits : P.BatchLayout → List ClientRequest → Prop} {admits' : Mode → List VerifiableInference.ClientRequest → Prop}
  (related : ∀ p requests, admits p requests → ∀ text ∈ H.scored secrets.1 requests, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2)
  (verdicts : ∀ p requests, admits p requests → reports (μ p) (classed H secrets.1 requests) =
    (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)))
  (widest : Widest P secrets.1)
include related verdicts widest

theorem leaks_plain (b : Batch P.BatchLayout) (a : admits b.mode (b.members.map (·.1))) : (scoring H secrets.1).leak (tellsOf relation reports) ((plainWrapper μ).srcBatch b) =
    (H.leakWithBits secrets b).map fun x => ((x.1.map (·.1), x.1.map (·.1.isSome), x.1.map (·.2)), x.2) := by
  unfold VerifiableInference.Labels.leak HonestProvers.leakWithBits
  erw [tells_eq H secrets.1 widest b (μ b.mode) (related _ _ a), labels_eq H secrets.1 b (μ b.mode), verdicts _ _ a]
  simp only [PMF.pure_map]

theorem leaks_links : ∀ b : Batch (Option P.BatchLayout), b.mode.elim (b.members.map (·.1) = []) (admits · (b.members.map (·.1))) →
    (scoring H secrets.1).leak (VerifiableInference.leakWithLinks (tellsOf relation reports)) ((linkWrapper μ).srcBatch b) =
    (H.renewingLeak secrets b).map fun x => ((x.1.map (·.1), Option.map (fun _ => (x.1.map (·.1.isSome), x.1.map (·.2))) b.mode), Option.map (fun _ => x.2) b.mode) := by
  rintro ⟨_ | p, members⟩ a
  · obtain rfl : members = [] := List.map_eq_nil_iff.1 a
    show (PMF.pure _).map _ = (PMF.pure _).map _
    simp only [PMF.pure_map]; rfl
  · show ((tellsOf relation reports ((scoring H secrets.1).batch ⟨μ p, srcMembers members⟩)).map _).map _ = (PMF.pure _).map _
    erw [tells_eq H secrets.1 widest ⟨p, members⟩ (μ p) (related _ _ a), labels_eq H secrets.1 ⟨p, members⟩ (some (μ p)), verdicts _ _ a]
    simp only [PMF.pure_map]; rfl

omit related verdicts widest in
theorem fits_links (admitted : ∀ p requests, admits p requests → admits' (μ p) (classed H secrets.1 requests)) : ∀ (m : Option P.BatchLayout) l, m.elim (l = []) (admits · l) →
    (VerifiableInference.Limits.withLinks ⟨admits', 0, 0, 0⟩).admits (m.map μ) ((l.map srcRequest).map ((scoring H secrets.1).tag (m.map μ))) := by
  rintro (_ | p) l a
  · obtain rfl : l = [] := a
    rfl
  · exact (congrArg (admits' (μ p)) (tag_eq H secrets.1 (some (μ p)) l)).mpr (admitted p l a)

variable (admitted : ∀ p requests, admits p requests → admits' (μ p) (classed H secrets.1 requests)) {batches queries bitChecks : ℕ} {ε : ℝ≥0∞}
  {first : RandomizedOracleAlgorithm Y} {y : Hash → Y} (one : ∀ h, first.run h = PMF.pure (y h))
include admitted one

theorem hides_plain {s : Y → VerifiableInference.Service (shownProofs Mode)}
    (c : ∀ h, ∃ R, Couples (H.service secrets) ((plainWrapper μ).service ((s (y h)).grading (scoring H secrets.1))) ⟨admits, batches, queries, bitChecks⟩ h R) {sim}
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after first s) (tellsOf relation reports) ⟨admits', batches, queries + batches, bitChecks⟩ ε) :
    ZeroKnowledgeBy (plainSimulator μ sim) (H.service secrets) (H.leakWithBits secrets) ⟨admits, batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_under _ (s := fun y => (s y).grading (scoring H secrets.1)) (one h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := gradedAfter (scoring H secrets.1) z (admits := fun m l => admits' m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  exact Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fun p l a => (congrArg (admits' (μ p)) (tag_eq H secrets.1 (μ p) l)).mpr (admitted p l a), le_rfl, le_rfl, .inl le_rfl⟩
    (leaks_plain related verdicts widest) z

theorem hides_links {budget} {s : Y → VerifiableInference.Service (shownTurns Mode)}
    (c : ∀ h, ∃ R, Couples (H.renewingService budget secrets) ((linkWrapper μ).service ((s (y h)).grading (scoring H secrets.1)))
      ⟨fun move requests => move.elim (requests = []) (admits · requests), batches, queries, bitChecks⟩ h R) {sim}
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after first s) (VerifiableInference.leakWithLinks (tellsOf relation reports)) (.withLinks ⟨admits', batches, queries + batches, bitChecks⟩) ε) :
    ZeroKnowledgeBy (linkSimulator μ sim) (H.renewingService budget secrets) (H.renewingLeak secrets)
      ⟨fun move requests => move.elim (requests = []) (admits · requests), batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_under _ (s := fun y => (s y).grading (scoring H secrets.1)) (one h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := gradedAfter (scoring H secrets.1) z
    (admits := fun m l => (VerifiableInference.Limits.withLinks ⟨admits', 0, 0, 0⟩).admits m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  exact Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fits_links admitted, le_rfl, le_rfl, .inl le_rfl⟩ (leaks_links related verdicts widest) z
end

end Proofs.Prover
