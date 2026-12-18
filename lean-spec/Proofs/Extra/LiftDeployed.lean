-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Deployments
import Proofs.Earlier.Core
import Proofs.Extra.LiftAhead
import Proofs.Extra.LiftLazy

/-! The prover of a deployment acts as one that makes all parts at the start. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
/-- The games below allow searches. Systems have none. -/
abbrev Statements.SharingMap.searches (_ : Statements.SharingMap) : ℕ := 0
def Statements.KeyedSystem.Secrets.records {z : Statements.KeyedSystem} (_ : z.Secrets) : Unit := ()
namespace Proofs.Extra.Lift.Deployed
open Statements Proofs.Core.At Function
variable (z : KeyedSystem) (H : z.Provers) (secrets : Set z.Secrets) (Fits : ∀ i, (z.iop i).Provability)

abbrev Answer : Type := Commitment × StepAnswer
abbrev Keys : Type := ∀ i, (z.iop i).Keys
/-- The strings of all servers, and the answers for all ties and searches. -/
abbrev Published : Type := (Fin z.batchProvers ⊕ Fin z.judges → Commitment × ProofStrings) × (Fin z.comparisons → Answer) × (Fin z.searches → Answer)
abbrev server (i) := (z.component i).translated.batchProver (z.component i).IsValid (H.provers i) (z.component i).bound .univ

def showing : Showing (Published z) (Σ i, DisclosedStep (z.iop i)) z.Step (Commitment × ProofStrings) StepAnswer Answer (fun i => DisclosedStep (z.iop i)) z.comparisons z.searches :=
  ⟨fun | .start i => .start i | .prove i t => .serve i t | .compare e => .tie e, Sigma.mk, id, fun c => (c.1, c.2, []), fun c a => (c.1, a)⟩
variable {z}
def released (x : z.Secrets) (j : Fin z.references) : RandomizedAlgorithm (CommitOutput × H.Tape) := do
  let (committer, ρ) ← H.committer j (x.reference j)
  let salts ← drawSalts 32
  pure (← withWorkFallback ((z.comparison (z.committing j)).safeguard.commitOutput true false [] (x.reference j) committer salts salts), ρ)
def tied (x : z.Secrets) (e) (made : (Commitment × ProofStrings) × (H.provers (.inl (z.batchProverOf e))).Memory) (master : CommitOutput × H.Tape) : RandomizedAlgorithm Answer := do
  let releases := (made.2.2.2.2.1.1, master.1)
  let online ← H.onlineProver e made.2 (x.reference _) master.2
  let (batch, readers) ← withWorkFallback ((z.comparison e).proveBatch (H.batchLayout e) {} releases [(emptyRequest.score :: emptyRequest.prompt, emptyRequest.output)] online (← drawSalts 40))
  pure (made.1.1, { publishedStrings none releases with batch }, [readers 0])
def searched (_ : z.Secrets) (k : Fin z.searches) : RandomizedAlgorithm Answer := k.elim0
def started (x : z.Secrets) (shared : H.Shared) : RandomizedAlgorithm (∀ i, (Commitment × ProofStrings) × (H.provers i).Memory) := let first i := (H.provers i).startBatchProver (x.own i) (H.use shared i)
  (inOrder fun i => first (.inl i)) >>= fun a => (inOrder fun j => first (.inr j)) >>= fun b => pure (Sum.rec a b)

/-- **It makes all at the start**: shared randomness, services, judges, masters, ties, searches. -/
def eager (run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun _ A => A) : StatefulProver (Keys z) (Published z) (Σ i, DisclosedStep (z.iop i)) StepAnswer where
  Secrets := secrets
  Witness := List ProofRequest
  State := ∀ i, (H.provers i).Memory
  start _ x := H.draw >>= fun a => started H x a >>= fun g => (inOrder fun j => run j (released H x j)) >>= fun m => (inOrder fun e => tied H x e (g _) (m (z.referenceOf e))) >>= fun p =>
    inOrder (searched x.1) >>= fun s => pure (((g · |>.1), p, s), (g · |>.2))
  prove keys s y u := (server z H y.1).prove (keys _) (s _) y.2 u >>= fun r => pure (r.1, update s y.1 r.2)
  Admits x earlier y u := (server z H y.1).Admits ⟨x.1.own _, trivial⟩ (earlier.filterMap fun ⟨j, t⟩ => if h : j = y.1 then some (h ▸ t) else none) y.2 u ∧
    ∀ batch ∈ y.2, (z.component y.1).isRestricted ((z.iop y.1).indexOf batch.1) → Fits y.1 (x.1.own _) batch.1 u

abbrev making (x : z.Secrets) (keys : Keys z) (run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun _ A => A) : Making (List ProofRequest) (Commitment × ProofStrings) StepAnswer Answer (fun i => DisclosedStep (z.iop i)) z.comparisons z.searches :=
  ⟨H.Shared, CommitOutput × H.Tape, fun i => (H.provers i).Memory, z.references, fun e => .inl (z.batchProverOf e), z.referenceOf, H.draw, fun a i => (H.provers i).startBatchProver (x.own i) (H.use a i),
    fun j => run j (released H x j), tied H x, searched x, fun i => (server z H i).prove (keys i)⟩

variable {run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape)}
theorem prove_eq (x keys s t u) : (z.prover H secrets Fits run).prove keys (x, s) t u = (fun r => (r.1, x, r.2)) <$> (making H x keys run).turn (showing z) s ((showing z).move t) u := by
  obtain ⟨a, b, latest, r⟩ := s
  cases t <;> simp only [KeyedSystem.prover, showing, Making.turn, tied, searched, map_bind, map_pure, bind_assoc, pure_bind] <;> rfl

theorem acts (x keys k h) : ((showing z).layer (Keys z)).Acts (Z := eager H secrets Fits run) (Z' := z.prover H secrets Fits run) (fun _ _ u => some u) x x keys k h := by
  refine late_acts (showing z) (Z := eager H secrets Fits run) (Z' := z.prover H secrets Fits run) (making H x.1 keys run) id (x.1, ·) id (started H x.1) (fun a => firsts_both ((making H x.1 keys run).first a) h) (RandomizedAlgorithm.run_bind ..)
    (fun _ _ _ => (congrArg _ (prove_eq ..)).trans (RandomizedAlgorithm.run_map ..)) rfl
    (fun _ _ _ _ => RandomizedAlgorithm.run_bind ..) ?_
  rintro l t u ok once m
  obtain ⟨t', old, e⟩ := List.mem_map.1 m
  obtain rfl : t' = t := by cases t <;> cases t' <;> cases e <;> rfl
  cases t'
  iterate 2 obtain ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ := once
  all_goals exact ok old

theorem own_turns (i) (l : List z.Step) : (l.filterMap (showing z).pass).filterMap (fun ⟨j, t⟩ => if h : j = i then some (h ▸ t) else none) = l.filterMap (·.at i) := by
  rw [List.filterMap_filterMap]; exact List.filterMap_congr fun t _ => by cases t <;> rfl

theorem fair (x keys) {k' k} (le : k' ≤ k) : ((showing z).layer (Keys z)).Fair (fun _ _ u => some u) keys ((z.prover H secrets Fits run).Admits x) ((eager H secrets Fits run).Admits x) k' k (showing z).Inv :=
  (showing z).fair id le fun l t u y ok e => by
    obtain _ | ⟨i, t⟩ | _ | _ := t <;> cases e
    exact ⟨(own_turns i l).symm ▸ ok.1, ok.2⟩

omit H secrets Fits run in
/-- **Zero knowledge**, with the same error. -/
theorem hides {ι : Type} {z : ι → KeyedSystem} {H : ∀ a, (z a).Provers} {secrets : ∀ a, Set (z a).Secrets} {Fits : ∀ a i, ((z a).iop i).Provability}
    {index : ∀ a, DeterministicAlgorithm (Option (Keys (z a)))} {S : ∀ a, StatefulSimulator (Keys (z a)) (Published (z a)) (Σ i, DisclosedStep ((z a).iop i)) StepAnswer} {N ζ} {run : ∀ a, _}
    (zk : StatefulProver.ZeroKnowledge index (fun a => eager (H a) (secrets a) (Fits a) (run a)) S N ζ) :
    StatefulProver.ZeroKnowledge index (fun a => (z a).prover (H a) (secrets a) (Fits a) (run a)) (fun a => ((showing (z a)).layer _).simulator (S a)) N ζ :=
  hides_behind (fun a => a) (Z' := fun a => (z a).prover (H a) (secrets a) (Fits a) (run a)) (fun a => (showing (z a)).layer (Keys (z a))) zk id (fun _ _ => le_rfl) fun a x keys _ => ⟨x, _, _, fair (H a) (secrets a) (Fits a) x keys le_rfl, fun h _ => acts (H a) (secrets a) (Fits a) x keys _ h⟩
theorem hidesAhead {index S n k ε} (zk : (eager H secrets Fits run).ZeroKnowledgeAhead index S n k ε) :
    (z.prover H secrets Fits run).ZeroKnowledgeAhead index (((showing z).layer (Keys z)).answering ((), ·) S) n k ε :=
  hidesAhead_behind _ _ (fun _ => rfl) zk fun x => ⟨x, _, _, fun keys => fair _ _ _ x keys le_rfl, fun h => acts _ _ _ x _ _ h⟩

theorem under {n k} (session : (z.prover H secrets Fits run).Session n k) {S T ε keys}
    (each : ∀ below : (eager H secrets Fits run).Session n k, below.secrets = session.secrets → Under T (below.real keys).run (ideal S below keys).run ε) :
    Under T (session.real keys).run (ideal (((showing z).layer _).simulator S) session keys).run ε := fun E => by
  let fine := fair (run := run) H secrets Fits session.secrets keys (le_refl k)
  have event {α β : Type} {p : PMF α} {q : PMF (β × α)} {P : α → Prop} {E : Set β} (e : p.map P = q.map (·.1 ∈ E)) : (q.map (·.1)).toOuterMeasure E = p.toOuterMeasure {a | P a} := by
    simpa only [PMF.toOuterMeasure_map_apply] using! (congrArg (PMF.toOuterMeasure · {won | won}) e).symm
  let play := Layer.play (Z := eager H secrets Fits run) session fine
  simp only [fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_real (Z := eager H secrets Fits run) session fine (acts _ _ _ _ _ _ h))).trans (event (play.real_pad keys h E)),
    fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_ideal (Z := eager H secrets Fits run) session fine S)).trans (event (play.ideal_pad S keys h E))]
  exact each (play.pad E).session rfl _

/-- **Each real view is made of one with the prover that makes all at the start.** -/
theorem beneath {n k} (session : (z.prover H secrets Fits run).Session n k) (keys h) : ∀ v ∈ ((session.real keys).run h).support,
    ∃ below : (eager H secrets Fits run).Session n k, below.secrets = session.secrets ∧ ∃ w ∈ ((below.real keys).run h).support,
      (∀ i a, (.start i, a) ∈ v.proofs → a = ((w.key.1 i).1, (w.key.1 i).2, [])) ∧ (∀ i t a, (.prove i t, a) ∈ v.proofs → a.1 = (w.key.1 i).1) ∧
      (∀ e a, (.compare e, a) ∈ v.proofs → a = w.key.2.1 e) ∧
      ∀ i, (v.proofs.filterMap fun (turn, _, answer) => (turn.at i).map (·, answer)) = w.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none := fun v m => by
  obtain ⟨below, e, w, seen, -, -, -, _, rfl, all, a, b, c⟩ := Layer.beneath session (fair H secrets Fits session.secrets keys le_rfl) (acts ..) v m
  refine ⟨below, e, w, seen, ?_⟩
  rw [a, b]
  refine ⟨fun _ _ m => ?_, fun _ _ _ m => ?_, fun _ _ m => ?_, fun i => ?_⟩
  iterate 3 obtain ⟨⟨_, _ | _⟩, -, ⟨⟩⟩ := List.mem_map.1 m <;> rfl
  rw [List.filterMap_map, List.filterMap_filterMap]
  refine List.filterMap_congr fun ⟨t, π⟩ m => ?_
  have := c _ m
  obtain _ | ⟨j, t⟩ | _ := t <;> cases π <;> cases this <;> try rfl
  by_cases d : j = i
  · subst d; simp [KeyedSystem.Step.at, showing, Showing.pass, Showing.answer]
  · simp [KeyedSystem.Step.at, showing, Showing.pass, d]

end Proofs.Extra.Lift.Deployed
