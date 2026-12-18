-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublishedBitsKit.lean: zero knowledge at every request with the revealed bits told, from index privacy on requests with bits. After KL/PublishedKit. -/
import KL.PublishedKit
noncomputable section
namespace KL.Published
open VerifiableInference AtEveryRequest FlashProve.Compiler
open CommitAndProve (AdvVerifier idealLoop realLoop)
section
variable {P Q : Type} (C : View P → Option Request) (told : Request → Option ℕ) (empty : P) (words : List Token)
abbrev outcome (r : Request) : Outcome := if (told r).isSome then .served else .refused
/-- The simulator that is told the bits of a served request, and nothing on a refused one. Below, the bits are the prompt's first word. -/
def givenBits (S : CommitAndProve.Simulator 256 Q Commitment Request P) : SimulatorWithLeakage Q (Option ℕ) P :=
  ⟨S.St, S.init, S.answer, fun s r bits => bits.elim (PMF.pure (empty, s)) fun b => S.prove s (b :: (words ++ r.1), r.2)⟩
variable (G : Inside P → View P)
def picksBits : CommitAndProve.ViewEnv 256 Commitment Request Unit P := fun i => (C (outer G i)).bind fun r => (told r).map fun b => ((b :: (words ++ r.1), r.2), ())
theorem stepsBits (S : CommitAndProve.Simulator 256 Q Commitment Request P) (V : MaliciousVerifier P) : ∀ n m o (i : Inside P) (s : S.St), n ≤ m → o.queryLog = i.trace →
    (∀ ps qs rs, G ⟨i.ivk, i.sessions ++ ps, i.trace ++ qs, i.coins ++ rs⟩ = replay C (outcome told) empty V n o ps qs rs) →
    AtEveryRequest.simulatedSteps (givenBits empty words S) told C V n o s = (idealLoop S (picksBits C told words G) (inner C (outcome told) empty V n o) m i s).map (outer G) := by
  have here {o : View P} {i : Inside P} (log : o.queryLog = i.trace) (e : G ⟨i.ivk, i.sessions ++ [], i.trace ++ [], i.coins ++ []⟩ = o) : outer G i = o := by
    simp only [List.append_nil] at e; rw [outer, show G i = o from e, ← log]
  induction V with
  | «stop» => intro n m o i s _ log e; rw [inner, idealLoop, PMF.pure_map, here log (e ..)]; rfl
  | query x k ih =>
    intro n m o i s le log e; rw [inner, idealLoop, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun a => ih a.1 _ _ _ _ _ le (congrArg (· ++ _) log) fun ps qs rs => by simpa [replay] using e ps ((x, a.1) :: qs) rs)
  | sample b k ih =>
    intro n m o i s le log e; rw [inner, idealLoop, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun a => ih a _ _ _ _ _ le log fun ps qs rs => by simpa [replay] using e ps qs (a.val :: rs))
  | requestProof k ih =>
    rintro (_ | n) m o i s le log e
    · rw [inner, idealLoop, PMF.pure_map, here log (e ..)]; rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
    rw [inner, AtEveryRequest.simulatedSteps]; simp only [replay] at e
    cases c : C o with
    | none => rw [c] at e; rw [Option.elim_none, idealLoop, PMF.pure_map, here log (e ..)]
    | some r =>
      simp only [c, Option.elim_some] at e ⊢
      rcases t : told r with _ | b
      · have y : ¬outcome told r = .served := by simp [outcome, t]
        simp only [if_neg y] at e ⊢
        simp only [givenBits, Option.elim_none, PMF.pure_bind]
        exact ih r _ _ _ _ _ _ (by omega) log e
      · have y : outcome told r = .served := by simp [outcome, t]
        simp only [if_pos y] at e ⊢
        have z : picksBits C told words G i = some ((b :: (words ++ r.1), r.2), ()) := by simp [picksBits, here log (e ..), c, t]
        rw [idealLoop, z]; simp only [givenBits, Option.elim_some, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun a => ih r a.1 _ _ _ _ _ (by omega) log fun ps qs rs => by simpa using e (((b :: (words ++ r.1), r.2), a.1) :: ps) qs rs)
end
variable {A : ArgumentSystem} {words : List Token} {model : A.Weights → List Token → Option Token} {empty : A.Proof} {prove verify}
theorem steps_withBits (h w r C) {told : Request → Option ℕ} (runs : ∀ x, (prove w r (words ++ x.1) x.2).run h = (told x).elim (PMF.pure empty) fun b => (A.prove w r (b :: (words ++ x.1)) x.2).run h) (V : MaliciousVerifier A.Proof) :
    ∀ n o, (realSteps (behind { A with prove, verify } words model) C w r V n o).run h = AtEveryRequest.simulatedSteps (givenBits empty words (honestAt A h w)) told C V n o r := by
  induction V with
  | «stop» => intro _ _; rfl
  | query x k ih =>
    intro n o; rw [AtEveryRequest.simulatedSteps]
    exact (ih ..).trans (PMF.pure_bind (h x, r) fun out => AtEveryRequest.simulatedSteps (givenBits empty words (honestAt A h w)) told C (k out.1) n { o with queryLog := o.queryLog ++ [(x, out.1)] } out.2).symm
  | sample b k ih => intro n i; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  | requestProof k ih =>
    rintro (_ | n) o; · rfl
    rw [realSteps, AtEveryRequest.simulatedSteps]; cases C o with
    | none => rfl
    | some x =>
      simp only [through_run_bind, ih, runs]
      cases told x
      · simp only [givenBits, Option.elim_none, PMF.pure_bind]
      · simp only [givenBits, Option.elim_some, honestAt, PMF.bind_map]; rfl
theorem everyRequestWithBits {claim S ζ} {told : A.Weights → Request → Option ℕ} (hides : CommitAndProve.HasStrongIndexPrivacyWith (A.asRelation claim) A.asArgument S ζ)
    (serves : ∀ w x, ∀ b ∈ told w x, claim w (b :: (words ++ x.1)) x.2) (runs : ∀ h w r x, (prove w r (words ++ x.1) x.2).run h = (told w x).elim (PMF.pure empty) fun b => (A.prove w r (b :: (words ++ x.1)) x.2).run h) :
    ZeroKnowledgeWhereBy (behind { A with prove, verify } words model) (givenBits empty words S) (fun _ => True) told ζ := by
  intro w C _ q V n few
  let G (i : Inside A.Proof) := replay C (outcome (told w)) empty (V i.ivk) n ⟨i.ivk, [], [], []⟩ i.sessions i.trace i.coins
  obtain ⟨near, same⟩ := hides w (picksBits C (told w) words G) (fun i x _ e => by
    obtain ⟨r, -, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨b, m, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact serves w r b m) q (fun c => inner C (outcome (told w)) empty (V c) n ⟨c, [], [], []⟩) n fun c => inner_bound _ _ _ _ _ _ _ (few c)
  have ideal : AtEveryRequest.simulatedExperiment (behind { A with prove, verify } words model) (givenBits empty words S) told V C w n =
      (CommitAndProve.idealExp (A.asRelation claim) S (fun c => inner C (outcome (told w)) empty (V c) n ⟨c, [], [], []⟩) (picksBits C (told w) words G) w n).map (outer G) :=
    (congrArg (PMF.bind _) (funext fun a : Commitment × S.St => stepsBits C (told w) empty words G S (V a.1) n n _ ⟨a.1, [], [], []⟩ a.2 le_rfl rfl fun _ _ _ => rfl)).trans (PMF.map_bind ..).symm
  have real (E) : Prob (realExperiment (behind { A with prove, verify } words model) V C w n) E =
      CommitAndProve.Pr (CommitAndProve.realExp A.asArgument (fun c => inner C (outcome (told w)) empty (V c) n ⟨c, [], [], []⟩) (picksBits C (told w) words G) w n) fun _ => outer G ⁻¹' E := by
    refine MeasureTheory.lintegral_congr fun h => .trans (congrArg (eventProbability · E) ?_) (eventProbability_map ..)
    simp only [realExperiment, CommitAndProve.realExp, CommitAndProve.run_bind, bind, through_run_bind, through_run_step, PMF.pure_bind, PMF.map_bind]
    simp only [ArgumentSystem.asArgument, RandomizedOracleAlgorithm.run_toCommitAndProve, bind, through_run_bind, through_run_step, PMF.pure_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => (steps_withBits (A := A) h w r C (runs h w r) ..).trans ((stepsBits C (told w) empty words G (honestAt A h w) _ n n _ ⟨_, [], [], []⟩ r le_rfl rfl fun _ _ _ => rfl).trans ?_))
    rw [← loop_honest]; simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  rw [ideal]
  refine ⟨iSup_le fun E => ?_, (eventProbability_map ..).trans same⟩
  rw [real, eventProbability_map]; exact (le_iSup _ (outer G ⁻¹' E)).trans near
/-- It works out what it isn't told from the request and a smaller value. -/
def working {Q T T' P : Type} (S : SimulatorWithLeakage Q T P) (f : Request → T' → T) : SimulatorWithLeakage Q T' P := ⟨S.State, S.start, S.answerQuery, fun s r t => S.simulateProof s r (f r t)⟩
theorem toldLess {T T' : Type} {B : ArgumentSystem} {S : SimulatorWithLeakage B.PublicParameters T B.Proof} {told ζ} {told' : B.Weights → Request → T'} {f} (hides : ZeroKnowledgeWhereBy B S (fun _ => True) told ζ)
    (same : ∀ w r, told w r = f r (told' w r)) : ZeroKnowledgeWhereBy B (working S f) (fun _ => True) told' ζ := fun w C picks q V n few => by
  have steps (U : MaliciousVerifier B.Proof) : ∀ n o (s : S.State), AtEveryRequest.simulatedSteps (working S f) (told' w) C U n o s = AtEveryRequest.simulatedSteps S (told w) C U n o s := by
    induction U with
    | «stop» => intro _ _ _; rfl
    | query x k ih | sample b k ih => intro n o s; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
    | requestProof k ih =>
      rintro (_ | n) o s; · rfl
      rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps]; cases C o with
      | none => rfl
      | some r => simp only [same]; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  rw [show AtEveryRequest.simulatedExperiment B (working S f) told' V C w n = AtEveryRequest.simulatedExperiment B S told V C w n from congrArg (PMF.bind _) (funext fun a : Commitment × S.State => steps ..)]
  exact hides w C picks q V n few
/-- A verifier that takes more with each proof, and says yes only where the given one does, is as sound. -/
theorem sound_richer {P : Type} {e claim ε} (part : P → A.Proof) {prove} {verify : Commitment → List Token → List Token → P → DeterministicOracleAlgorithm Bool} (k : SoundForWith A e claim ε)
    (imp : ∀ h c p o π, (verify c p o π).evaluate h = true → (A.verify c p o (part π)).evaluate h = true) : SoundForWith { A with Proof := P, prove, verify } e claim ε := fun a b St c d p q => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k a b St c d (fun s => (p s).bind fun x => .done (x.1, x.2.1, part x.2.2)) fun s => ManyProofsKit.qb_bind (n := 0) (q s) fun _ => by exact trivial)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact ManyProofsKit.ep_bind_le fun x => ManyProofsKit.ep_bind_le fun y => ManyProofsKit.ep_pure_le (And.imp_left (imp _ _ _ _ _))
theorem binds_richer {P : Type} {e ε prove verify} (k : BindsWith A e ε) : BindsWith { A with Proof := P, prove, verify } e ε := k
end KL.Published
