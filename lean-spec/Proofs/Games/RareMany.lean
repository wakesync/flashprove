-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Requests
import Proofs.Earlier.ManyProofs
import Proofs.Games.Rare

/-! The normal form `RareMany` of the games in which the adversary sends many messages. -/

noncomputable section
open scoped ENNReal
open Statements
namespace Proofs.Games
variable {α C M M' R R' : Type} {ε ε' : ℕ → ℕ → ℝ≥0∞}

/-- The messages that an adversary sends. -/
def play (h : Hash) (reply : M → R) : AdaptiveAdversary M R → PMF (List M)
  | .stop => PMF.pure []
  | .query i k => play h reply (k (h i))
  | .sample n k => (PMF.uniformOfFintype (Fin (n + 1))).bind fun x => play h reply (k x)
  | .send m k => (play h reply (k (reply m))).map (m :: ·)

theorem run_adaptive (h : Hash) (replyTo : M → DeterministicAlgorithm R) (a : AdaptiveAdversary M R) : (a.run replyTo).run h =
    (play h (fun m => (replyTo m).evaluate h) a).map (List.map fun m => (m, (replyTo m).evaluate h)) := by
  induction a with
  | stop => (conv_rhs => rw [play, PMF.pure_map]); rfl
  | query i k ih => exact ih _
  | sample n k ih => simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run, play, PMF.map_bind, ih]
  | send m k ih =>
    simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, ih, play,
      PMF.map_comp, PMF.bind_map]
    rfl

def translate (f : M → M') (g : M → R' → R) : AdaptiveAdversary M R → AdaptiveAdversary M' R'
  | .stop => .stop
  | .query i k => .query i fun x => translate f g (k x)
  | .sample n k => .sample n fun x => translate f g (k x)
  | .send m k => .send (f m) fun r => translate f g (k (g m r))

theorem bound_translate (f : M → M') (g : M → R' → R) {a : AdaptiveAdversary M R} {n k} (b : a.Bound n k) : (translate f g a).Bound n k := by
  induction a generalizing n k with
  | stop => trivial
  | query i _ ih => exact ⟨b.1, fun x => ih x (b.2 x)⟩
  | sample i _ ih => exact fun x => ih x (b x)
  | send i _ ih => exact ⟨b.1, fun x => ih _ (b.2 _)⟩

theorem play_translate (h : Hash) {f : M → M'} {g : M → R' → R} {reply reply'} (same : ∀ m, reply m = g m (reply' (f m))) (a) :
    play h reply' (translate f g a) = (play h reply a).map (List.map f) := by
  induction a with
  | stop => (conv_rhs => rw [play, PMF.pure_map]); rfl
  | query i k ih => exact ih _
  | sample n k ih => simp only [translate, play, PMF.map_bind, ih]
  | send m k ih => simp only [translate, play, ih, ← same, PMF.map_comp]; rfl

/-- After the committer, an adversary sends messages and sees the replies. It rarely sends a `bad` one. -/
def RareMany (reply : Hash → C → M → R) (bad : Hash → C → Trace → M → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (State : Type) (committer : RandomizedAlgorithm (C × State)), committer.QueryBound n →
    ∀ adversary : State → AdaptiveAdversary M R, (∀ s, (adversary s).Bound n' k) →
    chance (fun h => (committer.withTrace.run h).bind fun x =>
      (play h (reply h x.1.1) (adversary x.1.2)).bind fun l => PMF.pure (∃ m ∈ l, bad h x.1.1 x.2 m)) ≤ ε (n + n') k

variable {reply : Hash → C → M → R} {bad : Hash → C → Trace → M → Prop}

theorem RareMany.mono {reply' : Hash → C → M' → R'} {bad'} (rare : RareMany reply' bad' ε) (f : M → M') (g : M → R' → R)
    (same : ∀ h c m, reply h c m = g m (reply' h c (f m))) (le : ∀ h c log m, bad h c log m → bad' h c log (f m)) : RareMany reply bad ε := by
  intro n n' k State committer bc adversary ba
  refine le_trans ?_ (rare n n' k State committer bc (fun s => translate f g (adversary s)) fun s => bound_translate f g (ba s))
  refine MeasureTheory.lintegral_mono fun h => outer_bind_le _ fun x => ?_
  rw [play_translate h (same h _), PMF.bind_map]
  refine outer_bind_le _ fun o => ?_
  classical
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split
  · next c =>
    obtain ⟨m, i, b⟩ := c
    rw [if_pos]; exact ⟨f m, List.mem_map_of_mem i, le _ _ _ _ b⟩
  · exact bot_le

theorem RareMany.weaken (rare : RareMany reply bad ε) (le : ∀ n k, ε n k ≤ ε' n k) : RareMany reply bad ε' :=
  fun n n' k S c bc a ba => (rare n n' k S c bc a ba).trans (le ..)

theorem page_form_many {p : (State : Type) → RandomizedAlgorithm (C × State) → (State → AdaptiveAdversary M R) → ℝ≥0∞}
    (same : ∀ State committer adversary, p State committer adversary = chance fun h => (committer.withTrace.run h).bind fun x =>
      (play h (reply h x.1.1) (adversary x.1.2)).bind fun l => PMF.pure (∃ m ∈ l, bad h x.1.1 x.2 m)) :
    (∀ (n n' k : ℕ) (State : Type) (committer : RandomizedAlgorithm (C × State)) (adversary : State → AdaptiveAdversary M R),
      committer.QueryBound n → (∀ s, (adversary s).Bound n' k) → p State committer adversary ≤ ε (n + n') k) ↔ RareMany reply bad ε := by
  simp only [same]
  exact ⟨fun r n n' k S c bc a => r n n' k S c a bc, fun r n n' k S c a bc => r n n' k S c bc a⟩

theorem src_form_many {A : Type} (copy : AdaptiveAdversary M R → A) (onto : copy.Surjective) {Bound : A → ℕ → ℕ → Prop}
    (bound : ∀ a n k, Bound (copy a) n k ↔ a.Bound n k)
    {p : (State : Type) → VerifiableInference.RandomizedOracleAlgorithm (C × State) → (State → A) → ℝ≥0∞}
    (same : ∀ State (committer : RandomizedAlgorithm (C × State)) (adversary : State → AdaptiveAdversary M R),
      p State committer.toSrc (fun s => copy (adversary s)) = chance fun h => (committer.withTrace.run h).bind fun x =>
      (play h (reply h x.1.1) (adversary x.1.2)).bind fun l => PMF.pure (∃ m ∈ l, bad h x.1.1 x.2 m)) :
    (∀ (n n' k : ℕ) (State : Type) (committer : VerifiableInference.RandomizedOracleAlgorithm (C × State)), committer.QueryBound n →
      ∀ adversary : State → A, (∀ s, Bound (adversary s) n' k) → p State committer adversary ≤ ε (n + n') k) ↔ RareMany reply bad ε := by
  refine forall₄_congr fun n n' k S => toSrc_surjective.forall.trans (forall_congr' fun c => imp_congr (by simp) ?_)
  refine (onto.comp_left).forall.trans (forall_congr' fun a => imp_congr (by simp [bound]) ?_)
  rw [← same]; rfl

def toParty : AdaptiveAdversary M R → VerifiableInference.AdaptiveParty M R
  | .stop => .stop
  | .query i k => .query i fun x => toParty (k x)
  | .sample n k => .sample n fun x => toParty (k x)
  | .send m k => .send m fun x => toParty (k x)

theorem toParty_surjective : (toParty (M := M) (R := R)).Surjective := by
  intro a
  induction a with
  | stop => exact ⟨.stop, rfl⟩
  | query i _ ih => choose k e using ih; exact ⟨.query i k, by simp only [toParty, e]⟩
  | sample i _ ih => choose k e using ih; exact ⟨.sample i k, by simp only [toParty, e]⟩
  | send i _ ih => choose k e using ih; exact ⟨.send i k, by simp only [toParty, e]⟩

theorem bound_toParty (a : AdaptiveAdversary M R) (n k) : (toParty a).Bound n k ↔ a.Bound n k := by
  induction a generalizing n k <;> cases n <;> cases k <;> simp [toParty, AdaptiveAdversary.Bound, VerifiableInference.AdaptiveParty.Bound, *]

theorem src_bind_eq {β : Type} (a : VerifiableInference.RandomizedOracleAlgorithm α) (f : α → VerifiableInference.RandomizedOracleAlgorithm β) : a.bind f = a >>= f := rfl

theorem run_party (h : Hash) (replyTo : M → VerifiableInference.DeterministicOracleAlgorithm R) (a : AdaptiveAdversary M R) : ((toParty a).interact replyTo).run h =
    (play h (fun m => (replyTo m).evaluate h) a).map (List.map fun m => (m, (replyTo m).evaluate h)) := by
  induction a with
  | stop => (conv_rhs => rw [play, PMF.pure_map]); rfl
  | query i k ih => exact ih _
  | sample n k ih => simp only [toParty, VerifiableInference.AdaptiveParty.interact, VerifiableInference.RandomizedOracleAlgorithm.run, play, PMF.map_bind, ih]
  | send m k ih =>
    simp only [toParty, VerifiableInference.AdaptiveParty.interact, src_bind_eq, Src.run_bind, Src.run_step, PMF.pure_bind, ih, play, PMF.map_comp, PMF.bind_map]
    rfl

def toEach : AdaptiveAdversary (List Token × List Token × M) (List Bool) → VerifiableInference.AdaptiveProverEach M
  | .stop => .stop
  | .query i k => .query i fun x => toEach (k x)
  | .sample n k => .sample n fun x => toEach (k x)
  | .send m k => .send m.1 m.2.1 m.2.2 fun x => toEach (k x)

theorem toEach_surjective : (toEach (M := M)).Surjective := by
  intro a
  induction a with
  | stop => exact ⟨.stop, rfl⟩
  | query i _ ih => choose k e using ih; exact ⟨.query i k, by simp only [toEach, e]⟩
  | sample i _ ih => choose k e using ih; exact ⟨.sample i k, by simp only [toEach, e]⟩
  | send x y z _ ih => choose k e using ih; exact ⟨.send (x, y, z) k, by simp only [toEach, e]⟩

theorem bound_toEach (a : AdaptiveAdversary (List Token × List Token × M) (List Bool)) (n k) : (toEach a).Bound n k ↔ a.Bound n k := by
  induction a generalizing n k <;> cases n <;> cases k <;> simp [toEach, AdaptiveAdversary.Bound, VerifiableInference.AdaptiveProverEach.Bound, *]

theorem run_verifyEach (h : Hash) (S : VerifiableInference.ArgumentSystem) (c l) : (S.verifyEach c l).run h =
    PMF.pure (l.map fun m => (m.1, m.2.1, (S.verify c m.1 m.2.1 m.2.2).evaluate h)) := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [VerifiableInference.ArgumentSystem.verifyEach, Src.run_bind, Src.run_step, PMF.pure_bind, ih]; rfl

theorem run_each (h : Hash) (S : VerifiableInference.ArgumentSystem) (variants c) (a) : (S.interactEach variants c (toEach a)).run h =
    (play h (fun m => (variants m.1).map fun x => (S.verify c x m.2.1 m.2.2).evaluate h) a).map
      (List.flatMap fun m => (variants m.1).map fun x => (x, m.2.1, (S.verify c x m.2.1 m.2.2).evaluate h)) := by
  induction a with
  | stop => (conv_rhs => rw [play, PMF.pure_map]); rfl
  | query i k ih => exact ih _
  | sample n k ih => simp only [toEach, VerifiableInference.ArgumentSystem.interactEach, VerifiableInference.RandomizedOracleAlgorithm.run, play, PMF.map_bind, ih]
  | send m k ih =>
    simp only [toEach, VerifiableInference.ArgumentSystem.interactEach, src_bind_eq, Src.run_bind, run_verifyEach, PMF.pure_bind, ih, play, PMF.map_comp, PMF.bind_map,
      List.map_map, Function.comp_def, ← List.map_prod_left_eq_zip]
    rfl

theorem evaluate_filterM (h : Hash) (f : α → DeterministicAlgorithm Bool) (l : List α) :
    (l.filterM f).evaluate h = l.filter fun x => (f x).evaluate h := by
  have : ∀ acc, (List.filterAuxM f l acc).evaluate h = (l.filter fun x => (f x).evaluate h).reverse ++ acc := by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih => intro acc; cases e : (f x).evaluate h <;> simp [List.filterAuxM, ih, e]
  simp [List.filterM, this]

theorem evaluate_checkEach (h : Hash) (check l) : (VerifiableInference.checkEach check l).evaluate h = l.map fun x => (x, (check x).evaluate h) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [VerifiableInference.checkEach, Src.evaluate_bind, ih]; rfl

/-- The prompts at which a proof is accepted. -/
def promptsAt (P : HolographicProtocol) (h : Hash) (c : Commitment) (r : Submission) (π : P.Proof) : List (List Token) :=
  r.prompts.filter fun x => (P.verify c x r.output π).evaluate h

theorem evaluate_acceptedPrompts (P : HolographicProtocol) (h c r π) : (P.acceptedPrompts c r π).evaluate h = promptsAt P h c r π :=
  evaluate_filterM ..

theorem chance_congr {β : Type} {p : Hash → PMF α} {q : Hash → α → PMF β} {a b : Hash → α → β → Prop} (same : ∀ h x l, a h x l ↔ b h x l) :
    (chance fun h => (p h).bind fun x => (q h x).bind fun l => PMF.pure (a h x l)) =
      chance fun h => (p h).bind fun x => (q h x).bind fun l => PMF.pure (b h x l) := by simp only [same]

theorem soundForManyWith_iff_rare {P : HolographicProtocol} {E} : SoundForManyWith P E ε ↔
    RareMany (fun h c (m : Submission × P.Proof) => promptsAt P h c m.1 m.2)
      (fun h c log m => ∃ k ∈ promptsAt P h c m.1 m.2, ¬ ∃ w ∈ E c log, P.ValidOutput w k m.1.output) ε := by
  refine page_form_many fun _ _ _ => ?_
  simp only [prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, evaluate_acceptedPrompts, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def]
  refine chance_congr fun h x l => ⟨?_, ?_⟩
  · rintro ⟨r, π, cs, mem, b⟩
    obtain ⟨m, i, ⟨⟩⟩ := List.mem_map.1 mem
    exact ⟨_, i, b⟩
  · rintro ⟨m, i, b⟩
    exact ⟨m.1, m.2, _, List.mem_map.2 ⟨m, i, rfl⟩, b⟩

/-- The two checks of a proof at a hash function. -/
def bothAt (P : HolographicProtocol) (h : Hash) (c : Commitment × Commitment) (r : Submission) (π : P.Proof) (b : SlotRequest) : List (List Token) × Bool :=
  open Classical in (if π.2.2.safeguardCommitment = c.2 then promptsAt P h c.1 r π else [], decide ((P.readOpenings c π [b.opening] false).evaluate h b.slot = some b.bits))

theorem bothChecks_eq (P : HolographicProtocol) (h C C' r π b) : (P.bothChecks C C' r π b).evaluate h = bothAt P h (C, C') r π b := by
  rw [evaluate_bothChecks, evaluate_acceptedPrompts]; rfl

theorem soundOnRequests_iff_rare {P : HolographicProtocol} {E E' Right} : SoundOnRequests P E E' ε Right ↔
    RareMany (fun h (c : Commitment × Commitment) (m : Submission × P.Proof × SlotRequest) => bothAt P h c m.1 m.2.1 m.2.2)
      (fun h c log m => (bothAt P h c m.1 m.2.1 m.2.2).2 = true ∧ m.2.2.slot = slotNumber m.2.1.2.2.slotString ∧ ∃ k ∈ (bothAt P h c m.1 m.2.1 m.2.2).1,
          ¬ ∃ w ∈ E c.1 log, ∃ g ∈ E' c.2 log, Right m.2.1.1 w g k m.1.output m.2.2.bits) ε := by
  refine page_form_many fun _ _ _ => ?_
  simp only [prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, bothChecks_eq, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def]
  refine chance_congr fun h x l => ⟨?_, ?_⟩
  · rintro ⟨r, π, ev, cs, mem, b⟩
    obtain ⟨m, i, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨_, i, congrArg (·.2) e, (congrArg (·.1) e : _ = cs) ▸ b⟩
  · rintro ⟨m, i, a, b⟩
    exact ⟨m.1, m.2.1, m.2.2, _, List.mem_map.2 ⟨m, i, Prod.ext rfl (Prod.ext rfl a)⟩, b⟩

theorem src_soundAdaptive_iff_rare {S : VerifiableInference.ArgumentSystem} {E claim variants} : VerifiableInference.SoundAdaptiveAtEachWith S E claim variants ε ↔
    RareMany (fun h c (m : List Token × List Token × S.Proof) => (variants m.1).map fun x => (S.verify c x m.2.1 m.2.2).evaluate h)
      (fun h c log m => ∃ x ∈ variants m.1, (S.verify c x m.2.1 m.2.2).evaluate h = true ∧ ¬ ∃ w, E c log = some w ∧ claim w x m.2.1) ε := by
  refine src_form_many toEach toEach_surjective bound_toEach fun _ _ _ => ?_
  simp only [src_prob_eq, Src.run_bind, Src.run_pure, RandomizedAlgorithm.run_withTrace_toSrc, run_each, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def]
  refine chance_congr fun h x l => ⟨?_, ?_⟩
  · rintro ⟨p, o, i, b⟩
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at i
    obtain ⟨m, i, y, j, rfl, rfl, e⟩ := i
    exact ⟨m, i, y, j, e, b⟩
  · rintro ⟨m, i, y, j, e, b⟩
    exact ⟨y, m.2.1, List.mem_flatMap.2 ⟨m, i, List.mem_map.2 ⟨y, j, by rw [e]⟩⟩, b⟩

theorem src_verdictsAdaptive_iff_rare {A W G : Type} {bitCheck : VerifiableInference.BitCheck A} {variants} {E : _ → _ → Option W} {E' : _ → _ → Option G} {IsRight} :
    VerifiableInference.VerdictsSoundAdaptiveAtEach bitCheck variants E E' IsRight ε ↔
    RareMany (fun h (c : Commitment × A) (m : List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence) =>
        ((variants m.1).map fun x => (x, (bitCheck.check c x m.2.1 m.2.2.1).evaluate h), (bitCheck.read c (bitCheck.shared m.2.2.1) m.2.2.2).evaluate h))
      (fun h c log m => ∃ x ∈ variants m.1, (bitCheck.check c x m.2.1 m.2.2.1).evaluate h = true ∧
        ∃ r ∈ (bitCheck.read c (bitCheck.shared m.2.2.1) m.2.2.2).evaluate h (bitCheck.slot m.2.2.1),
          ¬ ∃ w ∈ E c.1 log, ∃ g ∈ E' c.2 log, IsRight w g x m.2.1 r) ε := by
  refine src_form_many toParty toParty_surjective bound_toParty fun _ _ _ => ?_
  simp only [src_prob_eq, Src.run_bind, Src.run_pure, RandomizedAlgorithm.run_withTrace_toSrc, run_party, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach]
  refine chance_congr fun h x l => ⟨?_, ?_⟩
  · rintro ⟨p, o, π, ev, each, rd, y, mem, j, b⟩
    obtain ⟨m, i, ⟨⟩⟩ := List.mem_map.1 mem
    simp only [List.mem_map, Prod.mk.injEq] at j
    obtain ⟨y, j, rfl, e⟩ := j
    exact ⟨_, i, y, j, e, b⟩
  · rintro ⟨m, i, y, j, e, b⟩
    exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2, _, _, y, List.mem_map.2 ⟨m, i, rfl⟩, List.mem_map.2 ⟨y, j, by rw [e]⟩, b⟩

end Proofs.Games
