-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestMove.lean: steps from the library's games on readings to the games on requests. -/
import KL.RequestGame
import KL.FinalPolicy
import KL.ManyPicked
noncomputable section
namespace KL.OnRequest
open FlashProve FlashProve.Compiler VerifiableInference MeasureTheory ManyProofsKit KL.Final
open scoped ENNReal Classical
variable {A W S : Type}
/-- The verifier says yes just if a test of the prompt and the check pass and the wanted value is read. -/
structure Follows (V : Verifier A) (B : BitCheck A) where
  files : V.Proof → B.ClientFiles × B.Evidence
  allows : V.Key → List Token → Bool
  want : V.Key → ℕ → B.Reading
  same : ∀ h c r π, (V.verify c r π).evaluate h = true ↔ allows (V.key π) r.prompt ∧ (B.check c r.prompt r.reply (files π).1).evaluate h ∧
    (B.read c (B.shared (files π).1) (files π).2).evaluate h (B.slot (files π).1) = some (want (V.key π) r.bits)
namespace Follows
variable {V : Verifier A} {B : BitCheck A} (F : Follows V B) {variants : List Token → List (List Token)}
def underRule (rule) : Follows (V.underRule rule) (B.underRule rule) :=
  ⟨F.files, F.allows, F.want, fun h c r π => by simp only [Verifier.underRule, BitCheck.underRule, evaluate_underRule]; exact F.same ..⟩
def sent (x : Request × V.Proof) := (x.1.prompt, x.1.reply, F.files x.2)
def seen (x : Request × V.Proof) (r : List (List Token × Bool) × (ℕ → Option B.Reading)) : List (List Token × Bool) :=
  r.1.map fun y => (y.1, decide (F.allows (V.key x.2) y.1 ∧ y.2 ∧ r.2 (B.slot (F.files x.2).1) = some (F.want (V.key x.2) x.1.bits)))
theorem answer_eq (h c x) : (V.answer variants c x).evaluate h = F.seen x ((B.answer variants c (F.sent x)).evaluate h) := by
  rw [evaluate_answer, Verifier.answer, FlashProve.Proof.TryingEach.evaluate_checkEach, seen, List.map_map]
  exact List.map_congr_left fun p _ => congrArg (p, ·) (Bool.eq_iff_iff.2 ((F.same ..).trans decide_eq_true_iff.symm))
/-- What is accepted is allowed and heard. -/
def Heard (accepted : V.Key → Request → Prop) (answers : Answers B) : Prop := ∀ k r, accepted k r → F.allows k r.prompt ∧ answers.Heard r.prompt r.reply (F.want k r.bits)
theorem interact (h c) (P : V.Provider) {E : Set V.Log} {E' : Set (Answers B)} (imp : ∀ (l : V.Log) l', F.Heard l.Accepts l' → l ∈ E → l' ∈ E') :
    eventProbability ((P.interact (V.answer variants c)).run h) E ≤ eventProbability (((P.map F.sent F.seen).interact (B.answer variants c)).run h) E' := by
  refine AdaptiveParty.interact_move _ _ h _ _ (F.answer_eq h c) _ _ _ fun l => imp _ _ ?_
  rintro _ r ⟨p, π, _, m, yes, rfl⟩
  obtain ⟨_, i, z⟩ := List.mem_map.1 m; obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
  rw [F.answer_eq] at yes
  obtain ⟨⟨_, b⟩, j, z⟩ := List.mem_map.1 yes; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; obtain ⟨u, v, w⟩ := of_decide_eq_true z'
  obtain rfl : b = true := v
  exact ⟨u, _, _, _, _, _, List.mem_map_of_mem i, j, w⟩
variable {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option S} {Right : W → S → List Token → List Token → B.Reading → Prop}
abbrev Holds (Right : W → S → List Token → List Token → B.Reading → Prop) (k : V.Key) (w : W) (s : S) (r : Request) : Prop := F.allows k r.prompt ∧ Right w s r.prompt r.reply (F.want k r.bits)
theorem wrong {x y} {l : V.Log} {l' : Answers B} (k : F.Heard l.Accepts l') (no : ¬Verifier.AllHold (F.Holds Right) x y l.Accepts) : ∃ prompt output files evidence each readings variant,
    ((prompt, output, files, evidence), each, readings) ∈ l' ∧ (variant, true) ∈ each ∧ ∃ r ∈ readings (B.slot files), ¬∃ w ∈ x, ∃ s ∈ y, Right w s variant output r :=
  by_contra fun z => no fun a r m => let ⟨u, _, _, _, _, _, i, j, t⟩ := k a r m; by_contra fun n => z ⟨_, _, _, _, _, _, _, i, j, _, t, fun ⟨w, a, s, b, c⟩ => n ⟨w, a, s, b, u, c⟩⟩
theorem always {Good Good' ε} (k : HoldsOfAllAnswers B variants Good ε) (imp : ∀ c log a l, F.Heard a l → Good c log l → Good' c log a) : V.Always variants Good' ε := fun a b n St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b n St c d (fun s => (p s).map F.sent F.seen) fun s => (q s).map _ _)
  simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ep_bind_le fun x => ?_
  rw [ep_map, ep_map]; exact F.interact h _ _ fun l l' u no g => no (imp _ _ _ _ u g)
theorem many {ε} (k : VerdictsSoundAdaptiveAtEach B variants e e' Right ε) : V.SoundForMany e e' (F.Holds Right) variants ε := fun a b n St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b n St c d (fun s => (p s).map F.sent F.seen) fun s => (q s).map _ _)
  simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ep_bind_le fun x => ?_
  rw [ep_map, ep_map]; exact F.interact h _ _ fun l l' => F.wrong
theorem counting {counted ε} (k : VerdictsSoundAdaptiveCounting B variants e e' Right counted ε) : V.SoundCounting e e' (F.Holds Right) variants counted ε := fun a a' b b' n St c d d' p q q' => by
  refine le_trans (lintegral_mono fun h => ?_) (k a a' b b' n St c d d' (fun s => (p s).map F.sent F.seen) (fun s => (q s).map _ _) fun s => (q' s).map _ _)
  simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ep_bind_le fun x => ?_
  rw [ep_map, ep_map]; exact F.interact h _ _ fun l l' => F.wrong
theorem one {ε} (k : VerdictsSound B e e' Right ε) : V.Sound e e' (F.Holds Right) ε := fun a b St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b St c d (fun s => (p s).bind fun x => .done (F.sent x)) fun s => queryBound_map _ _ _ (q s))
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact ep_bind_le fun x => ep_bind_le fun y => ep_pure_le fun ⟨yes, no⟩ => let ⟨u, v, w⟩ := (F.same ..).1 yes; ⟨v, _, w, fun ⟨w, a, s, b, c⟩ => no ⟨w, a, s, b, u, c⟩⟩
end Follows
theorem picked {W S : Published → Type} {V : Published → Verifier} {B : Published → BitCheck} (F : ∀ v, Follows (V v) (B v)) {variants} {e : ∀ v, _ → _ → Option (W v)} {e' : ∀ v, _ → _ → Option (S v)} {Right ε}
    (k : ManyVerdictsPicked variants B e e' Right ε) : SoundWhenPicked V e e' (fun v => (F v).Holds (Right v)) variants ε := fun a b n St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b n St c d (fun v s => (p v s).map (F v).sent (F v).seen) fun v s => (q v s).map _ _)
  simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ep_bind_le fun x => ?_
  rw [ep_map, ep_map]; exact (F _).interact h _ _ fun l l' => (F _).wrong
namespace Verifier
variable {V : Verifier A} {variants : List Token → List (List Token)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option S} {H H' : V.Key → W → S → Request → Prop}
theorem Always.imp {G G' ε} (k : V.Always variants G ε) (imp : ∀ c l a, G c l a → G' c l a) : V.Always variants G' ε := fun a b n St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b n St c d p q)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done]
  exact ep_bind_le fun x => ep_bind_le fun y => ep_pure_le (mt (imp _ _ _))
theorem SoundForMany.imp {ε} (k : V.SoundForMany e e' H variants ε) (imp : ∀ k w s r, H k w s r → H' k w s r) : V.SoundForMany e e' H' variants ε :=
  Always.imp k fun _ _ _ all k r m => let ⟨w, a, s, b, c⟩ := all k r m; ⟨w, a, s, b, imp _ _ _ _ c⟩
theorem Sound.imp {ε} (k : V.Sound e e' H ε) (imp : ∀ k w s r, H k w s r → H' k w s r) : V.Sound e e' H' ε := fun a b St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b St c d p q)
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  exact ep_bind_le fun x => ep_bind_le fun y => ep_pure_le (And.imp_right (mt fun ⟨w, a, s, b, c⟩ => ⟨w, a, s, b, imp _ _ _ _ c⟩))
/-- One proof is a case of many. -/
theorem SoundForMany.one {ε} (k : V.SoundForMany e e' H ([·]) ε) : V.Sound e e' H (ε · 1) := fun a b St c d p q => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b 1 St c d (fun s => Final.Proof.once (p s)) fun s => Final.Proof.once_bound _ _ (q s))
  simp only [bind, pure, Final.Proof.once_eq, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine ep_bind_le fun x => ep_bind_le fun y => ep_pure_le fun ⟨yes, no⟩ all => no (all _ _ ⟨_, _, _, List.mem_singleton.2 rfl, ?_, rfl⟩)
  rw [answer, FlashProve.Proof.TryingEach.evaluate_checkEach]; exact List.mem_singleton.2 (congrArg (y.1.prompt, ·) yes.symm)
end Verifier
end KL.OnRequest
