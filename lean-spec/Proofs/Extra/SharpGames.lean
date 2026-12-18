-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.Fixed
import Proofs.Core.HidesPick
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Steps.Stable

/-! Games at fixed parameters, from those in which the indexer runs first. -/

noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}
structure CheatingProvider (P : HolographicProtocol) (n n' k : ℕ) where
  State : Type
  committer : Bounded n ((Commitment × Commitment) × State)
  adversary : State →
    AdaptiveAdversary (ProofRequest × P.Proof × Bytes) Bool
  bound : ∀ state, (adversary state).Bound n' k

def CheatingProvider.chance {I : KeyedIOP D} {n n' k}
    (A : CheatingProvider I.iop n n' k) (s : Tensors → Tensors → ProofRequest → Prop)
    (E : Commitment → Trace → Option I.iop.Weights)
    (E' : Commitment → Trace → Option I.iop.Safeguard)
    (rule : BitString → DeterministicAlgorithm Digest := (.query · .done)) :
    ℝ≥0∞ :=
  Prob (do
      let (((C, C'), state), Q) ← A.committer.1.withTrace
      let run ← (A.adversary state).run fun (r, proof, opening) =>
        (decides (I.iop.checkAll C C' r proof opening)).underOverride rule
      pure (∃ r proof opening, ((r, proof, opening), true) ∈ run ∧
        ¬ ∃ w ∈ E C Q, ∃ g ∈ E' C' Q,
          s (I.weights w) (I.safeguard g) r))
    {won | won}

end Statements

namespace Proofs.Extra.Sharp
open Statements Proofs.Games Proofs.Steps Proofs.Core.At
open FlashProve.Compiler (preimage collisionError)

theorem measurable {α} (a : RandomizedAlgorithm α) (s) : Measurable fun h => (a.run h).toOuterMeasure s := by
  have := CommitAndProve.measurable_prob_run a.toSrc.toCommitAndProve s
  simpa only [VerifiableInference.RandomizedOracleAlgorithm.run_toCommitAndProve, RandomizedAlgorithm.run_toSrc] using! this

theorem prob_le_add {α β γ} {a : RandomizedAlgorithm α} {b : RandomizedAlgorithm β} {c : RandomizedAlgorithm γ} {s t u}
    (le : ∀ h, (a.run h).toOuterMeasure s ≤ (b.run h).toOuterMeasure t + (c.run h).toOuterMeasure u) : Prob a s ≤ Prob b t + Prob c u :=
  (MeasureTheory.lintegral_mono le).trans (MeasureTheory.lintegral_add_left (measurable _ _) _).le

theorem bind_le_add {α β γ δ} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {k : α → PMF δ} {s t u}
    (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t + (k a).toOuterMeasure u) :
    (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t + (p.bind k).toOuterMeasure u := by
  simp only [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]; gcongr with a; exact le a

theorem outer_le_one {α} (p : PMF α) (s) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a

/-- The order of the log matters. -/
def Clash (Q : Trace) : Prop := ∃ Q' : Trace, (∀ x, x ∈ Q' ↔ x ∈ Q) ∧ preimage Q' ≠ preimage Q

open HashCore HashCore.Game FlashProve.Compiler in
theorem clash_rare {α} {a : RandomizedAlgorithm α} {n} (few : a.QueryBound n) : Statements.Prob a.withTrace {x | Clash x.2} ≤ collisionError n := by
  rw [← prob_toSrc, RandomizedAlgorithm.toSrc_withTrace]
  refine (KL.Keyed.Staged.Proof.marked_le (X := fun _ => []) (k := 0) (N := n) (fun _ => le_rfl)
    (fun h r ys e => by simpa using ((reach_log e).1.bound ((RandomizedAlgorithm.queryBound_toSrc ..).2 few)).2) fun h r ys e won good _ => ?_).trans ?_
  · obtain ⟨Q', same, no⟩ := won
    have all := (reach_log e).2
    rw [List.map_nil, List.append_nil] at all
    have mem x (m : x ∈ r.2) : x.1 ∈ ys ∧ x = (x.1, h x.1) := by
      obtain ⟨y, u, rfl⟩ := List.mem_map.1 (all ▸ List.mem_reverse.2 m); exact ⟨u, rfl⟩
    let zs := Q'.reverse.map (·.1)
    have all' : zs.map (fun x => (x, h x)) = Q'.reverse := by
      rw [List.map_map]; exact (List.map_congr_left fun x m => (mem x ((same x).1 (List.mem_reverse.1 m))).2.symm).trans (List.map_id _)
    have both x : x ∈ zs ↔ x ∈ ys := ⟨fun m => by obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; exact (mem y ((same y).1 (List.mem_reverse.1 u))).1,
      fun m => List.mem_map.2 ⟨(x, h x), List.mem_reverse.2 ((same _).2 (List.mem_reverse.1 (all ▸ List.mem_map_of_mem m))), rfl⟩⟩
    have move {us vs : Qs} (k : ∀ x ∈ us, x ∈ vs) {x d} (m : (x, d) ∈ logOf h us) : (x, d) ∈ logOf h vs := by
      obtain ⟨d', m'⟩ := asked_logOf.2 (k _ (asked_logOf.1 ⟨d, m⟩))
      rwa [of_logOf _ _ _ m, ← of_logOf _ _ _ m']
    refine no ?_
    rw [preimage_eq_all, preimage_eq_all, ← all, ← all']
    funext d
    refine if_congr .rfl (?_ : pre _ (logOf h zs) = pre _ (logOf h ys)) rfl
    cases u : pre _ (logOf h zs)
    · cases v : pre _ (logOf h ys); · rfl
      exact (pre_ne_none (move (fun x => (both x).2) (pre_some v)) u).elim
    · exact (good.pre (move (fun x => (both x).1) (pre_some u))).symm
  · refine ENNReal.div_le_div_right ?_ _
    have : (0 + 12) * (n * (n + 1) / 2) ≤ 8 * (n + 1) * (n + 2) := by have := Nat.div_mul_le_self (n * (n + 1)) 2; nlinarith
    exact_mod_cast this

theorem logged_pure {α} (h) (x : α) : (pure x : RandomizedAlgorithm α).withTrace.run h = PMF.pure (x, []) := rfl

theorem fooled_fixed {R} {A : PreprocessingArgument R} {K Y Answer : Type} {mk : DeterministicAlgorithm K} {f : K → A.Keys} {i ε δ}
    (index : A.index.toRandomized = (fun x => some (f x)) <$> mk.toRandomized) (few : mk.toRandomized.QueryBound i)
    {check₀ : Commitment × Commitment → Y → DeterministicAlgorithm Bool} {Wrong₀} (rare : RarelyFooledAfter mk.toRandomized ε check₀ Wrong₀)
    (small : ∀ n, ε n + collisionError (n + i) ≤ δ n) (blind : ∀ c Q Q' y, preimage Q = preimage Q' → Wrong₀ c Q y → Wrong₀ c Q' y)
    (name : A.Commitment → Commitment) (sent : A.Keys → A.Commitment → A.Commitment → Answer → Y) {X : A.Extractor}
    {check : Unit → A.Keys → (C C' : A.Commitment) → Answer → DeterministicAlgorithm Bool} {Wrong : Unit → Option R.Model → Option R.Constraints → Answer → Prop}
    (le : ∀ h C C' Q a, let keys := f (mk.evaluate h); (check () keys C C' a).evaluate h = true → Wrong () (X.model C Q) (X.constraints C' Q) a →
      (check₀ (name C, name C') (sent keys C C' a)).evaluate h = true ∧ Wrong₀ (name C, name C') Q (sent keys C C' a)) :
    PreprocessingArgument.RarelyFooled (A := fun _ : Unit => A) (fun _ => X) δ (Answer := fun _ => Answer) check Wrong := by
  intro n₀ n₁ n₂ picker
  let committer (k : K) := picker.1 >>= fun x => (fun c => ((name c.1.1, name c.1.2), f k, c)) <$> (x.2 (f k)).1
  have bc k : (committer k).QueryBound (n₀ + n₁) := bound_bind picker.2 fun x => (queryBound_map ..).2 (x.2 _).2
  refine le_trans (prob_le_add fun h => ?_) ((add_le_add (rare (n₀ + n₁) n₂ _ committer (fun s => sent s.1 s.2.1.1 s.2.1.2 <$> s.2.2.1) bc fun s => (queryBound_map ..).2 s.2.2.2)
    ((clash_rare (bound_bind few bc)).trans (collision_mono (by omega)))).trans (small _))
  obtain ⟨L, u, -⟩ := logged_first (β := Unit) h mk
  have run : (picker.run fun _ => A.index) = (picker.1 >>= fun x => mk.toRandomized >>= fun k => (fun c => some ⟨x.1, f k, c⟩) <$> (x.2 (f k)).1).withTrace := by
    refine congrArg RandomizedAlgorithm.withTrace (bind_congr fun ⟨_, _⟩ => ?_)
    dsimp only; rw [index, bind_map_left]; rfl
  rw [run]
  simp only [committer, RandomizedAlgorithm.run_bind, logged_bind, logged_map, u, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  refine bind_le_add _ fun ⟨⟨⟨⟩, next⟩, P⟩ => bind_le_add _ fun ⟨⟨⟨C, C'⟩, prover⟩, Q⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  by_cases e : preimage (P ++ (L ++ Q)) = preimage (L ++ (P ++ Q))
  · refine le_add_right (outer_bind_le _ fun a => ?_)
    simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
    split
    · next k => rw [if_pos (by exact (le h C C' _ a k.1 k.2).imp_right (blind _ _ _ _ e))]
    · exact bot_le
  · refine le_add_left ((outer_le_one ..).trans ?_)
    rw [PMF.toOuterMeasure_pure_apply, if_pos]
    exact ⟨_, fun x => by simp only [List.mem_append]; tauto, e⟩

theorem after_of_binds {K S Rn : Type} {index : RandomizedAlgorithm K} {i} (few : index.QueryBound i) {commit : S → Rn → DeterministicAlgorithm Commitment} {E ε}
    (binds : BindsWith commit E ε) (side : Commitment × Commitment → Commitment) :
    RarelyFooledAfter index (fun n => ε (i + n)) (fun c (y : S × Rn) => do pure (decide ((← commit y.1 y.2) = side c))) fun c Q y => E (side c) Q ≠ some y.1 := by
  intro n n' State committer prover bc bp
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((binds (i + n) n' State ((fun x => (side x.1, x.2)) <$> (index >>= committer)) prover
    ((queryBound_map ..).2 (bound_bind few bc)) bp).trans_eq (congrArg ε (add_assoc ..)))
  simp only [RandomizedAlgorithm.run_bind, logged_bind, logged_map, PMF.bind_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  refine outer_bind_le _ fun ⟨k, L⟩ => outer_bind_le _ fun ⟨⟨c, s⟩, Q⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind]
  refine outer_bind_le _ fun ⟨w, r⟩ => ?_
  simp only [DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  split
  · next k => rw [if_pos (by exact ⟨of_decide_eq_true k.1, k.2⟩)]
  · exact bot_le

theorem extension_translate {M M' R R' : Type} (f : M → M') (g : M → R' → R) {a : AdaptiveAdversary M R} {s} (b : a.ExtensionBound s) : (translate f g a).ExtensionBound s := by
  induction a generalizing s with
  | stop => trivial
  | query i _ ih => exact b.imp fun _ k => ⟨k.1, k.2.1, fun x => ih x (k.2.2 x)⟩
  | sample i _ ih => exact fun x => ih x (b x)
  | send i _ ih => exact fun x => ih _ (b _)

section
variable {D} {I : KeyedIOP D} {n n' k} (A : CheatingProvider I.iop n n' k) {s : Tensors → Tensors → ProofRequest → Prop} {E : Commitment → Trace → Option I.iop.Weights} {E' : Commitment → Trace → Option I.iop.Safeguard}
  (holds : ∀ p w g r, I.iop.Holds p w g r → s (I.weights w) (I.safeguard g) r)

def asked (m : ProofRequest × I.iop.Proof × Bytes) : Submission × I.iop.Proof × SlotRequest :=
  (⟨[m.1.score :: m.1.prompt], by simp, m.1.output⟩, m.2.1, ⟨slotNumber m.2.1.2.2.slotString, m.1.bits, m.2.2⟩)
def heard (m : ProofRequest × I.iop.Proof × Bytes) (r : List (List Token) × Bool) : Bool := decide (I.iop.Allows m.2.1.1 (m.1.score :: m.1.prompt) ∧ (m.1.score :: m.1.prompt) ∈ r.1 ∧ r.2 = true)
def attack : Attack I.iop := ⟨A.State, A.committer.1, fun x => translate asked heard (A.adversary x)⟩

theorem heard_eq (h C C') (m : ProofRequest × I.iop.Proof × Bytes) : (decides (I.iop.checkAll C C' m.1 m.2.1 m.2.2)).evaluate h =
    heard m ((I.iop.bothChecks C C' (asked m).1 (asked m).2.1 (asked m).2.2).evaluate h) := by
  rw [bothChecks_eq, Bool.eq_iff_iff, checkAll_iff, checkWithoutTexts_eq]
  simp only [heard, asked, bothAt, promptsAt, decide_eq_true_eq]
  split <;> simp [*]

include holds in
theorem chance_le : A.chance s E E' ≤ Prob ((attack A).succeeds true E E') {won | won} := by
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [Attack.succeeds, attack, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.bind_map, if_true]
  refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => ?_
  have same (m : ProofRequest × I.iop.Proof × Bytes) : ((decides (I.iop.checkAll C C' m.1 m.2.1 m.2.2)).underOverride (.query · .done)).evaluate h = _ :=
    (DeterministicAlgorithm.evaluate_underRule ..).trans (heard_eq h C C' m)
  rw [play_translate h (f := asked) (reply' := fun m => (I.iop.bothChecks C C' m.1 m.2.1 m.2.2).evaluate h) same, PMF.bind_map]
  refine outer_bind_le _ fun l => ?_
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  obtain ⟨r, π, o, m, no⟩ := won
  obtain ⟨_, m, e⟩ := List.mem_map.1 m
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain ⟨a, b, c⟩ := of_decide_eq_true ((same _).symm.trans e)
  rw [if_pos]
  exact ⟨_, _, _, _, _, List.mem_map_of_mem (List.mem_map_of_mem m), _, b, c, rfl, fun ⟨w, u, g, v, k⟩ => no ⟨w, u, g, v, holds _ _ _ _ ⟨a, k⟩⟩⟩

include holds in
theorem chance_of_sound {ε} (sound : SoundOnRequests I.iop E E' ε) : A.chance s E E' ≤ ε (n + n') k := by
  refine (chance_le A holds).trans (le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound n n' k _ A.committer.1 (attack A).adversary A.committer.2 fun x => bound_translate _ _ (A.bound x)))
  simp only [Attack.succeeds, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, if_true]
  refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => outer_bind_le _ fun l => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  obtain ⟨r, π, b, ps, _, m, x, u, rfl, v, no⟩ := won
  rw [if_pos]
  exact ⟨r, π, b, ps, m, v, x, u, no⟩

omit A in
theorem le_chance {p : AdaptiveAdversary (ProofRequest × I.iop.Proof × Bytes) Bool → Prop} (committer : Bounded n ((Commitment × Commitment) × Subtype p)) (bound : ∀ a : Subtype p, a.1.Bound n' k) (rule)
    {check : Commitment × Commitment → ProofRequest × I.iop.Proof × Bytes → DeterministicAlgorithm Bool}
    (same : ∀ h c m, (check c m).evaluate h = ((decides (I.iop.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride rule).evaluate h) :
    Prob (do
      let ((C, adversary), Q) ← committer.1.withTrace
      let run ← adversary.1.run (check C)
      pure (∃ x ∈ run, x.2 = true ∧ ¬ ∃ w ∈ E C.1 Q, ∃ g ∈ E' C.2 Q, s (I.weights w) (I.safeguard g) x.1.1)) {won | won} ≤
      CheatingProvider.chance ⟨_, committer, (·.1), bound⟩ s E E' rule := by
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, same]
  refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => outer_bind_le _ fun l => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  obtain ⟨⟨⟨r, π, o⟩, _⟩, m, rfl, no⟩ := won
  rw [if_pos]
  exact ⟨r, π, o, m, no⟩
end

end Proofs.Extra.Sharp
