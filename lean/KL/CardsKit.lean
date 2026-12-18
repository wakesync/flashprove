-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsKit.lean: the model's next token, many proofs with a safeguard, and the error in numbers. -/
import KL.KlvPair
import KL.FamilyCards
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat
namespace Ends.Player
variable (S : Player) (w : Spec.Tensors)
/-- The token that is drawn without noise: the first with the largest logit, with heats in their order. -/
def greedy (tokens : List ℕ) : ℕ := (S.sampler w).draw tokens 0 fun _ => 0
/-- The same with noise. The tokens stand behind eight words of the seed and the temperature. -/
def sampled (words : List ℕ) : ℕ := let r := request (0 :: words) []; (S.sampler w).draw r.text r.temperature (r.noise (r.length - 1))
variable {S w}
theorem claim_sampled {c words reply} (hc : c % 7 = 0) (h : S.branch.claim w (c :: words) reply) (i) (hi : i < reply.length) : S.sampled w (words ++ reply.take i) = reply[i] := by
  rw [S.claims] at h
  have p : 9 < words.length := by have := h.1.1; simp [request] at this; omega
  have := (S.exact w).own (h.1.more (n := S.ends.rows) (min_le_left ..)) (by simp [Request.G, request, hc]) h.2 (words.length - 10 + i) (by simp [Request.judged, Request.length, request]; omega)
  unfold Request.noise at this
  have e : words.length - 10 + i + 1 = (words.drop 9).length + i := by simp; omega
  simp only [Request.token, Request.noise, request, e, List.drop_succ_cons, List.take_length_add_append, List.tail_cons, List.getD_cons_succ] at this
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi] at this
  unfold sampled Request.noise
  simp only [this, Request.length, request, List.drop_succ_cons, List.tail_cons, List.getD_cons_succ, List.append_nil, List.drop_append_of_le_length p.le,
    List.take_append_of_le_length (show 8 ≤ words.length by omega), List.getD_append _ _ _ _ (show 8 < words.length by omega)]
  rw [show (words.drop 9 ++ reply.take i).length - 1 = words.length - 10 + i by simp; omega]
theorem sampled_cold {seed : List ℕ} (h : seed.length = 8) (tokens) : S.sampled w (seed ++ 0 :: tokens) = S.greedy w tokens := by
  unfold sampled Request.noise; simp [greedy, request, noiseAt, List.drop_append, h, List.drop_of_length_le (show seed.length ≤ 9 by omega)]
end Ends.Player

/-- The system that proves and checks every prompt behind these words, with this model. -/
abbrev behind (A : ArgumentSystem) (words : List Token) (model : A.Weights → List Token → Option Token) : ArgumentSystem :=
  { A with nextToken := model, prove w r prompt := A.prove w r (words ++ prompt), verify c prompt := A.verify c (words ++ prompt) }
theorem behind_sound {A : ArgumentSystem} {words model e claim ε} (sound : SoundForWith A e claim ε) (only : ∀ w prompt output, claim w (words ++ prompt) output → (behind A words model).IsModelOutput w prompt output) :
    Sound (behind A words model) ε ∧ (BindsWith A e ε → SoundAndBinding (behind A words model) ε) :=
  have s : SoundForWith (behind A words model) e (fun w prompt => claim w (words ++ prompt)) ε :=
    Final.soundForWith_relabel (verify := fun c prompt => A.verify c (words ++ prompt)) (words ++ ·) (fun _ _ _ _ _ => id) sound
  ⟨sound_of_soundForWith s only, fun binds => soundAndBinding_of_soundForWith s binds only⟩

variable {rule : HashRule} {δ : ℝ≥0∞} (r : rule.Rare δ)
include r in
theorem many_ruled {A : ArgumentSystem} {e claim variants ε} (s : SoundAdaptiveAtEachWith A e claim variants ε) : SoundAdaptiveAtEachWith (A.underRule rule) e claim variants fun q n => ε q n + δ :=
  fun cq pq n St com hc prover hp => by
    refine le_trans (r.prob (fun h k => ?_) _) (add_le_add (s cq pq n St com hc prover hp) le_rfl)
    have ve c : ∀ l, ((A.underRule rule).verifyEach c l).run h = (A.verifyEach c l).run h := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [ArgumentSystem.verifyEach, bind, through_run_bind, through_run_step, ih]
        simp only [ArgumentSystem.underRule, evaluate_underRule, k]
    have all c (P : AdaptiveProverEach A.Proof) : ((A.underRule rule).interactEach variants c P).run h = (A.interactEach variants c P).run h := by
      induction P with
      | «stop» => rfl
      | query x n ih => exact ih _
      | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
      | send p o π n ih => simp only [ArgumentSystem.interactEach, through_run_bind, ve, ih]; rfl
    simp only [bind, through_run_bind, all]
    exact ((through_run_bind ..).trans (congrArg _ (funext fun _ => through_run_bind ..))).symm
include r in
theorem readings_ruled {W S : Type} {A : BitCheck} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right variants ε} (s : VerdictsSoundAdaptiveAtEach A variants e e' right ε) :
    VerdictsSoundAdaptiveAtEach ((A.trying ([·])).underRule rule) variants e e' right fun q n => ε q n + δ :=
  fun cq pq n St com hc prover hp => by
    refine le_trans (r.prob (fun h k => ?_) _) (add_le_add (s cq pq n St com hc prover hp) le_rfl)
    have one c x : (((A.trying ([·])).underRule rule).answer variants c x).evaluate h = (A.answer variants c x).evaluate h := by
      have (l : List (List Token)) : (checkEach (fun v => ((A.trying ([·])).underRule rule).check c v x.2.1 x.2.2.1) l).evaluate h = (checkEach (fun v => A.check c v x.2.1 x.2.2.1) l).evaluate h := by
        induction l with
        | nil => rfl
        | cons v l ih =>
          simp only [checkEach, bind, through_evaluate_bind, ih]
          simp only [BitCheck.underRule, BitCheck.trying, evaluate_underRule, k, List.map, anyAccepts, through_evaluate_bind]
          cases (A.check c v x.2.1 x.2.2.1).evaluate h <;> rfl
      simp only [BitCheck.answer, bind, through_evaluate_bind, this]
      simp only [BitCheck.underRule, evaluate_underRule, k]; rfl
    have all c (P : AdaptiveParty _ _) : (P.interact (((A.trying ([·])).underRule rule).answer variants c)).run h = (P.interact (A.answer variants c)).run h := by
      induction P with
      | «stop» => rfl
      | query x n ih => exact ih _
      | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
      | send x n ih => simp only [AdaptiveParty.interact, through_run_bind, through_run_step, one, ih]; rfl
    simp only [bind, through_run_bind, all]
    exact ((through_run_bind ..).trans (congrArg _ (funext fun _ => through_run_bind ..))).symm
theorem few_bitCheck {W S V : Type} {P : Protocol W S V} {n} (h : P.Sized n) (c files) : Few (P.bitCheck c files []) n Any := by
  obtain ⟨a, b, _, d, M, model, small, guard, batch, le⟩ := h
  refine Counted.step (a := n) (P := Any) ?_ (fun ⟨_, _⟩ _ => Counted.step (a := 0) (P := Any) (done trivial) (fun _ _ => Counted.step (guardC _) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)) le_rfl
  unfold Protocol.checkBatch
  refine Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => ?_) (by omega)
  refine Counted.step (few_check model _ _ _ _ _) (fun first h1 => ?_) (by omega)
  refine Counted.step (a := 13 + b + d) (P := fun link => ∀ e ∈ link.roots, Small M e.2.1) ?_ (fun second h2 => few_whole ?_) (by omega)
  · split
    · rename_i part e
      obtain ⟨cheap, depth, small'⟩ := guard part e
      exact mono (few_check cheap _ _ _ _ _) (fun link h e he => (h e he).symm ▸ small') (by omega)
    · exact done fun _ he => nomatch he
  · iterate 3 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine Counted.step (liftR (few_files _ model.1)) (fun _ _ => ?_) (by omega)
    refine Counted.step (few_start (fun t => batch _ _ _ _ t _ ?_) _ _) (fun _ _ => done trivial) (by omega)
    exact List.forall_mem_append.2 ⟨fun e he => (h1 e he).symm ▸ small, h2⟩
theorem System.extracted {p : ℕ} [Big p] {S S' : System p} (frame : S.frame = S'.frame) (code : S.code = S'.code) (rows : S.rows = S'.rows) (tail : S.tail = S'.tail) (pt : S.pt = S'.pt) (format : S.Format = S'.Format) (c log) :
    ((S.scheme.dress S.schemeLayout).salted.extractor S.scheme.extract c log).map (·.1) = ((S'.scheme.dress S'.schemeLayout).salted.extractor S'.scheme.extract c log).map (·.1) := by
  have d (x) : (S.scheme.extract x).map (·.1) = (S'.scheme.extract x).map (·.1) := by
    simp only [Iop.Scheme.extract, System.scheme, apply_dite (Option.map _), Option.map_some, Option.map_none]
    simp only [dite_eq_ite]
    have this (W) : S.payload W = S'.payload W := by simp only [System.payload, Programs.shape, code, rows, tail]
    exact @if_congr _ _ _ (_) (_) _ _ _ _ (by simp only [this, Programs.shape, code, rows, tail, pt, format]) (by simp only [this, code, rows, pt]) rfl
  simp only [Committed.extractor, Option.map_bind, Function.comp_def, d]
  simp only [Iop.Scheme.dress, System.scheme, System.schemeLayout, frame, code, rows]
end KL
