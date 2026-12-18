-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FewSeeds.lean: a seed drawn after the commitment, and the share of seeds with many replies, for all weights at once. -/
import KL.FewReplies
import Face.Seed
import FaceProof.Through
import VerifiableInference.ManyProofs
set_option exponentiation.threshold 600
noncomputable section
namespace KL.Ends
open Finset FlashProve FlashProve.IdealNoise VerifiableInference MeasureTheory
open scoped ENNReal Classical
/-- **The game.** The committer fixes commitment and text, the client then draws a seed, and the prover answers. It wins by a yes without the claim. -/
def SoundAfterSeed (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights) (claim : system.Weights → (text : List Token) → (seed : ℕ) → (prompt output : List Token) → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × List Token × State)), committer.QueryBound committerQueries →
    ∀ prover : State → ℕ → RandomizedOracleAlgorithm (List Token × List Token × system.Proof), (∀ state seed, (prover state seed).QueryBound proverQueries) →
      Prob (do
          let ((commitment, text, state), queryLog) ← committer.withQueryLog
          let seed ← uniformBits 256
          let (prompt, output, proof) ← prover state seed
          let accepted ← (system.verify commitment prompt output proof).asExperimentStep
          pure (extractor commitment queryLog, text, seed, prompt, output, accepted))
        {(extracted, text, seed, prompt, output, accepted) | accepted = true ∧ ¬ ∃ weights ∈ extracted, claim weights text seed prompt output} ≤ ε (committerQueries + proverQueries)
/-- The share of the seeds with a property. -/
def share (P : ℕ → Prop) : ℝ≥0∞ := ({seed : Fin (2 ^ 256) | P seed}.ncard : ℝ≥0∞) / 2 ^ 256
theorem share_eq (h) (P : ℕ → Prop) : eventProbability ((uniformBits 256).run h) {s | P s} = share P := by
  have any (n m : ℕ) (e : m = n + 1) : eventProbability ((RandomizedOracleAlgorithm.sample n fun d => .done (d : ℕ)).run h) {s | P s} = ({s : Fin m | P s}.ncard : ℝ≥0∞) / m := by
    subst e
    refine (PMF.toOuterMeasure_map_apply _ _ _).trans ?_
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    congr
  exact (any _ (2 ^ 256) (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm).trans (by rw [share, Nat.cast_pow, Nat.cast_ofNat])
theorem bind_le {α β γ : Type} {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {E E'} {δ : α → ℝ≥0∞} (h : ∀ x, eventProbability (f x) E ≤ eventProbability (g x) E' + δ x) :
    eventProbability (p.bind f) E ≤ eventProbability (p.bind g) E' + ∑' x, p x * δ x := by
  unfold eventProbability at *
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => (mul_le_mul_right (h x) _).trans_eq (mul_add ..)
theorem afterSeed {A : ArgumentSystem} {e valid ε claim δ} (sound : SoundForWith A e valid ε) (Bad : A.Weights → List Token → ℕ → Prop) (rare : ∀ w text, share (Bad w text) ≤ δ)
    (gives : ∀ w text, ∀ seed < 2 ^ 256, ∀ p o, valid w p o → ¬Bad w text seed → claim w text seed p o) : SoundAfterSeed A e claim (ε · + δ) := fun a b St com hc pr hp => by
  have : IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  refine le_trans ?_ (add_le_add_left (sound a b _ com hc (fun s => (uniformBits 256).bind (pr s.2)) fun s => by cases b <;> exact fun d => hp _ _) δ)
  rw [Prob, Prob, ← mul_one δ, ← measure_univ (μ := uniformRandomOracle), ← lintegral_const, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun h => ?_
  show eventProbability ((com.withQueryLog.bind _).run h) _ ≤ eventProbability ((com.withQueryLog.bind _).run h) _ + δ
  rw [through_run_bind, through_run_bind]
  refine (bind_le (δ := fun _ => δ) fun x => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  show eventProbability (((uniformBits 256).bind _).run h) _ ≤ eventProbability ((((uniformBits 256).bind _).bind _).run h) _ + δ
  rw [through_run_bind, through_run_bind, through_run_bind, PMF.bind_bind]
  let B : Set ℕ := {s | ∃ w ∈ e x.1.1 x.2, s < 2 ^ 256 → Bad w x.1.2.1 s}
  refine (bind_le (δ := B.indicator 1) fun s => ?_).trans (add_le_add_right ?_ _)
  · by_cases m : s ∈ B
    · rw [Set.indicator_of_mem m]; exact le_add_left ((measure_mono (Set.subset_univ _)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le)
    refine le_add_right ?_
    show eventProbability (((pr _ s).bind _).run h) _ ≤ _
    rw [through_run_bind]
    refine ManyProofsKit.ep_bind_le fun y => ?_
    simp only [bind, through_run_bind, through_run_step, PMF.pure_bind]
    exact ManyProofsKit.ep_pure_le fun ⟨yes, no⟩ => ⟨yes, fun ⟨w, u, v⟩ => no ⟨w, u, gives w _ s (by_contra fun n => m ⟨w, u, (absurd · n)⟩) _ _ v fun k => m ⟨w, u, fun _ => k⟩⟩⟩
  · refine le_trans (le_of_eq ?_) ((share_eq h (· ∈ B)).trans_le ?_)
    · exact (tsum_congr fun s => by by_cases m : s ∈ B <;> simp [m]).trans (PMF.toOuterMeasure_apply ..).symm
    cases k : e x.1.1 x.2 with
    | none => simp [share, B, k]
    | some w => refine le_of_eq_of_le (congrArg (fun S : Set (Fin (2 ^ 256)) => (S.ncard : ℝ≥0∞) / 2 ^ 256) (Set.ext fun s => ?_)) (rare w x.1.2.1); simp only [B, k, Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq, exists_eq_left', s.2, true_imp_iff]
theorem tail {Key Table : Type} [Fintype Key] [DecidableEq Key] [Fintype Table] (marked : Table → Prop) [DecidablePred marked] {k M : ℕ} (keys : Fintype.card Key = 2 ^ k * M) (rare : (#{v : Table | marked v} : ℝ) ≤ Fintype.card Table / 2 ^ k) :
    (#{f : Key → Table | 4 * M < #{key | marked (f key)}} : ℝ) ≤ Fintype.card (Key → Table) / 4 ^ M := by
  have sum : ∑ f : Key → Table, (2 : ℝ) ^ #{key | marked (f key)} = (Fintype.card Table + #{v : Table | marked v} : ℝ) ^ Fintype.card Key := by
    have one (f : Key → Table) : (2 : ℝ) ^ #{key | marked (f key)} = ∏ key, if marked (f key) then (2 : ℝ) else 1 := by rw [prod_ite, prod_const_one, mul_one, prod_const]
    have product := (prod_univ_sum (fun _ : Key => (univ : Finset Table)) fun _ v => if marked v then (2 : ℝ) else 1).symm
    rw [Fintype.piFinset_univ] at product
    simp only [one]
    rw [product, prod_const, card_univ, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have cast : (#{v : Table | marked v} : ℝ) + #{v : Table | ¬ marked v} = Fintype.card Table := by exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset Table)) marked
    congr 1; linarith
  have mean : ∑ f : Key → Table, (2 : ℝ) ^ #{key | marked (f key)} ≤ Fintype.card (Key → Table) * 4 ^ M := by
    rw [sum, Fintype.card_fun, Nat.cast_pow]
    refine (pow_le_pow_left₀ (b := (Fintype.card Table * (1 + 1 / 2 ^ k) : ℝ)) (by positivity) (by rw [mul_add, mul_one, mul_one_div]; linarith) _).trans ?_
    rw [mul_pow, keys, pow_mul (1 + 1 / 2 ^ k : ℝ)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    have e : (1 + 1 / 2 ^ k : ℝ) ^ 2 ^ k ≤ Real.exp 1 := by
      refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    linarith [Real.exp_one_lt_d9]
  have markov : (#{f : Key → Table | 4 * M < #{key | marked (f key)}} : ℝ) * 16 ^ M ≤ ∑ f : Key → Table, (2 : ℝ) ^ #{key | marked (f key)} := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun f mem => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => by positivity)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (mem_filter.1 mem).2.le
  have both := markov.trans mean
  rw [le_div_iff₀ (by positivity)]
  rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, ← mul_assoc] at both
  exact le_of_mul_le_mul_right both (by positivity)
theorem fewTexts (V : ℕ) : ∀ L, ∃ texts : Finset (List ℕ), texts.card ≤ (V + 1) ^ L ∧ ∀ text, text.length ≤ L → (∀ word ∈ text, word < V) → text ∈ texts
  | 0 => ⟨{[]}, by simp, fun text => by cases text <;> simp⟩
  | L + 1 => by
    obtain ⟨texts, few, all⟩ := fewTexts V L
    refine ⟨insert [] ((range V ×ˢ texts).image fun x => x.1 :: x.2), (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_), fun text x y => ?_⟩
    · rw [card_product, card_range, pow_succ, Nat.mul_add_one, Nat.mul_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ few) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    · obtain _ | ⟨a, t⟩ := text; · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.2 ⟨(a, t), mem_product.2 ⟨mem_range.2 (y a (.head _)), all t (Nat.le_of_succ_le_succ x) fun w m => y w (.tail _ m)⟩, rfl⟩)
variable {V P : ℕ} {logits : List ℕ → Row} {source source' : ℕ → ℕ → ℕ} {T n limit : ℕ} {text : List ℕ}
theorem within_finite : (within V logits source T text n limit).Finite := let ⟨s, _, all⟩ := fewTexts V n; s.finite_toSet.subset fun r m => all r m.1.le m.2.1
theorem within_congr (room : text.length + n ≤ P) (same : ∀ t < P, ∀ v < V, source t v = source' t v) : within V logits source T text n limit = within V logits source' T text n limit := by
  refine Set.ext fun r => and_congr_right fun long => and_congr_right fun words => iff_of_eq (congrArg (· ≤ _) (sum_congr rfl fun i m => congrArg (min · _) ?_))
  have lt := mem_range.1 m
  have y : r.getD i 0 < V := by rw [List.getD_eq_getElem _ _ (long ▸ lt)]; exact words _ (List.getElem_mem _)
  have x : (text ++ r.take i).length - 1 < P := by simp only [List.length_append, List.length_take]; omega
  have one {f g : Row} (h : ∀ v < V, f v = g v) : largest V f ≤ largest V g := largest_le (Nat.zero_lt_of_lt y) fun v k => (h v k).trans_le (le_largest _ k)
  unfold gapFrom; refine le_antisymm (one fun v k => ?_) (one fun v k => ?_) <;> simp only [same _ x _ k, same _ x _ y]
/-- Classes of the sum, each with bits for 1,000 tokens and bits once. -/
def levels : List (ℕ × ℕ × ℕ) := [(1, 214, 14), (2, 286, 19), (3, 393, 26), (4, 557, 40), (5, 844, 72)]
def bitsAt (level : ℕ × ℕ × ℕ) (length : ℕ) : ℕ := level.2.1 * length / 1000 + level.2.2
variable (V logits source text) in
/-- The replies of a length at temperature 1 within a class of the sum. -/
def replies (length sumClass : ℕ) : Set (List ℕ) := within V logits source 256 text length ((length + 128) * 2 ^ (sumClass + 1))
open Real in
theorem anyLength {tilt : ℝ} {d p x a b e : ℕ} (few : V ≤ 2 ^ 18) (warm : 1 < tilt) (clip : exp (-(tilt * (11 / 4))) ≤ d / 2 ^ 70)
    (base : (1105321610496 : ℕ) / 2 ^ 40 * (tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256)) + 2 ^ 18 * (d / 2 ^ 70 + (1 + (1105321610496 : ℕ) / 2 ^ 40 * (tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256))) / 2 ^ 31) ≤ (p : ℝ) / 2 ^ 40)
    (step : exp (tilt * (e / 2 ^ 16)) ≤ 2 ^ 0 * (x / 2 ^ 20)) (last : p ^ 1000 * (x ^ 1000 / 2 ^ 19980 + 1) * 2 ^ 0 ≤ 2 ^ (a + 40 * 1000 + 20) ∧ x ^ 128 ≤ 2 ^ (b + 20 * 128) ∧ x ^ 1000 ≤ (x ^ 1000 / 2 ^ 19980 + 1) * 2 ^ 19980) :
    idealBound V n 256 (11 / 4) ((e * (n + 128) : ℕ) / 2 ^ 16) 0 tilt 1 ≤ 2 ^ (a * n / 1000 + (b + 1)) := by
  rw [pow_zero, one_mul] at step
  have up (m : ℕ) : exp (tilt * (e / 2 ^ 16)) ^ m ≤ x ^ m / 2 ^ (20 * m) := (pow_le_pow_left₀ (exp_pos _).le step m).trans_eq (by rw [div_pow, pow_mul])
  generalize x ^ 1000 / 2 ^ 19980 + 1 = y at last
  have all := certified V (S := 1000 * (e / 2 ^ 16)) few warm clip base (k := 0) (x := y) (by
    rw [mul_left_comm, show (1000 : ℝ) = (1000 : ℕ) from rfl, exp_nat_mul, pow_zero, one_mul]
    refine (up 1000).trans (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
    rw [show 20 * 1000 = 20 + 19980 from rfl, pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have := last.2.2; generalize 19980 = z, 1000 = u at this ⊢; exact_mod_cast this) last.1
  have once := (up 128).trans (div_le_of_le_mul₀ (b := 2 ^ (20 * 128)) (c := 2 ^ b) (by positivity) (by positivity) (by rw [← pow_add]; have := last.2.1; generalize b + 20 * 128 = z, 128 = u at this ⊢; exact_mod_cast this))
  have factor : 0 < tokenFactor 256 tilt := mul_pos (exp_pos _) (div_pos (by push_cast; linarith) (by push_cast; linarith))
  have rest : 0 ≤ tokenRest 256 (11 / 4) tilt 1 := by unfold tokenRest; positivity
  unfold idealBound at all ⊢
  rw [pow_zero, mul_one, mul_left_comm, show (1000 : ℝ) = (1000 : ℕ) from rfl, exp_nat_mul, ← mul_pow] at all
  rw [pow_zero, mul_one, show tilt * ((e * (n + 128) : ℕ) / 2 ^ 16) = (128 + n : ℕ) * (tilt * (e / 2 ^ 16)) by push_cast; ring, exp_nat_mul, pow_add, mul_assoc, ← mul_pow, add_comm b, ← add_assoc, pow_add, mul_comm]
  refine mul_le_mul (le_of_pow_le_pow_left₀ (n := 1000) (by omega) (by positivity) ?_) once (by positivity) (by positivity)
  rw [pow_right_comm, ← pow_mul 2]
  exact (pow_le_pow_left₀ (by positivity) all n).trans ((pow_mul ..).symm.trans_le (pow_le_pow_right₀ one_le_two (by omega)))
theorem few_replies (few : V ≤ 2 ^ 18) (some : text ≠ []) (room : text.length + n ≤ P) : ∀ q ∈ levels, idealMean P V (fun source => (replies V logits source text n q.1).ncard) ≤ 2 ^ bitsAt q n := by
  simp only [levels, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (mean_within V logits 256 text (tilt := 112 / 8) some room (by norm_num) (by norm_num)).trans (anyLength (d := 22504) (p := 1190625873453) (x := 1122565) (b := 13) few (by norm_num)
      (exp_neg_le_of (k := 55) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 85 / 8) some room (by norm_num) (by norm_num)).trans (anyLength (d := 241321657) (p := 1220443441366) (x := 1151107) (b := 18) few (by norm_num)
      (exp_neg_le_of (k := 42) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 63 / 8) some room (by norm_num) (by norm_num)).trans (anyLength (d := 464521911299) (p := 1266497842027) (x := 1195046) (b := 25) few (by norm_num)
      (exp_neg_le_of (k := 31) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 52 / 8) some room (by norm_num) (by norm_num)).trans (anyLength (d := 20421741866695) (p := 1311568629723) (x := 1293240) (b := 39) few (by norm_num)
      (exp_neg_le_of (k := 25) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 48 / 8) some room (by norm_num) (by norm_num)).trans (anyLength (d := 80777356574013) (p := 1346403096992) (x := 1536242) (b := 71) few (by norm_num)
      (exp_neg_le_of (k := 23) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
/-- A 32-bit number for each seed, position and word. -/
abbrev NoiseTables (positions words : ℕ) : Type := Fin (2 ^ 256) → Fin positions → Fin words → Fin (2 ^ 32)
def NoiseTables.read (tables : NoiseTables P V) (seed position word : ℕ) : ℕ := if h : seed < 2 ^ 256 ∧ position < P ∧ word < V then tables ⟨seed, h.1⟩ ⟨position, h.2.1⟩ ⟨word, h.2.2⟩ else 0
variable (V P) in
/-- The largest share of seeds, over all functions and texts, at which some length and class have many replies. -/
def manyShare {W : Type} (logits : W → List ℕ → Row) (noise : ℕ → ℕ → ℕ → ℕ) (spare : ℕ) : ℝ≥0∞ := ⨆ w, ⨆ text : List ℕ, share fun seed =>
  (text ≠ [] ∧ ∀ word ∈ text, word < V) ∧ ∃ length, text.length + length ≤ P ∧ ∃ level ∈ levels, 2 ^ (bitsAt level length + spare) ≤ (replies V (logits w) (noise seed) text length level.1).ncard
theorem tables_of {W : Type} (logits : W → List ℕ → Row) {noise : ℕ → ℕ → ℕ → ℕ} (small : ∀ s < 2 ^ 256, ∀ t v, noise s t v < 2 ^ 32) : ∃ f : NoiseTables P V, manyShare V P logits noise = manyShare V P logits f.read :=
  ⟨fun s t v => ⟨_, small s s.2 t v⟩, funext fun _ => iSup_congr fun w => iSup_congr fun text => congrArg (fun S : Set (Fin (2 ^ 256)) => (S.ncard : ℝ≥0∞) / 2 ^ 256) (Set.ext fun s => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun fit =>
    exists_congr fun q => and_congr_right fun _ => by rw [replies, replies, within_congr fit]; intro t a v b; rw [NoiseTables.read, dif_pos ⟨s.2, a, b⟩])⟩
theorem mostTables {W : Type} [Fintype W] (logits : W → List ℕ → Row) (few : V ≤ 2 ^ 18) {k c : ℕ} (small : k ≤ 256) (count : Fintype.card W * ((V + 1) ^ P * (P * 5)) * 2 ^ c ≤ 4 ^ 2 ^ (256 - k)) :
    ({f : NoiseTables P V | ¬manyShare V P logits f.read k ≤ 20 * P / 2 ^ k}.ncard : ℝ) ≤ Fintype.card (NoiseTables P V) / 2 ^ c := by
  obtain ⟨texts, most, all⟩ := fewTexts V P
  have keys : Fintype.card (Fin (2 ^ 256)) = 2 ^ k * 2 ^ (256 - k) := by rw [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' small]
  have split : (2 : ℝ≥0∞) ^ 256 = 2 ^ k * ((2 ^ (256 - k) : ℕ) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' small]
  generalize 2 ^ (256 - k) = M at *
  let marked (i : W × List ℕ × ℕ × ℕ × ℕ × ℕ) (v : Fin P → Fin V → Fin (2 ^ 32)) := (i.2.1 ≠ [] ∧ i.2.1.length + i.2.2.1 ≤ P) ∧ 2 ^ (bitsAt i.2.2.2 i.2.2.1 + k) ≤ (replies V (logits i.1) (readSource v) i.2.1 i.2.2.1 i.2.2.2.1).ncard
  let Q := range P ×ˢ levels.toFinset; let I := (univ : Finset W) ×ˢ texts ×ˢ Q
  have cells : #Q ≤ P * 5 := by rw [card_product, card_range]; exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)
  have rare i (m : i ∈ I) : (#{v | marked i v} : ℝ) ≤ Fintype.card (Fin P → Fin V → Fin (2 ^ 32)) / 2 ^ k := by
    by_cases fit : i.2.1 ≠ [] ∧ i.2.1.length + i.2.2.1 ≤ P; swap
    · rw [filter_false_of_mem fun _ _ h => fit h.1, card_empty, Nat.cast_zero]; positivity
    have := few_replies (logits := logits i.1) few fit.1 fit.2 _ (List.mem_toFinset.1 (mem_product.1 (mem_product.1 (mem_product.1 m).2).2).2)
    rw [idealMean_eq, ← card_sources, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at this
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left (le_trans ?_ this) (by positivity)
    rw [mul_left_comm, ← pow_add, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun v m => by exact_mod_cast (mem_filter.1 m).2.2).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
  have sub : {f : NoiseTables P V | ¬manyShare V P logits f.read k ≤ 20 * P / 2 ^ k} ⊆ ↑(I.biUnion fun i => {f : NoiseTables P V | 4 * M < #{key | marked i (f key)}}) := fun f m => by
    by_contra no
    refine m (iSup_le fun w => iSup_le fun text => ?_)
    have each q (m : q ∈ Q) : #{key | text ∈ texts ∧ marked (w, text, q) (f key)} ≤ 4 * M := by
      by_cases t : text ∈ texts; swap; · simp [t]
      simp only [t, true_and]
      refine not_lt.1 fun many => no (mem_coe.2 (mem_biUnion.2 ⟨(w, text, q), mem_product.2 ⟨mem_univ w, mem_product.2 ⟨t, m⟩⟩, ?_⟩))
      rw [mem_filter_univ]; exact many
    have zero (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have top (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [share, ENNReal.div_le_iff (zero _) (top _), split, ← mul_assoc, ENNReal.div_mul_cancel (zero _) (top _)]
    refine le_trans (Nat.cast_le.2 ((Set.ncard_le_ncard (t := ↑(Q.biUnion fun q => {key | text ∈ texts ∧ marked (w, text, q) (f key)})) ?_).trans
      ((Set.ncard_coe_finset _).trans_le ((card_biUnion_le_card_mul _ _ _ each).trans (Nat.mul_le_mul_right _ cells))))) (le_of_eq (by push_cast; ring))
    rintro s ⟨fit, n, room, q, m, many⟩; have := List.length_pos_iff.2 fit.1
    refine mem_coe.2 (mem_biUnion.2 ⟨(n, q), mem_product.2 ⟨mem_range.2 (show n < P by omega), List.mem_toFinset.2 m⟩, mem_filter.2 ⟨mem_univ _, all _ (by omega) fit.2, ⟨fit.1, room⟩, many.trans_eq (congrArg (replies V _ · _ _ _ |>.ncard) ?_)⟩⟩)
    funext t v; simp only [NoiseTables.read, readSource, s.2, true_and]
  refine (Nat.cast_le.2 ((Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).trans_le card_biUnion_le))).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun i m => tail (marked i) keys (rare i m)).trans ?_
  have size : ((#I * 2 ^ c : ℕ) : ℝ) ≤ (4 ^ M : ℕ) := Nat.cast_le.2 (le_trans (by
    rw [card_product, card_product, card_univ]; gcongr) count)
  push_cast at size
  generalize Fintype.card (NoiseTables P V) = N
  rw [sum_const, nsmul_eq_mul, mul_div_left_comm, div_eq_mul_one_div _ (2 ^ c : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact size
end KL.Ends
