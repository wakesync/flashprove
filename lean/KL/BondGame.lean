-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondGame.lean: IDs that are told once, and others that are named later and bonded to them. For any bit checks. -/
import KL.CardsKit
namespace KL.Bond
open FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit MeasureTheory
open scoped ENNReal
abbrev Alg := RandomizedOracleAlgorithm
abbrev Reader (W : Type) := Commitment → QueryLog → Option W
abbrev Ids := Commitment × Commitment
variable {α β γ W W' S S' : Type}

/-! ## What is read under an ID doesn't change later -/
/-- Two stages, with the queries of the first and of both. -/
def stages (a : Alg α) (b : α → Alg β) : Alg (α × β × QueryLog × QueryLog) := a.withQueryLog.bind fun x => (b x.1).withQueryLog.bind fun y => .done (x.1, y.1, x.2, x.2 ++ y.2)
open HashCore HashCore.Game in
/-- One more query, which names both IDs. -/
def marked (c : Ids) (b : Alg β) : Alg β := .query (bitsOfBytes ((digOfDigest c.1).bytes ++ (digOfDigest c.2).bytes)) fun _ => b
def Stable (e : Reader W) (e' : Reader S) (δ : ℕ → ℝ≥0∞) : Prop := ∀ (α β : Type) (told : α → Ids) (a : Alg α) (b : α → Alg β) (m n : ℕ), a.QueryBound m → (∀ x, (b x).QueryBound n) →
  Prob (stages a fun x => marked (told x) (b x)) {z | ¬(e (told z.1).1 z.2.2.1 = e (told z.1).1 z.2.2.2 ∧ e' (told z.1).2 z.2.2.1 = e' (told z.1).2 z.2.2.2)} ≤ δ (m + n)
open HashCore HashCore.Game in
theorem stable {N N' A A' : Type} (part : Committed N A) (part' : Committed N' A') (x : Oracle → Option W) (x' : Oracle → Option S) (ok : part.anchor.2.Regular) (ok' : part'.anchor.2.Regular) :
    Stable (part.extractor x) (part'.extractor x') Compiler.collisionError := by
  intro α β told a b m n ha hb
  let mark (x : α) := (digOfDigest (told x).1).bytes ++ (digOfDigest (told x).2).bytes
  have cut h r ys (e : Reach h (stages a fun x => marked (told x) (b x)) [] r ys) : ∃ xs, Reach h a [] r.1 xs ∧ Reach h (b r.1) (bitsOfBytes (mark r.1) :: xs) r.2.1 ys ∧
      preimage r.2.2.1 = preAt (logOf h xs) ∧ preimage r.2.2.2 = preAt (logOf h ys) := by
    obtain ⟨x, xs, e1, e⟩ := reach_bind e
    obtain ⟨y, zs, e2, rfl, rfl⟩ := reach_bind e
    obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
    exact ⟨xs, e1, e2, by rw [← preimage_eq, l1]; simp, by rw [← preimage_eq, l2, l1]; simp⟩
  let X (y : Compiler.Bytes) := [digAt y (part.frame.length + 32 * part.publicFiles.length), digAt y (part'.frame.length + 32 * part'.publicFiles.length)]
  refine (fair_prob_le (X := X) (k := 5) (N := m + n + 1) (fun _ => by simp [X]) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (fun h r ys e => ?_) fun h r ys e bad _ good => (bad ?_).elim).trans (by rw [collision_eq]; simp)
  · obtain ⟨xs, e1, e2, -⟩ := cut h r ys e
    have := (e1.bound ha).2; have := (e2.bound (hb _)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  obtain ⟨xs, -, e2, l1, l2⟩ := cut h r ys e
  have s := suffix_logOf (h := h) (reach_suffix e2)
  rw [logOf_bytes] at s
  have one {N A F : Type} (P : Committed N A) (x : Oracle → Option F) (ok : P.anchor.2.Regular) (c : Commitment) (pl : digOfDigest c ∈ places X (mark r.1))
      (root : ∀ y, digAt y (P.frame.length + 32 * P.publicFiles.length) ∈ X y) : P.extractor x c r.2.2.1 = P.extractor x c r.2.2.2 := by
    have same : pre (digOfDigest c) (logOf h ys) = pre (digOfDigest c) (logOf h xs) := by
      rw [good.pre_stable s (seen_place ((of_logOf xs).mem_push _) pl)]
      have k := good.mono s
      unfold push at k ⊢; split; rfl
      rename_i n; rw [if_neg n] at k
      rw [pre, if_neg fun z : fn h _ = _ => k.2.1 (Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [← z] at pl; exact pl))), Option.or_none]
    rw [Committed.extractor, Committed.extractor, l1, l2, ofBits_digest, preAt_toNat, preAt_toNat, same]
    refine Option.bind_congr fun y e => congrArg x ?_
    have := openAt_stable (part := P) good ((suffix_push _ _ _).trans s) (seen_place (pre_some e) (extra_mem (root y))) ok
    simp only [digestAt_eq, preAt_toNat]
    exact this.symm
  exact ⟨one part x ok _ (both_places _ _).1 fun _ => List.mem_cons_self, one part' x' ok' _ (both_places _ _).2.1 fun _ => List.mem_cons_of_mem _ List.mem_cons_self⟩

/-! ## Games in stages -/
theorem run_joint (h : Hash) (a : Alg α) (b : α → Alg β) (f : α → β → γ) :
    (a.bind fun x => (b x).bind fun y => .done (f x y)).withQueryLog.run h = ((stages a b).run h).map fun z => (f z.1 z.2.1, z.2.2.2) := by
  unfold stages
  induction a with
  | done x => simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withQueryLog, log_map, ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map, List.nil_append]
  | query i next ih => simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, ManyProofsKit.run_bind, ih, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, List.cons_append]
  | sample n next ih => simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, ih, PMF.map_bind]
theorem run_first (h : Hash) (a : Alg α) (b : α → Alg β) (c : α → Ids) (k : α × QueryLog → β → Alg γ) :
    (a.withQueryLog.bind fun x => (b x.1).bind (k x)).run h = ((stages a fun x => marked (c x) (b x)).run h).bind fun z => (k (z.1, z.2.2.1) z.2.1).run h := by
  simp only [stages, marked, RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, ManyProofsKit.run_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [← run_withQueryLog_fst h (b x.1), PMF.bind_bind]; simp only [PMF.pure_bind]
theorem ep_bind_le {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {E F} (h : ∀ x, eventProbability (f x) E ≤ eventProbability (g x) F) : eventProbability (p.bind f) E ≤ eventProbability (p.bind g) F := by
  simp only [eventProbability, PMF.toOuterMeasure_bind_apply] at h ⊢; exact ENNReal.tsum_le_tsum fun z => mul_le_mul_right (h z) _
theorem union {Z ρ₀ ρ₁ ρ₂ : Type} (P : Alg Z) {g₀ : Alg ρ₀} {g₁ : Alg ρ₁} {g₂ : Alg ρ₂} {E₀ E₁ E₂ E} (k₀ : Hash → Z → PMF ρ₀) (k₁ : Hash → Z → PMF ρ₁) (k₂ : Hash → Z → ρ₂)
    (e₀ : ∀ h, g₀.run h = (P.run h).bind (k₀ h)) (e₁ : ∀ h, g₁.run h = (P.run h).bind (k₁ h)) (e₂ : ∀ h, g₂.run h = (P.run h).map (k₂ h))
    (covers : ∀ h z, k₂ h z ∉ E₂ → z ∉ E → eventProbability (k₀ h z) E₀ ≤ eventProbability (k₁ h z) E₁) : Prob g₀ E₀ ≤ Prob g₁ E₁ + Prob g₂ E₂ + Prob P E := by
  unfold Prob
  rw [← lintegral_add_left (Proof.measurable_run _ _), ← lintegral_add_right _ (Proof.measurable_run _ _)]
  refine lintegral_mono fun h => ?_
  have one (p : PMF ρ₀) : p.toOuterMeasure E₀ ≤ 1 := (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  simp only [eventProbability, e₀, e₁, e₂, PMF.map] at covers ⊢
  rw [show (P.run h).toOuterMeasure E = ((P.run h).bind PMF.pure).toOuterMeasure E by rw [PMF.bind_pure]]
  simp only [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add, Function.comp, PMF.toOuterMeasure_pure_apply]
  refine ENNReal.tsum_le_tsum fun z => mul_le_mul_right ?_ _
  split_ifs with a b b
  exacts [(one _).trans le_add_self, (one _).trans (le_add_right le_add_self), (one _).trans le_add_self, (covers h z a b).trans (le_add_right le_self_add)]

/-! ## The games -/
variable {F R R' : Type}
abbrev Test := DeterministicOracleAlgorithm Bool
/-- A check of a file under a root and a plan's own ID. If it passes, the root gives a value, related to whatever the plan's ID gives. Both are read from the queries so far. -/
def Holds (hold : Commitment → Commitment → F → Test) (r : Reader R) (e : Reader W) (Rel : R → W → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ q (a : Alg (Ids × F)), a.QueryBound q → Prob (a.withQueryLog.bind fun x => (hold x.1.1.1 x.1.1.2 x.1.2).asExperimentStep.bind fun ok => .done (x, ok))
    {z | z.2 = true ∧ ¬∀ w ∈ e z.1.1.1.2 z.1.2, ∃ x ∈ r z.1.1.1.1 z.1.2, Rel x w} ≤ ε q
/-- A check of a file under two pairs of IDs, the roots and a plan's own. If it passes, the roots give values, related to whatever the plan's IDs give. All are read from the queries so far. -/
def Ties (tie : Ids → Ids → F → Test) (r : Reader R) (r' : Reader R') (e : Reader W) (e' : Reader S) (Rel : R → R' → W → S → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ q (a : Alg (Ids × Ids × F)), a.QueryBound q → Prob (a.withQueryLog.bind fun x => (tie x.1.1 x.1.2.1 x.1.2.2).asExperimentStep.bind fun ok => .done (x, ok))
    {z | z.2 = true ∧ ¬∀ w ∈ e z.1.1.2.1.1 z.1.2, ∀ s ∈ e' z.1.1.2.1.2 z.1.2, ∃ x ∈ r z.1.1.1.1 z.1.2, ∃ y ∈ r' z.1.1.1.2 z.1.2, Rel x y w s} ≤ ε q
/-- **The bit check under roots.** The files name the plan's IDs. The client checks its proof under these, and the bit check also checks the tie to the roots. -/
@[reducible] def under (A : BitCheck) (tie : Ids → Ids → F → Test) : BitCheck where
  ClientFiles := (Ids × F) × A.ClientFiles
  Shared := (Ids × F) × A.Shared
  Evidence := A.Evidence
  Reading := A.Reading
  shared x := (x.1, A.shared x.2)
  slot x := A.slot x.2
  check _ prompt output x := A.check x.1.1 prompt output x.2
  read roots x evidence := (tie roots x.1.1 x.1.2).bind fun ok => if ok then A.read x.1.1 x.2 evidence else .done fun _ => none
/-- **The system under a root**: commitments are the root's; a proof names the plan's IDs and brings the tie. -/
@[reducible] def rooted (root A : ArgumentSystem) (hold : Commitment → Commitment → F → Test)
    (prove : root.Weights → root.CommitmentRandomness → List Token → List Token → Alg ((Commitment × F) × A.Proof)) : ArgumentSystem :=
  { root with Proof := (Commitment × F) × A.Proof, prove, verify c prompt output x := (hold c x.1.1 x.1.2).bind fun ok => if ok then A.verify x.1.1 prompt output x.2 else .done false }
/-- The roots are told. Later a plan's IDs are told with the tie; then any number of answers follow under them. If the tie passes, each verdict is right of what the roots gave when they were told. -/
def VerdictsAfter (A : BitCheck) (variants : List Token → List (List Token)) (tie : Ids → Ids → F → Test) (r : Reader R) (r' : Reader R')
    (Right : R → R' → List Token → List Token → A.Reading → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (q q' q'' n : ℕ) (St St' : Type) (teller : Alg (Ids × St)) (planner : St → Alg ((Ids × F) × St')) (provider : St' → AdaptiveParty _ _),
    teller.QueryBound q → (∀ s, (planner s).QueryBound q') → (∀ s, (provider s).Bound q'' n) →
    Prob (teller.withQueryLog.bind fun x => (planner x.1.2).bind fun y => (tie x.1.1 y.1.1 y.1.2).asExperimentStep.bind fun ok =>
        ((provider y.2).interact (A.answer variants y.1.1)).bind fun checked => .done (r x.1.1.1 x.2, r' x.1.1.2 x.2, ok, checked))
      {z | z.2.2.1 = true ∧ ∃ prompt output files evidence each readings variant, ((prompt, output, files, evidence), each, readings) ∈ z.2.2.2 ∧ (variant, true) ∈ each ∧
        ∃ v ∈ readings (A.slot files), ¬∃ x ∈ z.1, ∃ y ∈ z.2.1, Right x y variant output v} ≤ ε (q + q' + q'') n
/-- The same for replies. -/
def RepliesAfter (A : ArgumentSystem) (variants : List Token → List (List Token)) (hold : Commitment → Commitment → F → Test) (r : Reader R) (claim : R → List Token → List Token → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (q q' q'' n : ℕ) (St St' : Type) (teller : Alg (Commitment × St)) (planner : St → Alg ((Commitment × F) × St')) (prover : St' → AdaptiveProverEach A.Proof),
    teller.QueryBound q → (∀ s, (planner s).QueryBound q') → (∀ s, (prover s).Bound q'' n) →
    Prob (teller.withQueryLog.bind fun x => (planner x.1.2).bind fun y => (hold x.1.1 y.1.1 y.1.2).asExperimentStep.bind fun ok =>
        (A.interactEach variants y.1.1 (prover y.2)).bind fun checked => .done (r x.1.1 x.2, ok, checked))
      {z | z.2.1 = true ∧ ∃ prompt output, (prompt, output, true) ∈ z.2.2 ∧ ¬∃ x ∈ z.1, claim x prompt output} ≤ ε (q + q' + q'') n
variable {tie : Ids → Ids → F → Test} {r : Reader R} {r' : Reader R'} {e : Reader W} {e' : Reader S} {Rel : R → R' → W → S → Prop} {ε' δ : ℕ → ℝ≥0∞}
theorem qb_joint {c : α → Ids} {a : Alg α} {b : α → Alg β} {m n} (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n) (f : α → β → γ) :
    (a.bind fun x => (marked (c x) (b x)).bind fun y => .done (f x y)).QueryBound (m + n + 1) := qb_bind (n := n + 1) ha fun x => qb_bind (m := n + 1) (n := 0) (fun _ => hb x) fun _ => trivial
/-- All but the answers: the game costs at most the same game at the later telling, the tie, and a change of the roots' readings. -/
theorem late {ρ₀ ρ₁ : Type} (ties : Ties tie r r' e e' Rel ε') (still : Stable r r' δ) (told : α → Ids) (plan : β → Ids × F) {a : Alg α} {b : α → Alg β} {m n} (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n)
    (k₀ : α × QueryLog → β → Alg ρ₀) (f : α → β → γ) (k₁ : γ × QueryLog → Alg ρ₁) {E₀ E₁}
    (covers : ∀ h x y l l', r (told x).1 l = r (told x).1 l' → r' (told x).2 l = r' (told x).2 l' → ((tie (told x) (plan y).1 (plan y).2).evaluate h = true →
      ∀ w ∈ e (plan y).1.1 l', ∀ s ∈ e' (plan y).1.2 l', ∃ u ∈ r (told x).1 l', ∃ v ∈ r' (told x).2 l', Rel u v w s) → eventProbability ((k₀ (x, l) y).run h) E₀ ≤ eventProbability ((k₁ (f x y, l')).run h) E₁) :
    Prob (a.withQueryLog.bind fun x => (b x.1).bind (k₀ x)) E₀ ≤ Prob ((a.bind fun x => (marked (told x) (b x)).bind fun y => .done (f x y)).withQueryLog.bind k₁) E₁ + ε' (m + n + 1) + δ (m + n) := by
  refine (union (stages a fun x => marked (told x) (b x)) _ (fun h z => (k₁ (f z.1 z.2.1, z.2.2.2)).run h) (fun h z => (((told z.1, plan z.2.1), z.2.2.2), (tie (told z.1) (plan z.2.1).1 (plan z.2.1).2).evaluate h))
    (fun h => run_first h a b told k₀) (fun h => ?_) (fun h => ?_) fun h z p s => ?_).trans
    (add_le_add (add_le_add le_rfl (ties _ (a.bind fun x => (marked (told x) (b x)).bind fun y => .done (told x, plan y)) (qb_joint ha hb _))) (still _ _ told a b m n ha hb))
  · rw [ManyProofsKit.run_bind, run_joint, PMF.bind_map]; rfl
  · simp only [ManyProofsKit.run_bind, run_joint, PMF.bind_map, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]; rfl
  · exact covers h _ _ _ _ (not_not.1 s).1 (not_not.1 s).2 fun ok => not_not.1 fun no => p ⟨ok, no⟩
variable (ties : Ties tie r r' e e' Rel ε')
include ties
theorem verdicts {A : BitCheck} {Right ε} (still : Stable r r' δ) (sound : VerdictsSound A e e' Right ε) :
    VerdictsSound (under A tie) r r' (fun x y prompt output v => ∃ w s, Rel x y w s ∧ Right w s prompt output v) fun q => ε (q + 1) + ε' (q + 1) + δ q := fun m n St a ha b hb => by
  refine (late ties still (·.1) (·.2.2.1.1) ha (fun x => hb x.2) _ (fun _ y => (y.2.2.1.1.1, y)) _ fun h x y l l' u v tied => ?_).trans
    (add_le_add_left (add_le_add_left (sound (m + n + 1) 0 _ _ (qb_joint ha (fun x => hb x.2) _) (fun y => .done (y.1, y.2.1, y.2.2.1.2, y.2.2.2)) fun _ => trivial) _) _)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, through_evaluate_bind]
  refine ep_pure_le fun ⟨yes, t, rd, wrong⟩ => ?_
  cases ok : (tie x.1 y.2.2.1.1.1 y.2.2.1.1.2).evaluate h <;> rw [ok] at rd; · cases rd
  refine ⟨yes, t, rd, fun ⟨w, a, s, b, right⟩ => wrong ?_⟩
  obtain ⟨c, d, f, g, rel⟩ := tied ok w a s b
  exact ⟨c, u ▸ d, f, v ▸ g, w, s, rel, right⟩
omit ties

/-! ## What ties -/
variable {F' : Type} {hold : Commitment → Commitment → F → Test} {hold' : Commitment → Commitment → F' → Test} {Same : R → W → Prop} {Same' : R' → S → Prop} {ε : ℕ → ℝ≥0∞}
/-- Without a root, the plan's ID is the one that was told. -/
def itself (root own : Commitment) (_ : Unit) : Test := .done (root = own)
theorem holds_itself : Holds itself e e Eq 0 := fun _ _ _ => by
  refine (lintegral_mono (g := 0) fun h => ?_).trans_eq lintegral_zero
  simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
  exact (ep_bind_zero fun x => ep_pure_zero fun k => k.2 fun w m => ⟨w, (of_decide_eq_true k.1 : x.1.1.1 = _) ▸ m, rfl⟩).le
def both (hold : Commitment → Commitment → F → Test) (hold' : Commitment → Commitment → F' → Test) (roots own : Ids) (f : F × F') : Test :=
  (hold roots.1 own.1 f.1).bind fun ok => if ok then hold' roots.2 own.2 f.2 else .done false
theorem Holds.both (j : Holds hold r e Same ε) (j' : Holds hold' r' e' Same' ε') : Ties (both hold hold') r r' e e' (fun x y w s => Same x w ∧ Same' y s) fun q => ε q + ε' q := fun q a ha => by
  refine (union (E := ∅) a.withQueryLog _ (fun h z => PMF.pure ((((z.1.1.1, z.1.2.1.1), z.1.2.2.1), z.2), (hold z.1.1.1 z.1.2.1.1 z.1.2.2.1).evaluate h)) (fun h z => (((((z.1.1.2, z.1.2.1.2), z.1.2.2.2), z.2), (hold' z.1.1.2 z.1.2.1.2 z.1.2.2.2).evaluate h))) (fun h => ManyProofsKit.run_bind ..) (fun h => ?_) (fun h => ?_) fun h z p _ => ?_).trans
    ((add_le_add (add_le_add (j q (a.bind fun x => .done ((x.1.1, x.2.1.1), x.2.2.1)) (qb_bind (n := 0) ha fun _ => trivial)) (j' q (a.bind fun x => .done ((x.1.2, x.2.1.2), x.2.2.2)) (qb_bind (n := 0) ha fun _ => trivial)))
      (le_of_eq (b := 0) (by simp [Prob, eventProbability]))).trans_eq (add_zero _))
  · simp only [log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  · simp only [log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]; rfl
  simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, Bond.both, through_evaluate_bind]
  refine ep_pure_le fun ⟨ok, no⟩ => ?_
  cases k : (hold z.1.1.1 z.1.2.1.1 z.1.2.2.1).evaluate h <;> rw [k] at ok; · cases ok
  refine ⟨rfl, fun all => p ⟨ok, fun all' => no fun w m s m' => ?_⟩⟩
  obtain ⟨x, a, b⟩ := all w m; obtain ⟨y, c, d⟩ := all' s m'; exact ⟨x, a, y, c, b, d⟩
/-- **A bond** is a batch under another bit check, with one client's files and the bit check's: it passes if the client's check does and a verdict is read at its slot. -/
abbrev Sent (B : BitCheck) := List Token × List Token × B.ClientFiles × B.Evidence
def passes (B : BitCheck) (c : Ids) (x : Sent B) : Test := (B.check c x.1 x.2.1 x.2.2.1).bind fun ok => (B.read c (B.shared x.2.2.1) x.2.2.2).bind fun v => .done (ok && (v (B.slot x.2.2.1)).isSome)
theorem holds_of {X Y : Type} {B : BitCheck} {u : Reader X} {v : Reader Y} {Alike : X → Y → Prop} (sound : VerdictsSound B u v (fun x y _ _ _ => Alike x y) ε) (order : Ids → Ids)
    (gives : ∀ c l, ∀ x ∈ u (order c).1 l, ∀ y ∈ v (order c).2 l, Alike x y → ∀ w ∈ e c.2 l, ∃ z ∈ r c.1 l, Same z w) : Holds (fun root own => passes B (order (root, own))) r e Same ε := fun q a ha => by
  refine le_trans (lintegral_mono fun h => ?_) (sound q 0 _ (a.bind fun x => .done (order x.1, x.2)) (qb_bind (n := 0) ha fun _ => trivial) .done fun _ => trivial)
  simp only [bind, pure, log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind, passes, through_evaluate_bind]
  refine ep_bind_le fun z => ep_pure_le fun ⟨ok, no⟩ => ?_
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 ok; obtain ⟨t, b⟩ := Option.isSome_iff_exists.1 b
  exact ⟨a, t, b, fun ⟨x, m, y, m', k⟩ => no (gives _ _ x m y m' k)⟩

/-! ## Replies -/
variable (j : Holds hold r e Same ε') (still : Stable r r' δ)
include still in
theorem Stable.first : Stable r (fun _ _ => some ()) δ := fun _ _ told a b m n ha hb => by
  refine le_trans (lintegral_mono fun _ => ?_) (still _ _ told a b m n ha hb)
  exact (PMF.toOuterMeasure _).mono fun _ k y => k ⟨y.1, rfl⟩
include j in
theorem Holds.first : Ties (fun roots own => hold roots.1 own.1) r (fun _ _ => some ()) e (fun _ _ => some ()) (fun x _ w _ => Same x w) ε' := fun q a ha => by
  refine le_trans (lintegral_mono fun h => ?_) (j q (a.bind fun x => .done ((x.1.1, x.2.1.1), x.2.2)) (qb_bind (n := 0) ha fun _ => trivial))
  simp only [log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact ep_bind_le fun z => ep_pure_le fun ⟨ok, no⟩ => ⟨ok, fun all => no fun w m _ _ => let ⟨x, a, b⟩ := all w m; ⟨x, a, (), rfl, b⟩⟩

/-! ## The prover names one of some plans. As FaceProof/NamedLast of the library. -/
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
@[reducible] def among (A : ι → BitCheck) : BitCheck where
  ClientFiles := Σ i, (A i).ClientFiles
  Shared := Σ i, (A i).Shared
  Evidence := ∀ i, (A i).Evidence
  Reading := Σ i, (A i).Reading
  shared x := ⟨x.1, (A x.1).shared x.2⟩
  slot x := (A x.1).slot x.2
  check c prompt output x := (A x.1).check c prompt output x.2
  read c x evidence := ((A x.1).read c x.2 (evidence x.1)).bind fun v => .done fun slot => (v slot).map (⟨x.1, ·⟩)
omit [DecidableEq ι] in
theorem prob_sum {ρ : ι → Type} {Z} (P : Alg Z) {g₀ : Alg β} {g : ∀ i, Alg (ρ i)} {E₀} {E : ∀ i, Set (ρ i)} (k₀ : Hash → Z → β) (k : ∀ i, Hash → Z → ρ i) (e₀ : ∀ h, g₀.run h = (P.run h).map (k₀ h)) (e : ∀ i h, (g i).run h = (P.run h).map (k i h))
    (covers : ∀ h z, k₀ h z ∈ E₀ → ∃ i, k i h z ∈ E i) : Prob g₀ E₀ ≤ ∑ i, Prob (g i) (E i) := by
  unfold Prob
  rw [← lintegral_finsetSum _ fun i _ => Proof.measurable_run _ _]
  refine lintegral_mono fun h => ?_
  simp only [eventProbability, e₀, e, PMF.toOuterMeasure_map_apply]
  exact ((P.run h).toOuterMeasure.mono fun z m => Set.mem_iUnion.2 (covers h z m)).trans (measure_iUnion_fintype_le _ _)
end
end KL.Bond
namespace KL.Bond
open FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit
open scoped ENNReal
variable {F R' : Type} {A : ArgumentSystem} {hold : Commitment → Commitment → F → Test} {e : Reader A.Weights} {r' : Reader R'} {ε' δ : ℕ → ℝ≥0∞} {claim}
theorem replies {root : ArgumentSystem} {r : Reader root.Weights} {Same ε} (j : Holds hold r e Same ε') (still : Stable r r' δ) (sound : SoundForWith A e claim ε) (prove) :
    SoundForWith (rooted root A hold prove) r (fun x prompt output => ∃ w, Same x w ∧ claim w prompt output) fun q => ε (q + 1) + ε' (q + 1) + δ q := fun m n St a ha b hb => by
  refine (late j.first still.first (fun x => (x.1, x.1)) (fun y => ((y.2.2.1.1, y.2.2.1.1), y.2.2.1.2)) ha (fun x => hb x.2) _ (fun _ y => (y.2.2.1.1, y)) _ fun h x y l l' u _ tied => ?_).trans
    (add_le_add_left (add_le_add_left (sound (m + n + 1) 0 _ _ (qb_joint ha (fun x => hb x.2) _) (fun y => .done (y.1, y.2.1, y.2.2.2)) fun _ => trivial) _) _)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, through_evaluate_bind]
  refine ep_pure_le fun ⟨yes, wrong⟩ => ?_
  cases ok : (hold x.1 y.2.2.1.1 y.2.2.1.2).evaluate h <;> rw [ok] at yes; · cases yes
  refine ⟨yes, fun ⟨w, a, right⟩ => wrong ?_⟩
  obtain ⟨c, d, -, -, rel⟩ := tied ok w a () rfl
  exact ⟨c, u.trans d, w, rel, right⟩
end KL.Bond
