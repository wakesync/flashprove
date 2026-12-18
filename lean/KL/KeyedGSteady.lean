-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGSteady.lean: digests that are named late. What is read under any number of told digests doesn't change later, and a game with a late digest costs two games at the later time and such a change. After KL/BondGame. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedKitsGame
noncomputable section
namespace KL.Keyed.Proof.OneGame
open FlashProve FlashProve.Compiler VerifiableInference KL.AnyFiles Counted
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
local notation "Alg" => RandomizedOracleAlgorithm
variable {P C X R α β : Type}
/-- A step, with its queries. -/
def logged : Det α → Det (α × QueryLog)
  | .done a => .done (a, [])
  | .query x k => .query x fun r => (logged (k r)).bind fun y => .done (y.1, (x, r) :: y.2)
theorem step_bind (f : α → Det β) : ∀ d : Det α, (d.bind f).asExperimentStep = d.asExperimentStep.bind fun a => (f a).asExperimentStep
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun r => step_bind f (k r))
theorem logged_eq : ∀ d : Det α, (logged d).asExperimentStep = d.asExperimentStep.withQueryLog
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun r => by rw [step_bind, logged_eq]; rfl)
theorem logged_asks (h) : ∀ d : Det α, Compiler.asks h (logged d) = Compiler.asks h d
  | .done _ => rfl
  | .query x k => by
    have := asks_bind h (logged (k (h x))) fun y => .done (y.1, (x, h x) :: y.2)
    rw [logged, Compiler.asks, Compiler.asks]; erw [this, logged_asks, List.append_nil]
theorem logged_few : ∀ {d : Det α} {n}, FewAlg d n Any → FewAlg (logged d) n Any
  | .done _, _, _ => trivial
  | .query .., _, k => ⟨k.1, fun r => FewAlg.bind (logged_few (k.2 r)) (fun _ _ => trivial) le_rfl⟩
theorem alg_assoc {γ} (f : α → Alg β) (g : β → Alg γ) : ∀ a : Alg α, (a.bind f).bind g = a.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun r => alg_assoc f g (k r))
  | .sample n k => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun r => alg_assoc f g (k r))
theorem log_bind (f : α → Alg β) : ∀ a : Alg α, (a.bind f).withQueryLog = a.withQueryLog.bind fun x => (f x.1).withQueryLog.bind fun y => .done (y.1, x.2 ++ y.2)
  | .done x => by
    have k : ∀ b : Alg (β × QueryLog), b = b.bind fun y => .done (y.1, [] ++ y.2) := fun b => by
      induction b with
      | done _ => rfl
      | query x k ih => exact congrArg (RandomizedOracleAlgorithm.query x) (funext ih)
      | sample n k ih => exact congrArg (RandomizedOracleAlgorithm.sample n) (funext ih)
    exact k _
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun r => by rw [log_bind, alg_assoc, alg_assoc]; simp only [alg_assoc]; rfl)
  | .sample n k => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun r => log_bind f (k r))
theorem log_log : ∀ a : Alg α, a.withQueryLog.withQueryLog = a.withQueryLog.bind fun x => .done (x, x.2)
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun r => by erw [log_bind, log_log]; simp only [alg_assoc]; simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withQueryLog, List.append_nil])
  | .sample n k => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun r => log_log (k r))
open HashCore HashCore.Game in
/-- One more query, which names these digests. -/
def marked (told : List Commitment) (b : Alg β) : Alg β := .query (bitsOfBytes (OneLog.row told)) fun _ => b
/-- Two stages with the mark between them. The second reads the queries of the first. -/
def joint (told : α → List Commitment) (a : Alg α) (b : α × QueryLog → Alg β) : Alg ((α × QueryLog) × β × QueryLog) :=
  a.withQueryLog.bind fun x => (marked (told x.1) (b x)).withQueryLog.bind fun y => .done (x, y.1, x.2 ++ y.2)
/-- What is read under the told digests doesn't change later, but with chance δ. -/
def Steady {V : Type} (told : C → List Commitment) (read : C → QueryLog → V) (δ : ℕ → ℝ≥0∞) : Prop := ∀ (α β : Type) (name : α → C) (a : Alg α) (b : α × QueryLog → Alg β) (m n : ℕ), a.QueryBound m → (∀ x, (b x).QueryBound n) →
  Prob (joint (told ∘ name) a b) {z | read (name z.1.1) z.1.2 ≠ read (name z.1.1) z.2.2} ≤ δ (m + n)
open HashCore HashCore.Game ManyProofsKit in
theorem steady {I N : Type} {A F : I → Type} (part : ∀ i, Committed N (A i)) (x : ∀ i, Oracle → Option (F i)) (ok : ∀ i, (part i).anchor.2.Regular) (at' : List ℕ) (placed : ∀ i, (part i).frame.length + 32 * (part i).publicFiles.length ∈ at')
    (told : C → List Commitment) {t} (brief : ∀ c, (told c).length ≤ 8 + t) (under : C → I → Commitment) (among : ∀ c i, under c i ∈ told c) :
    Steady told (fun c log i => (part i).extractor (x i) (under c i) log) (collisionErrorAt (at'.length + t)) := by
  intro α β name a b m n ha hb
  let mark (y : α) := OneLog.row (told (name y))
  have cut h r ys (e : Reach h (joint (told ∘ name) a b) [] r ys) : ∃ xs, Reach h a [] r.1.1 xs ∧ Reach h (b r.1) (bitsOfBytes (mark r.1.1) :: xs) r.2.1 ys ∧
      preimage r.1.2 = preAt (logOf h xs) ∧ preimage r.2.2 = preAt (logOf h ys) := by
    obtain ⟨x, xs, e1, e⟩ := reach_bind e
    obtain ⟨y, zs, e2, rfl, rfl⟩ := reach_bind e
    obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
    exact ⟨xs, e1, e2, by rw [← preimage_eq, l1]; simp, by rw [← preimage_eq, l2, l1]; simp⟩
  let X (y : Compiler.Bytes) := at'.map (digAt y) ++ (List.range t).map fun i => digAt y (32 * (8 + i))
  refine (fair_prob_le (X := X) (k := max 5 (at'.length + t)) (N := m + n + 1) (fun _ => le_max_of_le_right (by simp [X])) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (fun h r ys e => ?_) fun h r ys e bad _ good => (bad ?_).elim).trans (by rw [collisionAt_eq]; simp)
  · obtain ⟨xs, e1, e2, -⟩ := cut h r ys e
    have := (e1.bound ha).2; have := (e2.bound (hb _)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  obtain ⟨xs, -, e2, l1, l2⟩ := cut h r ys e
  have s := suffix_logOf (h := h) (reach_suffix e2)
  rw [logOf_bytes] at s
  funext i
  let c := under (name r.1.1) i
  have pl : digOfDigest c ∈ Game.places X (mark r.1.1) := OneLog.row_places (X := fun y => at'.map (digAt y)) (brief _) (among _ i)
  have same : pre (digOfDigest c) (logOf h ys) = pre (digOfDigest c) (logOf h xs) := by
    rw [good.pre_stable s (seen_place ((of_logOf xs).mem_push _) pl)]
    have k := good.mono s
    unfold push at k ⊢; split; rfl
    rename_i n; rw [if_neg n] at k
    rw [pre, if_neg fun z : fn h _ = _ => k.2.1 (Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [← z] at pl; exact pl))), Option.or_none]
  show (part i).extractor (x i) c r.1.2 = (part i).extractor (x i) c r.2.2
  rw [Committed.extractor, Committed.extractor, l1, l2, ofBits_digest, preAt_toNat, preAt_toNat, same]
  refine Option.bind_congr fun y e => congrArg (x i) ?_
  have := openAt_stable (part := part i) good ((suffix_push _ _ _).trans s) (seen_place (pre_some e) (extra_mem (List.mem_append_left _ (List.mem_map_of_mem (f := digAt y) (placed i))))) (ok i)
  simp only [digestAt_eq, preAt_toNat]
  exact this.symm
theorem Steady.map {V V' : Type} {told : C → List Commitment} {read : C → QueryLog → V} {read' : C → QueryLog → V'} {δ δ'} (k : Steady told read δ) (same : ∀ c l l', read c l = read c l' → read' c l = read' c l') (le : ∀ q, δ q ≤ δ' q) :
    Steady told read' δ' := fun α β name a b m n ha hb => by
  refine (le_trans (MeasureTheory.lintegral_mono fun _ => ?_) (k α β name a b m n ha hb)).trans (le _)
  exact (PMF.toOuterMeasure _).mono fun _ => mt (same _ _ _)
open ManyProofsKit in
/-- **A late digest.** All that the cheater does is the first stage of two other games, whose first step also hands out its queries. -/
theorem GameOn.late {C₁ X₁ R₁ C₂ X₂ R₂ V : Type} {pre : Det P} {w} (short : FewAlg pre w Any) {answer : C → X → Det R} {bad : C → QueryLog → X → R → Prop}
    {answer₁ : C₁ → X₁ → Det R₁} {bad₁ ε₁} (one : GameOn (logged pre) answer₁ bad₁ ε₁) {answer₂ : C₂ → X₂ → Det R₂} {bad₂ ε₂} (two : GameOn (logged pre) answer₂ bad₂ ε₂)
    {told : C → List Commitment} {read : C → QueryLog → V} {δ} (still : Steady told read δ) (n₁ : C → X → C₁) (s₁ : C → X → QueryLog → X₁) (n₂ : C → X → C₂) (s₂ : C → X → X₂)
    (covers : ∀ h c log x log', read c log = read c log' → bad c log x ((answer c x).evaluate h) → ¬bad₂ (n₂ c x) log' (s₂ c x) ((answer₂ (n₂ c x) (s₂ c x)).evaluate h) →
      bad₁ (n₁ c x) log' (s₁ c x log') ((answer₁ (n₁ c x) (s₁ c x log')).evaluate h)) :
    GameOn pre answer bad fun q => ε₁ (q + 1) + ε₂ (q + 1) + δ (w + q) := fun a b St committer few prover few' => by
  let J := joint (told ∘ fun y : C × St => y.1) (pre.asExperimentStep.bind committer) fun y => prover y.1.2 y.2
  let all {D : Type} (n : C → X → D) (p : P × QueryLog) : Alg (D × C × X) := (committer p.1).withQueryLog.bind fun c => (marked (told c.1.1) (prover c.1.2 (p.2 ++ c.2))).bind fun x => .done (n c.1.1 x, c.1.1, x)
  have bound {D : Type} (n : C → X → D) p : (all n p).QueryBound (a + b + 1) := qb_bind (n := b + 1) (qb_log (few _)) fun c => qb_bind (m := b + 1) (n := 0) (fun _ => few' ..) fun _ => trivial
  have ran {D : Type} (n : C → X → D) : ((logged pre).asExperimentStep.bind (all n)).withQueryLog = J.bind fun z => .done ((n z.1.1.1 z.2.1, z.1.1.1, z.2.1), z.2.2) := by
    simp only [J, joint, all, logged_eq, log_bind, log_log, alg_assoc, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withQueryLog, List.append_nil, List.append_assoc]; rfl
  have g₁ := one (a + b + 1) 0 _ (all n₁) (bound _) (fun s log => .done (s₁ s.1 s.2 log)) fun _ _ => trivial
  have g₂ := two (a + b + 1) 0 _ (all n₂) (bound _) (fun s _ => .done (s₂ s.1 s.2)) fun _ _ => trivial
  have g₃ := still _ _ (fun y : C × St => y.1) (pre.asExperimentStep.bind committer) (fun y => prover y.1.2 y.2) (w + a) b (qb_bind short.queryBound few) fun _ => few' ..
  rw [ran] at g₁ g₂; rw [add_assoc w] at g₃
  refine (Bond.union J (fun h z => .pure (bad z.1.1.1 z.1.2 z.2.1 ((answer z.1.1.1 z.2.1).evaluate h))) (fun h z => let c := z.1.1.1; let x := z.2.1; .pure (bad₁ (n₁ c x) z.2.2 (s₁ c x z.2.2) ((answer₁ (n₁ c x) (s₁ c x z.2.2)).evaluate h)))
    (fun h z => let c := z.1.1.1; let x := z.2.1; bad₂ (n₂ c x) z.2.2 (s₂ c x) ((answer₂ (n₂ c x) (s₂ c x)).evaluate h)) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h z no same => ?_).trans (add_le_add (add_le_add g₁ g₂) g₃)
  · simp only [J, joint, marked, RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, ManyProofsKit.run_bind, run_step, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [← run_withQueryLog_fst h (prover ..), PMF.bind_bind]; simp only [PMF.pure_bind]
  · simp only [ManyProofsKit.run_bind, run_step, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]
  · simp only [ManyProofsKit.run_bind, run_step, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]; rfl
  exact ep_pure_le fun yes => covers h _ _ _ _ (not_not.1 same) yes no
end KL.Keyed.Proof.OneGame
