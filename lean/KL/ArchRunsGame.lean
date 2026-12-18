-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsGame.lean: one message after a party that begins runs of indexers and tells digests on its way. An indexer's queries count for collisions and pay their own price. After KL/PathsAfter and KL/KeyedGStagedSteady. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. -/
import KL.ArchRunsAcross
import KL.KeyedGStagedSteady
set_option autoImplicit false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open CommitAndProve.Architecture (Staging Record)
open Keyed.Staged.Proof (markOf logOf_mark card_marked Unhit le_tot)
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
local notation "Det" => DeterministicOracleAlgorithm
variable {N O V I J X R A α : Type} {P : J → Type} {h : Hash} {H : Game.Log}
attribute [local irreducible] Keyed.Staged.Proof.marked in
/-- A new answer that was marked. -/
theorem hit_le {n : ℕ} {a : Alg α} {E : Set α} (len : ∀ h r ys, Reach h a [] r ys → ys.length ≤ n) (cover : ∀ h r ys, Reach h a [] r ys → r ∈ E → ¬Unhit h ys) : Prob a E ≤ ((n * (n + 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  let Φ : Game.Wt := fun h x xs => if New h x xs ∧ digOfDigest (h x) ∈ Keyed.Staged.Proof.marked xs then 1 else 0
  let Ψ : Game.Wt := fun _ _ xs => ((xs.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256
  have mΦ x xs : Measurable fun h => Φ h x xs := measurable_of_local (S := {y | y ∈ x :: xs}) (List.finite_toSet _) fun a b e => by
    simp only [Φ, New, logOf_congr fun y m => e y (List.mem_cons_of_mem _ m), e x List.mem_cons_self]; congr
  refine (Game.prob_le (Φ := Φ) (Ψ := Ψ) (T := fun _ => 0) mΦ (fun _ _ => measurable_const) measurable_const (fun x xs h₀ => ?_) (fun h r ys q m => ?_) fun h r ys q => ?_).trans_eq (by rw [lintegral_zero, zero_add])
  · have lg h : logOf (Game.ov xs h₀ h) xs = logOf h₀ xs := logOf_congr fun y m => if_pos m
    by_cases n : New h₀ x xs; swap
    · refine le_of_eq_of_le (b := 0) ?_ zero_le
      rw [New] at n; simp only [Φ, New, lg, n, false_and, if_false, lintegral_zero]
    have nx : x ∉ xs := fun m => n.2 (asked_logOf.2 (n.1.symm ▸ m))
    have lg1 d h : logOf (Game.ov (x :: xs) (Function.update h₀ x d) h) xs = logOf h₀ xs := logOf_congr fun y m => by
      rw [Game.ov, if_pos (List.mem_cons_of_mem _ m), Function.update_of_ne (by rintro rfl; exact nx m)]
    have val d h : Game.ov (x :: xs) (Function.update h₀ x d) h x = d := by simp [Game.ov]
    refine (ov_fresh nx h₀ (mΦ x xs)).trans_le ?_
    rw [New] at n
    simp only [Φ, Ψ, New, lg1, n.1, n.2, val, not_false_eq_true, true_and, lintegral_const, measure_univ, mul_one]
    refine le_of_eq_of_le (Eq.trans ?_ (avg_mem (Keyed.Staged.Proof.marked xs) (q := fun d => digOfDigest d ∈ Keyed.Staged.Proof.marked xs) fun _ => Iff.rfl)) (ENNReal.div_le_div_right (Nat.cast_le.2 ((card_marked xs).trans (Nat.le_succ _))) _)
    congr 1; funext d; congr
  · rw [zero_add]; by_contra no
    exact cover h r ys q m fun x xs s n m => no (le_trans (if_pos ⟨n, m⟩).ge (le_tot Φ s))
  · have all : ∀ xs : Qs, tot Ψ h xs = ((xs.length * (xs.length + 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := fun xs => by
      induction xs with
      | nil => simp [tot]
      | cons x xs ih =>
        rw [tot, ih, ← ENNReal.add_div, ← Nat.cast_add, List.length_cons, show (xs.length + 1) * (xs.length + 1 + 1) = xs.length * (xs.length + 1) + 2 * (xs.length + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos, add_comm (xs.length + 1)]
    have := len h r ys q
    rw [all]; gcongr
theorem unhit_congr {h' : Hash} {ys ys' : Qs} (e : ys.map (fun x => (x, h x)) = ys'.map fun x => (x, h' x)) (u : Unhit h ys) : Unhit h' ys' := by
  obtain rfl : ys = ys' := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) e
  have same x (m : x ∈ ys) : h x = h' x := (Prod.mk.inj (List.map_inj_left.1 e x m)).2
  intro x xs s n
  have l : logOf h xs = logOf h' xs := logOf_congr fun y m => same y (s.subset (List.mem_cons_of_mem _ m))
  rw [← same x (s.subset List.mem_cons_self)]; exact u x xs s (by unfold New at n ⊢; rwa [l])
/-- As fair_prob_le, with marks. -/
theorem fair_marked_le {Y : Bytes → List Dig} {k n : ℕ} (few : ∀ x, (Y x).length ≤ k) {Φ Ψ : Game.Fn → Game.Log → ℝ≥0∞} {B : ℝ≥0∞} (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) {a : Alg α} {E : Set α}
    (T : Set Game.Fn) (len : ∀ h r ys, Reach h a [] r ys → ys.length ≤ n) (cover : ∀ h r ys, Reach h a [] r ys → r ∈ E → short (fn h) ∉ T → Game.Good Y (logOf h ys) → Unhit h ys → 1 ≤ sumL (Φ (short (fn h))) (logOf h ys)) :
    Prob a E ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + ((((k + 12) * (n * (n + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + B) := by
  let U (log : QueryLog) : Prop := ∀ h ys, List.map (fun x => (x, h x)) ys = log.reverse → Unhit h ys
  have one := fair_prob_le few fair bound (a := a.withQueryLog) (E := {r | r.1 ∈ E ∧ U r.2}) T (fun h r ys e => len h _ ys (reach_log e).1) fun h r ys e m nt k =>
    cover h _ ys (reach_log e).1 m.1 nt k (m.2 h ys (by simpa using (reach_log e).2))
  have two := hit_le (a := a.withQueryLog) (E := {r | ¬U r.2}) (fun h r ys e => len h _ ys (reach_log e).1) fun h r ys e m u => m fun h' ys' z => unhit_congr (by simpa [z] using (reach_log e).2) u
  refine le_trans (b := Prob a.withQueryLog {r | r.1 ∈ E ∧ U r.2} + Prob a.withQueryLog {r | ¬U r.2}) ?_ ((add_le_add one two).trans_eq ?_)
  · refine le_trans (lintegral_mono fun h => ?_) (lintegral_add_left (measurable_eventProbability_run _ _) _).le
    have e : ∀ a : Alg α, a.run h = (a.withQueryLog.run h).map (·.1) := fun a => by
      induction a with
      | done x => exact (PMF.pure_map (fun x : α × QueryLog => x.1) (x, [])).symm
      | query x k ih => simp only [RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, VerifiableInference.run_bind, ih, PMF.map_bind, PMF.pure_map]; rfl
      | sample m k ih => simp only [RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, ih, PMF.map_bind]
    rw [e, eventProbability, PMF.toOuterMeasure_map_apply]
    exact (measure_mono fun r m => (em (U r.2)).imp_left fun u => ⟨m, u⟩).trans (measure_union_le ..)
  · rw [show (k + 12) * (n * (n + 1) / 2) = (k + 11) * (n * (n + 1) / 2) + n * (n + 1) / 2 by ring, Nat.cast_add, ENNReal.add_div]; ring
variable (pre : ∀ j, Det (P j))
/-- The run of the party, with a mark for each digest that it tells. -/
def staged : Staging 256 P Commitment A → QueryLog → Alg (A × Record 256 P Commitment × QueryLog)
  | .pure a, log => .done (a, ⟨[], []⟩, log)
  | .query q k, log => .query q fun r => staged (k r) (log ++ [(q, r)])
  | .sample n k, log => .sample n fun r => staged (k r) log
  | .name d k, log => .query (markOf (digOfDigest d)) fun _ => (staged k log).bind fun out => .done (out.1, { out.2.1 with named := (d, log) :: out.2.1.named }, out.2.2)
  | .begin j k, log => (pre j).asExperimentStep.withQueryLog.bind fun made => (staged (k (some made.1)) (log ++ made.2)).bind fun out => .done (out.1, { out.2.1 with begun := ⟨j, made.1⟩ :: out.2.1.begun }, out.2.2)
variable {pre}
theorem traced {β γ : Type} (g : β → γ) : ∀ d : Det β, ((d.asExperimentStep.toCommitAndProve.bind fun m => .pure (g m)).withTrace).run h = (d.asExperimentStep.withQueryLog.run h).map fun x => (g x.1, x.2)
  | .done x => (PMF.pure_map (fun x : β × QueryLog => (g x.1, x.2)) (x, [])).symm
  | .query x k => by
    have := traced g (k (h x))
    simp only [DeterministicOracleAlgorithm.asExperimentStep, RandomizedOracleAlgorithm.toCommitAndProve, CommitAndProve.OracleAlgorithm.bind, CommitAndProve.OracleAlgorithm.withTrace, CommitAndProve.OracleAlgorithm.run, CommitAndProve.run_bind,
      RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.run, VerifiableInference.run_bind, this, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
theorem staged_run (plain : ∀ j, (pre j).underRule endRule = pre j) (S : Staging 256 P Commitment A) (log) : (staged pre S log).run h = (S.run (indexers pre) log).run h := by
  induction S generalizing log with
  | pure => rfl
  | query q k ih => exact ih ..
  | sample n k ih => exact congrArg _ (funext fun _ => ih ..)
  | name c k ih => rw [staged, RandomizedOracleAlgorithm.run, VerifiableInference.run_bind, ih, Staging.run, CommitAndProve.run_bind]; rfl
  | begin j k ih =>
    rw [staged, Staging.run, CommitAndProve.run_bind, indexers, Keyed.Indexed.reading, plain, traced, VerifiableInference.run_bind, PMF.bind_map]
    exact congrArg _ (funext fun made => by rw [VerifiableInference.run_bind, ih, Function.comp, CommitAndProve.run_bind]; rfl)
theorem mkLog_append {b b' : QueryLog} (e : mkLog b = mkLog b') : ∀ a : QueryLog, mkLog (a ++ b) = mkLog (a ++ b')
  | [] => e
  | _ :: a => by simp only [List.cons_append, mkLog, mkLog_append e a]
variable (pre) in
/-- What the indexers of these runs ask. -/
def asksOf (h : Hash) (begun : List (Σ j, P j)) : List Bytes := begun.flatMap fun b => Compiler.asks h (pre b.1)
theorem staged_reach {w : ℕ} (hw : ∀ j, (pre j).asExperimentStep.QueryBound w) {ys} (S : Staging 256 P Commitment A) : ∀ {out log xs t n r}, S.Bound t n r → mkLog log.reverse = logOf h xs → Reach h (staged pre S log) xs out ys →
    (xs <:+ ys ∧ ys.length ≤ xs.length + t + n + w * r) ∧ mkLog out.2.2.reverse = logOf h ys ∧ (∀ x ∈ out.2.1.named, ∃ zs, markOf (digOfDigest x.1) :: zs <:+ ys ∧ mkLog x.2.reverse = logOf h zs) ∧
    out.2.1.begun.length ≤ r ∧ Logged h (logOf h ys) (asksOf pre h out.2.1.begun) ∧ ∀ (φ : Game.Log → ℝ≥0∞) (top : ℝ≥0∞) (z : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) → (∀ τ, τ <:+ logOf h ys → φ τ ≤ z (site τ)) →
      sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + (t * top + ((asksOf pre h out.2.1.begun).map z).sum) := by
  induction S with
  | pure =>
    rintro _ _ _ _ _ _ _ e ⟨rfl, rfl⟩
    exact ⟨⟨List.suffix_rfl, by omega⟩, e, nofun, Nat.zero_le _, logged_nil, fun _ _ _ _ _ => le_self_add⟩
  | query q k ih =>
    intro out log xs t n r b e run
    obtain ⟨⟨u, v⟩, a, c, d, f, g⟩ := ih _ (xs := q :: xs) (b.2 _) (by rw [List.reverse_append, logOf, List.map_cons]; simp only [List.reverse_singleton, List.singleton_append, mkLog, e, logOf]) run
    have := b.1
    refine ⟨⟨(List.suffix_cons ..).trans u, by rw [List.length_cons] at v; omega⟩, a, c, d, f, fun φ top z x y => (g φ top z x y).trans ((add_le_add (sumL_logOf x xs [q]) le_rfl).trans_eq ?_)⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    simp only [List.length_singleton, Nat.succ_sub_one, Nat.cast_succ, Nat.cast_zero]; ring
  | sample m k ih => rintro out log xs t n r b e ⟨i, run⟩; exact ih i (b i) e run
  | name c k ih =>
    intro out log xs t n r b e run
    obtain ⟨o, _, run, rfl, rfl⟩ := reach_bind (a := staged pre k log) run
    obtain ⟨⟨u, v⟩, a, c', d, f, g⟩ := ih b.2 (e.trans (logOf_mark ..).symm) run
    have := b.1
    exact ⟨⟨(List.suffix_cons ..).trans u, by rw [List.length_cons] at v; omega⟩, a, List.forall_mem_cons.2 ⟨⟨xs, u, e⟩, c'⟩, d, f, fun φ top z x y => logOf_mark (h := h) _ xs ▸ g φ top z x y⟩
  | begin j k ih =>
    intro out log xs t n r b e run
    obtain ⟨made, us, first, run⟩ := reach_bind run
    obtain ⟨o, _, run, rfl, rfl⟩ := reach_bind run
    obtain ⟨first, e0⟩ := reach_log first
    obtain ⟨⟨u, v⟩, a, c, d, f, g⟩ := ih _ (b.2 _) (xs := us) (by rw [List.reverse_append, logOf, e0]; exact mkLog_append e _) run
    obtain ⟨-, l0, ac0⟩ := reach_asks _ _ first
    have s := suffix_logOf (h := h) u; have q := first.bound (hw j)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    rw [Nat.succ_sub_one] at v d
    refine ⟨⟨q.1.trans u, by have := q.2; rw [Nat.mul_succ]; omega⟩, a, c, Nat.succ_le_succ d, logged_append.2 ⟨fun y m => s.subset (l0 y m), f⟩, fun φ top z x y => ?_⟩
    refine (g φ top z x y).trans ((add_le_add (ac0 φ z fun τ m => y τ (m.trans s)) le_rfl).trans_eq ?_)
    simp only [asksOf, List.flatMap_cons, List.map_append, List.sum_append]; ring
/-- What the party ends with, and the checks of its message. -/
def played (pre : ∀ j, Det (P j)) (S : Staging 256 P Commitment A) (name : List (Σ j, P j) → A → Commitment × Commitment) (sent : List (Σ j, P j) → A → X) (answer : Commitment × Commitment → X → Det R)
    (bad : Commitment × Commitment → List (Commitment × QueryLog) → QueryLog → X → R → Prop) : Alg Prop :=
  (staged pre S []).bind fun z => let c := name z.2.1.begun z.1; let x := sent z.2.1.begun z.1
    .query (markOf (digOfDigest c.1)) fun _ => .query (markOf (digOfDigest c.2)) fun _ => (answer c x).asExperimentStep.bind fun u => .done (bad c z.2.1.named z.2.2 x u)
/-- **The game.** On a good log each told digest has ended at its naming, and both digests of the message at the last log. -/
theorem markedGame {Y : Bytes → List Dig} {k w v t n r : ℕ} (few : ∀ x, (Y x).length ≤ k) {Φ Ψ : Game.Fn → Game.Log → ℝ≥0∞} {B : ℝ≥0∞} (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set Game.Fn)
    (hw : ∀ j, (pre j).asExperimentStep.QueryBound w) {S : Staging 256 P Commitment A} (hs : S.Bound t n r) {name} {sent : _ → A → X} {answer : Commitment × Commitment → X → Det R} {bad} (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound v)
    (cover : ∀ h c named log x (begun : List (Σ j, P j)) H, begun.length ≤ r →
      (∀ y ∈ (c.1, log) :: (c.2, log) :: named, Ended Y t h y.1 y.2 (asksOf pre h begun ++ Compiler.asks h (answer c x)) H) → short (fn h) ∉ T → bad c named log x ((answer c x).evaluate h) → 1 ≤ sumL (Φ (short (fn h))) H) :
    let N := t + n + w * r + 2 + v
    Prob (played pre S name sent answer bad) {p | p} ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + ((((k + 12) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + B) := by
  have cut h p ys (e : Reach h (played pre S name sent answer bad) [] p ys) : ∃ z xs u, let c := name z.2.1.begun z.1; let x := sent z.2.1.begun z.1
      Reach h (staged pre S []) [] z xs ∧ Reach h (answer c x).asExperimentStep (markOf (digOfDigest c.2) :: markOf (digOfDigest c.1) :: xs) u ys ∧ p = bad c z.2.1.named z.2.2 x u := by
    obtain ⟨z, xs, a, e⟩ := reach_bind e
    obtain ⟨u, _, b, rfl, rfl⟩ := reach_bind (a := (answer _ _).asExperimentStep) e
    exact ⟨z, xs, u, a, b, rfl⟩
  refine fair_marked_le few fair bound T (fun h p ys e => ?_) fun h p ys e m nt good unhit => ?_
  · obtain ⟨z, xs, u, a, b, -⟩ := cut h p ys e
    have := (staged_reach hw S hs rfl a).1.2; have := (b.bound (hv ..)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  obtain ⟨z, xs, u, a, b, rfl⟩ := cut h p ys e
  obtain ⟨-, last, told, few', logged, cost⟩ := staged_reach hw S hs rfl a
  obtain ⟨rfl, l1, ac1⟩ := reach_asks _ _ b
  have s := (b.bound (hv ..)).1
  rw [logOf_mark, logOf_mark] at ac1
  have s0 : xs <:+ ys := ((List.suffix_cons ..).trans (List.suffix_cons ..)).trans s
  have s1 := suffix_logOf (h := h) s0
  refine cover h _ _ _ _ _ _ few' (fun y m => ?_) nt m
  have ⟨zs, u, e⟩ : ∃ zs, markOf (digOfDigest y.1) :: zs <:+ ys ∧ mkLog y.2.reverse = logOf h zs := by
    obtain rfl | m := List.mem_cons.1 m; · exact ⟨xs, (List.suffix_cons ..).trans s, last⟩
    obtain rfl | m := List.mem_cons.1 m; · exact ⟨_, s, last.trans (logOf_mark ..).symm⟩
    exact (told y m).imp fun _ k => ⟨k.1.trans s0, k.2⟩
  refine ⟨good, of_logOf ys, logged_append.2 ⟨fun q m => s1.subset (logged q m), l1⟩, ⟨_, suffix_logOf ((List.suffix_cons ..).trans u), by rw [preimage_eq_all, e], fun q m => ?_⟩, fun φ top f most _ le => ?_⟩
  · obtain ⟨_, rfl⟩ := u; exact unhit.found m
  · refine (ac1 φ f le).trans ((add_le_add (cost φ top f most fun τ q => le τ (q.trans s1)) le_rfl).trans_eq ?_)
    simp only [List.map_append, List.sum_append, logOf, List.map_nil, mkLog, sumL]; ring
/-- From the game to the hash function behind the rule. -/
theorem Across.ofPlayed (plain : ∀ j, (pre j).underRule endRule = pre j) (answer : Commitment × Commitment → X → Det R) (bad : Commitment × Commitment → List (Commitment × QueryLog) → QueryLog → X → R → Prop) {ε : ℕ → ℕ → ℕ → ℝ≥0∞}
    (small : ∀ (A : Type) t n r (S : Staging 256 P Commitment A), S.Bound t n r → ∀ name sent, Prob (played pre S name sent answer bad) {p | p} ≤ ε t n r) :
    Across pre (fun h c named log x => bad c named log x ((answer c x).evaluate h)) fun t n r => ε t n r + 1 / 2 ^ 250 := fun A t n r S bound name sent => by
  refine le_trans (le_of_eq (lintegral_congr fun hash => .symm ?_)) ((endRule_rare.prob (a := played pre S name sent (fun c x => (answer c x).underRule endRule) bad)
    (fun h e => by simp only [played, through_run_bind, RandomizedOracleAlgorithm.run, through_run_step, evaluate_underRule, e]) _).trans (add_le_add (small A t n r S bound name sent) le_rfl))
  simp only [played, through_run_bind, RandomizedOracleAlgorithm.run, through_run_step, PMF.pure_bind, evaluate_underRule, staged_run plain, eventProbability_eq, CommitAndProve.prob_bind, CommitAndProve.prob_pure, Set.mem_ofPred_eq]
  exact (CommitAndProve.prob_eq_expect ..).symm
theorem Across.via {Wrong ε ε'} (k : Across (X := X) pre Wrong ε) {Y : Type} {Wrong' : Hash → Commitment × Commitment → List (Commitment × QueryLog) → QueryLog → Y → Prop} (f : Y → X)
    (sub : ∀ h c named log y, Wrong' h c named log y → Wrong h c named log (f y)) (le : ∀ t n r, ε t n r ≤ ε' t n r) : Across pre Wrong' ε' := fun A t n r S b name sent =>
  (le_trans (lintegral_mono fun _ => CommitAndProve.prob_mono _ fun _ => sub _ _ _ _ _) (k A t n r S b name fun c x => f (sent c x))).trans (le ..)
variable [DecidableEq N]
theorem steadyBy_of {W : Type} {e : Commitment → QueryLog → Option W} {named c log w} (last : e c log = some w) (all : ∀ earlier, (c, earlier) ∈ named → e c earlier = e c log) : steadyBy e named c log = some w := by
  rw [steadyBy, last, Option.filter_eq_some_iff]; exact ⟨rfl, decide_eq_true fun x m => (all x m).trans last⟩
omit [DecidableEq N] in
/-- All logs at which a digest has ended give the same, once its input is in the last log. -/
theorem ended_same {S F : Type} {part : Committed N S} {more q c log qs root} {named : List (Commitment × QueryLog)} (x : Oracle → Option F) (ok : part.anchor.2.Regular) (none : part.publicFiles = []) (n : List.length root = 32) (m : (part.input h root, digOfDigest c) ∈ H)
    (last : Ended (places more) q h c log qs H) (each : ∀ y ∈ named, Ended (places more) q h y.1 y.2 qs H) : ∀ earlier, (c, earlier) ∈ named → part.extractor x c earlier = part.extractor x c log := fun earlier u => by
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length part).trans (by rw [none]; rfl)), List.append_nil] at m
  have place : digAt (tagged 7 (part.frame ++ root)) (part.frame.length + 32 * part.publicFiles.length) ∈ places more (tagged 7 (part.frame ++ root)) := last_mem (o := 32) (by decide) (by simp [unH_tagged, n, none])
  rw [(each _ u).extractor part x ok m place, last.extractor part x ok m place]
theorem loneBy_input {S : Type} {K : Option (Key N)} {part : Committed N S} {pieces c file r qs} (does : Check.Does h (loneBy K part pieces c file) r qs) (logged : Logged h H qs) : ∃ root : Bytes, root.length = 32 ∧ (part.input h root, digOfDigest c) ∈ H := by
  rw [loneBy, Check.does_bind] at does
  obtain ⟨_, _, _, -, does, rfl⟩ := does
  rw [Check.lift_bind] at does
  obtain ⟨_, run, rfl⟩ := does
  simp only [logged_append] at logged
  exact firstWith_input run logged.2.2
variable (M : I → Member N O V) in
/-- As Missed, for what is extracted at the last log and at each naming. -/
def MissedAcross (c : Commitment × Commitment) (named : List (Commitment × QueryLog)) (log : QueryLog) : Sent I → List (Option (ℕ × V)) → Prop
  | .inl (i, a, b), _ => ¬((a.isSome → (steadyBy ((M i).model.extractor (M i).extract) named c.1 log).isSome) ∧ (b.isSome → (steadyBy ((M i).guard.extractor (M i).extract') named c.2 log).isSome))
  | .inr (i, p, o, π, _), found => π.1.safeguardCommitment = c.2 ∧ ¬∃ w ∈ steadyBy ((M i).model.extractor (M i).extract) named c.1 log, ∃ g ∈ steadyBy ((M i).guard.extractor (M i).extract') named c.2 log,
      (M i).claim w p o ∧ ∀ v, some (number ((π.1.client.drop 1).take 4), v) ∈ found → (M i).IsRight w g p o v
variable {M : I → Member N O V} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig}
local notation "Z" => family M round fine more fun (_ : I) (_ : Step) (_ : Game.Log) => True
open Counted in
/-- **One message at a member of the prover's choice**, after r runs of indexers with w queries and the price e each. -/
theorem Roster.across (R : Roster M round total fine more fun _ _ _ => True) [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields w : ℕ} {e} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any)
    (passes : ∀ i, (∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (gives : ∀ i σ a data copy, ((M i).tied σ false a data copy → ((M i).extract a).isSome) ∧ ((M i).tied σ true a data copy → ((M i).extract' a).isSome))
    (plain : ∀ j, (pre j).underRule endRule = pre j) (short' : ∀ j, FewAlg (pre j) w Any)
    (paid : ∀ j h H, Game.Good (places more) H → ¬ (Z).Clean (short (fn h)) H → Logged h H (Compiler.asks h (pre j)) → ((Compiler.asks h (pre j)).map ((Z).weight (short (fn h)) H)).sum ≤ e) :
    Across pre (fun h c named log x => ∃ r ∈ Check.at h (checks M c x), MissedAcross M c named log x r) fun t n r => let N := t + n + w * r + 2 + (queries + 35 + 2 ^ 32 * 34)
      t * round + (r * e + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + (((10 + fields + 12) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + 1 / 2 ^ 250 := by
  refine Across.ofPlayed plain (fun c x => (checks M c x).run) (fun c named log x r => ∃ u ∈ r, MissedAcross M c named log x u) fun A t n r S bound name sent => ?_
  obtain ⟨Φ, Ψ, fair, most, spent⟩ := (Z).fair (t * (Z).bound + (r * e + (4 * round + total + 3 * (1 / 2 ^ 256))))
  refine (markedGame (Y := places more) (k := 10 + fields) (v := queries + 35 + 2 ^ 32 * 34) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) fair most {g | ¬ fine (pieceOf g)} (fun j => (short' j).queryBound) bound
    (fun c x => FewAlg.queryBound (Q := fun r => ∀ u ∈ r, Any u) ?_) fun h c named log x begun H count all ok ⟨u, yes, no⟩ => ?_).trans ?_
  · obtain ⟨i, a, b⟩ | ⟨i, p, o, π, y⟩ := x
    exacts [few_le (brief ..) (by omega), R.few_checks (few ..)]
  · refine (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans (le_of_eq ?_)
    rw [show (Z).bound = round from rfl]; generalize (10 + fields + 12) * _ = u; ring
  replace ok := not_not.1 ok
  have one := all _ (.head _); have two := all _ (.tail _ (.head _)); have each y (m : y ∈ named) := all y (.tail _ (.tail _ m)); have good : Game.Good (places more) H := one.good
  obtain ⟨l0, logged⟩ := logged_append.1 one.logged
  have p i := R.priced i (pieceOf (short (fn h)))
  have does := Check.does_of_at (c := checks M c x) yes
  suffices k : ¬ (Z).Clean (short (fn h)) H ∧ (¬ (Z).Clean (short (fn h)) H → Check.Costs h H ((Z).weight (short (fn h)) H) (checks M c x) (4 * round + total + 3 * (1 / 2 ^ 256))) by
    have cost : ((asksOf pre h begun ++ Compiler.asks h (checks M c x).run).map ((Z).weight (short (fn h)) H)).sum ≤ r * e + (4 * round + total + 3 * (1 / 2 ^ 256)) := by
      rw [List.map_append, List.sum_append, asksOf, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine add_le_add ((List.sum_le_card_nsmul _ e (List.forall_mem_map.2 fun b m => paid _ h H good k.1 fun y u => l0 y (List.mem_flatMap.2 ⟨b, m, u⟩))).trans ?_) (k.2 k.1 logged)
      rw [List.length_map, nsmul_eq_mul]; gcongr
    by_contra n
    exact k.1 fun τ s b => n (spent _ _ τ ((one.account _ _ _ ((Z).price_le _) (fun _ => (Z).price_silent _) fun _ => (Z).price_le_weight _).trans (add_le_add le_rfl cost)) s b)
  generalize asksOf pre h begun ++ _ = qs' at one two each; clear all l0 yes
  generalize Compiler.asks h (checks M c x).run = qs at does logged
  have kept {W} {f : Commitment → QueryLog → Option W} {d} (a : (f d log).isSome) (b : ∀ earlier, (d, earlier) ∈ named → f d earlier = f d log) : (steadyBy f named d log).isSome := by
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a; rw [steadyBy_of a b]; rfl
  obtain ⟨i, a, b⟩ | ⟨i, pr, o, π, y⟩ := x
  · refine ⟨fun clean => no ?_, fun bad => ?_⟩
    · simp only [checks, Check.does_bind] at does
      obtain ⟨_, _, _, r1, ⟨_, _, _, r2, -, rfl⟩, rfl⟩ := does
      simp only [logged_append] at logged
      refine ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 s
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r1; have l := (logged_append.1 logged.1).1; obtain ⟨_, a, b⟩ := loneBy_input r l
        exact kept ((R.lone_shows i good (fun _ => trivial) ok clean one l).1 (passes i).1 (fun _ _ _ => (gives i _ _ _ _).1) r) (ended_same _ ((p i).1 false).1.1 (R.labels i (fun _ => default) false).2.2 a b one each)
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r2; have l := (logged_append.1 logged.2.1).1; obtain ⟨_, a, b⟩ := loneBy_input r l
        exact kept ((R.lone_shows i good (fun _ => trivial) ok clean two l).2 (passes i).2 (fun _ _ _ => (gives i _ _ _ _).2) r) (ended_same _ ((p i).1 true).1.1 (R.labels i (fun _ => default) true).2.2 a b two each)
    · have k := R.lone_costs (h := h) i good (fun _ => trivial) bad
      refine (Check.costs_bind (f := fun _ => _) ?_ fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (k c.1 []).2.2
      · cases a; exacts [fun _ => zero_le, Check.costs_last (k ..).1 fun _ _ _ => le_rfl]
      · cases b; exacts [fun _ => zero_le, Check.costs_last (k ..).2.1 fun _ _ _ => le_rfl]
  refine ⟨fun clean => no.2 ?_, fun bad => Check.costs_last (R.costs i good (fun _ => trivial) bad _ _) fun b _ _ => (Family.weight_silent _ _ H ?_).le⟩
  · simp only [checks, Check.does_bind, Check.does_liftM] at does
    obtain ⟨⟨root, outcome⟩, _, _, r1, ⟨_, _, _, r2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := does
    simp only [logged_append] at logged
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good r2 logged.2.1
    obtain ⟨-, z, z', ⟨mz, mz'⟩, w, ew, all⟩ := R.shows i good (fun _ => trivial) one.of ok clean r1 logged.1
    have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
    obtain ⟨g, eg, right⟩ := all _ lt _ s pr rfl holds
    have a {l} (k : Ended (places more) t h c.1 l qs' H) := k.extractor _ (M i).extract ((p i).1 false).1.1 mz.1 mz.2
    have b {l} (k : Ended (places more) t h c.2 l qs' H) := k.extractor _ (M i).extract' ((p i).1 true).1.1 (no.1 ▸ mz'.1) mz'.2
    refine ⟨w, steadyBy_of ((a one).trans ew) fun _ m => (a (each _ m)).trans (a one).symm, g, steadyBy_of ((b two).trans eg) fun _ m => (b (each _ m)).trans (b two).symm, right.1, fun v mem => right.2 v ?_⟩
    rw [evaluate_mapM] at mem; obtain ⟨file, mf, ef⟩ := List.mem_map.1 mem
    exact ((slot_read (protocol := (M i).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => logged.2.2 y (by rw [asks_mapM]; exact List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _ s
  · rw [Check.asked_bind]
    refine silent_append.2 ⟨rest_silent (M i).protocol.toProtocol false pr _ _ b h, ?_⟩
    cases Check.at h ((M i).protocol.clientRest false pr o π.1 b); · exact silent_nil
    rw [Option.elim_some, show Check.asked h (liftM _) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2, asks_mapM]
    exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M i).protocol.toProtocol b file h y hy
/-- **Openings**, to commitments of the prover's choice, at either digest. -/
theorem opensAcross {L : Type} {S : L → Type} {part : ∀ l, Committed ℕ (S l)} {pieces : L → List Bytes} {extract : ∀ l, Oracle → Option (S l)} (side : L → Bool) {w v : ℕ} (opens : ∀ l, (part l).Opens (extract l)) (none : ∀ l, (part l).publicFiles = [])
    (few : ∀ l s x, ((part l).commit (pieces l) s x).asExperimentStep.QueryBound v) (plain : ∀ j, (pre j).underRule endRule = pre j) (hw : ∀ j, (pre j).asExperimentStep.QueryBound w) :
    Across pre (fun h c named log (x : Σ l, S l × (part l).Randomness) => let d := bif side x.1 then c.2 else c.1
      ((part x.1).commit (pieces x.1) x.2.1 x.2.2).evaluate h = d ∧ steadyBy ((part x.1).extractor (extract x.1)) named d log ≠ some x.2.1) fun t n r => let N := t + n + w * r + 2 + v
      (((10 + 12) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + 1 / 2 ^ 250 := by
  refine Across.ofPlayed plain (fun _ (x : Σ l, S l × (part l).Randomness) => (part x.1).commit (pieces x.1) x.2.1 x.2.2) (fun c named log (x : Σ l, S l × (part l).Randomness) u => let d := bif side x.1 then c.2 else c.1; u = d ∧ steadyBy ((part x.1).extractor (extract x.1)) named d log ≠ some x.2.1)
    fun A t n r P bound name sent => ?_
  refine (markedGame (Y := places fun _ => []) (k := 10) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun x => (List.length_append ..).trans_le le_rfl) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ hw bound (fun _ x => few ..) fun h c named log x begun H _ all _ ⟨e, no⟩ => (no ?_).elim).trans (by simp)
  have last : Ended (places fun _ => []) t h (bif side x.1 then c.2 else c.1) log (asksOf pre h begun ++ Compiler.asks h ((part x.1).commit (pieces x.1) x.2.1 x.2.2)) H := by cases side x.1; exacts [all _ (.head _), all _ (.tail _ (.head _))]
  obtain ⟨z, m, reads⟩ := commit_opens (opens _) last.good (logged_append.1 last.logged).2
  rw [e] at m
  refine steadyBy_of ?_ (ended_same _ (opens _).1 (none _) (Dig.length_bytes z) m last fun y u => all y (.tail _ (.tail _ u)))
  have d := digAt_input (part x.1) h (Dig.length_bytes z)
  rw [last.extractor _ _ (opens _).1 m ?_, d, Dig.ofBytes_bytes, reads]
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length _).trans (by rw [none]; rfl)), List.append_nil]
  exact last_mem (o := 32) (by decide) (by simp [unH_tagged, Dig.length_bytes, none])
end KL.AnyFiles
