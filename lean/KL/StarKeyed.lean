-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarKeyed.lean: answers drawn ahead by key; answers moved off a few values; a matching of tapes. -/
import KL.Star
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {K α β : Type}
abbrev Entries : Type := List (BitString × Digest)
/-- A program some of whose queries carry keys. -/
inductive Keyed (K α : Type) : Type
  | done (result : Option α)
  | query (input : BitString) (next : Digest → Keyed K α)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Keyed K α)
  | mark (key : K) (input : BitString) (next : Digest → Keyed K α)
namespace Keyed
def lift : ROA β → (β → Keyed K α) → Keyed K α
  | .done b, κ => κ b
  | .query x next, κ => .query x fun d => lift (next d) κ
  | .sample n next, κ => .sample n fun i => lift (next i) κ
def plain : Keyed K α → ROA (Option α)
  | .done a => .done a
  | .query x next | .mark _ x next => .query x fun d => (next d).plain
  | .sample n next => .sample n fun i => (next i).plain
variable (B : Finset K) (L : K → Digest) in
/-- A new key at a new input gives the answer, which is then kept. -/
def run : Keyed K α → Entries → List K → List BitString → ROA (Option α)
  | .done a, _, _, _ => .done a
  | .query x next, es, used, asked => (es.lookup x).elim (.query x fun d => (next d).run es used (x :: asked)) fun d => (next d).run es used asked
  | .sample n next, es, used, asked => .sample n fun i => (next i).run es used asked
  | .mark k x next, es, used, asked => if k ∈ B ∧ k ∉ used ∧ x ∉ asked ∧ es.lookup x = none then (next (L k)).run ((x, L k) :: es) (k :: used) asked else .done none
variable {B : Finset K} {L : K → Digest}
theorem run_update {k d} : ∀ (p : Keyed K α) es used asked, k ∈ used → p.run B (Function.update L k d) es used asked = p.run B L es used asked
  | .done _, _, _, _, _ => rfl
  | .query _ next, es, used, _, m | .sample _ next, es, used, _, m => by simp only [run, fun i a => run_update (k := k) (d := d) (next i) es used a m]
  | .mark k' _ next, _, _, _, m => ite_congr rfl (fun c => by rw [Function.update_of_ne (fun e : k' = k => c.2.1 (e ▸ m)), run_update _ _ _ _ (.tail _ m)]) fun _ => rfl
theorem lazy_le (f : α → ℝ≥0∞) : ∀ (p : Keyed K α) es used asked (T : Ans), (∀ x ∉ asked, T x = none) →
    expect (labLaw B) (fun L => expect (lrun (p.run B L es used asked) T) (·.elim 0 f)) ≤ expect (lrun p.plain fun x => (es.lookup x).or (T x)) (·.elim 0 f)
  | .done _, _, _, _, _, _ => (expect_const ..).le
  | .sample _ next, es, used, asked, T, new => by
    simp only [run, plain, lrun, expect_bind]
    rw [expect_comm]
    exact expect_mono _ fun i => lazy_le f (next i) es used asked T new
  | .query x next, es, used, asked, T, new => by
    simp only [run, plain]
    cases c : es.lookup x with
    | some d => simp only [Option.elim, lrun, askL, c, Option.some_or, PMF.pure_bind]; exact lazy_le f (next d) es used asked T new
    | none =>
      simp only [Option.elim, lrun, askL, c, Option.none_or]
      cases c' : T x with
      | some d => simp only [PMF.pure_bind]; exact lazy_le f (next d) es used _ T fun y m => new y fun n => m (.tail _ n)
      | none =>
        simp only [expect_bind, expect_map]
        rw [expect_comm]
        refine expect_mono _ fun d => (lazy_le f (next d) es used _ _ fun y m => ?_).trans (le_of_eq ?_)
        · rw [Function.update_of_ne fun e : y = x => m (e ▸ .head _), new y fun n => m (.tail _ n)]
        · congr 2; funext y; by_cases e : y = x <;> simp [e, c]
  | .mark k x next, es, used, asked, T, new => by
    simp only [run, plain]
    split; swap; · simp [lrun, expect_pure, expect_const]
    rename_i c
    refine (Twin.labLaw_stable c.1 _).trans_le ?_
    simp only [lrun, askL, c.2.2.2, new x c.2.2.1, Option.none_or, expect_bind, expect_map]
    refine le_of_eq_of_le (expect_congr _ fun L => expect_map ..) ?_
    simp only [Function.update_self, fun L d p es => run_update (B := B) (L := L) (d := d) (α := α) p es (k :: used) asked (.head _)]
    rw [expect_comm]
    refine expect_mono _ fun d => (lazy_le f (next d) _ _ asked T new).trans (le_of_eq ?_)
    congr 2; funext y; by_cases e : y = x
    · simp [e]
    · simp [e, List.lookup_cons, beq_eq_false_iff_ne.2 e]
def Gives (E : Set α) : Set (Option α) := {o | ∃ a ∈ E, o = some a}
theorem gives (E : Set α) : (Gives E).indicator 1 = fun o : Option α => o.elim (0 : ℝ≥0∞) (E.indicator 1) := funext fun o => by cases o <;> simp [Gives, Set.indicator]
/-- **Answers drawn ahead.** -/
theorem ahead_le (p : Keyed K α) (E) : expect (labLaw B) (fun L => VerifiableInference.Prob (p.run B L [] [] []) (Gives E)) ≤ VerifiableInference.Prob p.plain (Gives E) := by
  have := lazy_le (B := B) (E.indicator 1) p [] [] [] (fun _ => none) fun _ _ => rfl
  simp only [prob_eq_lrun, pr_eq_expect]
  rw [← gives] at this
  convert this using 4 <;> rfl
theorem plain_lift (κ : β → Keyed K α) : ∀ a : ROA β, (lift a κ).plain = a.bind fun b => (κ b).plain
  | .done _ => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => plain_lift κ (next d))
  | .sample n next => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun d => plain_lift κ (next d))
theorem run_bound : ∀ (p : Keyed K α) q es used asked, p.plain.QueryBound q → (p.run B L es used asked).QueryBound q
  | .done _, _, _, _, _, _ => trivial
  | .query .., 0, _, _, _, b | .mark .., 0, _, _, _, b => b.elim
  | .query x next, q + 1, es, _, _, b => by
    rw [run]; cases es.lookup x
    exacts [fun d => run_bound _ _ _ _ _ (b d), qb_mono _ (run_bound _ _ _ _ _ (b _)) (Nat.le_succ q)]
  | .mark _ _ next, q + 1, _, _, _, b => by rw [run]; split; exacts [qb_mono _ (run_bound _ _ _ _ _ (b _)) (Nat.le_succ q), trivial]
  | .sample _ next, q, _, _, _, b => by rw [plain, RandomizedOracleAlgorithm.QueryBound] at b; rw [run, RandomizedOracleAlgorithm.QueryBound]; exact fun i => run_bound _ _ _ _ _ (b i)
theorem run_last (h : Hash) (es used) : ∀ (a : ROA α) asked, ((lift a fun b => .done (some b)).run B L es used asked).run h = (a.run (hashWithValues (es.lookup ·) h)).map some
  | .done _, _ => Eq.symm (PMF.pure_map ..)
  | .query x next, _ => by
    simp only [lift, run, RandomizedOracleAlgorithm.run, hashWithValues]
    cases es.lookup x <;> exact run_last h es used _ _
  | .sample _ next, _ => (congrArg _ (funext fun i => run_last h es used (next i) _)).trans (PMF.map_bind ..).symm
end Keyed

/-! ## Answers moved off a list of values -/
variable (Z : List Digest)
def hits : ROA α → ROA Prop
  | .done _ => .done False
  | .query x next => .query x fun d => if d ∈ Z then .done True else hits (next d)
  | .sample n next => .sample n fun i => hits (next i)
theorem hits_le : ∀ (a : ROA α) (q : ℕ) (T : Ans), a.QueryBound q → (∀ x, ∀ d ∈ T x, d ∉ Z) → expect (lrun (hits Z a) T) (fun p => if p then 1 else 0) ≤ q * (Z.length * (1 / 2 ^ 256))
  | .done _, _, _, _, _ => by simp [hits, lrun, expect_pure]
  | .query .., 0, _, b, _ => b.elim
  | .sample _ next, q, T, b, off => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [hits, lrun, expect_bind]
    exact (expect_mono _ fun i => hits_le (next i) q T (b i) off).trans (expect_const ..).le
  | .query x next, q + 1, T, b, off => by
    simp only [hits, lrun, askL, Nat.cast_succ, add_mul, one_mul]
    cases c : T x with
    | some d => simp only [PMF.pure_bind, if_neg (off x d c)]; exact (hits_le _ q T (b d) off).trans le_self_add
    | none =>
      simp only [expect_bind, expect_map]
      have few := union_le (unif Digest) Z (fun z => {z}) (ε := 1 / 2 ^ 256) fun z _ => by simp [eventProbability, Digest]; norm_num
      refine (expect_mono (G := fun d => q * (Z.length * (1 / 2 ^ 256)) + Set.indicator {d | ∃ z ∈ Z, d ∈ ({z} : Set Digest)} 1 d) _ fun d => ?_).trans (by rw [expect_add, expect_const, ← event_eq]; exact add_le_add le_rfl few)
      split <;> rename_i m
      · simp [lrun, expect_pure, m]
      · refine (hits_le _ q _ (b d) fun y e n => ?_).trans le_self_add
        by_cases u : y = x
        · simp [u] at n; exact n ▸ m
        · exact off y e (by rwa [Function.update_of_ne u] at n)
theorem off_hits {h h' : Hash} (same : ∀ x, h x ∉ Z → h' x = h x) (E) : ∀ a : ROA α, eventProbability (a.run h) E ≤ eventProbability (a.run h') E + eventProbability ((hits Z a).run h) {p | p} ∧
    eventProbability (a.run h') E ≤ eventProbability (a.run h) E + eventProbability ((hits Z a).run h) {p | p}
  | .done _ => ⟨le_self_add, le_self_add⟩
  | .query x next => by
    simp only [hits, RandomizedOracleAlgorithm.run]
    split <;> rename_i m
    · constructor <;> exact (event_le_one ..).trans (by simp [RandomizedOracleAlgorithm.run, event_eq, expect_pure])
    · rw [same x m]; exact off_hits same E _
  | .sample _ next => by
    simp only [hits, RandomizedOracleAlgorithm.run, event_bind, ← expect_add]
    exact ⟨expect_mono _ fun i => (off_hits same E _).1, expect_mono _ fun i => (off_hits same E _).2⟩
/-- **What holds at all hash functions without these values holds**, but for a query that meets one. -/
theorem moved {a : ROA α} {b : ROA β} {q : ℕ} (u : a.QueryBound q) (v : b.QueryBound q) {d} (off : d ∉ Z) {E F} (le : ∀ h : Hash, (∀ x, h x ∉ Z) → eventProbability (a.run h) E ≤ eventProbability (b.run h) F) :
    VerifiableInference.Prob a E ≤ VerifiableInference.Prob b F + 2 * (q * (Z.length * (1 / 2 ^ 256))) := by
  have rare {γ : Type} {c : ROA γ} (w : c.QueryBound q) : VerifiableInference.Prob (hits Z c) {p | p} ≤ q * (Z.length * (1 / 2 ^ 256)) := by
    rw [prob_eq_lrun, pr_eq_expect]; convert hits_le Z c q (fun _ => none) w (by simp) using 3 <;> rfl
  refine (prob_add b F (G := fun h => eventProbability ((hits Z b).run h) {p | p} + eventProbability ((hits Z a).run h) {p | p}) fun h => ?_).trans (add_le_add le_rfl ?_)
  · have same x (m : h x ∉ Z) : (fun x => if h x ∈ Z then d else h x) x = h x := if_neg m
    rw [← add_assoc]
    exact (off_hits Z same E a).1.trans (add_le_add ((le _ fun x => by split <;> assumption).trans (off_hits Z same F b).2) le_rfl)
  · rw [MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run ..), two_mul]; exact add_le_add (rare v) (rare u)

/-! ## Two inputs with one answer -/
def logged : ROA α → Entries → ROA Entries
  | .done _, l => .done l
  | .query x next, l => .query x fun d => logged (next d) ((x, d) :: l)
  | .sample n next, l => .sample n fun i => logged (next i) l
def Clash (l : Entries) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ a.2 = b.2
theorem clash_le {N : ℕ} : ∀ (a : ROA α) (q : ℕ) l (T : Ans), a.QueryBound q → (∀ x, ∀ d ∈ T x, (x, d) ∈ l) → ¬ Clash l → l.length + q ≤ N → expect (lrun (logged a l) T) (fun l => if Clash l then 1 else 0) ≤ q * (N * (1 / 2 ^ 256))
  | .done _, _, _, _, _, _, no, _ => by simp [logged, lrun, expect_pure, no]
  | .query .., 0, _, _, b, _, _, _ => b.elim
  | .sample _ next, q, l, T, b, u, no, le => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [logged, lrun, expect_bind]
    exact (expect_mono _ fun i => clash_le (next i) q l T (b i) u no le).trans (expect_const ..).le
  | .query x next, q + 1, l, T, b, u, no, le => by
    simp only [logged, lrun, askL, Nat.cast_succ, add_mul, one_mul]
    cases c : T x with
    | some d =>
      simp only [PMF.pure_bind]
      have old {z} (m : z ∈ (x, d) :: l) : z ∈ l := (List.mem_cons.1 m).elim (· ▸ u x d c) id
      exact (clash_le _ q _ T (b d) (fun y e m => .tail _ (u y e m)) (fun ⟨a, m, b, m', k⟩ => no ⟨a, old m, b, old m', k⟩) (by simp; omega)).trans le_self_add
    | none =>
      simp only [expect_bind, expect_map]
      have few := union_le (unif Digest) l (fun z => {z.2}) (ε := 1 / 2 ^ 256) fun z _ => by simp [eventProbability, Digest]; norm_num
      refine (expect_mono (G := fun d => q * (N * (1 / 2 ^ 256)) + Set.indicator {d | ∃ z ∈ l, d ∈ ({z.2} : Set Digest)} 1 d) _ fun d => ?_).trans (by
        rw [expect_add, expect_const, ← event_eq]; exact add_le_add le_rfl (few.trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)))
      by_cases m : ∃ z ∈ l, d ∈ ({z.2} : Set Digest)
      · exact (Ride.expect_le_one _ fun _ => by split <;> simp).trans (by rw [Set.indicator_of_mem (by exact m)]; exact le_add_self)
      refine (clash_le _ q _ _ (b d) (fun y e n => ?_) (fun ⟨a, v, b, v', k⟩ => ?_) (by simp; omega)).trans le_self_add
      · by_cases s : y = x
        · simp [s] at n; simp [s, n]
        · exact .tail _ (u y e (by rwa [Function.update_of_ne s] at n))
      · obtain rfl | v := List.mem_cons.1 v <;> obtain rfl | v' := List.mem_cons.1 v'
        exacts [k.1 rfl, m ⟨b, v', k.2⟩, m ⟨a, v, k.2.symm⟩, no ⟨a, v, b, v', k⟩]
theorem logged_step (h : Hash) : ∀ (d : DA α) l, ∃ l', (logged d.asExperimentStep l).run h = PMF.pure l' ∧ l ⊆ l' ∧ ∀ x ∈ d.inputs h, (x, h x) ∈ l'
  | .done _, l => ⟨l, rfl, List.Subset.refl _, nofun⟩
  | .query x next, l => (logged_step h (next (h x)) ((x, h x) :: l)).imp fun _ k => ⟨k.1, fun _ m => k.2.1 (.tail _ m), List.forall_mem_cons.2 ⟨k.2.1 (.head _), k.2.2⟩⟩
/-- **A clash in the last step of a short program is rare.** -/
theorem clash_rare {a : ROA α} {d : α → DA β} {q} (b : (a.bind fun x => (d x).asExperimentStep).QueryBound q) : ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂uniformRandomOracle ≤ q * (q * (1 / 2 ^ 256)) ∧
    ∀ h, eventProbability (a.run h) {w | ∃ x ∈ (d w).inputs h, ∃ y ∈ (d w).inputs h, x ≠ y ∧ h x = h y} ≤ g h := by
  refine ⟨_, FlashProve.Proof.measurable_run {l | Clash l} (logged (a.bind fun x => (d x).asExperimentStep) []), (prob_eq_lrun ..).trans_le ?_, fun h => ?_⟩
  · rw [pr_eq_expect]; convert clash_le (N := q) _ q [] (fun _ => none) b (by simp) (by simp [Clash]) (by simp) using 3 <;> rfl
  clear b; generalize ([] : Entries) = l
  induction a generalizing l with
  | done w =>
    obtain ⟨l', e, -, k⟩ := logged_step h (d w) l
    erw [e, event_eq, event_eq, expect_pure, expect_pure]
    rw [Set.indicator_apply]; split; swap; · exact zero_le
    obtain ⟨x, u, y, v, c⟩ := ‹_ ∈ _›
    exact (Set.indicator_of_mem (show l' ∈ {l | Clash l} from ⟨_, k x u, _, k y v, c⟩) 1).ge
  | query x next ih => exact ih _ _
  | sample n next ih => erw [event_bind, event_bind]; exact expect_mono _ fun i => ih i l

/-! ## A matching -/
theorem matching {Ω V : Type} [Fintype Ω] [Nonempty Ω] {kept kept' : Ω → Prop} {view view' : Ω → V} {μ} (a : Dominated (unif Ω) kept view μ) (b : Dominated (unif Ω) kept' view' μ) :
    ∃ π : Equiv.Perm Ω, eventProbability (unif Ω) {t | ¬ (kept t ∧ kept' (π t) ∧ view t = view' (π t))} ≤ eventProbability (unif Ω) {t | ¬ kept t} + eventProbability (unif Ω) {t | ¬ kept' t} := by
  let A (π : Equiv.Perm Ω) := Finset.univ.filter fun t => kept t ∧ kept' (π t) ∧ view t = view' (π t)
  obtain ⟨π, most⟩ := Finite.exists_max fun π => (A π).card
  let P := eventProbability (unif Ω)
  have split (E : Set Ω) (f : Ω → V) : P E = ∑' v, P {t | t ∈ E ∧ f t = v} := by
    simp only [P, event_eq, ← expect_tsum]
    refine expect_congr _ fun t => ?_
    rw [tsum_eq_single (f t) fun v n => Set.indicator_of_notMem (fun c => n c.2.symm) _]; simp [Set.indicator]
  have each v : P {t | t ∈ {t | kept t ∧ t ∉ A π} ∧ view t = v} + P {t | t ∈ {t | kept' t} ∧ view' t = v} ≤ μ v := by
    by_cases c : ∃ t, (kept t ∧ t ∉ A π) ∧ view t = v
    swap; · exact (add_le_add (event_none fun t _ m => c ⟨t, m⟩) (b v)).trans_eq (zero_add _)
    obtain ⟨t, ⟨kt, nt⟩, rfl⟩ := c
    have all u (k : kept' (π u) ∧ view' (π u) = view t) : u ∈ A π := by_contra fun nu => by
      refine absurd (most (π * Equiv.swap t u)) (not_le.2 (Finset.card_lt_card ⟨fun w m => ?_, fun s => nt (s ?_)⟩))
      · simpa [A, Equiv.swap_apply_of_ne_of_ne (show w ≠ t from fun e => nt (e ▸ m)) (show w ≠ u from fun e => nu (e ▸ m))] using m
      · simp [A, kt, k]
    refine le_trans ?_ (a (view t))
    simp only [P, event_eq]
    rw [← expect_equiv π (Set.indicator {u | u ∈ {t | kept' t} ∧ view' u = view t} 1), ← expect_add]
    refine expect_mono _ fun u => ?_
    have := all u
    simp only [Set.indicator, A, Finset.mem_filter, Set.mem_ofPred_eq, Pi.one_apply] at this ⊢
    split_ifs <;> simp_all
  have sum : P {t | kept t ∧ t ∉ A π} + P {t | kept' t} ≤ P {t | ¬ kept' t} + P {t | kept' t} := by
    rw [split _ view, split {t | kept' t} view', ← ENNReal.tsum_add, ← split]
    refine (ENNReal.tsum_le_tsum each).trans (μ.tsum_coe.trans_le ?_)
    simp only [P, event_eq, ← expect_add]
    exact (expect_const _ 1).ge.trans (expect_mono _ fun t => by by_cases kept' t <;> simp [*])
  refine ⟨π, le_trans ?_ (add_le_add le_rfl ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one ..))).1 sum))⟩
  simp only [P, event_eq, ← expect_add]
  exact expect_mono _ fun t => by by_cases kept t <;> simp [*, A, Set.indicator]
end FlashProve.Compiler.Star
