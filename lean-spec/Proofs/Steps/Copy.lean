-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.PreprocessingCopy
import Proofs.Single.Library

/-! The page's preprocessing arguments in the implementation's notion. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps.Copy
open Statements Proofs.Single
open CommitAndProve (OracleAlgorithm AdvVerifier Pr PrCoins prob View)
open CommitAndProve.Architecture
variable {α β γ δ : Type}

def Ex (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a
theorem Ex_pure (a : α) (f) : Ex (PMF.pure a) f = f a := by
  rw [Ex, tsum_eq_single a fun b e => by simp [PMF.pure_apply, e]]; simp
theorem Ex_bind (p : PMF α) (k : α → PMF β) (f) : Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]; exact ENNReal.tsum_comm
theorem Ex_const (p : PMF α) (c) : Ex p (fun _ => c) = c := by rw [Ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem Ex_mono {p : PMF α} {f g} (le : ∀ a ∈ p.support, f a ≤ g a) : Ex p f ≤ Ex p g := ENNReal.tsum_le_tsum fun a => by
  by_cases z : p a = 0; · simp [z]
  exact mul_le_mul_right (le a z) _
theorem Ex_event (p : PMF α) (E : Set α) : p.toOuterMeasure E = Ex p fun a => if a ∈ E then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases c : a ∈ E <;> simp [c]
theorem Ex_some (p : PMF (Option α)) (f : α → ℝ≥0∞) : ∑' a, p (some a) * f a = Ex p (·.elim 0 f) :=
  (Option.some_injective α).tsum_eq (f := fun o => p o * o.elim 0 f) fun | none, n => by simp at n | some a, _ => ⟨a, rfl⟩

/-- Related outcomes have the same weight. -/
def Tied (R : α → β → Prop) (μ : PMF α) (ν : PMF β) : Prop :=
  ∀ f g, ((∀ a b, R a b → f a ≤ g b) → Ex μ f ≤ Ex ν g) ∧ ((∀ a b, R a b → g b ≤ f a) → Ex ν g ≤ Ex μ f)
variable {T : α → β → Prop}
theorem Tied.all {μ ν} (k : ∀ a ∈ PMF.support μ, ∀ b ∈ PMF.support ν, T a b) : Tied T μ ν := fun f g =>
  ⟨fun le => (Ex_mono fun a m => (Ex_const ν _).ge.trans (Ex_mono fun b m' => le _ _ (k a m b m'))).trans (Ex_const ..).le,
    fun le => (Ex_mono fun b m' => (Ex_const μ _).ge.trans (Ex_mono fun a m => le _ _ (k a m b m'))).trans (Ex_const ..).le⟩
theorem Tied.pure {a b} (k : T a b) : Tied T (PMF.pure a) (PMF.pure b) := .all fun _ m _ m' => by
  cases (PMF.mem_support_pure_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m'; exact k
theorem Tied.same {p : PMF γ} {u v} (k : ∀ x ∈ p.support, Tied T (u x) (v x)) : Tied T (p.bind u) (p.bind v) := fun f g => by
  simp only [Ex_bind]; exact ⟨fun le => Ex_mono fun x m => (k x m f g).1 le, fun le => Ex_mono fun x m => (k x m f g).2 le⟩
theorem Tied.eq {μ ν} (t : Tied T μ ν) {f g} (e : ∀ a b, T a b → f a = g b) : Ex μ f = Ex ν g :=
  le_antisymm ((t f g).1 fun _ _ r => (e _ _ r).le) ((t f g).2 fun _ _ r => (e _ _ r).ge)

theorem log_bind (h : Hash) (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : (a >>= f).withTrace.run h =
    (a.withTrace.run h).bind fun x => ((f x.1).withTrace.run h).bind fun y => PMF.pure (y.1, x.2 ++ y.2) := by
  induction a with
  | done x => exact ((PMF.pure_bind (x, []) _).trans (PMF.bind_pure _)).symm
  | query i k ih =>
    show (((k (h i) >>= f).withTrace >>= _).run h) = PMF.bind (((k (h i)).withTrace >>= _).run h) _
    simp only [RandomizedAlgorithm.run_bind, ih, PMF.bind_bind, PMF.pure_bind, RandomizedAlgorithm.done_eq, RandomizedAlgorithm.run_pure, List.cons_append]
  | sample b k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
theorem log_pure (h : Hash) (x : α) : (pure x : RandomizedAlgorithm α).withTrace.run h = PMF.pure (x, []) := rfl
theorem log_step (h : Hash) (a : DeterministicAlgorithm α) : ∃ l, ∀ {β} (f : α → β), (a >>= fun x => pure (f x)).toRandomized.withTrace.run h = PMF.pure (f (a.evaluate h), l) := by
  induction a with
  | done x => exact ⟨[], fun _ => rfl⟩
  | query i k ih =>
    obtain ⟨l, e⟩ := ih (h i)
    exact ⟨(i, h i) :: l, fun f => (RandomizedAlgorithm.run_bind h _ _).trans ((congrArg (PMF.bind · _) (e f)).trans (PMF.pure_bind ..))⟩
def logOf (h : Hash) (a : DeterministicAlgorithm α) : Trace := (log_step h a).choose
theorem log_eq (h : Hash) (a : DeterministicAlgorithm α) (f : α → β) : (a >>= fun x => pure (f x)).toRandomized.withTrace.run h = PMF.pure (f (a.evaluate h), logOf h a) := (log_step h a).choose_spec f
theorem run_step (h : Hash) (a : DeterministicAlgorithm α) : a.toRandomized.asOracleAlgorithm.run h = PMF.pure (a.evaluate h) :=
  (run_copy ..).trans (DeterministicAlgorithm.run_toRandomized ..)
theorem run_libPure (h : Hash) (x : α) : (pure x : OracleAlgorithm 256 α).run h = PMF.pure x := rfl
theorem run_libPure' (h : Hash) (x : α) : (OracleAlgorithm.pure x : OracleAlgorithm 256 α).run h = PMF.pure x := rfl

/-- Back to the page's form, with a map on the result. -/
def back (f : α → β) : OracleAlgorithm 256 α → RandomizedAlgorithm β
  | .pure x => .done (f x)
  | .query q k => .query q fun a => back f (k a)
  | .sample b k => .sample b fun a => back f (k a)
theorem bound_back (f : α → β) (a : OracleAlgorithm 256 α) (n) : (back f a).QueryBound n ↔ a.QueryBound n := by
  induction a generalizing n <;> cases n <;> simp only [back, RandomizedAlgorithm.QueryBound, OracleAlgorithm.QueryBound, *]
theorem run_back (h : Hash) (f : α → β) (a : OracleAlgorithm 256 α) : (back f a).run h = (a.run h).bind fun x => PMF.pure (f x) := by
  induction a <;> simp only [back, RandomizedAlgorithm.run, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, *]
theorem log_back (h : Hash) (f : α → β) (a : OracleAlgorithm 256 α) : (back f a).withTrace.run h = (a.withTrace.run h).bind fun x => PMF.pure (f x.1, x.2) := by
  induction a with
  | pure x => exact (PMF.pure_bind (x, []) fun x : α × Trace => PMF.pure (f x.1, x.2)).symm
  | query q k ih =>
    show (((back f (k (h q))).withTrace >>= _).run h) = PMF.bind (((k (h q)).withTrace.bind _).run h) _
    simp only [RandomizedAlgorithm.run_bind, run_libBind, ih, PMF.bind_bind, PMF.pure_bind, RandomizedAlgorithm.done_eq, RandomizedAlgorithm.run_pure, run_libPure']
  | sample b k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
def within {n} (f : α → β) (a : Within 256 n α) : Bounded n β := ⟨back f a.1, (bound_back ..).2 a.2⟩
def now {n} (x : α) : Bounded n α := ⟨.done x, by cases n <;> trivial⟩

/-! ## The picks -/

variable {R : IndexedRelation} {Parameters : Type} {A : Parameters → PreprocessingArgument R} (provider : ∀ pp, (A pp).Provider) (most : Parameters → ℕ)
abbrev family : Family 256 (A · |>.KeyName) (blocks := fun _ => 1) (fun pp => (·.elim (provider pp).Model fun _ => (provider pp).Constraints)) (fun _ => R.Request) :=
  ⟨fun _ => Unit, fun _ => .pure (), fun pp _ => (provider pp).copy (most pp)⟩
def up {B : PreprocessingArgument R} (p : B.Provider) (N) (x : B.Keys) : (p.copy N).Keys := ((·.elim x.1.1 fun _ => x.1.2), fun key => ((x.2 key).1, x.1, (x.2 key).2))
theorem index_eq {B : PreprocessingArgument R} (p : B.Provider) (N) : (p.copy N).index = (B.index >>= fun x => pure (x.map (up p N))).toRandomized.asOracleAlgorithm := rfl

variable {provider most} {X : Parameters → Unit → Type} {Y : Parameters → Type} {tI tW : ℕ}
  (picker : Within 256 tI (Σ pp, ∀ d : Unit, ((provider pp).copy (most pp)).Keys → Option (Within 256 tW (X pp d))))

def picked (h : Hash) : PMF (Option (Σ pp, (A pp).Keys × X pp () × Trace)) :=
  (picker.1.withTrace.run h).bind fun p => ((A p.1.1).index.evaluate h).elim (PMF.pure none) fun keys =>
    (p.1.2 () (up _ _ keys)).elim (PMF.pure none) fun c => (c.1.withTrace.run h).bind fun y =>
      PMF.pure (some ⟨p.1.1, keys, y.1, p.2 ++ logOf h (A p.1.1).index ++ y.2⟩)

theorem afterPick_eq (h : Hash) (z : α) (rest : ∀ pp d, ((provider pp).copy (most pp)).Keys → X pp d → Trace → OracleAlgorithm 256 α) (G : α → ℝ≥0∞) (zero : G z = 0) :
    Ex (((family provider most).afterPick picker.1 fun pp d next keys first => (next d keys).elim (pure z) fun c => c.1.withTrace >>= fun y => rest pp d keys y.1 (first ++ y.2)).run h) (·.elim 0 G) =
      Ex (picked picker h) (·.elim 0 fun x => Ex ((rest x.1 () (up _ _ x.2.1) x.2.2.1 x.2.2.2).run h) G) := by
  simp only [Family.afterPick, picked, run_libBind', Ex_bind, OracleAlgorithm.withTrace, run_libPure', Ex_pure, Argument.withKeys, run_libBind]
  refine congrArg _ (funext fun p => ?_)
  rw [index_eq, run_trace, log_eq, Ex_pure]
  rcases (A p.1.1).index.evaluate h with _ | keys; · simp [run_libPure', Ex_pure]
  simp only [Option.map_some, Option.elim_some, run_libBind, Ex_bind, run_libPure', Ex_pure, List.append_nil]
  rcases p.1.2 () (up _ _ keys) with _ | c; · simp [run_libPure, Ex_pure, zero]
  simp only [Option.elim_some, run_libBind', Ex_bind, Ex_pure]

variable (f : ∀ pp, (A pp).Keys → X pp () → Y pp) (lose : ∀ pp, X pp () → Y pp)
def Picks (h : Hash) : Option (Σ pp, (A pp).Keys × X pp () × Trace) → Option (Σ pp, (A pp).Keys × Y pp) × Trace → Prop
  | none, b => ∀ y ∈ b.1, ∃ x, y.2.2 = lose y.1 x
  | some x, b => b = (some ⟨x.1, x.2.1, f x.1 x.2.1 x.2.2.1⟩, x.2.2.2) ∧ (A x.1).index.evaluate h = some x.2.1

theorem pick : (∀ h g, Ex (picked picker h) (·.elim 0 g) = 0) ∨
    ∃ other : ParameterAdversary (A · |>.Keys) Y tI tW, ∀ h, Tied (Picks f lose h) (picked picker h) ((other.run (A · |>.index)).run h) := by
  by_cases some' : ∃ pp, Nonempty (X pp ())
  swap
  · refine .inl fun h g => le_antisymm ((Ex_mono ?_).trans (Ex_const ..).le) zero_le
    rintro (_ | x) -; · rfl
    exact (some' ⟨_, ⟨x.2.2.1⟩⟩).elim
  obtain ⟨p₀, ⟨x₀⟩⟩ := some'
  refine .inr ⟨within (fun p => if e : Nonempty (X p.1 ()) then ⟨p.1, fun keys => (p.2 () (up _ _ keys)).elim (now (lose _ e.some)) (within (f _ keys))⟩
    else ⟨p₀, fun _ => now (lose _ x₀)⟩) picker, fun h => ?_⟩
  have step (pp) : (A pp).index.toRandomized.withTrace.run h = PMF.pure ((A pp).index.evaluate h, logOf h (A pp).index) := by
    simpa using log_eq h (A pp).index id
  simp only [ParameterAdversary.run, log_bind, within, log_back, PMF.bind_bind, PMF.pure_bind, picked, step]
  refine .same fun p _ => ?_
  by_cases e : Nonempty (X p.1.1 ())
  · rw [dif_pos e]; dsimp only
    rcases k : (A p.1.1).index.evaluate h with _ | keys
    · simp only [log_pure, PMF.pure_bind]; exact .pure nofun
    simp only [Option.elim_some, log_bind, PMF.bind_bind, log_pure, PMF.pure_bind]
    rcases p.1.2 () (up _ _ keys) with _ | c
    · refine .all fun a m b m' => ?_
      cases (PMF.mem_support_pure_iff ..).1 m
      erw [log_pure, PMF.pure_bind] at m'
      cases (PMF.mem_support_pure_iff ..).1 m'
      rintro _ ⟨⟩; exact ⟨_, rfl⟩
    · simp only [Option.elim_some, within, log_back, PMF.bind_bind, PMF.pure_bind]
      exact .same fun y _ => .pure ⟨by simp, k⟩
  · rw [dif_neg e]; dsimp only
    refine .all fun a m b m' => ?_
    obtain rfl : a = none := by
      revert m
      rcases (A p.1.1).index.evaluate h with _ | keys; · exact (PMF.mem_support_pure_iff ..).1
      simp only [Option.elim_some]
      rcases p.1.2 () (up _ _ keys) with _ | c; · exact (PMF.mem_support_pure_iff ..).1
      intro m; obtain ⟨y, -⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (e ⟨y.1⟩).elim
    revert m'
    rcases (A p₀).index.evaluate h with _ | keys <;> simp only [log_bind, now, RandomizedAlgorithm.done_eq, log_pure, PMF.pure_bind, PMF.mem_support_pure_iff] <;> rintro rfl _ ⟨⟩
    exact ⟨_, rfl⟩

theorem cheats {E : ∀ pp, (A pp).Extractor} {E' : (family provider most).Extractor} {ε} {Answer : Parameters → Type} {Answer' : Parameters → Unit → Type} {check Wrong judge Wrong'}
    (rare : PreprocessingArgument.RarelyFooled (Answer := Answer) E ε check Wrong) (turn : ∀ pp, Answer' pp () → Answer pp)
    (same : ∀ h pp keys cm x, OracleAlgorithm.run h (judge pp () (up _ _ keys) cm x) = PMF.pure ((check pp keys (cm none) (cm (some 0)) (turn pp x)).evaluate h))
    (wrong : ∀ pp (keys : Part 1 → (A pp).CommitKey) (cm : Part 1 → (A pp).Commitment) Q x, Wrong' pp () (fun part => E' pp () part (keys part) (cm part) Q) x → Wrong pp ((E pp).model (cm none) Q) ((E pp).constraints (cm (some 0)) Q) (turn pp x)) :
    (family provider most).CheatsAtMost E' (Answer := Answer') judge Wrong' (ε <| · + ·) := by
  intro tI tC tP cheater
  let f pp (x : (Part 1 → (A pp).Commitment) × Within 256 tP (Answer' pp ())) : ((A pp).Commitment × (A pp).Commitment) × Bounded tP (Answer pp) := ((x.1 none, x.1 (some 0)), within (turn pp) x.2)
  have k h := afterPick_eq (X := fun pp d => (Part 1 → (A pp).Commitment) × Within 256 tP (Answer' pp d)) cheater h False
    (fun pp d keys x Q => x.2.1 >>= fun answer => judge pp d keys x.1 answer >>= fun yes => pure (yes = true ∧ Wrong' pp d (fun part => E' pp d part (keys.1 part) (x.1 part) Q) answer))
    (fun p => if p then 1 else 0) (if_neg id)
  have ev (p : PMF (Option Prop)) : prob p {some True} = Ex p (·.elim 0 fun p => if p then 1 else 0) :=
    (Ex_event ..).trans (congrArg _ (funext fun | none => by simp | some p => by simp))
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun h => (ev _).trans (k h))) ?_
  obtain z | ⟨other, tied⟩ := pick (X := fun pp d => (Part 1 → (A pp).Commitment) × Within 256 tP (Answer' pp d)) cheater (fun pp _ => f pp) f
  · simp [z]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (rare tI tC tP other)
  simp only [Ex_event, RandomizedAlgorithm.run_bind, Ex_bind]
  refine (tied h _ _).1 ?_
  rintro (_ | x) b r; · exact zero_le
  obtain ⟨rfl, -⟩ := r
  simp only [Option.elim_some, run_libBind', Ex_bind, same, Ex_pure, run_libPure, f, within, RandomizedAlgorithm.run_bind, run_back, DeterministicAlgorithm.run_toRandomized, RandomizedAlgorithm.run_pure]
  refine Ex_mono fun a _ => ?_
  split
  · next c => rw [if_pos (by exact ⟨c.1, wrong _ _ _ _ _ c.2⟩)]
  · exact zero_le

/-! ## The watcher as a verifier that declines by itself, and tells the test by the parity of its draws -/

section
variable {I K Z P S : Type} (env : View 256 I Z (Option P) → Option Z) (test : Set (View 256 I Z (Option P)))
  (answer : S → BitString → Digest) (prove : S → Z → PMF (P × S))

def loop : AdvVerifier 256 Z (Option P) → View 256 I Z (Option P) → S → ℕ → PMF (View 256 I Z (Option P))
  | .halt, v, _, _ => PMF.pure v
  | .query q k, v, s, n => loop (k (answer s q)) { v with trace := v.trace ++ [(q, answer s q)] } s n
  | .sample m k, v, s, n => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => loop (k r) { v with coins := v.coins ++ [r.val] } s n
  | .request k, v, s, 0 => (env v).elim (PMF.pure v) fun x => loop (k x none) { v with sessions := v.sessions ++ [(x, none)] } s 0
  | .request k, v, s, n + 1 => (env v).elim (PMF.pure v) fun x => (prove s x).bind fun o => loop (k x (some o.1)) { v with sessions := v.sessions ++ [(x, some o.1)] } o.2 n

def close (v : View 256 I Z (Option P)) : InstanceVerifier Z P := if v ∈ test ↔ Odd v.coins.length then .stop else .sample 0 fun _ => .stop
def tree : AdvVerifier 256 Z (Option P) → View 256 I Z (Option P) → ℕ → InstanceVerifier Z P
  | .halt, v, _ => close test v
  | .query q k, v, n => .query q fun a => tree (k a) { v with trace := v.trace ++ [(q, a)] } n
  | .sample m k, v, n => .sample m fun r => tree (k r) { v with coins := v.coins ++ [r.val] } n
  | .request k, v, 0 => (env v).elim (close test v) fun x => tree (k x none) { v with sessions := v.sessions ++ [(x, none)] } 0
  | .request k, v, n + 1 => (env v).elim (close test v) fun _ => .requestProof fun x π => tree (k x (some π)) { v with sessions := v.sessions ++ [(x, some π)] } n

theorem bound_tree (V : AdvVerifier 256 Z (Option P)) : ∀ v n t, V.QueryBound t → (tree env test V v n).QueryBound t := by
  have c v t : (close test v).QueryBound t := by unfold close; split; exacts [trivial, fun _ => trivial]
  induction V with
  | halt => exact fun _ _ _ _ => c ..
  | query q k ih => rintro v n (_ | t) b; exacts [b.elim, ⟨Nat.succ_pos _, fun a => ih a _ _ _ (b a)⟩]
  | sample m k ih => intro v n t b; simp only [AdvVerifier.QueryBound] at b; exact fun a => ih a _ _ _ (b a)
  | request k ih =>
    rintro v (_ | n) t b <;> simp only [AdvVerifier.QueryBound] at b <;> rw [tree] <;> cases env v
    exacts [c .., ih _ _ _ _ _ (b ..), c .., fun _ _ => ih _ _ _ _ _ (b ..)]

variable (start : K → I) (N : ℕ)
def seen (u : InstanceView K Z P) : View 256 I Z (Option P) := ⟨start u.key, u.proofs.map (Prod.map id some), u.trace, u.randomDraws⟩
def Counts (c : K) (n : ℕ) (v : View 256 I Z (Option P)) (u : InstanceView K Z P) : Prop :=
  u.key = c ∧ v.ivk = start c ∧ u.proofs.length + n = N ∧ ∃ d : List Z, v.sessions = u.proofs.map (Prod.map id some) ++ d.map (·, none) ∧ (d = [] ∨ n = 0)
def Ends (c : K) (v : View 256 I Z (Option P)) (u : InstanceView K Z P) : Prop := (∃ n, Counts start N c n v u) ∧ (v ∈ test ↔ Odd u.randomDraws.length)

theorem loop_tied (c) (V : AdvVerifier 256 Z (Option P)) : ∀ v u s n, Counts start N c n v u → v.trace = u.trace → v.coins = u.randomDraws →
    Tied (Ends test start N c) (loop env answer prove V v s n)
      ((tree env test V v n).steps (fun _ => PMF.uniformOfFintype _) (fun s q => PMF.pure (answer s q, s)) (fun s x (_ : Unit) => prove s x) (fun u => (env (seen start u)).map (·, ())) n u s) := by
  have last v u (s : S) n (k : Counts start N c n v u) (e : v.coins = u.randomDraws) : Tied (Ends test start N c) (PMF.pure v)
      ((close test v).steps (fun _ => PMF.uniformOfFintype _) (fun s q => PMF.pure (answer s q, s)) (fun s x (_ : Unit) => prove s x) (fun u => (env (seen start u)).map (·, ())) n u s) := by
    unfold close; split <;> rename_i o <;> simp only [InstanceVerifier.steps]
    · exact .pure ⟨⟨n, k⟩, e ▸ o⟩
    refine .all fun a m b m' => ?_
    cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨r, -, m'⟩ := (PMF.mem_support_bind_iff ..).1 m'
    cases (PMF.mem_support_pure_iff ..).1 m'
    refine ⟨⟨n, k⟩, ?_⟩
    simp only [List.length_append, List.length_singleton, Nat.odd_add_one, ← e]; tauto
  induction V with
  | halt => exact fun v u s n k _ e => last v u s n k e
  | query q next ih =>
    intro v u s n k a b; simp only [loop, tree, InstanceVerifier.steps, bind, PMF.pure_bind]
    exact ih _ _ _ s n k (congrArg (· ++ _) a) b
  | sample m next ih =>
    intro v u s n k a b; simp only [loop, tree, InstanceVerifier.steps, bind]
    exact .same fun r _ => ih _ _ _ s n k a (congrArg (· ++ _) b)
  | request next ih =>
    rintro v u s (_ | n) k a b <;> rw [loop, tree] <;> rcases e : env v with _ | x
    · exact last v u s _ k b
    · obtain ⟨k1, k2, k3, d, k4, -⟩ := k
      exact ih _ _ _ u s 0 ⟨k1, k2, k3, d ++ [x], by simp [k4], .inr rfl⟩ a b
    · exact last v u s _ k b
    obtain ⟨k1, k2, k3, d, k4, rfl | ⟨⟨⟩⟩⟩ := k
    have : seen start u = v := by cases v; simp_all [seen]
    simp only [Option.elim_some, InstanceVerifier.steps, this, e, Option.map_some, bind]
    exact .same fun o _ => ih _ _ _ _ o.2 n ⟨k1, k2, by simp; omega, [], by simp [k4], .inl rfl⟩ a b

theorem run_steps (h : Hash) {W} {ask : S → BitString → RandomizedAlgorithm (Digest × S)} {give : S → Z → W → RandomizedAlgorithm (P × S)} {E : InstanceView K Z P → Option (Z × W)}
    (V : InstanceVerifier Z P) : ∀ k v s, (V.steps (m := RandomizedAlgorithm) (.sample · .done) ask give E k v s).run h =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun s q => (ask s q).run h) (fun s x u => (give s x u).run h) E k v s := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps]; rfl
  | query q next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, ih]; rfl
  | sample b next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run, PMF.bind_pure, ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps]
    · rfl
    rcases E v with _ | ⟨x, u⟩
    · rfl
    simp only [RandomizedAlgorithm.run_bind, ih]; rfl
end

section
variable {B : PreprocessingArgument R} {p : B.Provider} {N : ℕ} (h : Hash) (keys : B.Keys)

theorem real_loop (k' env first) (V) : ∀ v s n, v.ivk.1 = up p N keys → (realLoop ((p.copy N).under k') env V v (first, some (s, n))).run h =
    loop env (fun _ => h) (fun s x => (p.prove (keys.2 x.1).1 s x.2).run h) V v s n := by
  induction V with
  | halt => intros; rfl
  | query q next ih => exact fun v s n e => ih _ _ s n e
  | sample m next ih => exact fun v s n e => congrArg (PMF.bind _) (funext fun r => ih _ _ s n e)
  | request next ih =>
    rintro v s (_ | n) e <;> erw [realLoop, loop] <;> rcases env v with _ | x
    · rfl
    · exact ih _ _ _ s 0 e
    · rfl
    refine (run_libBind ..).trans ?_
    erw [e, run_copy, RandomizedAlgorithm.run_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun o => (PMF.pure_bind ..).trans (ih _ _ _ o.2 n e))

variable (S : StatefulSimulator B.Keys B.Published (B.KeyName × R.Request) B.Proof)
theorem set_loop (env) (V) : ∀ v s n, ((S.copy p N).loop (fun _ => ()) env V v (s, n)).run h =
    loop env (fun s q => (S.programmed s q).getD (h q)) (fun s x => (S.simulateProof s x).run h) V v s n := by
  induction V with
  | halt => intros; rfl
  | query q next ih =>
    intro v s n; erw [Setter.loop, loop, ← ih]
    show OracleAlgorithm.run h (OracleAlgorithm.bind (Option.elim (S.programmed s q) _ _) _) = _
    cases S.programmed s q <;> rfl
  | sample m next ih => exact fun v s n => congrArg (PMF.bind _) (funext fun r => ih _ _ s n)
  | request next ih =>
    rintro v s (_ | n) <;> erw [Setter.loop, loop] <;> rcases env v with _ | x
    · rfl
    · exact ih _ _ _ s 0
    · rfl
    refine (run_libBind ..).trans ?_
    erw [run_copy, RandomizedAlgorithm.run_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun o => (PMF.pure_bind ..).trans (ih _ _ _ o.2 n))

variable (p) in
abbrev relation : Relation B.KeyName (blocks := 1) (·.elim p.Model fun _ => p.Constraints) R.Request Unit :=
  ⟨fun _ x => R.IsValid B.spec (p.model (x none)) (p.constraints (x (some 0))), B.Serves, fun _ _ _ => ()⟩
def shown (x : B.Published) : (p.copy N).Keys × (p.copy N).Published := (up p N keys, (·.elim x.1 fun _ => x.2))

variable (all : ∀ w g, p.Holds w g) {t} (c : Choice (relation p) (p.copy N) t)
def session : p.stateful.Session t N where
  secrets := ⟨(c.data none, c.data (some 0)), all _ _⟩
  proofs := N
  few := le_rfl
  verifier x := tree c.environment c.test (c.watcher (shown keys x)) ⟨shown keys x, [], [], []⟩ N
  bounded _ := bound_tree _ _ _ _ _ _ (c.few _)
  environment u := (c.environment (seen (shown keys) u)).map (·, ())
  fair _ _ _ e := by
    obtain ⟨x, k, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    exact (c.fair _ _ k).symm
def idle : p.stateful.Session t N := ⟨⟨(c.data none, c.data (some 0)), all _ _⟩, 0, Nat.zero_le _, fun _ => .stop, fun _ => trivial, fun _ => none, nofun⟩

theorem run_under {β} (k') (rest : _ → _ → OracleAlgorithm 256 β) : (((p.copy N).under k').withKeys rest).run h = ((rest k' []).run h).bind fun v => PMF.pure (some v) :=
  run_libBind h (rest k' []) _
theorem commit_eq {β} (k' ck data) (rest : _ → OracleAlgorithm 256 β) : ((((p.copy N).under k').commitAll ck data).bind rest).run h =
    ((p.commitModel (ck none) (data none)).run h).bind fun a => ((p.commitConstraints (ck (some 0)) a.2 (data (some 0))).run h).bind fun b =>
      (rest (fun | none => (a.1.1, a.1.2, p.modelOpening a.2) | some _ => (b.1.1, b.1.2, p.constraintsOpening b.2), a.2, some (b.2, N))).run h := by
  simp only [Argument.commitAll, inTurn, run_libBind, PMF.bind_bind, run_libPure', PMF.pure_bind]
  erw [run_copy, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine congrArg _ (funext fun a => (PMF.pure_bind ..).trans ?_)
  erw [run_copy, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine congrArg _ (funext fun b => (PMF.pure_bind ..).trans (congrArg (fun x => (rest (x, _)).run h) (funext ?_)))
  rintro (_ | ⟨_ | _, l⟩); exacts [rfl, rfl, absurd l (by omega)]

def Done (Q : B.Published → Prop) (o : Option (p.copy N).View) (u : InstanceView B.Published (B.KeyName × R.Request) B.Proof) : Prop :=
  Q u.key ∧ ∃ v ∈ o, Ends c.test (shown keys) N u.key v u

theorem done_of {μ ν x} {Q : B.Published → Prop} (q : Q x) (k : Tied (Ends c.test (shown keys) N x) μ ν) : Tied (Done keys c Q) (μ.bind fun v => PMF.pure (some v)) ν := fun f g => by
  simp only [Ex_bind, Ex_pure]
  have e {v u} (r : Ends c.test (shown keys) N x v u) : Done keys c Q (some v) u := by obtain rfl := r.1.choose_spec.1; exact ⟨q, v, rfl, r⟩
  exact ⟨fun le => (k _ _).1 fun _ _ r => le _ _ (e r), fun le => (k _ _).2 fun _ _ r => le _ _ (e r)⟩

theorem real_tied : Tied (Done keys c fun x => ∃ s s', (x.1, s) ∈ ((p.commitModel keys.1.1 (c.data none)).run h).support ∧ (x.2, s') ∈ ((p.commitConstraints keys.1.2 s (c.data (some 0))).run h).support)
    ((c.real (up p N keys)).run h) (((session keys all c).real keys).run h) := by
  erw [Choice.real, realExp, run_under, commit_eq]
  simp only [StatefulProver.Session.real, RandomizedAlgorithm.run_bind, PMF.bind_bind, run_steps]
  erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine .same fun a ma => ?_
  erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine .same fun b mb => ?_
  erw [PMF.pure_bind]
  refine done_of keys c (x := (a.1, b.1)) ⟨_, _, ma, mb⟩ ?_
  have k := loop_tied c.environment c.test (fun _ => h) (fun s x => (p.prove (keys.2 x.1).1 s x.2).run h) (shown keys) N (a.1, b.1) (c.watcher (shown keys (a.1, b.1)))
    ⟨_, [], [], []⟩ { key := (a.1, b.1) } b.2 N ⟨rfl, rfl, Nat.zero_add _, [], rfl, .inl rfl⟩ rfl rfl
  erw [← real_loop h keys (up p N keys) _ a.2 _ _ _ _ rfl] at k
  refine Eq.mpr (congrArg (Tied _ · _) ?_) k
  exact congrArg (fun x => (realLoop ((p.copy N).under (up p N keys)) c.environment (c.watcher (up p N keys, x)) ⟨(up p N keys, x), [], [], []⟩ (a.2, some (b.2, N))).run h)
    (funext fun | none => rfl | some _ => rfl)

theorem set_tied (made : B.index.evaluate h = some keys) : let s := session keys all c
    Tied (Done keys c fun _ => True) ((c.simulated (S.copy p N) (up p N keys)).run h) (((S.start keys).run h).bind fun x => ((s.verifier x.1).steps (m := RandomizedAlgorithm) (.sample · .done)
      (fun state input => match S.programmed state input with | some a => pure (a, state) | none => .query input fun a => pure (a, state))
      (fun state x _ => S.simulateProof state x) s.environment s.proofs { key := x.1 } x.2).run h) := by
  intro s
  have : (S.copy p N).start.run h = ((S.start keys).run h).bind fun x => PMF.pure (some (shown keys x.1, x.2, N)) := by
    refine (run_libBind ..).trans ?_
    rw [index_eq, run_step, PMF.pure_bind, DeterministicAlgorithm.evaluate_bind, made]
    exact (run_libBind ..).trans (congrArg (PMF.bind · _) (run_copy ..))
  rw [Choice.simulated, run_libBind, this]; erw [PMF.bind_bind]
  refine .same fun x _ => ?_
  rw [run_steps]; erw [PMF.pure_bind]
  refine Eq.mpr (congrArg (Tied _ · _) ((run_libBind ..).trans (congrArg (PMF.bind · _) (set_loop h S ..)))) (done_of keys c (x := x.1) trivial ?_)
  have k := loop_tied c.environment c.test (fun s q => (S.programmed s q).getD (h q)) (fun s x => (S.simulateProof s x).run h) (shown keys) N x.1 (c.watcher (shown keys x.1))
    ⟨_, [], [], []⟩ { key := x.1 } x.2 N ⟨rfl, rfl, Nat.zero_add _, [], rfl, .inl rfl⟩ rfl rfl
  refine Eq.mpr (congrArg (fun a => Tied _ _ (InstanceVerifier.steps _ a _ _ _ _ _ _)) (funext₂ fun s q => ?_)) k
  cases S.programmed s q <;> rfl
end

theorem picked_keys {h x} (m : some x ∈ (picked picker h).support) : (A x.1).index.evaluate h = some x.2.1 := by
  obtain ⟨p, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  revert m
  rcases e : (A p.1.1).index.evaluate h with _ | keys; · simp
  simp only [Option.elim_some]
  rcases p.1.2 () (up _ _ keys) with _ | c; · simp
  intro m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m; exact e

theorem mean_eq {tV} (picker : (family provider most).Picker (relation <| provider ·) tI tW tV) (value) : Family.mean picker value =
    ∫⁻ h, Ex (picked (X := fun pp _ => Choice (relation (provider pp)) _ tV) picker h) (·.elim 0 fun x => value x.1 () (up _ _ x.2.1) x.2.2.1 x.2.2.2 h) ∂CommitAndProve.U 256 := by
  refine MeasureTheory.lintegral_congr fun h => (Ex_some _ fun g : Hash → ℝ≥0∞ => g h).trans ?_
  refine (afterPick_eq (X := fun pp _ => Choice (relation (provider pp)) _ tV) picker h 0 (fun pp d keys c Q => pure (value pp d keys c Q)) (· h) rfl).trans ?_
  simp only [run_libPure, Ex_pure]

theorem mean_zero {tV} (picker : (family provider most).Picker (relation <| provider ·) tI tW tV) {value}
    (z : ∀ h pp keys c Q, (A pp).index.evaluate h = some keys → value pp () (up _ _ keys) c Q h ≤ 0) : Family.mean picker value ≤ 0 := by
  rw [mean_eq]
  refine (MeasureTheory.lintegral_mono fun h => (Ex_mono (g := fun _ => 0) ?_).trans (Ex_const ..).le).trans (by simp)
  rintro (_ | x) m; exacts [le_rfl, z _ _ _ _ _ (picked_keys _ m)]

theorem passes {h : Hash} {a : DeterministicAlgorithm Bool} (yes : a.evaluate h = true) : Passes h a.toRandomized.asOracleAlgorithm := by
  simp [Passes, PrCoins, prob, run_step, yes, PMF.toOuterMeasure_pure_apply]

theorem served_or {Z P} {l : List (Z × P)} {d : List Z} {n N earlier x} (len : l.length + n = N) (last : d = [] ∨ n = 0)
    (k : earlier ++ [x] <+: l.map (Prod.map id some) ++ d.map (·, none)) : if (served earlier).length < N then ∃ π ∈ x.2, (x.1, π) ∈ l else x.2 = none := by
  have one (l : List (Z × P)) : (served (l.map (Prod.map id some))).length = l.length := by simp [served, List.filter_map, Function.comp_def]
  obtain ⟨rest, k⟩ := k
  rw [List.append_assoc, List.append_eq_append_iff] at k
  obtain ⟨_ | ⟨y, t⟩, a, b⟩ | ⟨t, rfl, b⟩ := k
  case inl.cons =>
    obtain ⟨u, w, rfl, rfl, c⟩ := List.map_eq_append_iff.1 a
    obtain ⟨z, w, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 c
    cases (List.cons.inj b).1
    rw [one, if_pos (by simp at len; omega)]; exact ⟨z.2, rfl, by simp⟩
  all_goals
    have m : x ∈ d.map (·, none) := by first | (rw [b]; simp; done) | (rw [List.nil_append] at b; rw [← b]; simp)
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
    obtain rfl := last.resolve_left (List.ne_nil_of_mem mz)
    rw [if_neg]
  · rw [List.append_nil] at a; rw [← a, one]; omega
  · have := one l; simp only [served, List.filter_append, List.map_append, List.length_append] at this ⊢; omega

theorem near_of {μ ν : Set α → ℝ≥0∞} {ε} (k : statisticalDistance μ ν ≤ ε) (E) {a b} (e : a = μ E ∧ b = ν E) : a ≤ b + ε ∧ b ≤ a + ε := by
  have := (le_iSup (fun E => max (μ E - ν E) (ν E - μ E)) E).trans k
  rw [e.1, e.2]; exact ⟨tsub_le_iff_left.1 (le_of_max_le_left this), tsub_le_iff_left.1 (le_of_max_le_right this)⟩
end Proofs.Steps.Copy

set_option maxHeartbeats 800000 in
open Statements Proofs.Steps.Copy Proofs.Single CommitAndProve.Architecture in
theorem Proved.preprocessingAsInImplementation : delta% Statements.Goal.preprocessingAsInImplementation := by
  intro R Parameters A provider N k most F R'
  refine ⟨fun pp h => ?_, fun one E ε => ?_, fun all => ⟨fun complete tI tW tV picker => ⟨mean_zero picker ?_, mean_zero picker ?_⟩, fun S ζ hides tI tW tV picker => ?_⟩⟩
  · erw [CommitAndProve.PrCoins, index_eq, run_step, CommitAndProve.prob, PMF.toOuterMeasure_pure_apply, if_neg]
    rintro ⟨_, m, key, part, no⟩
    obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.1 ((DeterministicAlgorithm.evaluate_bind ..).symm.trans m)
    exact no rfl
  · intro E'
    have inv {M M' : Type} {f : M → M'} {s} (b : Set.BijOn f .univ s) (x) : (some (f x)).bind (Function.partialInv f) = some x :=
      Function.partialInv_left (fun _ _ => b.injOn trivial trivial) x
    have got {M M' : Type} {f : M → M'} {s} (b : Set.BijOn f .univ s) {o : Option M'} {w} (m : w ∈ o) (i : w ∈ s) : ∃ x, o.bind (Function.partialInv f) = some x ∧ f x = w := by
      obtain ⟨x, -, rfl⟩ := b.surjOn i; cases m; exact ⟨x, inv b x, rfl⟩
    refine ⟨fun b => ⟨cheats b.1 (fun _ => id) (fun _ _ _ _ _ => run_step ..) ?_, cheats b.2.1 (fun _ x => x.2) ?_ ?_,
      cheats b.2.2.1 (fun pp x => ((provider pp).model x.1, x.2)) (fun _ _ _ _ _ => run_step ..) ?_, cheats b.2.2.2 (fun pp x => ((provider pp).constraints x.2.1, x.2.2)) ?_ ?_⟩,
      fun s => cheats s (fun _ x => ((x.2.1 none, x.2.1 (some 0)), x.1, x.2.2)) ?_ ?_⟩
    · rintro pp _ cm Q _ no ⟨w, m, i⟩; obtain ⟨x, e, -⟩ := got (one pp).1 m i; cases e.symm.trans no
    · rintro h pp keys cm ⟨i, π⟩; obtain rfl := Subsingleton.elim i 0; exact run_step ..
    · rintro pp _ cm Q ⟨j, π⟩ no ⟨w, m, i⟩; obtain rfl := Subsingleton.elim j 0; obtain ⟨x, e, -⟩ := got (one pp).2 m i; cases e.symm.trans no
    · exact fun pp _ cm Q x no e => no ((congrArg (Option.bind · _) e).trans (inv (one pp).1 _))
    · rintro h pp keys cm ⟨i, π⟩; obtain rfl := Subsingleton.elim i 0; exact run_step ..
    · rintro pp _ cm Q ⟨j, x⟩ no e; obtain rfl := Subsingleton.elim j 0; exact no ((congrArg (Option.bind · _) e).trans (inv (one pp).2 _))
    · intro h pp keys cm x
      simp only [Argument.accepts, allParts, inTurn, run_libBind, run_libPure', PMF.pure_bind, PMF.bind_bind, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
      erw [run_step, PMF.pure_bind, run_step, PMF.pure_bind, run_step, PMF.pure_bind]; rfl
    · rintro pp _ cm Q x no ⟨w, m, g, m', a, b, v⟩
      obtain ⟨w, e, rfl⟩ := got (one pp).1 m a; obtain ⟨g, e', rfl⟩ := got (one pp).2 m' b
      refine no ⟨fun | none => w | some _ => g, ?_, v⟩
      rintro (_ | j); · exact e
      obtain rfl := Subsingleton.elim j 0; exact e'
  · intro h pp keys c Q made
    refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 ?_))
    rintro _ m rfl
    erw [openExp, run_under, commit_eq] at m
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, allParts, inTurn, run_libBind, run_libPure', Option.some.injEq] at m
    obtain ⟨_, ⟨a, ma, b, mb, u, mu, _, ⟨_, ⟨v, mv, rfl⟩, _, rfl, rfl⟩, rfl⟩, no⟩ := m
    have y := (complete pp h keys made).1 _ _ (all ..) _ _ _ ma _ _ _ mb
    erw [run_step, PMF.mem_support_pure_iff] at mu mv
    obtain rfl : u = true := mu.trans (y _ (.head _))
    obtain rfl : v = true := mv.trans (y _ (.tail _ (.head _)))
    cases no
  · intro h pp keys c Q made
    let s := session keys (all pp) c
    refine (Ex_event ..).le.trans (((real_tied h keys (all pp) c _ fun u => if u ∈ ((s.real keys).run h).support then 0 else 1).1 ?_).trans
      ((Ex_mono fun u m => (if_pos m).le).trans (Ex_const ..).le))
    rintro _ u ⟨⟨s₁, s₂, ma, mb⟩, v, rfl, ⟨n, -, iv, len, d, ses, last⟩, -⟩
    split; swap; · exact zero_le
    rename_i bad; rw [if_neg fun m => ?_]
    obtain ⟨_, ⟨⟩, no⟩ := bad
    have y := (complete pp h keys made).1 _ _ (all ..) _ _ _ ma _ _ _ mb
    have z := (complete pp h keys made).2 _ _ s u m
    refine no ?_
    unfold ServedOrDeclined; rw [iv]
    refine ⟨fun | none => passes (y _ (.tail _ (.tail _ (.head _)))) | some _ => passes (y _ (.tail _ (.tail _ (.tail _ (.head _))))), fun earlier x pre => ?_⟩
    have w := served_or len last (ses ▸ pre)
    split <;> rename_i b
    · obtain ⟨π, e, i⟩ := (if_pos b).mp w; exact ⟨π, e, passes (z _ _ _ i)⟩
    · exact (if_neg b).mp w
  · intro real ideal
    obtain z | ⟨other, tied⟩ := pick (X := fun pp _ => Choice (relation (provider pp)) _ tV) picker (fun pp keys => session keys (all pp)) fun pp => idle (all pp)
    · have e v : Family.mean picker v = 0 := (mean_eq picker v).trans ((MeasureTheory.lintegral_congr fun h => z h _).trans MeasureTheory.lintegral_zero)
      exact ⟨(e _).trans_le zero_le, (e _).trans_le zero_le⟩
    have odd {pp keys c Q o u} (r : Done (N := most pp) (p := provider pp) (t := tV) keys c Q o u) : o ∈ some '' c.test ↔ Odd u.randomDraws.length := by
      obtain ⟨-, v, rfl, -, r⟩ := r; simpa using r
    refine near_of (hides tI tW tV k other) {o | o.elim False fun x => Odd x.2.2.2.randomDraws.length} ?_
    constructor <;> refine (mean_eq ..).trans (MeasureTheory.lintegral_congr fun h => ?_) <;> rw [Ex_event, RandomizedAlgorithm.run_bind, Ex_bind] <;> refine (tied h).eq ?_ <;> rintro (_ | x) ⟨b, Q⟩ r
    rotate_left; swap; rotate_right
    iterate 2
      · obtain _ | ⟨pp, keys, s⟩ := b; · simp [Ex_pure]
        obtain ⟨c, e⟩ := r _ rfl
        dsimp only at e ⊢; rw [e]
        simp [idle, StatefulProver.Session.real, InstanceVerifier.steps, Ex_bind, Ex_pure, Ex_const, -bind_pure_comp]
    all_goals
      obtain ⟨⟨⟩, made⟩ := r
      simp only [Option.elim_some, CommitAndProve.PrCoins, CommitAndProve.prob, Ex_event, RandomizedAlgorithm.run_bind, Ex_bind, RandomizedAlgorithm.run_pure, Ex_pure]
    · exact (real_tied h _ (all _) _).eq fun o u r => congrArg (fun q : Prop => @ite ENNReal q (Classical.propDecidable q) 1 0) (propext (odd r))
    · exact ((set_tied h _ (S _) (all _) _ made).eq fun o u r => congrArg (fun q : Prop => @ite ENNReal q (Classical.propDecidable q) 1 0) (propext (odd r))).trans (Ex_bind ..)
