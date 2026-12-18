-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DrawnList.lean: an entry of a drawn list is fresh; bounds that pass through independent draws.
About definitions, not programs.
-/
import Hide.Twin2.Fixed

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin

variable {X Y β : Type}

theorem bind_le {p : PMF X} {k : X → PMF Y} {E : Set Y} {δ : ℝ≥0∞} (h : ∀ x, eventProbability (k x) E ≤ δ) : eventProbability (p.bind k) E ≤ δ := by
  rw [event_eq, tsum_bind]
  calc _ ≤ ∑' x, p x * δ := ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (by rw [← event_eq]; exact h x)
    _ = δ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- A bound at each value of the first draw. -/
theorem both_le_fst {p : PMF X} {q : PMF Y} {E : Set (X × Y)} {δ : ℝ≥0∞} (h : ∀ x, eventProbability q {y | (x, y) ∈ E} ≤ δ) : eventProbability (both p q) E ≤ δ :=
  bind_le fun x => by rw [event_map]; exact h x

/-- An event of the first draw. -/
theorem kernel_fst (p : PMF X) (k : X → PMF Y) (E : Set X) : eventProbability (p.bind fun x => (k x).map (x, ·)) {z | z.1 ∈ E} = eventProbability p E := by
  rw [event_eq, event_eq, tsum_bind]
  refine tsum_congr fun x => congrArg _ ?_
  rw [tsum_map]
  show ∑' y, k x y * E.indicator 1 x = _
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem kernel_pos {p : PMF X} {k : X → PMF Y} {z : X × Y} (h : (p.bind fun x => (k x).map (x, ·)) z ≠ 0) : p z.1 ≠ 0 := by
  obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ PMF.support _ from h)
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact u

theorem lawOf_then (a : RandomizedOracleAlgorithm X) (f : X → RandomizedOracleAlgorithm Y) : lawOf (a.bind f) = (lawOf a).bind fun x => lawOf (f x) := by
  induction a with
  | done a => exact (PMF.pure_bind a fun x => lawOf (f x)).symm
  | query x k ih => exact ih _
  | sample b k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm

theorem roa_done : ∀ p : RandomizedOracleAlgorithm X, p.bind .done = p
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => roa_done (k d))
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => roa_done (k d))

theorem roa_assoc (f : X → RandomizedOracleAlgorithm Y) (g : Y → RandomizedOracleAlgorithm β) : ∀ p : RandomizedOracleAlgorithm X, (p.bind f).bind g = p.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => roa_assoc f g (k d))
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => roa_assoc f g (k d))

theorem mapM_cons_law (n : ℕ) (b : β) (l : List β) : lawOf ((b :: l).mapM fun _ => drawBytes n) =
    (both (lawOf (drawBytes n)) (lawOf (l.mapM fun _ => drawBytes n))).map fun z => z.1 :: z.2 := by
  have : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _ (id_map := fun x => roa_done x) (pure_bind := fun _ _ => rfl) (bind_assoc := fun x f g => roa_assoc f g x)
  rw [List.mapM_cons]
  show lawOf ((drawBytes n).bind fun x => (l.mapM fun _ => drawBytes n).bind fun xs => .done (x :: xs)) = _
  simp only [lawOf_then, both, PMF.map_bind, PMF.map_comp]
  rfl

theorem list_fresh {n : ℕ} : ∀ (l : List β) (m : ℕ), m < l.length → ∀ E : Set (List Bytes),
    (∀ (xs : List Bytes) (s s' : Bytes), s.length = n → s'.length = n → m < xs.length → xs.set m s ∈ E → xs.set m s' ∈ E → s = s') → eventProbability (lawOf (l.mapM fun _ => drawBytes n)) E ≤ 1 / 256 ^ n
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | b :: l, 0, _, E, one => by
    rw [mapM_cons_law, event_map]
    exact both_le fun xs => drawBytes_le fun s a s' a' u u' => one (s :: xs) s s' u u' (Nat.succ_pos _) a a'
  | b :: l, m + 1, h, E, one => by
    rw [mapM_cons_law, event_map]
    exact both_le_fst fun x => list_fresh l m (by simpa using h) _ fun xs s s' u u' lt a a' => one (x :: xs) s s' u u' (by simpa using lt) a a'

/-- **An entry of a drawn list is fresh.** -/
theorem drawList_fresh {count m : ℕ} (lt : m < count) {E : Set (ℕ → Bytes)}
    (one : ∀ (d : ℕ → Bytes) (s s' : Bytes), s.length = 32 → s'.length = 32 → Function.update d m s ∈ E → Function.update d m s' ∈ E → s = s') : eventProbability (lawOf (drawList count 32)) E ≤ 1 / 2 ^ 256 := by
  have e : lawOf (drawList count 32) = (lawOf ((List.range count).mapM fun _ => drawBytes 32)).map fun xs i => xs.getD i [] := by
    show lawOf (((List.range count).mapM fun _ => drawBytes 32).bind fun drawn => .done (drawn.getD · [])) = _
    rw [lawOf_then]
    exact PMF.bind_pure_comp _ _
  have up : ∀ (xs : List Bytes) s, m < xs.length → (fun i => (xs.set m s).getD i []) = Function.update (fun i => xs.getD i []) m s := fun xs s h => funext fun i => by
    by_cases c : i = m
    · subst c; simp [h]
    · simp [Function.update_of_ne c, List.getElem?_set_ne (Ne.symm c)]
  rw [e, event_map]
  refine (list_fresh _ m (by simpa using lt) _ fun xs s s' u u' h a a' => one (fun i => xs.getD i []) s s' u u' (up xs s h ▸ a) (up xs s' h ▸ a')).trans_eq ?_
  norm_num

end HashCore.Hide.Twin2
