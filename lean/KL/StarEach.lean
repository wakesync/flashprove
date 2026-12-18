-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarEach.lean: programs in turn: under one another, with keys, and labels that are apart. Cf. VCV-io and Mathlib (Copyright (c) 2018 Mario Carneiro; Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.StarLay
import KL.StarKit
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
variable {K Z α β γ : Type} {h : Hash}
theorem Under.mono {q q' ε} {a b : Z → ROA α} (u : Under q ε a b) (le : q' ≤ q) : Under q' ε a b := fun pre z k p p' v => u pre z k p p' (v.trans le)
theorem Under.use {q ε} {a b : Z → ROA α} (u : Under q ε a b) {W V : Type} {pre : ROA W} (z : W → Z) {k : W → α → ROA V} {p p'} (le : p + p' ≤ q) (v : pre.QueryBound p) (w : ∀ y x, (k y x).QueryBound p') (E) :
    VerifiableInference.Prob (pre.bind fun y => (a (z y)).bind (k y)) E ≤ VerifiableInference.Prob (pre.bind fun y => (b (z y)).bind (k y)) E + ε := u pre z k p p' le v w E
theorem Under.then {Y q c ε} {a b : Z → ROA α} (u : Under (q + c) ε a b) (φ : Y → Z) {k : Y → α → ROA β} (few : ∀ y x, (k y x).QueryBound c) : Under q ε (fun y => (a (φ y)).bind (k y)) fun y => (b (φ y)).bind (k y) :=
  fun pre z k' p p' v w w' E => by simp only [Ride.assoc]; exact u pre (φ ∘ z) _ p (c + p') (by omega) w (fun _ _ => ManyProofsKit.qb_bind (few ..) fun _ => w' ..) E
theorem Under.each {c ε} : ∀ {n q} {α : Fin n → Type} {a b : ∀ i, Z → ROA (α i)}, (∀ i, Under (q + n * c) ε (a i) (b i)) → (∀ i z, (a i z).QueryBound c ∧ (b i z).QueryBound c) →
    Under q (n * ε) (fun z => each (a · z)) fun z => each (b · z)
  | 0, _, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ => le_self_add
  | n + 1, q, _, a, b, u, few => fun pre z k p p' v w w' E => by
    have one := u 0 pre z (fun y x => (RandomizedOracleAlgorithm.each fun i => a i.succ (z y)).bind fun rest => k y (Fin.cons x rest)) p (n * c + p') (by rw [Nat.succ_mul]; omega) w
      (fun _ _ => ManyProofsKit.qb_bind (qb_each fun i => (few _ _).1) fun _ => w' ..) E
    have two := Under.each (q := q + c) (fun i => Under.mono (u i.succ) (by rw [Nat.succ_mul]; omega)) (fun i => few i.succ) (pre.bind fun y => (b 0 (z y)).bind fun x => .done (y, x)) (z ·.1)
      (fun y rest => k y.1 (Fin.cons y.2 rest)) (p + c) p' (by omega) (ManyProofsKit.qb_bind w fun _ => qb_done (few ..).2 _) (fun _ _ => w' ..) E
    simp only [RandomizedOracleAlgorithm.each, Ride.assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc] at one two ⊢
    exact one.trans (add_le_add two le_rfl)
theorem each_sub : ∀ {n} {a b : Fin n → ROA (Option α)}, (∀ i F, F none = 0 → expect ((a i).run h) F ≤ expect ((b i).run h) F) → ∀ G : (Fin n → Option α) → ℝ≥0∞, (∀ y i, y i = none → G y = 0) →
    expect ((each a).run h) G ≤ expect ((each b).run h) G
  | 0, _, _, _, _, _ => le_rfl
  | n + 1, a, b, u, G, v => by
    simp only [run_each, expect_bind, expect_map]
    exact (expect_mono _ fun x => each_sub (fun i => u i.succ) _ fun y i e => v _ i.succ e).trans (u 0 _ ((expect_congr _ fun y => v _ 0 rfl).trans (expect_zero _)))
theorem each_none : ∀ {n} (a : Fin n → ROA (Option α)), eventProbability ((each a).run h) {y | ∃ i, y i = none} ≤ ∑ i, eventProbability ((a i).run h) {none}
  | 0, _ => event_none nofun
  | n + 1, a => by
    rw [run_each, event_bind, Fin.sum_univ_succ, event_eq ((a 0).run h), ← expect_const ((a 0).run h) (∑ i : Fin n, _), ← expect_add]
    refine expect_mono _ fun x => ?_
    cases x; · exact (event_le_one ..).trans (by simp)
    exact (event_map' ..).trans_le ((event_mono _ fun y _ m => by simpa [Fin.exists_fin_succ] using m).trans ((each_none _).trans le_add_self))
def keach : {n : ℕ} → (Fin n → (α → Keyed K γ) → Keyed K γ) → ((Fin n → α) → Keyed K γ) → Keyed K γ
  | 0, _, κ => κ finZeroElim
  | _ + 1, g, κ => g 0 fun a => keach (fun i => g i.succ) fun rest => κ (Fin.cons a rest)
theorem keach_plain {F : Keyed K γ → ℝ≥0∞} : ∀ {n} {g} {a : Fin n → ROA α}, (∀ i κ, F (g i κ) ≤ expect ((a i).run h) fun x => F (κ x)) → ∀ κ, F (keach g κ) ≤ expect ((each a).run h) fun y => F (κ y)
  | 0, _, _, _, κ => (expect_pure _ fun y => F (κ y)).ge
  | n + 1, g, a, u, κ => by
    simp only [run_each, expect_bind, expect_map]
    exact (u 0 _).trans (expect_mono _ fun x => keach_plain (fun i => u i.succ) _)
theorem keach_bound {c p} : ∀ {n} {g : Fin n → (α → Keyed K γ) → Keyed K γ}, (∀ i κ p, (∀ x, (κ x).plain.QueryBound p) → (g i κ).plain.QueryBound (c + p)) → ∀ κ, (∀ y, (κ y).plain.QueryBound p) → (keach g κ).plain.QueryBound (n * c + p)
  | 0, _, _, _, v => qb_mono _ (v _) (Nat.le_add_left ..)
  | n + 1, _, u, _, v => qb_mono _ (u 0 _ _ fun _ => keach_bound (fun i => u i.succ) _ fun _ => v _) (by rw [Nat.succ_mul]; omega)
/-- Files and answers of all bonds. -/
def pack {n} (y : Fin n → Option (List α × Entries)) : (Fin n → List α) × Entries := (fun i => (y i).elim [] (·.1), (List.ofFn fun i => (y i).elim [] (·.2)).reverse.flatten)
attribute [local irreducible] low in
theorem keach_low {B L ok} {f : γ → ℝ≥0∞} {P : Entries → Prop} (tail : ∀ a b, P (a ++ b) → P b) : ∀ {n} {g} {a : Fin n → ROA (Option (List α × Entries))} {I : ℕ → Entries → Prop} {U : ℕ → K → Prop},
    (∀ (i : Fin n) old, I i old → ∀ κ G, (∀ y, ¬ P (y.2 ++ old) → G y = 0) → (∀ y, I (i + 1) (y.2 ++ old) → G y ≤ low B L h ok f (κ y.1) (y.2 ++ old) (U (i + 1))) → expect ((a i).run h) (·.elim 0 G) ≤ low B L h ok f (g i κ) old (U i)) →
    ∀ old, I 0 old → ∀ κ (G : (Fin n → _) → ℝ≥0∞), (∀ y, (∃ i, y i = none) ∨ ¬ P ((pack y).2 ++ old) → G y = 0) → (∀ y, I n ((pack y).2 ++ old) → G y ≤ low B L h ok f (κ (pack y).1) ((pack y).2 ++ old) (U n)) → expect ((each a).run h) G ≤ low B L h ok f (keach g κ) old (U 0)
  | 0, _, _, _, _, _, old, i, κ, G, _, w => (expect_pure ..).trans_le ((w _ i).trans_eq (congrArg (low B L h ok f · _ _) (congrArg κ (funext finZeroElim))))
  | n + 1, g, a, I, U, u, old, i, κ, G, v, w => by
    simp only [run_each, expect_bind, expect_map]
    have e x (y : Fin n → Option (List α × Entries)) : pack (Fin.cons (some x) y) = (Fin.cons x.1 (pack y).1, (pack y).2 ++ x.2) := Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (by simp [pack, List.ofFn_succ])
    refine le_trans (expect_mono _ fun x => ?_) (u 0 old i _ (fun x => expect ((each fun i => a i.succ).run h) fun y => G (Fin.cons (some x) y))
      (fun x n => (expect_congr _ fun y => v _ (.inr fun c => n (tail (pack y).2 _ (by simpa only [e, List.append_assoc] using c)))).trans (expect_zero _)) fun x j => keach_low tail (I := fun i => I (i + 1)) (U := fun i => U (i + 1)) (fun i => u i.succ) _ j _ _ (fun y c => v _ (c.imp (fun ⟨i, c⟩ => ⟨i.succ, c⟩) (by simp only [e, List.append_assoc]; exact id))) fun y => ?_)
    · cases x; exacts [((expect_congr _ fun y => v _ (.inl ⟨0, rfl⟩)).trans (expect_zero _)).le, le_rfl]
    simpa only [e, List.append_assoc] using w (Fin.cons (some x) y)
theorem label_rare {B : Finset K} {a} (m : a ∈ B) (g : (K → Digest) → Digest) (blind : ∀ L d, g (Function.update L a d) = g L) : eventProbability (labLaw B) {L | L a = g L} ≤ 1 / 2 ^ 256 := by
  rw [event_eq]
  refine (Twin.labLaw_stable m _).trans_le ((expect_mono _ fun L => (event_eq ..).symm.trans_le ((event_map' ..).trans_le ?_)).trans_eq (expect_const ..))
  refine (event_mono (F := {g L}) _ fun d _ e => by simpa [blind] using e).trans ?_
  simp [eventProbability, Digest]; norm_num
theorem labels_apart {B : Finset K} (l : List K) (m : ∀ a ∈ l, a ∈ B) (d) : eventProbability (labLaw B) {L | ¬ ∀ a ∈ l, L a ≠ d ∧ ∀ b ∈ l, L a = L b → a = b} ≤ (l.length * l.length : ℕ) * (1 / 2 ^ 256) := by
  refine (event_mono _ fun L _ bad => ?_).trans ((union_le _ (l ×ˢ l) (fun z => {L | L z.1 = if z.1 = z.2 then d else L z.2}) fun z u => label_rare (m _ (List.mem_product.1 u).1) _ fun L x => ?_).trans_eq (by simp [List.length_product]))
  · by_contra no
    refine bad fun a u => ⟨fun e => no ⟨(a, a), List.mem_product.2 ⟨u, u⟩, by simpa using e⟩, fun b v e => by_contra fun n => no ⟨(a, b), List.mem_product.2 ⟨u, v⟩, by simpa [n] using e⟩⟩
  · split; exacts [rfl, Function.update_of_ne (Ne.symm ‹_›) ..]
theorem sim_same {h' S} {a b : ROA α} (e : b.run h' = a.run h) : Sim h h' S a b fun x y => x = y ∧ x ∈ (a.run h).support := fun F G C _ le => by
  rw [e, add_left_comm, ← expect_add]; exact (expect_mono_support _ fun x m => le x x ⟨rfl, m⟩).trans le_add_self
theorem cost_none : ∀ a : ROA α, cost h ((∅ : Set BitString).indicator 1) a = 0
  | .done _ => rfl
  | .query _ k => by simp only [cost, cost_none (k _)]; simp
  | .sample _ k => by simp only [cost, fun i => cost_none (k i), expect_zero]
end FlashProve.Compiler.Star
