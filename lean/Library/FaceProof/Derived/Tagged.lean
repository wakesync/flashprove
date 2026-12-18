-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. FaceProof/Derived/Tagged.lean: experiments whose steps say whose they are, read with fresh draws and with derived ones; the bias of reading a number modulo a range.
-/
import FaceProof.Derived.Count

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Derived
open Prob HashCore.ZK
variable {C L α β γ : Type}

theorem assoc (f : α → ROA β) (g : β → ROA γ) : ∀ a : ROA α, (a.bind f).bind g = a.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => assoc f g (k d))
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => assoc f g (k d))

theorem rounds (G : ℕ → ℝ≥0∞) (n : ℕ) : ∀ m : ℕ, ∑ i ∈ Finset.range (n * m), G (i % n) = m * ∑ i ∈ Finset.range n, G i
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, rounds G n m, Nat.cast_succ, add_mul, one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i h => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 h)])

theorem mod_le (b N : ℕ) [Nonempty (Fin N)] (F : Fin (b + 1) → ℝ≥0∞) (one : ∀ v, F v ≤ 1) :
    expect (unif (Fin (b + 1))) F ≤ expect (unif (Fin N)) (fun i => F (Fin.ofNat _ i)) + (N % (b + 1) : ℕ) / (N : ℕ) := by
  have pos : (N : ℝ≥0∞) ≠ 0 := by simpa using card_ne_zero' (Fin N)
  have le : expect (unif (Fin (b + 1))) F ≤ 1 := expect_le_of_forall_le _ fun v _ => one v
  have s : ∑ i ∈ Finset.range (b + 1), F (Fin.ofNat _ i) = (b + 1 : ℕ) * expect (unif (Fin (b + 1))) F := by
    rw [expect_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp), Finset.sum_range]
    simp only [Fin.ofNat_val_eq_self]
  have t : ∑ i ∈ Finset.range ((b + 1) * (N / (b + 1))), F (Fin.ofNat _ (i % (b + 1))) ≤ ∑ i : Fin N, F (Fin.ofNat _ i) := by
    rw [← Finset.sum_range fun i => F (Fin.ofNat _ i)]
    exact (Finset.sum_congr rfl fun i _ => congrArg F (Fin.ext (Nat.mod_mod ..))).trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.mul_div_le ..)))
  rw [rounds (fun i => F (Fin.ofNat _ i)), s] at t
  rw [expect_unif (C := Fin N), Fintype.card_fin, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (.inl pos) (.inl (by simp))]
  generalize expect (unif (Fin (b + 1))) F = e at le t
  calc e * N = (N / (b + 1) : ℕ) * ((b + 1 : ℕ) * e) + e * (N % (b + 1) : ℕ) := by
        conv_lhs => rw [← Nat.div_add_mod N (b + 1), Nat.cast_add, Nat.cast_mul]
        ring
    _ ≤ _ := add_le_add t (mul_le_of_le_one_left' le)

inductive Tg (C α : Type) : Type
  | done (a : α)
  | query (x : BitString) (k : Digest → Tg C α)
  | sample (b : ℕ) (k : Fin (b + 1) → Tg C α)
  | own (x : BitString) (k : Digest → Tg C α)
  | draw (b : ℕ) (k : Fin (b + 1) → Tg C α)
  | mark (c : C) (k : Tg C α)

def Tg.forget : Tg C α → ROA α
  | .done a => .done a
  | .query x k | .own x k => .query x fun d => (k d).forget
  | .sample b k | .draw b k => .sample b fun d => (k d).forget
  | .mark _ k => k.forget

def Tg.after (k : β → Tg C α) : ROA β → Tg C α
  | .done a => k a
  | .query x n => .own x fun d => after k (n d)
  | .sample b n => .draw b fun d => after k (n d)

theorem forget_after (k : β → Tg C α) : ∀ a : ROA β, (Tg.after k a).forget = a.bind fun x => (k x).forget
  | .done _ => rfl
  | .query x n => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => forget_after k (n d))
  | .sample b n => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => forget_after k (n d))

def leaves : (l : List (SeedNode L)) → ((Fin l.length → Digest) → Pg L α) → Pg L α
  | [], k => k Fin.elim0
  | u :: l, k => .leaf u fun d => leaves l fun ds => k (Fin.cons d ds)

theorem leaves_ends {P} : ∀ (l : List (SeedNode L)) (k : _ → Pg L α) xs ns, (∀ ds, (k ds).Ends P xs ((l.map .leaf).reverse ++ ns)) → (leaves l k).Ends P xs ns
  | [], _, _, _, h => h _
  | u :: l, _, _, _, h => fun d => leaves_ends l _ _ _ fun ds => by simpa using h (Fin.cons d ds)

theorem leaves_ideal (h : Hash) : ∀ (l : List (SeedNode L)) (k : _ → Pg L α), (leaves l k).ideal.run h = (unif (Fin l.length → Digest)).bind fun ds => (k ds).ideal.run h
  | [], k => ((congrArg _ (funext fun ds => by rw [show ds = Fin.elim0 from funext fun i => i.elim0]; rfl)).trans (PMF.bind_const ..)).symm
  | u :: l, k => by
    rw [leaves, Pg.ideal, run_draw]
    simp only [leaves_ideal h l]
    rw [bind_bind_eq_prod_bind, ← unif_prod]
    exact unif_bind_equiv (Fin.consEquiv fun _ => Digest) fun ds => (k ds).ideal.run h

variable (D : Derivation C)

def follow (b : ℕ) (k : Fin (b + 1) → D.Notes → Pg D.Label α) : SeedRecipe D.Label → D.Notes → Pg D.Label α
  | .fresh, n => .sample b fun v => k v (.drew b v :: .fresh :: n)
  | .read l, n => leaves l fun ds => k (D.valueOf b ds) (notesAfterRead b (D.valueOf b ds) l n)
  | .root r, n => .root (follow b k r (.made .root :: n))
  | .inner u r, n => .inner u (follow b k r (.made (.inner u) :: n))
  | .ask x r, n => .query x fun d => follow b k (r d) (.askedForLabel x d :: n)

def Tg.comp : Tg C α → D.Notes → Pg D.Label α
  | .done a, _ => .done a
  | .query x k, n => .query x fun d => (k d).comp n
  | .sample b k, n => .sample b fun d => (k d).comp n
  | .own x k, n => .query x fun d => (k d).comp (.asked x d :: n)
  | .draw b k, n => follow D b (fun v => (k v).comp) (D.recipe n b) n
  | .mark c k, n => k.comp (.call c :: n)

theorem leaves_real (W) : ∀ (l : List (SeedNode D.Label)) (k : _ → Pg D.Label α), (leaves l k).real D W = (D.hashAll W l).bind fun ds => (k ds).real D W
  | [], _ => rfl
  | _ :: l, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => Eq.symm ((assoc ..).trans (leaves_real W l _).symm))

theorem follow_real (b) (k : _ → _ → Pg D.Label α) : ∀ r W n, (follow D b k r n).real D W = (D.follow b r W n).bind fun m => (k m.1 m.2.2).real D m.2.1
  | .fresh, _, _ => rfl
  | .read _, _, _ => Eq.symm ((assoc ..).trans (leaves_real ..).symm)
  | .root r, _, _ => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun _ => follow_real b k r _ _)
  | .inner _ r, _, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => follow_real b k r _ _)
  | .ask _ r, _, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun d => follow_real b k (r d) _ _)

theorem after_real (k : β → Tg C α) : ∀ (a : ROA β) W n, ((Tg.after k a).comp D n).real D W = (D.derive a W n).bind fun m => ((k m.1).comp D m.2.2).real D m.2.1
  | .done _, _, _ => rfl
  | .query _ r, _, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun d => after_real k (r d) _ _)
  | .sample _ r, _, _ => (follow_real ..).trans (Eq.symm ((assoc ..).trans (congrArg _ (funext fun m => (after_real k (r m.1) _ _).symm))))

theorem within (h : Hash) {x : α} : ∀ (t : Tg C α) W n, x ∈ (((t.comp D n).real D W).run h).support → x ∈ (t.forget.run h).support
  | .done _, _, _, m => m
  | .query _ k, _, _, m | .own _ k, _, _, m => within h (k _) _ _ m
  | .mark _ k, _, _, m => within h k _ _ m
  | .sample _ k, _, _, m => (PMF.mem_support_bind_iff ..).2 (((PMF.mem_support_bind_iff ..).1 m).imp fun d i => ⟨i.1, within h (k d) _ _ i.2⟩)
  | .draw _ k, _, _, m => by
    rw [Tg.comp, follow_real, run_bind] at m
    obtain ⟨z, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨z.1, PMF.mem_support_uniformOfFintype _, within h (k z.1) _ _ m⟩

/-- A property of the notes and the count of questions at every end. -/
def Tg.Last (P : D.Notes → ℕ → Prop) : Tg C α → D.Notes → ℕ → Prop
  | .done _, n, c => P n c
  | .query _ k, n, c => ∀ d, (k d).Last P n (c + 1)
  | .sample _ k, n, c => ∀ d, (k d).Last P n c
  | .own x k, n, c => ∀ d, (k d).Last P (.asked x d :: n) (c + 1)
  | .draw b k, n, c => ∀ v after, RecipeLeaves b after (D.recipe n b) n → (k v).Last P after c
  | .mark x k, n, c => k.Last P (.call x :: n) c

theorem read_facts (b v l) (n : List (SeedNote C L)) : let m := notesAfterRead b v l n
    m.filterMap (·.step) = (l.map .leaf).reverse ++ n.filterMap (·.step) ∧ m.filterMap (·.called) = n.filterMap (·.called) ∧ m.countP (·.isForLabel) = n.countP (·.isForLabel) ∧
      m.countP (·.isDraw) = n.countP (·.isDraw) ∧ (m.map (·.bias)).sum = (SeedNote.read b l.length : SeedNote C L).bias + (n.map (·.bias)).sum := by
  simp [notesAfterRead, List.filterMap_cons, SeedNote.step, SeedNote.called, SeedNote.isForLabel, SeedNote.isDraw, SeedNote.bias, Function.comp_def, List.filterMap_map, List.countP_map]

theorem follow_ends {G} {b c} {k : _ → _ → Pg D.Label α} : ∀ r n xs, (∀ v after xs, RecipeLeaves b after r n → xs.length = c + after.countP (·.isForLabel) → (k v after).Ends G xs (after.filterMap (·.step))) →
    xs.length = c + n.countP (·.isForLabel) → (follow D b k r n).Ends G xs (n.filterMap (·.step))
  | .fresh, _, _, h, e => fun v => h v _ _ ⟨v, v.is_le, rfl⟩ e
  | .read l, n, _, h, e => leaves_ends l _ _ _ fun _ => (read_facts b _ l n).1 ▸ h _ _ _ ⟨_, Fin.is_le _, rfl⟩ ((read_facts b _ l n).2.2.1 ▸ e)
  | .root r, _, _, h, e => follow_ends r _ _ h e
  | .inner _ r, _, _, h, e => follow_ends r _ _ h e
  | .ask _ r, _, _, h, e => fun d => follow_ends (r d) _ _ (fun v a xs l => h v a xs ⟨d, l⟩) (by rw [List.countP_cons_of_pos rfl]; exact congrArg (· + 1) e)

theorem comp_ends {G} : ∀ (t : Tg C α) n c xs, t.Last D (fun n c => ∀ xs : List BitString, xs.length = c + n.countP (·.isForLabel) → G xs (n.filterMap (·.step))) n c →
    xs.length = c + n.countP (·.isForLabel) → (t.comp D n).Ends G xs (n.filterMap (·.step))
  | .done _, _, _, _, h, e => h _ e
  | .query _ k, _, _, _, h, e => fun d => comp_ends (k d) _ _ _ (h d) ((congrArg (· + 1) e).trans (Nat.add_right_comm ..))
  | .own _ k, _, _, _, h, e => fun d => comp_ends (k d) _ _ _ (h d) ((congrArg (· + 1) e).trans (Nat.add_right_comm ..))
  | .sample _ k, _, _, _, h, e => fun d => comp_ends (k d) _ _ _ (h d) e
  | .mark _ k, _, _, _, h, e => comp_ends k _ _ _ h e
  | .draw _ k, _, _, _, h, e => follow_ends D _ _ _ (fun v a xs l e => comp_ends (k v) a _ xs (h v a l) e) e

theorem mean_le (p : PMF β) {F G : β → ℝ≥0∞} {x y : ℝ≥0∞} (h : ∀ v, F v + x ≤ G v + y) : expect p F + x ≤ expect p G + y := by
  rw [← expect_const p x, ← expect_const p y, ← expect_add, ← expect_add]
  exact expect_mono _ h

theorem follow_bias (h : Hash) (E : Set α) {b y} {F : Fin (b + 1) → ℝ≥0∞} (one : ∀ v, F v ≤ 1) {k : _ → _ → Pg D.Label α} : ∀ r n,
    (∀ v after, RecipeLeaves b after r n → F v + (after.map (·.bias)).sum ≤ pr ((k v after).ideal.run h) E + y) →
    expect (unif _) F + (n.map (·.bias)).sum ≤ pr ((follow D b k r n).ideal.run h) E + y
  | .fresh, n, u => (mean_le _ fun v => by simpa [SeedNote.bias] using u v _ ⟨v, v.is_le, rfl⟩).trans_eq (congrArg (· + y) (pr_bind ..).symm)
  | .root r, n, u => by simpa [SeedNote.bias] using! follow_bias h E one r _ u
  | .inner _ r, n, u => by simpa [SeedNote.bias] using! follow_bias h E one r _ u
  | .ask x r, n, u => by simpa [SeedNote.bias] using! follow_bias h E one (r (h x)) _ fun v a l => u v a ⟨_, l⟩
  | .read l, n, u => by
    have : Nonempty (Fin ((2 ^ 256) ^ l.length)) := ⟨D.number _ default⟩
    rw [follow, leaves_ideal, pr_bind]
    refine (add_le_add (mod_le b ((2 ^ 256) ^ l.length) F one) le_rfl).trans ?_
    rw [← map_unif_equiv (D.number l.length), expect_map, add_assoc]
    exact mean_le _ fun ds => (congrArg _ (read_facts b _ l n).2.2.2.2.symm).trans_le (u _ _ ⟨_, Fin.is_le _, rfl⟩)

theorem comp_bias (h : Hash) (E : Set α) {y} : ∀ (t : Tg C α) n c, t.Last D (fun n _ => (n.map (·.bias)).sum ≤ y) n c → pr (t.forget.run h) E + (n.map (·.bias)).sum ≤ pr ((t.comp D n).ideal.run h) E + y
  | .done _, _, _, u => add_le_add le_rfl u
  | .query x k, _, _, u => comp_bias h E (k (h x)) _ _ (u _)
  | .own x k, _, _, u => by simpa [SeedNote.bias] using! comp_bias h E (k (h x)) _ _ (u _)
  | .mark _ k, _, _, u => by simpa [SeedNote.bias] using! comp_bias h E k _ _ u
  | .sample _ k, _, _, u => (congrArg (· + _) (pr_bind ..)).trans_le ((mean_le _ fun v => comp_bias h E (k v) _ _ (u v)).trans_eq (congrArg (· + y) (pr_bind ..).symm))
  | .draw _ k, _, _, u => (congrArg (· + _) (pr_bind ..)).trans_le (follow_bias D h E (fun _ => pr_le_one ..) _ _ fun v a l => comp_bias h E (k v) a _ (u v a l))

theorem Tg.Last.mono {D : Derivation C} {P Q : D.Notes → ℕ → Prop} (h : ∀ n c, P n c → Q n c) : ∀ {t : Tg C α} {n c}, t.Last D P n c → t.Last D Q n c
  | .done _, _, _, u => h _ _ u
  | .query .., _, _, u | .own .., _, _, u | .sample .., _, _, u => fun d => mono h (u d)
  | .mark _ k, _, _, u => mono h (t := k) u
  | .draw .., _, _, u => fun v a l => mono h (u v a l)

/-- **Derived draws against fresh ones.** -/
theorem near {ε y : ℝ≥0∞} (t : Tg C α) (u : t.Last D (fun n c => (∀ xs : List BitString, xs.length = c + n.countP (·.isForLabel) → pr (law D (n.filterMap (·.step))) {z | ¬ Clean z.2 xs} ≤ ε) ∧ (n.map (·.bias)).sum ≤ y) [] 0) :
    statisticalDistance (Prob ((t.comp D []).real D [])) (Prob t.forget) ≤ ε + y := by
  rw [funext (prob_eq_lrun _), funext (prob_eq_lrun t.forget)]
  refine distance_le fun E => le_trans ?_ ((add_le_add (ideal_le D _ (comp_ends D t [] 0 [] (u.mono fun _ _ h => h.1) rfl) E) le_rfl).trans_eq (add_assoc ..))
  rw [← prob_eq_lrun, ← prob_eq_lrun]
  refine (MeasureTheory.lintegral_mono fun h => (add_zero _).symm.trans_le (comp_bias D h E t [] 0 (u.mono fun _ _ h => h.2))).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  rfl

end VerifiableInference.Derived
