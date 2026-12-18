-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Costs
import Proofs.Keys.Derive
import Proofs.Keys.Near

/-! Any service keeps its completeness under a key schedule. If it makes few queries, it keeps its
zero knowledge too, at a price. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
open VerifiableInference (SeedStep SeedNode SeedNote SeedRecipe Derivation RecipeLeaves notesAfterRead)
open VerifiableInference.Derived (Tg Pg kept kept_cons read_facts)
namespace Proofs.Keys
variable {I : Interface} {Mode α β γ A B : Type}

/-- The service makes at most `a` queries at its start, `b` in a turn and none in a bit check. -/
structure Asks (Z : Service I) (a b : ℕ) : Prop where
  start : Z.start.QueryBound a
  batch : ∀ s m r, (Z.batch s m r).QueryBound b
  bitCheck : ∀ s i a, (Z.ask s i a).QueryBound 0

/-- The same, counting an input only once in each step. This is what the price depends on. -/
structure AsksAt (Z : Service I) (a b : ℕ) : Prop where
  start : Paths Z.start fun l _ => l.toFinset.card ≤ a
  batch : ∀ s m r, Paths (Z.batch s m r) fun l _ => l.toFinset.card ≤ b
  bitCheck : ∀ s i a, (Z.ask s i a).QueryBound 0

theorem Asks.at {Z : Service I} {a b} (h : Asks Z a b) : AsksAt Z a b :=
  ⟨(Few.of_bound h.1).1.mono fun _ _ k => k.2.1, fun s m r => (Few.of_bound (h.2 s m r)).1.mono fun _ _ k => k.2.1, h.3⟩

theorem bound_sample {N} {k : Fin (N + 1) → RandomizedAlgorithm α} {n} :
    (RandomizedAlgorithm.sample N k).QueryBound n ↔ ∀ d, (k d).QueryBound n := by cases n <;> rfl

section Counting
variable (K : KeySchedule Mode) (R Q : ℕ)

/-- The notes after `a` numbers: labels are used once, and the bias has room for all later numbers. -/
def Good (a : ℕ) (n : Notes) : Prop := (plan K).Tidy (stepsOf n) ∧ n.countP (·.isForLabel) = 0 ∧
  (n.map (·.bias)).sum + 1 / ((a + 1) * 2 ^ 256 : ℕ) ≤ 1 / 2 ^ 256

/-- `Tg.Last`, with the inputs asked in place of their count. -/
def Ends (P : Notes → List BitString → Prop) : Tg Mark α → Notes → List BitString → Prop
  | .done _, n, xs => P n xs
  | .query x k, n, xs => ∀ d, Ends P (k d) n (x :: xs)
  | .sample _ k, n, xs => ∀ d, Ends P (k d) n xs
  | .own .., _, _ => False
  | .draw b k, n, xs => ∀ v after, RecipeLeaves b after (recipe K n) n → Ends P (k v) after xs
  | .mark x k, n, xs => Ends P k (.call x :: n) xs

def Last (n : Notes) (xs : List BitString) : Prop := (∃ a, Good K a n) ∧ kept (stepsOf n) ≤ R ∧ xs.toFinset.card ≤ Q

/-- After `a` numbers and at least `p` keys, the tree adds at most `k` keys and asks at most `q` inputs. -/
def Ok (t : Tg Mark α) (a p k q : ℕ) : Prop := ∀ (n : Notes) (xs : List BitString), Good K a n → p ≤ kept (stepsOf n) →
  kept (stepsOf n) + k ≤ R → xs.toFinset.card + q ≤ Q → Ends K (Last K R Q) t n xs

/-- The schedule adds at most `first` keys at the start and `later` in a turn. -/
def Adds (first later : ℕ) : Prop := ∀ h a b,
  min (if h.turns.isEmpty then 1023 else 15) (K.newKeys h a b).length + 1 ≤ if h.turns.isEmpty then first else later

variable {K R Q}

theorem Ends.last {P} {t : Tg Mark α} {n xs} (h : Ends K P t n xs) (c) : t.Last (derivation K) (fun n _ => ∃ xs, P n xs) n c := by
  induction t generalizing n xs c with
  | done => exact ⟨xs, h⟩
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d) _
  | own => exact h.elim
  | draw _ _ ih => exact fun v a l => ih v (h v a l) _
  | mark _ _ ih => exact ih h _

theorem Ends.comp {P G} (imp : ∀ n xs, P n xs → G xs (stepsOf n)) {t : Tg Mark α} {n xs} (h : Ends K P t n xs) :
    (t.comp (derivation K) n).Ends G xs (stepsOf n) := by
  induction t generalizing n xs with
  | done => exact imp _ _ h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
  | own => exact h.elim
  | mark _ _ ih => exact ih (n := .call _ :: n) h
  | draw b k ih =>
    change (VerifiableInference.Derived.follow (derivation K) b _ (recipe K n) n).Ends G xs _
    replace h v a (l : RecipeLeaves b a (recipe K n) n) := ih v (h v a l)
    have shape : recipe K n = .root (.read []) ∨ (∃ u, recipe K n = .inner u (.read [])) ∨ (∃ l, recipe K n = .read l) ∨ recipe K n = .fresh := by
      unfold recipe; split <;> simp
    obtain e | ⟨u, e⟩ | ⟨l, e⟩ | e := shape <;> rw [e] at h ⊢
    · exact h _ _ ⟨_, Fin.is_le _, rfl⟩
    · exact h _ _ ⟨_, Fin.is_le _, rfl⟩
    · exact VerifiableInference.Derived.leaves_ends l _ _ _ fun _ => (congrArg _ (read_facts b _ l n).1).mp (h _ _ ⟨_, Fin.is_le _, rfl⟩)
    · exact fun v => h v _ ⟨v, v.is_le, rfl⟩

theorem Ok.mono {t : Tg Mark α} {a p k q p' k' q'} (h : Ok K R Q t a p k q) (x : p ≤ p') (y : k ≤ k') (z : q ≤ q') : Ok K R Q t a p' k' q' :=
  fun n c g _ _ _ => h n c g (by omega) (by omega) (by omega)

theorem ok_done (x : α) (a p k q) : Ok K R Q (.done x) a p k q := fun _ _ g _ _ _ => ⟨⟨a, g⟩, by omega, by omega⟩

theorem card_cons (x : BitString) (xs : List BitString) : (x :: xs).toFinset.card ≤ xs.toFinset.card + 1 := by
  rw [List.toFinset_cons]; exact Finset.card_insert_le ..

theorem bias_extra (B N k e : ℕ) (pos : 0 < B) :
    ((B ^ (k + e) % N : ℕ) : ℝ≥0∞) / (B ^ (k + e) : ℕ) ≤ (B ^ k % N : ℕ) / (B ^ k : ℕ) := by
  rw [← ENNReal.mul_div_mul_right (B ^ k % N : ℕ) _ (c := (B ^ e : ℕ)) (by positivity) (ENNReal.natCast_ne_top _), ← Nat.cast_mul, ← Nat.cast_mul, pow_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 ((Nat.mod_mul_mod ..).ge.trans (Nat.mod_le ..))) _

theorem ok_plain {t : β → Tg Mark α} {a p k q} (e : ∀ x, Ok K R Q (t x) a p k q) (u : RandomizedAlgorithm β) (few : u.QueryBound 0) :
    Ok K R Q (tagPlain t u) a p k q := by
  induction u with
  | done x => exact e x
  | query => exact few.elim
  | sample N _ ih => exact fun n c g x y z d => ih d (few d) n c g x y z

theorem ok_run {t : β → KeyHistory Mode → Tg Mark α} {k q} (e : ∀ x h, Ok K R Q (t x h) h.numbers.length 1 k q) (u : RandomizedAlgorithm β) :
    ∀ m h, Paths u (fun l _ => l.toFinset.card ≤ m) → Ok K R Q (tagRun K t u h) h.numbers.length 1 k (q + m) := by
  intro m h few n c g x y z
  replace few : Paths u fun l _ => (c.toFinset ∪ l.toFinset).card + q ≤ Q :=
    few.mono fun l _ _ => by have := Finset.card_union_le c.toFinset l.toFinset; omega
  clear z
  induction u generalizing h n c with
  | done r => exact e r h n c g x y (by simpa only [Paths, List.toFinset_nil, Finset.union_empty] using few)
  | query _ _ ih => exact fun d => ih d { h with trace := _ } n _ g x y ((few d).mono fun l _ k => by simpa using k)
  | sample N _ ih =>
    rintro v _ ⟨w, -, rfl⟩
    obtain ⟨tidy, len⟩ := KL.KeyPlan.Tidy.blocks (blockKeys K h N) g.1 x
    obtain ⟨s, -, l, -, b⟩ := read_facts N w ((plan K).blocks (blockKeys K h N) (stepsOf n)) (.call (.inr (blockKeys K h N)) :: n)
    have same : kept (stepsOf (notesAfterRead N w ((plan K).blocks (blockKeys K h N) (stepsOf n)) (.call (.inr (blockKeys K h N)) :: n))) = kept (stepsOf n) := by
      rw [stepsOf, s, kept, (VerifiableInference.Derived.leaf_counts ..).1, (VerifiableInference.Derived.leaf_counts ..).2.1]; rfl
    refine ih v _ _ c ⟨(congrArg _ s).mpr tidy, l.trans g.2.1, le_trans ?_ g.2.2⟩ (x.trans same.ge) ((congrArg (· + k) same).trans_le y) (few v)
    rw [b, len, blockKeys, List.length_map, List.length_range, List.map_cons, List.sum_cons, add_right_comm, add_comm]
    refine add_le_add (zero_add _).le (le_trans (add_le_add ?_ le_rfl) (VerifiableInference.Derived.tail_le _ (by simp)))
    exact (bias_extra (2 ^ 256) _ _ _ (Nat.two_pow_pos _)).trans (VerifiableInference.Derived.spare (2 ^ 256) N _ (Nat.one_lt_two_pow (by decide)))

theorem ok_grow {t : Tg Mark α} {a k q} (e : Ok K R Q t a 1 k q) (l) : Ok K R Q (tagGrow t (none :: l)) a 0 (k + l.length + 1) q := by
  have none (w x y) (n : Notes) : ((notesAfterRead 0 w [] (.made x :: .call y :: n)).map (·.bias)).sum = (n.map (·.bias)).sum := by
    simp [notesAfterRead, SeedNote.bias]
  have root {l k} (ih : Ok K R Q (tagGrow t l) a 1 k q) : Ok K R Q (tagGrow t (.none :: l)) a 0 (k + 1) q := by
    rintro n c g - y z v _ ⟨w, -, rfl⟩
    have : kept (.root :: stepsOf n) = kept (stepsOf n) + 1 := kept_cons ..
    exact ih _ c ⟨⟨⟨nofun, g.1.1⟩, g.1.2⟩, g.2.1, by rw [none]; exact g.2.2⟩ (le_of_le_of_eq (by omega) this.symm)
      ((congrArg (· + k) this).trans_le (by omega)) z
  have grow (l) : Ok K R Q (tagGrow t l) a 1 (k + l.length) q := by
    induction l with
    | nil => exact e
    | cons new l ih =>
      obtain _ | ⟨i, f⟩ := new
      · exact (root ih).mono (Nat.zero_le _) le_rfl le_rfl
      rintro n c g x y z v _ ⟨w, -, rfl⟩
      have this (u) : kept (.inner u :: stepsOf n) = kept (stepsOf n) + 1 := kept_cons ..
      rw [List.length_cons] at y
      exact ih _ c ⟨g.1.child x (s := .inner _) rfl, g.2.1, by rw [none]; exact g.2.2⟩ (le_of_le_of_eq (by omega) (this _).symm)
        ((congrArg (· + _) (this _)).trans_le (by omega)) z
  exact root (grow l)

theorem ok_keys {t : KeyHistory Mode → Tg Mark α} {k q first later} (adds : Adds K first later) (e : ∀ h, Ok K R Q (t h) h.numbers.length 1 k q) (h) :
    Ok K R Q (tagKeys K h t) h.numbers.length 0 (k + if h.turns.isEmpty then first else later) (q + 2) := by
  intro n c g x y z u v
  refine ok_grow (e _) _ n _ g x (le_trans ?_ y) ?_
  · have := adds h u v; rw [List.length_take]; omega
  · have := card_cons (K.hashed h none) c; have := card_cons (K.hashed h (some u)) (K.hashed h none :: c); omega

end Counting

variable (Z : Service I) (K : KeySchedule I.Mode) (sch : ServiceView I → Option (Batch I.Mode))

def tagSteps : Adversary I → ℕ → ServiceView I → Z.State → KeyHistory I.Mode → Tg Mark (ServiceView I)
  | .stop, _, v, _, _ => .done v
  | .query x k, n, v, s, h => .query x fun d => tagSteps (k d) n { v with trace := v.trace ++ [(x, d)] } s h
  | .sample b k, n, v, s, h => .sample b fun d => tagSteps (k d) n { v with randomSamples := v.randomSamples ++ [d.val] } s h
  | .nextBatch _, 0, v, _, _ => .done v
  | .nextBatch k, n + 1, v, s, h => (sch v).elim (.done v) fun b =>
    tagKeys K { h with turns := h.turns ++ [(b.mode, b.members.map (·.1))] } <|
      tagRun K (fun r h => tagSteps (k (shown b r.1 r.2.1)) n { v with batches := v.batches ++ [shown b r.1 r.2.1] } r.2.2 h)
        (Z.batch s b.mode (b.members.map (·.1)))
  | .ask i a k, n, v, s, h => tagPlain (fun r => tagSteps (k r.1) n { v with asks := v.asks ++ [(i, a, r.1)] } r.2
      { h with asks := h.asks ++ [(h.turns.length, i)] }) (Z.ask s i a)

def tagGame (adv : Commitment → I.Published → Adversary I) (n : ℕ) : Tg Mark (ServiceView I) :=
  tagKeys K {} (tagRun K (fun r => tagSteps Z K sch (adv r.1 r.2.1) n { commitment := r.1, published := r.2.1 } r.2.2) Z.start)

theorem forget_steps (hash) (adv : Adversary I) : ∀ n v s h,
    (tagSteps Z K sch adv n v s h).forget.run hash = (worldAt Z hash).steps sch adv n v s := by
  induction adv with
  | stop => intros; rw [tagSteps, steps_stop]; rfl
  | query x k ih => intros; rw [tagSteps, steps_query, PMF.pure_bind]; exact ih ..
  | sample b k ih => intros; rw [tagSteps, steps_sample]; exact congrArg (PMF.bind _) (funext fun d => ih d ..)
  | ask i what k ih => intros; rw [tagSteps, steps_bitCheck, forget_plain]; exact congrArg (PMF.bind _) (funext fun d => ih ..)
  | nextBatch k ih =>
    rintro (_ | n) v s h
    · rw [tagSteps, steps_zero]; rfl
    rw [tagSteps, steps_batch]
    cases sch v with
    | none => rfl
    | some b => rw [Option.elim_some, Option.elim_some, PMF.bind_map]; apply forget_keys; apply forget_run; exact fun _ _ => ih _ _ _ _ _

theorem forget_game (hash adv n) : (tagGame Z K sch adv n).forget.run hash = (Z.world.experiment sch adv n).run hash := by
  rw [tagGame, run_experiment, experiment_eq]
  apply forget_keys; apply forget_run; exact fun _ _ => forget_steps _ _ _ _ _ _ _ _ _

theorem keyed_start (hash) : (worldAt (Z.withKeys K) hash).start =
    (((K.addKeys *> K.run Z.start).run {}).run hash).map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2) := RandomizedAlgorithm.run_map ..

theorem keyed_batch (hash s t b) : (worldAt (Z.withKeys K) hash).batch (s, t) b =
    (((K.addKeys *> K.run (Z.batch s b.mode (b.members.map (·.1)))).run
      { t with turns := t.turns ++ [(b.mode, b.members.map (·.1))] }).run hash).map fun r => (shown b r.1.1 r.1.2.1, r.1.2.2, r.2) :=
  (congrArg (PMF.map _) (RandomizedAlgorithm.run_map hash ((K.addKeys *> K.run (Z.batch s _ _)).run _)
    fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2))).trans (PMF.map_comp ..)

theorem keyed_bitCheck (hash s t i a) : (worldAt (Z.withKeys K) hash).ask (s, t) i a =
    ((Z.ask s i a).run hash).map fun r => (r.1, r.2, { t with asks := t.asks ++ [(t.turns.length, i)] }) := RandomizedAlgorithm.run_map ..

theorem acts_steps {hash} (plain : ruledHash hash = hash) (adv : Adversary I) : ∀ n v s h,
    Acts K hash (tagSteps Z K sch adv n v s h) h fun t => (worldAt (Z.withKeys K) hash).steps sch adv n v (s, t) := by
  induction adv with
  | stop => intros; simp only [tagSteps, steps_stop]; exact fun _ _ _ _ _ => rfl
  | query x k ih => intro n v s h; simp only [tagSteps, steps_query, PMF.pure_bind]; exact ih _ n _ s h
  | sample b k ih =>
    intro n v s h; simp only [tagSteps, steps_sample]
    exact fun t W m x y => congrArg (PMF.bind _) (funext fun d => ih d _ _ _ _ t W m x y)
  | ask i what k ih =>
    intro n v s h; rw [tagSteps]
    rintro t W m rfl y
    beta_reduce
    rw [steps_bitCheck, keyed_bitCheck, PMF.bind_map]
    exact acts_plain (fun r : _ × _ => ih r.1 n { v with asks := v.asks ++ [(i, what, r.1)] } r.2 _) _ { t with asks := _ } W m rfl ⟨y.1, y.2, y.3⟩
  | nextBatch k ih =>
    rintro (_ | n) v s h
    · simp only [tagSteps, steps_zero]; exact fun _ _ _ _ _ => rfl
    refine Acts.congr ?_ fun t _ => (steps_batch ..).symm
    rw [tagSteps]
    cases sch v with
    | none => exact fun _ _ _ _ _ => rfl
    | some b =>
      rintro t W m rfl y
      beta_reduce
      rw [Option.elim_some, Option.elim_some, keyed_batch, PMF.bind_map]
      refine acts_turn plain ?_ _ _ { t with turns := _ } W m rfl ⟨y.1, y.2, y.3⟩
      exact fun _ _ => ih _ _ _ _ _

theorem real_game {hash} (plain : ruledHash hash = hash) (adv n) :
    (((tagGame Z K sch adv n).comp (derivation K) []).real (derivation K) []).run hash = ((Z.withKeys K).world.experiment sch adv n).run hash := by
  rw [run_experiment, experiment_eq, keyed_start, PMF.bind_map]
  refine acts_turn plain ?_ _ _ {} [] [] rfl ⟨rfl, rfl, rfl⟩
  exact fun _ _ => acts_steps Z K sch plain _ _ _ _ _

variable {Z} in
theorem ok_steps {R Q a b} {first later} (few : AsksAt Z a b) (adds : Adds K first later) (adv : Adversary I) : ∀ n v s h q p seen, adv.Bounded q p seen →
    Ok K R Q (tagSteps Z K sch adv n v s h) h.numbers.length 1 (later * n) (q + n * (b + 2)) := by
  induction adv with
  | stop => intros; rw [tagSteps]; exact ok_done _ _ _ _ _
  | query x k ih =>
    intro n v s h q p seen bound; rw [tagSteps]
    exact fun m c g w y z d => ih d _ _ _ _ _ _ _ (bound.2 d) m _ g w y (by have := bound.1; have := card_cons x c; omega)
  | sample _ k ih =>
    intro n v s h q p seen bound; rw [tagSteps]
    exact fun m c g x y z d => ih d _ _ _ _ _ _ _ (bound d) m _ g x y z
  | ask i what k ih =>
    intro n v s h q p seen bound; rw [tagSteps]
    exact ok_plain (fun _ => ih _ _ _ _ _ _ _ _ (bound.2.2 _)) _ (few.bitCheck ..)
  | nextBatch k ih =>
    rintro (_ | n) v s h q p seen bound <;> rw [tagSteps]
    · exact ok_done _ _ _ _ _
    cases sch v with
    | none => exact ok_done _ _ _ _ _
    | some x =>
      refine (ok_keys (k := later * n) (q := q + n * (b + 2) + b) adds (fun h => ?_)
        { h with turns := h.turns ++ [(x.mode, x.members.map (·.1))] }).mono (Nat.zero_le _) ?_ ?_
      · refine ok_run ?_ _ _ h (few.batch ..)
        exact fun _ _ => ih _ _ _ _ _ _ _ _ (bound _)
      · rw [if_neg (by simp)]; rfl
      · rw [Nat.succ_mul]; omega

/-- The price of `r` keys, if `q` different inputs are asked. -/
def priceOf (q r : ℕ) : ℝ≥0∞ := ((q + r) * r + 65 : ℕ) / 2 ^ 256

/-- The price of any schedule, for `q` queries in all and `n` turns. -/
def price (q n : ℕ) : ℝ≥0∞ := ((q + 32 * (n + 64)) * (32 * (n + 64)) + 65 : ℕ) / 2 ^ 256

theorem priceOf_le {q r : ℕ} (c d : ℕ) (e : d + c = 256) (h : (q + r) * r + 65 ≤ 2 ^ d) : priceOf q r ≤ 1 / 2 ^ c := by
  rw [priceOf, ← e, pow_add _ _ c, ← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ d) (by simp) (by simp), mul_one]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem price_le {q n : ℕ} (c d : ℕ) (e : d + c = 256) (h : (q + 32 * (n + 64)) * (32 * (n + 64)) + 65 ≤ 2 ^ d) : price q n ≤ 1 / 2 ^ c :=
  priceOf_le c d e h

variable {Z} {limits : Limits I.Mode}

theorem keyed_near {a b first later R} (few : AsksAt Z a b) (adds : Adds K first later) (keys : later * limits.batches + first ≤ R) (run : Run I limits) :
    statisticalDistance (Prob ((Z.withKeys K).world.experiment run.scheduler run.adversary run.batchCount))
      (Prob (Z.world.experiment run.scheduler run.adversary run.batchCount)) ≤
      priceOf (limits.queries + limits.batches * (b + 2) + a + 2) R := by
  generalize hQ : limits.queries + limits.batches * (b + 2) + a + 2 = Q
  set t := tagGame Z K run.scheduler run.adversary run.batchCount with ht
  have ok : Ok K R Q t 0 0 _ _ :=
    ok_keys adds (fun h => ok_run (fun _ _ => ok_steps K _ few adds _ _ _ _ _ _ _ _ (run.bounded ..)) _ _ h few.start) {}
  have := Nat.mul_le_mul_right (b + 2) run.few
  have last := ok [] [] ⟨⟨trivial, nofun, .nil⟩, rfl, VerifiableInference.Derived.Room.start⟩ le_rfl
    (by have := Nat.mul_le_mul_left later run.few; change 0 + (_ + first) ≤ _; omega) (by change 0 + _ ≤ _; omega)
  have near := near_of_ends (derivation K) (ε := ((Q + R) * R : ℕ) / 2 ^ 256) (y := 1 / 2 ^ 256) t
    (last.comp fun n xs ⟨⟨_, g⟩, r, q⟩ => unclean_le (derivation K) rfl g.1.1 g.1.2.2 r q)
    ((last.last 0).mono fun n _ ⟨_, ⟨_, g⟩, _⟩ => le_self_add.trans g.2.2)
  have e : VerifiableInference.Prob t.forget = Prob (Z.world.experiment run.scheduler run.adversary run.batchCount) := by
    funext E; simp only [VerifiableInference.Prob, ht, forget_game]; rfl
  rw [e] at near
  have rare : statisticalDistance (Prob ((Z.withKeys K).world.experiment run.scheduler run.adversary run.batchCount))
      (VerifiableInference.Prob ((t.comp (derivation K) []).real (derivation K) [])) ≤ 1 / 2 ^ 250 := by
    have same h (plain : ruledHash h = h) := (real_game Z K run.scheduler plain run.adversary run.batchCount).trans (RandomizedAlgorithm.run_toSrc ..).symm
    simp only [distance_le, ← prob_toSrc]
    exact fun E => ⟨FlashProve.Compiler.endRule_rare.prob (fun h p => (same h p).symm) E, FlashProve.Compiler.endRule_rare.prob same E⟩
  refine (distance_trans rare near).trans_eq ?_
  have : (1 : ℝ≥0∞) / 2 ^ 250 = 2 ^ 6 / 2 ^ 256 := by
    rw [← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ 6) (by simp) (by simp), mul_one, ← pow_add]
  rw [priceOf, this, ← ENNReal.add_div, ← ENNReal.add_div]
  congr 1; push_cast; ring

theorem keyed_hides_at {a b first later R} (few : AsksAt Z a b) (adds : Adds K first later) (keys : later * limits.batches + first ≤ R)
    {S : ServiceSimulator I A B} {leak e} (z : ZeroKnowledgeBy S Z leak limits e) :
    ZeroKnowledgeBy S (Z.withKeys K) leak limits (e + priceOf (limits.queries + limits.batches * (b + 2) + a + 2) R) :=
  fun run => ⟨distance_trans (keyed_near K few adds keys run) (z run).1, (z run).2⟩

theorem keyed_hides {a b} (few : Asks Z a b) {S : ServiceSimulator I A B} {leak e} (z : ZeroKnowledgeBy S Z leak limits e) :
    ZeroKnowledgeBy S (Z.withKeys K) leak limits (e + price (limits.queries + limits.batches * (b + 2) + a + 2) limits.batches) :=
  keyed_hides_at K (first := 1024) (later := 16) (R := 32 * (limits.batches + 64)) few.at (fun _ _ _ => by split <;> omega) (by omega) z

theorem support_turn {hash} {u : RandomizedAlgorithm α} {s r} (m : r ∈ (((K.addKeys *> K.run u).run s).run hash).support) :
    r.1 ∈ (u.run hash).support := by
  simp only [seqRight_eq_bind, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨⟨_, s⟩, -, m⟩ := m
  induction u generalizing s with
  | done x => cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl
  | query x _ ih => exact ih _ _ m
  | sample N _ ih =>
    simp only [KeySchedule.run, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, -, _, -, _, -, m⟩ := m
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, ih _ _ m⟩

theorem support_steps (hash) {w} (adv : Adversary I) : ∀ n v s t, w ∈ ((worldAt (Z.withKeys K) hash).steps sch adv n v (s, t)).support →
    w ∈ ((worldAt Z hash).steps sch adv n v s).support := by
  induction adv with
  | stop => intro _ _ _ _; rw [steps_stop, steps_stop]; exact id
  | query x k ih => intro _ _ _ _; rw [steps_query, steps_query, PMF.pure_bind, PMF.pure_bind]; exact ih _ _ _ _ _
  | sample b k ih =>
    intro _ _ _ _; simp only [steps_sample, PMF.mem_support_bind_iff]
    exact fun ⟨d, x, y⟩ => ⟨d, x, ih _ _ _ _ _ y⟩
  | ask i what k ih =>
    intro _ _ _ _; rw [steps_bitCheck, steps_bitCheck, keyed_bitCheck, PMF.bind_map]; simp only [PMF.mem_support_bind_iff]
    exact fun ⟨d, x, y⟩ => ⟨d, x, ih _ _ _ _ _ y⟩
  | nextBatch k ih =>
    rintro (_ | n) v s t
    · rw [steps_zero, steps_zero]; exact id
    rw [steps_batch, steps_batch]
    cases sch v with
    | none => exact id
    | some b =>
      rw [Option.elim_some, Option.elim_some, keyed_batch, PMF.bind_map, PMF.bind_map]; simp only [PMF.mem_support_bind_iff]
      exact fun ⟨d, x, y⟩ => ⟨d.1, support_turn K x, ih _ _ _ _ _ y⟩

theorem keyed_holds {property} (holds : HoldsInEveryRun Z limits property) : HoldsInEveryRun (Z.withKeys K) limits property := by
  refine fun run hash v m => holds run hash v ?_
  rw [run_experiment, experiment_eq] at m ⊢
  rw [keyed_start, PMF.bind_map] at m
  obtain ⟨d, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact (PMF.mem_support_bind_iff ..).2 ⟨d.1, support_turn K x, support_steps K _ hash _ _ _ _ _ y⟩

end Proofs.Keys
