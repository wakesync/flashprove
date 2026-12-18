-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Running
import Proofs.Earlier.HeldProofs
import Proofs.Keys.Keyed

/-! The law for derived randomness at the page's secret keys, as in Proofs/Keys, with one format for all schedules. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
open VerifiableInference (SeedStep SeedNode SeedNote SeedRecipe Derivation RecipeLeaves notesAfterRead)
open VerifiableInference.Derived (Tg Pg kept kept_cons read_facts)
open Proofs.Keys (digestAt digestAt_ofFn digestAt_bits Mark Notes stepsOf tagPlain tagGrow run_ask Paths card_cons bias_extra)
namespace Proofs.Extra.Seeds
variable {Mode α β γ : Type}

variable (F : SeedFormat) (K : SeedSchedule Mode)

@[reducible] def plan : KL.KeyPlan Mark where
  Label := ℕ
  rootBits := 256
  input s l x := F.input (digestAt s) l x
  tells s l x s' l' x' a b e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at a b
    refine (F.determines _ _ _ _ _ _ e).imp_left fun e => List.ext_getElem (a.trans b.symm) fun i p q => ?_
    have := congrFun e ⟨i, a ▸ p⟩
    rwa [digestAt, digestAt, List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ q] at this
  number := F.value
  long := rfl
  name := .refl _
  file _ := []
  keys _ _ := []
  stream _ _ _ := 0

def recipe : Notes → SeedRecipe ℕ
  | .call (.inl none) :: _ => .root (.read [])
  | .call (.inl (some (q, f))) :: n => .inner ((plan F).child (stepsOf n) q f) (.read [])
  | .call (.inr qs) :: n => .read ((plan F).blocks qs (stepsOf n))
  | _ => .fresh

@[reducible] def derivation : Derivation Mark := { (plan F).toSeedLayout with recipe := fun n _ => recipe F n }

def blockKeys (h : ProverHistory Mode) (N : ℕ) : List ℕ :=
  (List.range (VerifiableInference.digestsFor N h.numbers.length + K.extraBlocks h N)).map (K.seedOfBlock h N)

def tagRun (k : β → ProverHistory Mode → Tg Mark α) : RandomizedAlgorithm β → ProverHistory Mode → Tg Mark α
  | .done x, h => k x h
  | .query x n, h => .query x fun d => tagRun k (n d) { h with trace := h.trace ++ [(x, d)] }
  | .sample N n, h => .mark (.inr (blockKeys K h N)) <| .draw N fun v => tagRun k (n v) { h with numbers := h.numbers ++ [(v.val, N)] }

def tagKeys (h : ProverHistory Mode) (t : ProverHistory Mode → Tg Mark α) : Tg Mark α :=
  .query (K.hashed h none) fun a => .query (K.hashed h (some a)) fun b =>
    tagGrow (t { h with trace := h.trace ++ [(K.hashed h none, a), (K.hashed h (some a), b)] })
      (none :: (K.newSeeds h a b).take (if h.steps.isEmpty then 1023 else 15))

/-! ### Without keys -/

theorem forget_run (hash) {k : β → ProverHistory Mode → Tg Mark α} {f : β → PMF α} (e : ∀ x h, (k x h).forget.run hash = f x)
    (a : RandomizedAlgorithm β) : ∀ h, (tagRun K k a h).forget.run hash = (a.run hash).bind f := by
  induction a with
  | done x => exact fun h => (e x h).trans (PMF.pure_bind ..).symm
  | query x n ih => exact fun h => ih _ _
  | sample N n ih => exact fun h => Eq.trans (congrArg (PMF.bind _) (funext fun d => ih d _)) (PMF.bind_bind ..).symm

theorem forget_keys (hash h) {t : ProverHistory Mode → Tg Mark α} {p} (e : ∀ h, (t h).forget.run hash = p) :
    (tagKeys K h t).forget.run hash = p := by
  have all (h l) : (tagGrow (t h) l).forget.run hash = p := by
    induction l with
    | nil => exact e h
    | cons _ _ ih => exact Eq.trans (PMF.bind_const ..) ih
  exact all _ (none :: _)

/-! ### With keys -/

theorem value_blocks (N) {n m} (ds : Fin n → Digest) (e : n = m) :
    (derivation F).valueOf N ds = Fin.ofNat (N + 1) (F.value m ((List.ofFn ds).getD · default)) := by
  subst e
  rw [show (fun i : Fin n => (List.ofFn ds).getD i default) = ds by simp]; rfl

theorem blocks_length (qs : List ℕ) : ∀ ns, ((plan F).blocks qs ns).length = qs.length := by
  induction qs with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => congrArg (· + 1) (ih _)

/-- The page's keys and counters, against the implementation's kept strings and steps. -/
structure Tracks (s : SeedState Mode) (W : List BitString) (ns : List (SeedStep ℕ)) : Prop where
  keys : s.seeds = W.map digestAt
  length : W.length = kept ns
  counters : s.counters = (plan F).children ns

def bump (s : SeedState Mode) (q : ℕ) : SeedState Mode :=
  let i := min q (s.seeds.length - 1)
  { s with counters := Function.update s.counters i (s.counters i + 1) }

variable {F K} {hash : Hash}

theorem Tracks.counts {s : SeedState Mode} {W ns} (t : Tracks F s W ns) {q f} {x : SeedStep ℕ} (is : x.node = some ((plan F).child ns q f)) :
    (bump s q).counters = (plan F).children (x :: ns) := by
  funext r
  simp only [bump, t.keys, t.counters, List.length_map, t.length, KL.KeyPlan.children, List.filterMap_cons_some is,
    List.countP_cons, KL.KeyPlan.child, Function.update_apply, decide_eq_true_eq, eq_comm (a := r)]
  split
  · next e => rw [e]
  · rfl

variable (F hash) in
/-- The tagged tree `t`, at history `h`, acts as `f` does on the page's state. -/
def Acts (t : Tg Mark α) (h : ProverHistory Mode) (f : SeedState Mode → PMF α) : Prop :=
  ∀ s W (n : Notes), s.toProverHistory = h → Tracks F s W (stepsOf n) →
    ((t.comp (derivation F) n).real (derivation F) W).run hash = f s

theorem Acts.congr {t : Tg Mark α} {h : ProverHistory Mode} {f g} (a : Acts F hash t h f) (e : ∀ s, s.toProverHistory = h → f s = g s) : Acts F hash t h g :=
  fun s W n x y => (a s W n x y).trans (e s x)

section Plain
variable (plain : ruledHash hash = hash)
include plain

theorem run_next {s : SeedState Mode} {W ns} (t : Tracks F s W ns) (q) (f : List BitString → BitString) : ((F.next q (f W)).run s).run hash =
    PMF.pure (hash ((derivation F).inputAt W ((plan F).child ns q f)), bump s q) := by
  have e : (derivation F).inputAt W ((plan F).child ns q f) =
      F.input (s.seeds.getD (min q (s.seeds.length - 1)) default) (s.counters (min q (s.seeds.length - 1))) (f W) := by
    rw [t.keys, t.counters, List.length_map, t.length, show (default : Digest) = digestAt [] from rfl, List.getD_map]; rfl
  rw [e]
  refine (RandomizedAlgorithm.run_bind hash (withWorkFallback (.query _ .done)) fun d => pure (d, bump s q)).trans ?_
  rw [run_ask plain, PMF.pure_bind]; rfl

theorem run_blocks (W) (qs : List ℕ) : ∀ (s : SeedState Mode) ns, Tracks F s W ns → ∃ s' ds,
    ((derivation F).hashAll W ((plan F).blocks qs ns)).run hash = PMF.pure ds ∧
    ((qs.mapM (F.next · [])).run s).run hash = PMF.pure (List.ofFn ds, s') ∧ s'.toProverHistory = s.toProverHistory ∧
    Tracks F s' W ((((plan F).blocks qs ns).map .leaf).reverse ++ ns) := by
  induction qs with
  | nil => exact fun s ns t => ⟨s, Fin.elim0, rfl, rfl, rfl, t⟩
  | cons q qs ih =>
    intro s ns t
    obtain ⟨s', ds, a, b, c, d⟩ := ih (bump s q) (.leaf ((plan F).child ns q fun _ => []) :: ns)
      ⟨t.keys, t.length, t.counts rfl⟩
    refine ⟨s', Fin.cons (hash ((derivation F).inputAt W ((plan F).child ns q fun _ => []))) ds, ?_, ?_, c, ?_⟩
    · exact (Src.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..))
    · simp only [List.mapM_cons, StateT.run_bind, RandomizedAlgorithm.run_bind, run_next plain t q fun _ => [], PMF.pure_bind, b,
        StateT.run_pure, RandomizedAlgorithm.run_pure]
      exact congrArg (fun l => PMF.pure (l, s')) (List.ofFn_cons ..).symm
    · simpa [KL.KeyPlan.blocks] using d

theorem acts_run {k : β → ProverHistory Mode → Tg Mark α} {f : β × SeedState Mode → PMF α}
    (e : ∀ x h, Acts F hash (k x h) h fun s => f (x, s)) (a : RandomizedAlgorithm β) :
    ∀ h, Acts F hash (tagRun K k a h) h fun s => (((F.run K a).run s).run hash).bind f := by
  induction a with
  | done x => exact fun h s W n p q => (e x h s W n p q).trans (PMF.pure_bind (x, s) f).symm
  | query x _ ih =>
    rintro _ s W n rfl t
    exact ih _ _ { s with trace := s.trace ++ [(x, hash x)] } W n rfl ⟨t.1, t.2, t.3⟩
  | sample N next ih =>
    rintro _ s W n rfl t
    obtain ⟨s', ds, a, b, c, d⟩ := run_blocks plain W (blockKeys K s.toProverHistory N) s _ t
    conv at b => lhs; rw [blockKeys, List.mapM_map]; simp only [VerifiableInference.digestsFor, ← mul_assoc, Function.comp_def]
    have v := value_blocks F N
      (m := (if N + 1 ∣ 2 ^ 256 then 1 else Nat.clog (2 ^ 256) ((N + 1) * (s.numbers.length + 1) * (s.numbers.length + 2)) + 1) +
        K.extraBlocks s.toProverHistory N) ds
      (by rw [blocks_length, blockKeys, List.length_map, List.length_range, VerifiableInference.digestsFor, mul_assoc])
    change ((VerifiableInference.Derived.leaves ((plan F).blocks (blockKeys K s.toProverHistory N) (stepsOf n)) _).real (derivation F) W).run hash = _
    rw [VerifiableInference.Derived.leaves_real]
    refine (Src.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans ((PMF.pure_bind ..).trans ?_))
    simp only [SeedFormat.run, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, RandomizedAlgorithm.run_bind, b, PMF.pure_bind, v]
    refine ih _ _ _ _ _ (by dsimp only; rw [c]) ((congrArg (Tracks F _ W) (VerifiableInference.Derived.read_facts ..).1).mpr ?_)
    exact ⟨d.keys, d.length, d.counters⟩

theorem acts_keys {t : ProverHistory Mode → Tg Mark α} {f} (e : ∀ h, Acts F hash (t h) h f) (h) :
    Acts F hash (tagKeys K h t) h fun s => (((F.addSeeds K).run s).run hash).bind fun r => f r.2 := by
  have grow (h l) : Acts F hash (tagGrow (t h) l) h fun s => (((forIn l PUnit.unit fun new _ => do
      let keys := (← get).seeds
      let key ← new.elim (liftM (RandomizedAlgorithm.sample (2 ^ 256 - 1) fun n => .done fun i : Fin 256 => n.val.testBit i))
        fun q => F.next q.1 (q.2 keys)
      set { (← get) with seeds := keys ++ [key] }
      pure (ForInStep.yield PUnit.unit) : StateT (SeedState Mode) RandomizedAlgorithm PUnit).run s).run hash).bind fun r => f r.2 := by
    induction l with
    | nil => exact (e h).congr fun s _ => Eq.symm (PMF.pure_bind ..)
    | cons new l ih =>
      intro s W n p t
      simp only [List.forIn_cons, bind_assoc, pure_bind, StateT.run_bind, StateT.run_get, StateT.run_set, RandomizedAlgorithm.run_bind, PMF.bind_bind]
      obtain _ | ⟨q, g⟩ := new
      · refine Eq.trans (congrArg (PMF.bind _) (funext fun r => ?_)) (PMF.bind_bind ..).symm
        refine Eq.trans ?_ (PMF.pure_bind ..).symm
        refine ih _ _ _ p ⟨?_, ?_, t.counters⟩
        · rw [List.map_append, List.map_singleton, ← t.keys]; exact congrArg (fun d => s.seeds ++ [d]) (digestAt_bits _).symm
        · exact Eq.trans (by rw [List.length_append, t.length]; rfl) (VerifiableInference.Derived.kept_cons .root (stepsOf n)).symm
      · have := run_next plain t q fun W => g (W.map digestAt)
        rw [← t.keys] at this
        rw [Option.elim_some, this, PMF.pure_bind]
        refine ih _ _ _ p ⟨?_, ?_, t.counts (x := .inner _) rfl⟩
        · rw [List.map_append, List.map_singleton, ← t.keys, digestAt_ofFn]
        · exact Eq.trans (by rw [List.length_append, t.length]; rfl) (VerifiableInference.Derived.kept_cons (.inner _) (stepsOf n)).symm
  rintro s W n rfl tr
  have ask (x) (k : Digest → Tg Mark α) : (((Tg.query x k).comp (derivation F) n).real (derivation F) W).run hash =
    (((k (hash x)).comp (derivation F) n).real (derivation F) W).run hash := rfl
  have logged (log l) := grow { s.toProverHistory with trace := log } l { s with trace := log } W n rfl ⟨tr.1, tr.2, tr.3⟩
  rw [tagKeys, ask, ask, logged]
  simp only [SeedFormat.addSeeds, StateT.run_set, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
    RandomizedAlgorithm.run_bind, run_ask plain, PMF.pure_bind, PMF.bind_bind, StateT.run_pure, RandomizedAlgorithm.run_pure]
  rfl

theorem acts_turn {k : β → ProverHistory Mode → Tg Mark α} {f : β × SeedState Mode → PMF α}
    (e : ∀ x h, Acts F hash (k x h) h fun s => f (x, s)) (a : RandomizedAlgorithm β) (h) :
    Acts F hash (tagKeys K h (tagRun K k a)) h fun s => (((F.addSeeds K *> F.run K a).run s).run hash).bind f :=
  (acts_keys plain (acts_run plain e a) h).congr fun s _ => by
    simp only [seqRight_eq_bind, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.bind_bind]

end Plain
section Counting
variable (F) (R Q : ℕ)

/-- The notes after `a` numbers: labels are used once, and the bias has room for all later numbers. -/
def Good (a : ℕ) (n : Notes) : Prop := (plan F).Tidy (stepsOf n) ∧ n.countP (·.isForLabel) = 0 ∧
  (n.map (·.bias)).sum + 1 / ((a + 1) * 2 ^ 256 : ℕ) ≤ 1 / 2 ^ 256

/-- `Tg.Last`, with the inputs asked in place of their count. -/
def Ends (P : Notes → List BitString → Prop) : Tg Mark α → Notes → List BitString → Prop
  | .done _, n, xs => P n xs
  | .query x k, n, xs => ∀ d, Ends P (k d) n (x :: xs)
  | .sample _ k, n, xs => ∀ d, Ends P (k d) n xs
  | .own .., _, _ => False
  | .draw b k, n, xs => ∀ v after, RecipeLeaves b after (recipe F n) n → Ends P (k v) after xs
  | .mark x k, n, xs => Ends P k (.call x :: n) xs

def Last (n : Notes) (xs : List BitString) : Prop := (∃ a, Good F a n) ∧ kept (stepsOf n) ≤ R ∧ xs.toFinset.card ≤ Q

/-- After `a` numbers and at least `p` keys, the tree adds at most `k` keys and asks at most `q` inputs. -/
def Ok (t : Tg Mark α) (a p k q : ℕ) : Prop := ∀ (n : Notes) (xs : List BitString), Good F a n → p ≤ kept (stepsOf n) →
  kept (stepsOf n) + k ≤ R → xs.toFinset.card + q ≤ Q → Ends F (Last F R Q) t n xs

variable {F R Q}

theorem Ends.last {P} {t : Tg Mark α} {n xs} (h : Ends F P t n xs) (c) : t.Last (derivation F) (fun n _ => ∃ xs, P n xs) n c := by
  induction t generalizing n xs c with
  | done => exact ⟨xs, h⟩
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d) _
  | own => exact h.elim
  | draw _ _ ih => exact fun v a l => ih v (h v a l) _
  | mark _ _ ih => exact ih h _

theorem Ends.comp {P G} (imp : ∀ n xs, P n xs → G xs (stepsOf n)) {t : Tg Mark α} {n xs} (h : Ends F P t n xs) :
    (t.comp (derivation F) n).Ends G xs (stepsOf n) := by
  induction t generalizing n xs with
  | done => exact imp _ _ h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
  | own => exact h.elim
  | mark _ _ ih => exact ih (n := .call _ :: n) h
  | draw b k ih =>
    change (VerifiableInference.Derived.follow (derivation F) b _ (recipe F n) n).Ends G xs _
    replace h v a (l : RecipeLeaves b a (recipe F n) n) := ih v (h v a l)
    have shape : recipe F n = .root (.read []) ∨ (∃ u, recipe F n = .inner u (.read [])) ∨ (∃ l, recipe F n = .read l) ∨ recipe F n = .fresh := by
      unfold recipe; split <;> simp
    obtain e | ⟨u, e⟩ | ⟨l, e⟩ | e := shape <;> rw [e] at h ⊢
    · exact h _ _ ⟨_, Fin.is_le _, rfl⟩
    · exact h _ _ ⟨_, Fin.is_le _, rfl⟩
    · exact VerifiableInference.Derived.leaves_ends l _ _ _ fun _ => (congrArg _ (read_facts b _ l n).1).mp (h _ _ ⟨_, Fin.is_le _, rfl⟩)
    · exact fun v => h v _ ⟨v, v.is_le, rfl⟩

theorem Ok.mono {t : Tg Mark α} {a p k q p' k' q'} (h : Ok F R Q t a p k q) (x : p ≤ p') (y : k ≤ k') (z : q ≤ q') : Ok F R Q t a p' k' q' :=
  fun n c g _ _ _ => h n c g (by omega) (by omega) (by omega)

theorem ok_done (x : α) (a p k q) : Ok F R Q (.done x) a p k q := fun _ _ g _ _ _ => ⟨⟨a, g⟩, by omega, by omega⟩

theorem ok_run {t : β → ProverHistory Mode → Tg Mark α} {k q} (e : ∀ x h, Ok F R Q (t x h) h.numbers.length 1 k q) (u : RandomizedAlgorithm β) :
    ∀ m h, Paths u (fun l _ => l.toFinset.card ≤ m) → Ok F R Q (tagRun K t u h) h.numbers.length 1 k (q + m) := by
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
    obtain ⟨s, -, l, -, b⟩ := read_facts N w ((plan F).blocks (blockKeys K h N) (stepsOf n)) (.call (.inr (blockKeys K h N)) :: n)
    have same : kept (stepsOf (notesAfterRead N w ((plan F).blocks (blockKeys K h N) (stepsOf n)) (.call (.inr (blockKeys K h N)) :: n))) = kept (stepsOf n) := by
      rw [stepsOf, s, kept, (VerifiableInference.Derived.leaf_counts ..).1, (VerifiableInference.Derived.leaf_counts ..).2.1]; rfl
    refine ih v _ _ c ⟨(congrArg _ s).mpr tidy, l.trans g.2.1, le_trans ?_ g.2.2⟩ (x.trans same.ge) ((congrArg (· + k) same).trans_le y) (few v)
    rw [b, len, blockKeys, List.length_map, List.length_range, List.map_cons, List.sum_cons, add_right_comm, add_comm]
    refine add_le_add (zero_add _).le (le_trans (add_le_add ?_ le_rfl) (VerifiableInference.Derived.tail_le _ (by simp)))
    exact (bias_extra (2 ^ 256) _ _ _ (Nat.two_pow_pos _)).trans (VerifiableInference.Derived.spare (2 ^ 256) N _ (Nat.one_lt_two_pow (by decide)))

theorem ok_grow {t : Tg Mark α} {a k q} (e : Ok F R Q t a 1 k q) (l) : Ok F R Q (tagGrow t (none :: l)) a 0 (k + l.length + 1) q := by
  have none (w x y) (n : Notes) : ((notesAfterRead 0 w [] (.made x :: .call y :: n)).map (·.bias)).sum = (n.map (·.bias)).sum := by
    simp [notesAfterRead, SeedNote.bias]
  have root {l k} (ih : Ok F R Q (tagGrow t l) a 1 k q) : Ok F R Q (tagGrow t (.none :: l)) a 0 (k + 1) q := by
    rintro n c g - y z v _ ⟨w, -, rfl⟩
    have : kept (.root :: stepsOf n) = kept (stepsOf n) + 1 := kept_cons ..
    exact ih _ c ⟨⟨⟨nofun, g.1.1⟩, g.1.2⟩, g.2.1, by rw [none]; exact g.2.2⟩ (le_of_le_of_eq (by omega) this.symm)
      ((congrArg (· + k) this).trans_le (by omega)) z
  have grow (l) : Ok F R Q (tagGrow t l) a 1 (k + l.length) q := by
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

end Counting
end Proofs.Extra.Seeds
