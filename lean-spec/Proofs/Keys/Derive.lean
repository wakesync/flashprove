-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Worlds

/-! A key schedule depends on the order and sizes of a service's draws, so a service with keys isn't
determined by the distributions of the service. This file therefore applies the implementation's law for
derived randomness (`Derived.near`) to the page's own game, written as a tagged tree. -/

noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
open VerifiableInference (SeedStep SeedNode SeedNote SeedRecipe Derivation RecipeLeaves notesAfterRead)
open VerifiableInference.Derived (Tg Pg kept)
namespace Proofs.Keys
variable {I : Interface} {Mode α β γ A B : Type}

def digestAt (bits : BitString) : Digest := fun i => bits.getD i false

theorem digestAt_ofFn (d : Digest) : digestAt (List.ofFn d) = d := funext fun i => by
  rw [digestAt, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem digestAt_bits (r : ℕ) : digestAt (VerifiableInference.Derived.bitsOf 256 r) = fun i : Fin 256 => r.testBit i := funext fun i => by
  simp [digestAt, VerifiableInference.Derived.bitsOf]

/-- A mark asks for one new key, or names the keys of a number's blocks. -/
abbrev Mark : Type := KL.KeyStep ⊕ List ℕ
abbrev Notes : Type := List (SeedNote Mark ℕ)
abbrev stepsOf (n : Notes) : List (SeedStep ℕ) := n.filterMap (·.step)

variable (K : KeySchedule Mode)

@[reducible] def plan : KL.KeyPlan Mark where
  Label := ℕ
  rootBits := 256
  input s l x := K.input (digestAt s) l x
  tells s l x s' l' x' a b e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at a b
    refine (K.determines _ _ _ _ _ _ e).imp_left fun e => List.ext_getElem (a.trans b.symm) fun i p q => ?_
    have := congrFun e ⟨i, a ▸ p⟩
    rwa [digestAt, digestAt, List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ q] at this
  number := K.value
  long := rfl
  name := .refl _
  file _ := []
  keys _ _ := []
  stream _ _ _ := 0

def recipe : Notes → SeedRecipe ℕ
  | .call (.inl none) :: _ => .root (.read [])
  | .call (.inl (some (q, f))) :: n => .inner ((plan K).child (stepsOf n) q f) (.read [])
  | .call (.inr qs) :: n => .read ((plan K).blocks qs (stepsOf n))
  | _ => .fresh

@[reducible] def derivation : Derivation Mark := { (plan K).toSeedLayout with recipe := fun n _ => recipe K n }

def blockKeys (h : KeyHistory Mode) (N : ℕ) : List ℕ :=
  (List.range (VerifiableInference.digestsFor N h.numbers.length + K.extraBlocks h N)).map (K.keyOfBlock h N)

def tagRun (k : β → KeyHistory Mode → Tg Mark α) : RandomizedAlgorithm β → KeyHistory Mode → Tg Mark α
  | .done x, h => k x h
  | .query x n, h => .query x fun d => tagRun k (n d) { h with trace := h.trace ++ [(x, d)] }
  | .sample N n, h => .mark (.inr (blockKeys K h N)) <| .draw N fun v => tagRun k (n v) { h with numbers := h.numbers ++ [(v.val, N)] }

def tagPlain (k : β → Tg Mark α) : RandomizedAlgorithm β → Tg Mark α
  | .done x => k x
  | .query x n => .query x fun d => tagPlain k (n d)
  | .sample N n => .sample N fun v => tagPlain k (n v)

def tagGrow (t : Tg Mark α) : List (Option (ℕ × (List Digest → BitString))) → Tg Mark α
  | [] => t
  | new :: l => .mark (.inl (new.map fun q => (q.1, fun W => q.2 (W.map digestAt)))) <| .draw 0 fun _ => tagGrow t l

def tagKeys (h : KeyHistory Mode) (t : KeyHistory Mode → Tg Mark α) : Tg Mark α :=
  .query (K.hashed h none) fun a => .query (K.hashed h (some a)) fun b =>
    tagGrow (t { h with trace := h.trace ++ [(K.hashed h none, a), (K.hashed h (some a), b)] })
      (none :: (K.newKeys h a b).take (if h.turns.isEmpty then 1023 else 15))

/-! ### Without keys -/

theorem forget_run (hash) {k : β → KeyHistory Mode → Tg Mark α} {f : β → PMF α} (e : ∀ x h, (k x h).forget.run hash = f x)
    (a : RandomizedAlgorithm β) : ∀ h, (tagRun K k a h).forget.run hash = (a.run hash).bind f := by
  induction a with
  | done x => exact fun h => (e x h).trans (PMF.pure_bind ..).symm
  | query x n ih => exact fun h => ih _ _
  | sample N n ih => exact fun h => Eq.trans (congrArg (PMF.bind _) (funext fun d => ih d _)) (PMF.bind_bind ..).symm

theorem forget_plain (hash) (k : β → Tg Mark α) (a : RandomizedAlgorithm β) :
    (tagPlain k a).forget.run hash = (a.run hash).bind fun x => (k x).forget.run hash := by
  induction a with
  | done x => exact Eq.symm (PMF.pure_bind ..)
  | query x n ih => exact ih _
  | sample N n ih => exact Eq.trans (congrArg (PMF.bind _) (funext ih)) (PMF.bind_bind ..).symm

theorem forget_keys (hash h) {t : KeyHistory Mode → Tg Mark α} {p} (e : ∀ h, (t h).forget.run hash = p) :
    (tagKeys K h t).forget.run hash = p := by
  have all (h l) : (tagGrow (t h) l).forget.run hash = p := by
    induction l with
    | nil => exact e h
    | cons _ _ ih => exact Eq.trans (PMF.bind_const ..) ih
  exact all _ (none :: _)

/-! ### With keys -/

theorem value_blocks (N) {n m} (ds : Fin n → Digest) (e : n = m) :
    (derivation K).valueOf N ds = Fin.ofNat (N + 1) (K.value m ((List.ofFn ds).getD · default)) := by
  subst e
  rw [show (fun i : Fin n => (List.ofFn ds).getD i default) = ds by simp]; rfl

theorem blocks_length (qs : List ℕ) : ∀ ns, ((plan K).blocks qs ns).length = qs.length := by
  induction qs with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => congrArg (· + 1) (ih _)

/-- The page's keys and counters, against the implementation's kept strings and steps. -/
structure Tracks (s : KeyState Mode) (W : List BitString) (ns : List (SeedStep ℕ)) : Prop where
  keys : s.keys = W.map digestAt
  length : W.length = kept ns
  counters : s.counters = (plan K).children ns

def bump (s : KeyState Mode) (q : ℕ) : KeyState Mode :=
  let i := min q (s.keys.length - 1)
  { s with counters := Function.update s.counters i (s.counters i + 1) }

variable {K} {hash : Hash}

theorem Tracks.counts {s W ns} (t : Tracks K s W ns) {q f} {x : SeedStep ℕ} (is : x.node = some ((plan K).child ns q f)) :
    (bump s q).counters = (plan K).children (x :: ns) := by
  funext r
  simp only [bump, t.keys, t.counters, List.length_map, t.length, KL.KeyPlan.children, List.filterMap_cons_some is,
    List.countP_cons, KL.KeyPlan.child, Function.update_apply, decide_eq_true_eq, eq_comm (a := r)]
  split
  · next e => rw [e]
  · rfl

variable (K hash) in
/-- The tagged tree `t`, at history `h`, acts as `f` does on the page's state. -/
def Acts (t : Tg Mark α) (h : KeyHistory Mode) (f : KeyState Mode → PMF α) : Prop :=
  ∀ s W (n : Notes), s.toKeyHistory = h → Tracks K s W (stepsOf n) →
    ((t.comp (derivation K) n).real (derivation K) W).run hash = f s

theorem Acts.congr {t : Tg Mark α} {h f g} (a : Acts K hash t h f) (e : ∀ s, s.toKeyHistory = h → f s = g s) : Acts K hash t h g :=
  fun s W n x y => (a s W n x y).trans (e s x)

theorem acts_plain {k : β → Tg Mark α} {h} {f : β → KeyState Mode → PMF α} (e : ∀ x, Acts K hash (k x) h (f x))
    (a : RandomizedAlgorithm β) : Acts K hash (tagPlain k a) h fun s => (a.run hash).bind (f · s) := by
  induction a with
  | done x => exact fun s W n p q => (e x s W n p q).trans (PMF.pure_bind x (f · s)).symm
  | query x _ ih => exact ih _
  | sample N _ ih => exact fun s W n p q => Eq.trans (congrArg (PMF.bind _) (funext fun d => ih d s W n p q)) (PMF.bind_bind ..).symm

section Plain
variable (plain : ruledHash hash = hash)
include plain

theorem run_ask (x) : (withWorkFallback (.query x .done)).run hash = PMF.pure (hash x) := by
  rw [withWorkFallback, DeterministicAlgorithm.run_toRandomized, evaluate_workRuled, plain]; rfl

theorem run_next {s W ns} (t : Tracks K s W ns) (q) (f : List BitString → BitString) : ((K.next q (f W)).run s).run hash =
    PMF.pure (hash ((derivation K).inputAt W ((plan K).child ns q f)), bump s q) := by
  have e : (derivation K).inputAt W ((plan K).child ns q f) =
      K.input (s.keys.getD (min q (s.keys.length - 1)) default) (s.counters (min q (s.keys.length - 1))) (f W) := by
    rw [t.keys, t.counters, List.length_map, t.length, show (default : Digest) = digestAt [] from rfl, List.getD_map]; rfl
  rw [e]
  refine (RandomizedAlgorithm.run_bind hash (withWorkFallback (.query _ .done)) fun d => pure (d, bump s q)).trans ?_
  rw [run_ask plain, PMF.pure_bind]; rfl

theorem run_blocks (W) (qs : List ℕ) : ∀ s ns, Tracks K s W ns → ∃ s' ds,
    ((derivation K).hashAll W ((plan K).blocks qs ns)).run hash = PMF.pure ds ∧
    ((qs.mapM (K.next · [])).run s).run hash = PMF.pure (List.ofFn ds, s') ∧ s'.toKeyHistory = s.toKeyHistory ∧
    Tracks K s' W ((((plan K).blocks qs ns).map .leaf).reverse ++ ns) := by
  induction qs with
  | nil => exact fun s ns t => ⟨s, Fin.elim0, rfl, rfl, rfl, t⟩
  | cons q qs ih =>
    intro s ns t
    obtain ⟨s', ds, a, b, c, d⟩ := ih (bump s q) (.leaf ((plan K).child ns q fun _ => []) :: ns)
      ⟨t.keys, t.length, t.counts rfl⟩
    refine ⟨s', Fin.cons (hash ((derivation K).inputAt W ((plan K).child ns q fun _ => []))) ds, ?_, ?_, c, ?_⟩
    · exact (Src.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..))
    · simp only [List.mapM_cons, StateT.run_bind, RandomizedAlgorithm.run_bind, run_next plain t q fun _ => [], PMF.pure_bind, b,
        StateT.run_pure, RandomizedAlgorithm.run_pure]
      exact congrArg (fun l => PMF.pure (l, s')) (List.ofFn_cons ..).symm
    · simpa [KL.KeyPlan.blocks] using d

theorem acts_run {k : β → KeyHistory Mode → Tg Mark α} {f : β × KeyState Mode → PMF α}
    (e : ∀ x h, Acts K hash (k x h) h fun s => f (x, s)) (a : RandomizedAlgorithm β) :
    ∀ h, Acts K hash (tagRun K k a h) h fun s => (((K.run a).run s).run hash).bind f := by
  induction a with
  | done x => exact fun h s W n p q => (e x h s W n p q).trans (PMF.pure_bind (x, s) f).symm
  | query x _ ih =>
    rintro _ s W n rfl t
    exact ih _ _ { s with trace := s.trace ++ [(x, hash x)] } W n rfl ⟨t.1, t.2, t.3⟩
  | sample N next ih =>
    rintro _ s W n rfl t
    obtain ⟨s', ds, a, b, c, d⟩ := run_blocks plain W (blockKeys K s.toKeyHistory N) s _ t
    conv at b => lhs; rw [blockKeys, List.mapM_map]; simp only [VerifiableInference.digestsFor, ← mul_assoc, Function.comp_def]
    have v := value_blocks K N
      (m := (if N + 1 ∣ 2 ^ 256 then 1 else Nat.clog (2 ^ 256) ((N + 1) * (s.numbers.length + 1) * (s.numbers.length + 2)) + 1) +
        K.extraBlocks s.toKeyHistory N) ds
      (by rw [blocks_length, blockKeys, List.length_map, List.length_range, VerifiableInference.digestsFor, mul_assoc])
    change ((VerifiableInference.Derived.leaves ((plan K).blocks (blockKeys K s.toKeyHistory N) (stepsOf n)) _).real (derivation K) W).run hash = _
    rw [VerifiableInference.Derived.leaves_real]
    refine (Src.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans ((PMF.pure_bind ..).trans ?_))
    simp only [KeySchedule.run, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, RandomizedAlgorithm.run_bind, b, PMF.pure_bind, v]
    refine ih _ _ _ _ _ (by dsimp only; rw [c]) ((congrArg (Tracks K _ W) (VerifiableInference.Derived.read_facts ..).1).mpr ?_)
    exact ⟨d.keys, d.length, d.counters⟩

theorem acts_keys {t : KeyHistory Mode → Tg Mark α} {f} (e : ∀ h, Acts K hash (t h) h f) (h) :
    Acts K hash (tagKeys K h t) h fun s => ((K.addKeys.run s).run hash).bind fun r => f r.2 := by
  have grow (h l) : Acts K hash (tagGrow (t h) l) h fun s => (((forIn l PUnit.unit fun new _ => do
      let keys := (← get).keys
      let key ← new.elim (liftM (RandomizedAlgorithm.sample (2 ^ 256 - 1) fun n => .done fun i : Fin 256 => n.val.testBit i))
        fun q => K.next q.1 (q.2 keys)
      modify fun s => { s with keys := keys ++ [key] }
      pure (ForInStep.yield PUnit.unit) : StateT (KeyState Mode) RandomizedAlgorithm PUnit).run s).run hash).bind fun r => f r.2 := by
    induction l with
    | nil => exact (e h).congr fun s _ => Eq.symm (PMF.pure_bind ..)
    | cons new l ih =>
      intro s W n p t
      simp only [List.forIn_cons, bind_assoc, pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, RandomizedAlgorithm.run_bind, PMF.bind_bind]
      obtain _ | ⟨q, g⟩ := new
      · refine Eq.trans (congrArg (PMF.bind _) (funext fun r => ?_)) (PMF.bind_bind ..).symm
        refine Eq.trans ?_ (PMF.pure_bind ..).symm
        refine ih _ _ _ p ⟨?_, ?_, t.counters⟩
        · rw [List.map_append, List.map_singleton, ← t.keys]; exact congrArg (fun d => s.keys ++ [d]) (digestAt_bits _).symm
        · exact Eq.trans (by rw [List.length_append, t.length]; rfl) (VerifiableInference.Derived.kept_cons .root (stepsOf n)).symm
      · have := run_next plain t q fun W => g (W.map digestAt)
        rw [← t.keys] at this
        rw [Option.elim_some, this, PMF.pure_bind]
        refine ih _ _ _ p ⟨?_, ?_, t.counts (x := .inner _) rfl⟩
        · rw [List.map_append, List.map_singleton, ← t.keys, digestAt_ofFn]
        · exact Eq.trans (by rw [List.length_append, t.length]; rfl) (VerifiableInference.Derived.kept_cons (.inner _) (stepsOf n)).symm
  rintro s W n rfl tr
  have ask (x) (k : Digest → Tg Mark α) : (((Tg.query x k).comp (derivation K) n).real (derivation K) W).run hash =
    (((k (hash x)).comp (derivation K) n).real (derivation K) W).run hash := rfl
  have logged (log l) := grow { s.toKeyHistory with trace := log } l { s with trace := log } W n rfl ⟨tr.1, tr.2, tr.3⟩
  rw [tagKeys, ask, ask, logged]
  simp only [KeySchedule.addKeys, StateT.run_modify, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
    RandomizedAlgorithm.run_bind, run_ask plain, PMF.pure_bind, PMF.bind_bind, StateT.run_pure, RandomizedAlgorithm.run_pure]

theorem acts_turn {k : β → KeyHistory Mode → Tg Mark α} {f : β × KeyState Mode → PMF α}
    (e : ∀ x h, Acts K hash (k x h) h fun s => f (x, s)) (a : RandomizedAlgorithm β) (h) :
    Acts K hash (tagKeys K h (tagRun K k a)) h fun s => (((K.addKeys *> K.run a).run s).run hash).bind f :=
  (acts_keys plain (acts_run plain e a) h).congr fun s _ => by
    simp only [seqRight_eq_bind, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.bind_bind]

end Plain
end Proofs.Keys
