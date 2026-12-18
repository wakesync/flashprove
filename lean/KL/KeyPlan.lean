-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyPlan.lean: draws read from streams of keys, as the prover's key schedule has them (spec/MACHINE, sections 1 and 9). -/
import Face.Final.DerivedSeedsLaw
noncomputable section
namespace KL
open VerifiableInference VerifiableInference.Derived
open scoped ENNReal
/-- A further kept value: a fresh root, or the hash of a kept value, given by its number, with any function of the kept values beside it. -/
abbrev KeyStep : Type := Option (ℕ × (List BitString → BitString))
/-- **A key schedule.** The start and each turn begin with the digests of two files (of requests; they may be one), a fresh seed and up to 15 further values (1,023 at the start): lasting keys, and the turn's key,
H(seed, lasting keys, digest, plan, branch). Each block of a draw comes from the stream of any kept value, under the next name. All choices may read the secrets and all that has happened. -/
structure KeyPlan (Call : Type) extends SeedLayout where
  long : rootBits = 256
  name : ℕ ↪ Label
  file : List (SeedNote Call Label) → BitString
  keys : List (SeedNote Call Label) → Digest → List KeyStep
  stream : List (SeedNote Call Label) → ℕ → ℕ → ℕ
namespace KeyPlan
variable {A B : Type} (K : KeyPlan (A ⊕ B))
abbrev Steps := List (SeedStep K.Label)
def children (ns : K.Steps) (parent : ℕ) : ℕ := (ns.filterMap (·.node)).countP (·.parent = parent)
def child (ns : K.Steps) (parent : ℕ) (beside : List BitString → BitString) : SeedNode K.Label := let q := min parent (kept ns - 1); ⟨q, K.name (K.children ns q), beside⟩
def blocks : List ℕ → K.Steps → List (SeedNode K.Label)
  | [], _ => []
  | q :: rest, ns => let u := K.child ns q fun _ => []; u :: blocks rest (.leaf u :: ns)
def grow (next : K.Steps → SeedRecipe K.Label) : List KeyStep → K.Steps → SeedRecipe K.Label
  | [], ns => next ns
  | none :: rest, ns => .root (grow next rest (.root :: ns))
  | some (q, beside) :: rest, ns => let u := K.child ns q beside; .inner u (grow next rest (.inner u :: ns))
/-- A draw is read modulo its range, with 256 bits to spare. -/
def recipe (notes : List (SeedNote (A ⊕ B) K.Label)) (bound : ℕ) : SeedRecipe K.Label := let ns := notes.filterMap (·.step)
  let read ns := SeedRecipe.read (K.blocks ((List.range (digestsFor bound notes.length)).map (K.stream notes bound)) ns)
  if notes.countP (·.isForLabel) ≤ 2 * (notes.filterMap (·.called)).countP (·.isLeft) then .ask (K.file notes) fun d => let notes' := .askedForLabel (K.file notes) d :: notes
    .ask (K.file notes') fun d => K.grow read (none :: (K.keys notes' d).take (if notes.countP (·.isForLabel) = 0 then 1023 else 15)) ns
  else read ns
def derivation : Derivation (A ⊕ B) := { K.toSeedLayout with recipe := K.recipe }
/-- The price after so many queries and turns. -/
def price (queries turns : ℕ) : ℝ≥0∞ := sharedError 256 (queries + 2 * (turns + 1)) (16 * (turns + 64)) (16 * (turns + 64)) + 1 / 2 ^ 256

def Tidy (ns : K.Steps) : Prop := ParentsFirst ns ∧ (∀ u ∈ ns.filterMap (·.node), ∃ i < K.children ns u.parent, u.label = K.name i) ∧ ((ns.filterMap (·.node)).map fun u => (u.parent, u.label)).Nodup
variable {K}
theorem Tidy.child {ns} (h : K.Tidy ns) (pos : 0 < kept ns) {s q b} (is : s.node = .some (K.child ns q b)) : K.Tidy (s :: ns) := by
  have more (r) : K.children (s :: ns) r = K.children ns r + if (K.child ns q b).parent = r then 1 else 0 := by simp only [children, List.filterMap_cons_some is, List.countP_cons, decide_eq_true_eq]
  unfold Tidy; simp only [more]; rw [List.filterMap_cons_some is]
  refine ⟨⟨fun _ e => Option.some.inj (is.symm.trans e) ▸ (min_le_right _ _).trans_lt (Nat.sub_lt pos one_pos), h.1⟩, List.forall_mem_cons.2 ⟨⟨_, by rw [if_pos rfl]; exact Nat.lt_succ_self _, rfl⟩,
    fun u m => (h.2.1 u m).imp fun _ k => ⟨k.1.trans_le (Nat.le_add_right ..), k.2⟩⟩, List.nodup_cons.2 ⟨fun m => ?_, h.2.2⟩⟩
  obtain ⟨u, m, e⟩ := List.mem_map.1 m
  obtain ⟨i, lt, l⟩ := h.2.1 u m
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact lt.ne ((K.name.injective (l.symm.trans b)).trans (congrArg _ a.symm))
theorem Tidy.blocks : ∀ (l : List ℕ) {ns}, K.Tidy ns → 0 < kept ns → K.Tidy (((K.blocks l ns).map .leaf).reverse ++ ns) ∧ (K.blocks l ns).length = l.length
  | [], _, h, _ => ⟨h, rfl⟩
  | q :: l, ns, h, pos => by
    obtain ⟨a, b⟩ := blocks l (h.child pos (s := .leaf (K.child ns q fun _ => [])) rfl) (by rw [kept_cons]; omega)
    exact ⟨by simpa [KeyPlan.blocks] using a, congrArg (· + 1) b⟩
theorem grown {b after next} : ∀ (l : List KeyStep) (n : List (SeedNote (A ⊕ B) K.Label)), K.Tidy (n.filterMap (·.step)) → 0 < kept (n.filterMap (·.step)) →
    RecipeLeaves b after (K.grow next l (n.filterMap (·.step))) n → ∃ m, RecipeLeaves b after (next (m.filterMap (·.step))) m ∧ K.Tidy (m.filterMap (·.step)) ∧
      kept (m.filterMap (·.step)) = kept (n.filterMap (·.step)) + l.length ∧ m.countP (·.isForLabel) = n.countP (·.isForLabel) ∧ n.length ≤ m.length ∧ (m.map (·.bias)).sum = (n.map (·.bias)).sum
  | [], n, h, _, k => ⟨n, k, h, rfl, rfl, le_rfl, rfl⟩
  | none :: l, n, h, pos, k => by
    have e := kept_cons (.root : SeedStep K.Label) (n.filterMap (·.step))
    obtain ⟨m, a, b, c, d, f, g⟩ := grown l (.made .root :: n) ⟨⟨nofun, h.1⟩, h.2⟩ (pos.trans_le (e ▸ Nat.le_add_right ..)) k
    exact ⟨m, a, b, c.trans ((congrArg (· + _) e).trans (by rw [add_assoc, add_comm _ l.length]; rfl)), d, (Nat.le_succ _).trans f, g.trans (zero_add _)⟩
  | .some (q, beside) :: l, n, h, pos, k => by
    have e := kept_cons (.inner (K.child (n.filterMap (·.step)) q beside)) (n.filterMap (·.step))
    obtain ⟨m, a, b, c, d, f, g⟩ := grown l (.made (.inner _) :: n) (h.child pos (s := .inner _) rfl) (pos.trans_le (e ▸ Nat.le_add_right ..)) k
    exact ⟨m, a, b, c.trans ((congrArg (· + _) e).trans (by rw [add_assoc, add_comm _ l.length]; rfl)), d, (Nat.le_succ _).trans f, g.trans (zero_add _)⟩
variable (K) in
def Good (n : List (SeedNote (A ⊕ B) K.Label)) : Prop := K.Tidy (n.filterMap (·.step)) ∧ Room n ∧ n.countP (·.isForLabel) ≤ 2 * kept (n.filterMap (·.step)) ∧
  kept (n.filterMap (·.step)) ≤ (if n.countP (·.isForLabel) = 0 then 0 else 8 * (n.countP (·.isForLabel) + 126)) ∧ n.countP (·.isForLabel) ≤ 2 * ((n.filterMap (·.called)).countP (·.isLeft) + 1)
theorem Good.step {n after b} (h : K.Good n) (l : RecipeLeaves b after (K.recipe n b) n) : K.Good after := by
  obtain ⟨t, r, c, d, g⟩ := h
  have read {m : List (SeedNote (A ⊕ B) K.Label)} (t : K.Tidy (m.filterMap (·.step))) (pos : 0 < kept (m.filterMap (·.step))) (long : n.length ≤ m.length) (e : (m.map (·.bias)).sum = (n.map (·.bias)).sum)
      (k : RecipeLeaves b after (.read (K.blocks ((List.range (digestsFor b n.length)).map (K.stream n b)) (m.filterMap (·.step)))) m) :
      K.Tidy (after.filterMap (·.step)) ∧ Room after ∧ kept (after.filterMap (·.step)) = kept (m.filterMap (·.step)) ∧ after.countP (·.isForLabel) = m.countP (·.isForLabel) := by
    obtain ⟨v, -, rfl⟩ := k
    obtain ⟨x, y⟩ := Tidy.blocks ((List.range (digestsFor b n.length)).map (K.stream n b)) t pos
    obtain ⟨s, -, u, -⟩ := read_facts b v (K.blocks ((List.range (digestsFor b n.length)).map (K.stream n b)) (m.filterMap (·.step))) m
    exact ⟨s ▸ x, r.read (by simpa using y) long e, by rw [s, kept, (leaf_counts ..).1, (leaf_counts ..).2.1]; rfl, u⟩
  have same := called_of l
  unfold Good
  rw [same]
  by_cases e : n.countP (·.isForLabel) ≤ 2 * (n.filterMap (·.called)).countP (·.isLeft)
  · obtain ⟨x₀, x, l⟩ := (congrArg (RecipeLeaves b after · n) (if_pos e)).mp l
    let n' := .askedForLabel (K.file n) x₀ :: n
    have k := kept_cons (.root : SeedStep K.Label) (n.filterMap (·.step))
    obtain ⟨m, a₁, a₂, a₃, a₄, a₅, a₆⟩ := grown ((K.keys n' x).take _) (.made .root :: .askedForLabel (K.file n') x :: n') ⟨⟨nofun, t.1⟩, t.2⟩ ((Nat.succ_pos _).trans_eq k.symm) l
    replace a₃ : _ = kept (n.filterMap (·.step)) + 1 + _ := a₃.trans (congrArg (· + _) k)
    replace a₄ : m.countP (·.isForLabel) = n.countP (·.isForLabel) + 1 + 1 := a₄.trans ((List.countP_cons_of_pos (p := (·.isForLabel)) (a := .askedForLabel (K.file n') x) (l := n') rfl).trans (congrArg (· + 1) (List.countP_cons_of_pos rfl)))
    obtain ⟨u, v, y, z⟩ := read a₂ (by omega) ((Nat.le_add_right _ 3).trans a₅) (a₆.trans (by simp [SeedNote.bias, n'])) a₁
    have := List.length_take_le (if n.countP (·.isForLabel) = 0 then 1023 else 15) (K.keys n' x)
    exact ⟨u, v, by omega, by rw [if_neg (by omega)]; split at d <;> simp only [*, if_true, if_false] at this a₃ <;> omega, by omega⟩
  · obtain ⟨u, v, y, z⟩ := read t (by omega) le_rfl rfl ((congrArg (RecipeLeaves b after · n) (if_neg e)).mp l)
    exact ⟨u, v, by omega, by rwa [y, z], by omega⟩
theorem keeps {n} (w : K.derivation.Writes n) : K.Good n := by
  induction w with
  | start => exact ⟨⟨trivial, nofun, .nil⟩, .start, le_rfl, le_rfl, Nat.zero_le _⟩
  | call _ _ h => exact ⟨h.1, h.2.1.cons rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (List.Sublist.countP_le (List.sublist_cons_self ..))))⟩
  | asked _ _ _ h => exact ⟨h.1, h.2.1.cons rfl, h.2.2⟩
  | drew _ _ l h => exact h.step l
/-- **Every key schedule keeps the rules**, at this price. -/
theorem costs {I : Interface} (K : KeyPlan I.Call) (limits : Limits I.Mode) (start batch : ℕ) : K.derivation.Costs limits start batch 0 (price (limits.queries + start + limits.batches * batch) limits.batches) :=
  ⟨2 * (limits.batches + 1), 1 / 2 ^ 256, .inr ⟨16 * (limits.batches + 64), 16 * (limits.batches + 64), fun n w few _ => by
    obtain ⟨t, r, -, d, g⟩ := keeps w
    replace g := g.trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ few)); replace d : _ ≤ 16 * (limits.batches + 64) := d.trans (by split <;> omega)
    exact ⟨t.1, ⟨t.2.2, (Nat.le_add_right ..).trans d, (Nat.le_add_left ..).trans d⟩, g, le_self_add.trans r⟩, by rw [show K.derivation.rootBits = 256 from K.long]; exact le_rfl⟩⟩
theorem price_le {q n : ℕ} (a b : ℕ) (hq : q + 34 * (n + 64) ≤ 2 ^ a) (hn : 32 * (n + 64) ≤ 2 ^ b) (c : ℕ) (e : a + b + 1 + c = 256) : price q n ≤ 1 / 2 ^ c := by
  have one : (1 : ℕ) ≤ 2 ^ a * 2 ^ b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : (q + 2 * (n + 1) + 16 * (n + 64) + 16 * (n + 64)) * (16 * (n + 64) + 16 * (n + 64)) + 1 ≤ 2 ^ (a + b + 1) := by
    have : n + 1 ≤ n + 64 := Nat.add_le_add_left (by norm_num) n
    generalize n + 64 = m at *
    have := Nat.mul_le_mul (show q + 2 * (n + 1) + 16 * m + 16 * m ≤ 2 ^ a by omega) (show 16 * m + 16 * m ≤ 2 ^ b by omega)
    rw [pow_succ, pow_add]; omega
  rw [price, sharedError, ← ENNReal.add_div, ← mul_div_assoc, ← ENNReal.add_div, ← e, pow_add _ _ c, ← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ (a + b + 1)) (by simp) (by simp), mul_one]
  exact ENNReal.div_le_div_right (by exact_mod_cast this) _
/-- A case: two lasting keys at the start, and for the start and each turn a seed and the key H(seed, lasting keys, digest, more), whose stream gives the draws. -/
def sample (Call : Type) (beside : List (SeedNote Call ℕ) → BitString) (file : List (SeedNote Call ℕ) → BitString) : KeyPlan Call :=
  { SeedLayout.plain 256 with
    long := rfl, name := .refl _, file
    keys := fun notes digest => let made := kept (notes.filterMap (·.step)); let key := some (made, fun held => held.getD 1 [] ++ held.getD 2 [] ++ List.ofFn digest ++ beside notes)
      if made = 0 then [none, none, key] else [key]
    stream := fun notes _ _ => notes.length + 16 }
end KeyPlan
end KL
