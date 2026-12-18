-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeededArgument.lean: a prover without state that draws one secret seed of 256 bits for each proof and hashes all its other coins; the committer does the same, once.
It is a lemma on any argument of the definition, by the library's law of derived draws (Face/Final/DerivedSeedsLaw). -/
import KL.Single
import KL.SharedBatchCore
noncomputable section
namespace KL
open VerifiableInference VerifiableInference.Derived CommitAndProve MeasureTheory
open scoped ENNReal
variable {X W Ix PP ISK Pf α : Type}

/-- **How coins are hashed**: a layout of inputs that tells seed and label, names for numbers, a file for each job (an index to commit, or an instance and witness to prove),
and what is hashed beside the seed, any function of the lasting key, the job and the file's digest. -/
structure SeedPlan (Job : Type) extends SeedLayout where
  long : rootBits = 256
  name : ℕ ↪ Label
  file : Job → BitString
  beside : BitString → Job → VerifiableInference.Digest → BitString

namespace SeedPlan
variable {Job : Type} (K : SeedPlan Job)
/-- The blocks H(key, name j), H(key, name (j + 1)), and so on. -/
def blocks (key : BitString) : ℕ → (m : ℕ) → RandomizedOracleAlgorithm (Fin m → VerifiableInference.Digest)
  | _, 0 => .done Fin.elim0
  | j, m + 1 => .query (K.input key (K.name j) []) fun first => (blocks key (j + 1) m).bind fun others => .done (Fin.cons first others)
/-- The algorithm with each draw read from the key's next blocks, modulo its range, with 256 bits to spare. It draws nothing. -/
def stream (key : BitString) : RandomizedOracleAlgorithm α → ℕ → RandomizedOracleAlgorithm α
  | .done a, _ => .done a
  | .query x k, j => .query x fun d => stream key (k d) j
  | .sample b k, j => (K.blocks key j (digestsFor b j)).bind fun ds => stream key (k (Fin.ofNat _ (K.number _ ds))) (j + digestsFor b j)
/-- **One job**: the digest of its file, one fresh seed, the key H(seed, name 0, beside), then the algorithm on the key's blocks from number 1 on. It also returns the seed. -/
def job (what : Job) (lasting : BitString → BitString) (a : RandomizedOracleAlgorithm α) : RandomizedOracleAlgorithm (α × BitString) :=
  .query (K.file what) fun digest => .sample (2 ^ K.rootBits - 1) fun r => let seed := (List.range K.rootBits).map r.val.testBit
    .query (K.input seed (K.name 0) (K.beside (lasting seed) what digest)) fun key => (K.stream (List.ofFn key) a 1).mapResult (·, seed)
/-- The price after so many queries (of all parties, without the blocks) and proofs. -/
def price (queries proofs : ℕ) : ℝ≥0∞ := (((queries + 3 * (proofs + 1)) * (2 * (proofs + 1)) + (proofs + 2) : ℕ) : ℝ≥0∞) / 2 ^ 256
end SeedPlan
namespace SeedPlan
variable {Job A B : Type} (K : SeedPlan Job)
def lead {L : Type} : List (SeedStep L) → ℕ
  | .leaf _ :: rest => lead rest + 1
  | _ => 0
def recipe (what : Option (A ⊕ B) → Job) (n : List (SeedNote (A ⊕ B) K.Label)) (b : ℕ) : SeedRecipe K.Label := let ns := n.filterMap (·.step); let calls := n.filterMap (·.called)
  if ns.countP (·.isRoot) ≤ calls.countP (·.isLeft) then .ask (K.file (what calls.head?)) fun d => .root (.inner ⟨kept ns, K.name 0, fun held => K.beside (held.headD []) (what calls.head?) d⟩
    (.read (leavesUnder K.toSeedLayout K.name (kept ns + 1) 0 (digestsFor b 0))))
  else .read (leavesUnder K.toSeedLayout K.name (kept ns - 1) (lead ns) (digestsFor b (lead ns)))
@[reducible] def derivation (what : Option (A ⊕ B) → Job) : Derivation (A ⊕ B) := { K.toSeedLayout with recipe := K.recipe what }

def Tidy (ns : List (SeedStep K.Label)) : Prop := ParentsFirst ns ∧ (∀ u ∈ ns.filterMap (·.node), u.parent < kept ns ∧ (u.parent + 1 = kept ns → ∃ i < lead ns, u.label = K.name i)) ∧
  ((ns.filterMap (·.node)).map fun u => (u.parent, u.label)).Nodup
variable {K}
theorem Tidy.root {ns} (h : K.Tidy ns) : K.Tidy (.root :: ns) := by
  have e : kept (.root :: ns) = kept ns + 1 := kept_cons ..
  exact ⟨⟨nofun, h.1⟩, fun u m => have := (h.2.1 u m).1; ⟨by omega, by omega⟩, h.2.2⟩
theorem Tidy.new {ns} (h : K.Tidy ns) {q x} (e : q + 1 = kept ns) {s : SeedStep K.Label} (is : s.node = some ⟨q, K.name (lead ns), x⟩) :
    ParentsFirst (s :: ns) ∧ (((s :: ns).filterMap (·.node)).map fun u => (u.parent, u.label)).Nodup := by
  rw [List.filterMap_cons_some is]
  refine ⟨⟨fun _ k => Option.some.inj (is.symm.trans k) ▸ (Nat.lt_succ_self q).trans_eq e, h.1⟩, List.nodup_cons.2 ⟨fun m => ?_, h.2.2⟩⟩
  obtain ⟨u, m, k⟩ := List.mem_map.1 m
  obtain ⟨a, b⟩ := Prod.mk.inj k
  obtain ⟨i, lt, l⟩ := (h.2.1 u m).2 ((congrArg (· + 1) a).trans e)
  exact lt.ne (K.name.injective (l.symm.trans b))
theorem Tidy.inner {ns} (h : K.Tidy ns) (x) : K.Tidy (.inner ⟨kept ns, K.name 0, x⟩ :: .root :: ns) := by
  have e : kept (.root :: ns) = kept ns + 1 := kept_cons ..
  have e' : kept (.inner ⟨kept ns, K.name 0, x⟩ :: .root :: ns) = kept (.root :: ns) + 1 := kept_cons ..
  obtain ⟨a, b⟩ := h.root.new e.symm (s := .inner ⟨kept ns, K.name 0, x⟩) rfl
  refine ⟨a, fun u m => ?_, b⟩
  have : u.parent < kept ns + 1 := by
    rcases List.mem_cons.1 m with rfl | m
    exacts [Nat.lt_succ_self _, (h.2.1 u m).1.trans (Nat.lt_succ_self _)]
  exact ⟨by omega, by omega⟩
theorem under_succ (q j m) : ((leavesUnder K.toSeedLayout K.name q j (m + 1)).map SeedStep.leaf).reverse = .leaf ⟨q, K.name (j + m), fun _ => []⟩ :: ((leavesUnder K.toSeedLayout K.name q j m).map .leaf).reverse := by
  simp [leavesUnder, List.range_succ]
theorem lead_under (q j ns) : ∀ m, lead (((leavesUnder K.toSeedLayout K.name q j m).map .leaf).reverse ++ ns) = lead ns + m
  | 0 => rfl
  | m + 1 => by rw [under_succ, List.cons_append, lead, lead_under q j ns m]; rfl
theorem kept_under {L : Type} (l : List (SeedNode L)) (ns) : kept ((l.map .leaf).reverse ++ ns) = kept ns := by rw [kept, (leaf_counts ..).1, (leaf_counts ..).2.1]; rfl
theorem Tidy.leaves {ns} (h : K.Tidy ns) {q} (e : q + 1 = kept ns) : ∀ m, K.Tidy (((leavesUnder K.toSeedLayout K.name q (lead ns) m).map .leaf).reverse ++ ns)
  | 0 => h
  | m + 1 => by
    have t := leaves h e m
    have l := lead_under (K := K) q (lead ns) ns m
    have k := kept_under (leavesUnder K.toSeedLayout K.name q (lead ns) m) ns
    rw [under_succ, List.cons_append, ← l]
    generalize ((leavesUnder K.toSeedLayout K.name q (lead ns) m).map SeedStep.leaf).reverse ++ ns = ms at t k
    have e' : kept (.leaf ⟨q, K.name (lead ms), fun _ => []⟩ :: ms) = kept ms := kept_cons ..
    obtain ⟨a, b⟩ := t.new (e.trans k.symm) (s := .leaf ⟨q, K.name (lead ms), fun _ => []⟩) rfl
    refine ⟨a, fun u m => ?_, b⟩
    rw [e']
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨(Nat.lt_succ_self q).trans_eq (e.trans k.symm), fun _ => ⟨_, Nat.lt_succ_self _, rfl⟩⟩
    · exact ⟨(t.2.1 u m).1, fun z => ((t.2.1 u m).2 z).imp fun _ y => ⟨y.1.trans (Nat.lt_succ_self _), y.2⟩⟩
theorem digests_pos (b j) : 0 < digestsFor b j := by unfold digestsFor; split_ifs <;> omega
theorem bias_le (b j) : (SeedNote.read b (digestsFor b j) : SeedNote A B).bias + 1 / ((j + digestsFor b j + 1) * 2 ^ 256 : ℕ) ≤ 1 / ((j + 1) * 2 ^ 256 : ℕ) :=
  (add_le_add (spare (2 ^ 256) b j (Nat.one_lt_two_pow (by decide))) le_rfl).trans (tail_le _ (Nat.lt_add_of_pos_right (digests_pos b j)))
variable (K) in
def Good (n : List (SeedNote (A ⊕ B) K.Label)) : Prop := let ns := n.filterMap (·.step); let roots := ns.countP (·.isRoot)
  K.Tidy ns ∧ ns.countP (·.isInner) = roots ∧ n.countP (·.isForLabel) = roots ∧ roots ≤ (n.filterMap (·.called)).countP (·.isLeft) + 1 ∧
    (n.map (·.bias)).sum + 1 / ((lead ns + 1) * 2 ^ 256 : ℕ) ≤ (roots + 1 : ℕ) / 2 ^ 256
theorem opened {C L : Type} (u : SeedNode L) (f d) (n : List (SeedNote C L)) : let m := SeedNote.made (.inner u) :: .made .root :: .askedForLabel f d :: n
    (m.filterMap (·.step)).countP (·.isRoot) = (n.filterMap (·.step)).countP (·.isRoot) + 1 ∧ (m.filterMap (·.step)).countP (·.isInner) = (n.filterMap (·.step)).countP (·.isInner) + 1 ∧
      m.countP (·.isForLabel) = n.countP (·.isForLabel) + 1 ∧ m.filterMap (·.called) = n.filterMap (·.called) := by
  simp [List.filterMap, SeedNote.step, SeedNote.called, SeedNote.isForLabel, SeedStep.isRoot, SeedStep.isInner]
theorem Good.step {what : Option (A ⊕ B) → Job} {n after b} (h : K.Good n) (l : RecipeLeaves b after (K.recipe what n b) n) : K.Good after := by
  obtain ⟨t, c, d, g, r⟩ := h
  by_cases e : (n.filterMap (·.step)).countP (·.isRoot) ≤ (n.filterMap (·.called)).countP (·.isLeft)
  · obtain ⟨x, v, -, rfl⟩ := (congrArg (RecipeLeaves b after · n) (if_pos e)).mp l
    unfold Good
    simp only [read_facts, leaf_counts, lead_under, under_length]
    simp only [opened]
    refine ⟨(t.inner _).leaves ((kept_cons ..).trans (congrArg (· + 1) (kept_cons ..))).symm _, congrArg (· + 1) c, congrArg (· + 1) d, Nat.succ_le_succ e, ?_⟩
    have z := bias_le (A := A ⊕ B) (B := K.Label) b 0
    calc _ = (n.map (·.bias)).sum + _ := by simp only [List.map_cons, List.sum_cons, SeedNote.bias, zero_add]; rw [add_comm _ (List.sum _), add_assoc]; exact congrArg (fun j => _ + (_ + 1 / (((j + 1) * 2 ^ 256 : ℕ) : ℝ≥0∞))) (Nat.zero_add _)
      _ ≤ _ := add_le_add (le_self_add.trans r) z
      _ = _ := by rw [Nat.zero_add, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.add_div, ← Nat.cast_add_one]
  · obtain ⟨v, -, rfl⟩ := (congrArg (RecipeLeaves b after · n) (if_neg e)).mp l
    unfold Good
    simp only [read_facts, leaf_counts, lead_under, under_length]
    refine ⟨t.leaves (by rw [kept]; omega) _, c, d, g, le_trans ?_ r⟩
    rw [add_comm _ (List.sum _), add_assoc]
    exact add_le_add le_rfl (bias_le ..)
theorem keeps {what : Option (A ⊕ B) → Job} {n} (w : (K.derivation what).Writes n) : K.Good n := by
  induction w with
  | start => exact ⟨⟨trivial, nofun, .nil⟩, rfl, rfl, Nat.zero_le _, show (0 : ℝ≥0∞) + 1 / ((0 + 1) * 2 ^ 256 : ℕ) ≤ (0 + 1 : ℕ) / 2 ^ 256 by simp only [zero_add, one_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, le_refl]⟩
  | call _ _ h => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (Nat.succ_le_succ (List.Sublist.countP_le (List.sublist_cons_self ..))), (congrArg (· + _) (zero_add _)).trans_le h.2.2.2.2⟩
  | asked _ _ _ h => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (congrArg (· + _) (zero_add _)).trans_le h.2.2.2.2⟩
  | drew _ _ l h => exact h.step l
theorem costs {I : Interface} (K : SeedPlan Job) (what) (limits : Limits I.Mode) (start batch : ℕ) :
    (K.derivation what).Costs limits start batch 0 (price (limits.queries + start + limits.batches * batch) limits.batches) :=
  ⟨limits.batches + 1, (limits.batches + 2 : ℕ) / 2 ^ 256, .inr ⟨limits.batches + 1, limits.batches + 1, fun n w few _ => by
    obtain ⟨t, c, d, g, r⟩ := keeps w
    replace g := g.trans (Nat.succ_le_succ few)
    exact ⟨t.1, ⟨t.2.2, g, c ▸ g⟩, d ▸ g, (le_self_add.trans r).trans (ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.succ_le_succ g)) _)⟩, by
      rw [show (K.derivation what).rootBits = 256 from K.long, sharedError, price, ← ENNReal.add_div, ← mul_div_assoc, ← ENNReal.add_div, Limits.allQueries]
      refine le_of_eq (congrArg (· / _) ?_); push_cast; ring⟩⟩
theorem run_query (x) (k : _ → RandomizedOracleAlgorithm α) (h : Hash) : (RandomizedOracleAlgorithm.query x k).run h = (k (h x)).run h := rfl
theorem run_sample (b) (k : _ → RandomizedOracleAlgorithm α) (h : Hash) : (RandomizedOracleAlgorithm.sample b k).run h = (PMF.uniformOfFintype _).bind fun r => (k r).run h := rfl
theorem blocks_run (key : BitString) (h : Hash) : ∀ m j, (K.blocks key j m).run h = PMF.pure fun i : Fin m => h (K.input key (K.name (j + i)) [])
  | 0, _ => congrArg PMF.pure (Subsingleton.elim ..)
  | m + 1, j => by
    rw [blocks, run_query, VerifiableInference.run_bind, blocks_run key h m, PMF.pure_bind, run_done]
    exact congrArg _ (funext fun i => i.cases rfl fun i => by rw [Fin.cons_succ, Fin.val_succ, add_assoc, add_comm 1])
theorem hashAll_run {C : Type} (D : Derivation C) (held) (h : Hash) : ∀ l, (D.hashAll held l).run h = PMF.pure fun i => h (D.inputAt held l[i])
  | [] => congrArg PMF.pure (funext fun i => i.elim0)
  | _ :: l => by
    rw [Derivation.hashAll, run_query, VerifiableInference.run_bind, hashAll_run D held h l, PMF.pure_bind, run_done]
    exact congrArg _ (funext fun i => i.cases rfl fun i => rfl)
theorem follow_read {C : Type} (D : Derivation C) (b l held n) (h : Hash) : (D.follow b (.read l) held n).run h =
    let v := D.valueOf b fun i : Fin l.length => h (D.inputAt held l[i]); PMF.pure (v, held, notesAfterRead b v l n) := by
  rw [Derivation.follow, VerifiableInference.run_bind, hashAll_run, PMF.pure_bind, run_done]
theorem number_congr {m m' : ℕ} (e : m = m') {f g} (same : ∀ i a b, f ⟨i, a⟩ = g ⟨i, b⟩) : (K.number m f : ℕ) = K.number m' g := by
  subst e; rw [show f = g from funext fun i => same i i.2 i.2]
def mark {L : Type} (n : List (SeedNote (A ⊕ B) L)) : ℕ × ℕ × List (A ⊕ B) := (kept (n.filterMap (·.step)), (n.filterMap (·.step)).countP (·.isRoot), n.filterMap (·.called))
theorem mark_read {L : Type} (b v l) (n : List (SeedNote (A ⊕ B) L)) : mark (notesAfterRead b v l n) = mark n := by simp only [mark, read_facts, kept_under, leaf_counts]
theorem streams (what : Option (A ⊕ B) → Job) (h : Hash) (pre : List BitString) (key) {m : ℕ × ℕ × List (A ⊕ B)} (x : m.1 = pre.length + 1) (y : m.2.1 = m.2.2.countP (·.isLeft) + 1) :
    ∀ (a : RandomizedOracleAlgorithm α) (n : List (SeedNote (A ⊕ B) K.Label)) (j : ℕ), mark n = m → lead (n.filterMap (·.step)) = j →
    (((K.derivation what).derive a (pre ++ [key]) n).run h).map (fun r => (r.1, r.2.1, mark r.2.2)) = ((K.stream key a j).run h).map (·, pre ++ [key], m)
  | .done _, _, _, rfl, _ => by simp only [Derivation.derive, stream, run_done, PMF.pure_map]
  | .query _ k, _, _, e, l => streams what h pre key x y (k _) _ _ e l
  | .sample b k, n, _, rfl, rfl => by
    rw [Derivation.derive, show (K.derivation what).recipe n b = _ from if_neg (Nat.not_le.2 ((Nat.lt_succ_self _).trans_eq y.symm)), stream, VerifiableInference.run_bind, VerifiableInference.run_bind, blocks_run, PMF.pure_bind,
      follow_read, PMF.pure_bind]
    refine (streams what h pre key x y (k _) _ _ (mark_read ..) ((congrArg lead (read_facts ..).1).trans (lead_under ..))).trans ?_
    congr 4
    refine Fin.ext (congrArg (· % _) (number_congr (under_length ..) fun i _ _ => congrArg h ?_))
    have : kept (n.filterMap (·.step)) - 1 = pre.length := Nat.sub_eq_of_eq_add x
    simp [Derivation.inputAt, leavesUnder, this]
theorem jobs (what : Option (A ⊕ B) → Job) (h : Hash) (pre : List BitString) (a : RandomizedOracleAlgorithm α) (n : List (SeedNote (A ⊕ B) K.Label))
    (x : (mark n).1 = pre.length) (y : (mark n).2.1 = (mark n).2.2.countP (·.isLeft)) :
    (((K.derivation what).derive (.sample 0 fun _ => a) pre n).run h).map (fun r => (r.1, r.2.1.headD [], r.2.1.length, mark r.2.2)) =
      ((K.job (what (mark n).2.2.head?) (fun seed => (pre ++ [seed]).headD []) a).run h).map fun r => (r.1, (pre ++ [r.2]).headD [], pre.length + 2, pre.length + 2, (mark n).2.1 + 1, (mark n).2.2) := by
  rw [Derivation.derive, show (K.derivation what).recipe n 0 = _ from if_pos y.le, job, VerifiableInference.run_bind, Derivation.follow, run_query, Derivation.follow, run_sample, run_query, run_sample, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [Derivation.follow, run_query, run_query, follow_read, PMF.pure_bind, RandomizedOracleAlgorithm.run_mapResult, PMF.map_comp]
  dsimp only
  generalize (List.range K.rootBits).map r.val.testBit = seed
  have e : (pre ++ [seed]).getD (kept (n.filterMap (·.step))) [] = seed := by rw [show kept _ = pre.length from x]; simp
  rw [Derivation.inputAt, e]
  refine .trans (PMF.map_comp (fun r : α × List BitString × (K.derivation what).Notes => (r.1, r.2.1, mark r.2.2)) _ (fun r : α × List BitString × ℕ × ℕ × List (A ⊕ B) => (r.1, r.2.1.headD [], r.2.1.length, r.2.2))).symm ((congrArg _ (streams what h (pre ++ [seed]) _ (m := (pre.length + 2, (mark n).2.1 + 1, (mark n).2.2))
    (by rw [List.length_append]; rfl) (congrArg (· + 1) y) a _ 1 ((mark_read ..).trans ?_) ?_)).trans ((PMF.map_comp ..).trans ?_))
  · exact Prod.ext ((kept_cons ..).trans (congrArg (· + 1) ((kept_cons ..).trans (congrArg (· + 1) x)))) (Prod.ext (by simp only [mark, opened]) rfl)
  · rw [(read_facts ..).1, lead_under]; rfl
  · refine congrArg (PMF.map · _) (funext fun v => ?_)
    exact Prod.ext rfl (Prod.ext (by cases pre <;> rfl) (Prod.ext (by simp only [Function.comp, List.length_append, List.length_singleton]) rfl))
theorem stream_map {β : Type} (f : α → β) (key) (h : Hash) : ∀ (a : RandomizedOracleAlgorithm α) j, (K.stream key (a.bind fun v => .done (f v)) j).run h = ((K.stream key a j).run h).map f
  | .done _, _ => by simp only [RandomizedOracleAlgorithm.bind, stream, run_done, PMF.pure_map]
  | .query _ k, _ => stream_map f key h (k _) _
  | .sample _ k, _ => by
    rw [RandomizedOracleAlgorithm.bind, stream, stream, VerifiableInference.run_bind, VerifiableInference.run_bind, blocks_run, PMF.pure_bind, PMF.pure_bind]
    exact stream_map f key h (k _) _
theorem job_map {β : Type} (f : α → β) (what lasting) (h : Hash) (a : RandomizedOracleAlgorithm α) : (K.job what lasting (a.bind fun v => .done (f v))).run h = ((K.job what lasting a).run h).map fun r => (f r.1, r.2) := by
  simp only [job, run_query, run_sample, RandomizedOracleAlgorithm.run_mapResult, stream_map, PMF.map_bind, PMF.map_comp]; rfl
theorem stream_support (key) (h : Hash) : ∀ (a : RandomizedOracleAlgorithm α) j, ∀ v ∈ ((K.stream key a j).run h).support, v ∈ (a.run h).support
  | .done _, _, _, m => m
  | .query _ k, _, _, m => stream_support key h (k _) _ _ m
  | .sample _ k, _, _, m => by
    rw [stream, VerifiableInference.run_bind, blocks_run, PMF.pure_bind] at m
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, stream_support key h (k _) _ _ m⟩
theorem job_support {what lasting} {h : Hash} {a : RandomizedOracleAlgorithm α} {v} (m : v ∈ ((K.job what lasting a).run h).support) : v.1 ∈ (a.run h).support := by
  rw [job, run_query, run_sample] at m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [run_query, RandomizedOracleAlgorithm.run_mapResult] at m
  obtain ⟨_, k, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact stream_support _ _ _ _ _ k
end SeedPlan
end KL
