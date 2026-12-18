-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterSpine.lean: a digest that hangs on a fresh salt by a short chain misses a list, under any table of given answers. After KL/KeysGuess. -/
import KL.AfterBase
import KL.KeysGuess
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
open VerifiableInference Prob Ride Counted Function
open Kits (expect_more)
open Keys (Within one_digest some_of climbed digestBytes_injective)
open HashCore.Hide.Twin2 (tagged_use)
open HashCore (bitsOfBytes bitsOfBytes_injective)
open HashCore.ZK (lrun Ans)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "δ" => (1 / 2 ^ 256 : ℝ≥0∞)
variable {Ω ι : Type} {h : Hash}
def chained : BitString → List (Digest → BitString) → DA Digest
  | x, [] => .query x .done
  | x, f :: l => .query x fun d => chained (f d) l
theorem chained_more (f) : ∀ l x, (chained x (l ++ [f])).evaluate h = h (f ((chained x l).evaluate h))
  | [], _ => rfl
  | _ :: l, _ => chained_more f l _
theorem chain_rare {Z : List Digest} {N : ℕ} (short : Z.length ≤ N) : ∀ fs x l T, (∀ f ∈ fs, Injective f) → Within T l → x ∉ l → l.length + fs.length ≤ N →
    eventProbability (lrun ((chained x fs).asExperimentStep.bind fun c => .done (decide (c ∈ Z))) T) {true} ≤ (fs.length + 1 : ℕ) * (N * δ)
  | [], x, l, T, _, w, new, n => by
    erw [Keys.fresh w new]; rw [List.length_nil, Nat.zero_add, Nat.cast_one, one_mul]
    exact (event_map' _ (fun d => decide (d ∈ Z)) _).trans_le ((event_mono _ fun d _ m => by exact ⟨d, of_decide_eq_true m, rfl⟩).trans
      ((some_of (Fits := fun y => {d | y = d}) (fun y => one_digest fun _ u _ v => u.symm.trans v) Z).trans (mul_le_mul_left (Nat.cast_le.2 short) _)))
  | f :: fs, x, l, T, one, w, new, n => by
    erw [Keys.fresh w new, event_bind]
    let B : Set Digest := {d | ∃ y ∈ x :: l, y = f d}
    have few : eventProbability (unif Digest) B ≤ N * δ := (some_of (Fits := fun y => {d | y = f d}) (fun y => one_digest fun _ u _ v => one f (.head _) (u.symm.trans v)) _).trans (mul_le_mul_left (Nat.cast_le.2 (by simp at n ⊢; omega)) _)
    refine (expect_more (g := B.indicator 1) (c := (fs.length + 1 : ℕ) * (N * δ)) fun d _ => ?_).trans ((add_le_add_left ((event_eq ..).symm.trans_le few) _).trans_eq (by simp [add_mul, add_comm]))
    by_cases c : d ∈ B; · exact (event_le_one ..).trans (by simp [c])
    exact (chain_rare short fs _ (x :: l) _ (fun g m => one g (.tail _ m)) (fun y n => (update_of_ne (not_or.1 (mt List.mem_cons.2 n)).1 ..).trans (w y (not_or.1 (mt List.mem_cons.2 n)).2)) (fun m => c ⟨_, m, rfl⟩) (by simp at n ⊢; omega)).trans le_add_self
/-- The first input by its salt, and the further ones by the answer before. -/
abbrev Thread : Type := (Bytes → BitString) × List (Digest → BitString)
def Thread.Fine (y : Thread) (n : ℕ) : Prop := (∀ s s', s.length = 32 → s'.length = 32 → y.1 s = y.1 s' → s = s') ∧ (∀ f ∈ y.2, Injective f) ∧ y.2.length ≤ n
def Thread.last (y : Thread) (h : Hash) (salt : Bytes) : Digest := (chained (y.1 salt) y.2).evaluate h
def Thread.more (y : Thread) (f : Digest → BitString) : Thread := (y.1, y.2 ++ [f])
theorem Thread.Fine.more {y : Thread} {n f} (k : y.Fine n) (one : Injective f) : (y.more f).Fine (n + 1) := ⟨k.1, List.forall_mem_append.2 ⟨k.2.1, List.forall_mem_singleton.2 one⟩, by simpa [Thread.more] using k.2.2⟩
/-- From the first leaf to the root. -/
def spine (shape : TreeShape) (word : ℕ → Bytes) (salts : ℕ → Bytes) : DA Thread := do
  pure (fun s => ((shape.rule.hash 0 s (word 0)).inputs fun _ => default).headD [], (← Keys.beside shape fun p => (salts p, word p)).map fun b d => bitsOfBytes (digestBytes d ++ b))
theorem spine_facts {shape : TreeShape} {name : ℕ} {leaves} (k : Salted (name, shape, leaves)) (word salts) : Few (spine shape word salts) (2 ^ 41) (·.Fine 41) ∧
    ∀ s, ((shape.build fun p => (update salts 0 s p, word p)).evaluate h).root = digestBytes (((spine shape word salts).evaluate h).last h s) := by
  obtain ⟨tree, padded, e⟩ : ∃ tree padded, shape.rule = .salted tree padded := by have := k.1; cases e : shape.rule <;> simp_all [LeafRule.saltLength]
  have small : shape.leaves ≤ 2 ^ 40 := k.2.2.2.1
  refine ⟨step (Keys.few_beside k.1 _) (fun bs u => done ⟨fun s s' _ _ v => ?_, List.forall_mem_map.2 fun b _ _ _ v => digestBytes_injective (List.append_cancel_right (bitsOfBytes_injective v)), ?_⟩) (by dsimp only; omega), fun s => ?_⟩
  · rw [e] at v
    exact List.append_cancel_left (List.append_cancel_right (List.append_cancel_right (tagged_use (by decide) (by decide) (bitsOfBytes_injective v)).2))
  · rw [List.length_map]; exact u.trans (Nat.succ_le_succ (Nat.clog_le_of_le_pow small))
  have climb : ∀ (bs : List Bytes) x, (hash x >>= (climbed · bs)).evaluate h = digestBytes ((chained (bitsOfBytes x) (bs.map fun b d => bitsOfBytes (digestBytes d ++ b))).evaluate h) := fun bs => by
    induction bs with
    | nil => exact fun _ => rfl
    | cons b bs ih => exact fun x => (evaluate_bind ..).trans (ih (digestBytes (h (bitsOfBytes x)) ++ b))
  have same : Keys.beside shape (fun p => (update salts 0 s p, word p)) = Keys.beside shape fun p => (salts p, word p) := by
    have congr {f g : ℕ → DA Bytes} (l : List ℕ) (e : ∀ p ∈ l, f p = g p) : l.mapM f = l.mapM g := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.mapM_cons, List.mapM_cons, e a (.head _), ih fun p m => e p (.tail _ m)]
    unfold Keys.beside; rw [congr _ fun p m => ?_]
    simp only [update_of_ne (show p ≠ 0 by have := List.mem_range'_1.1 m; omega)]
  rw [Keys.root_beside k.2.1, same, spine, evaluate_bind h (Keys.beside ..), evaluate_pure, update_self, e]
  exact climb ..
theorem root_digest {shape : TreeShape} {name : ℕ} {leaves} (k : Salted (name, shape, leaves)) (word salts : ℕ → Bytes) : let r := ((shape.build fun p => (salts p, word p)).evaluate h).root; digestBytes (digestIn r 0) = r := by
  have := (spine_facts (h := h) k word salts).2 (salts 0); rw [update_eq_self] at this
  simp only [this, Twin2.Seals.digestIn_digestBytes]
variable [Given]
/-- An event of draws and the hash function, rare in the mean. -/
def Seldom (μ : PMF Ω) (E : Hash → Set Ω) (ε : ℝ≥0∞) : Prop := ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂law ≤ ε ∧ ∀ h, eventProbability μ (E h) ≤ g h
variable {μ : PMF Ω} {E F : Hash → Set Ω} {ε ε' : ℝ≥0∞}
theorem Seldom.mono (k : Seldom μ F ε) (sub : ∀ h, ∀ ω ∈ μ.support, ω ∈ E h → ω ∈ F h) (le : ε ≤ ε') : Seldom μ E ε' := k.imp fun _ k => ⟨k.1, k.2.1.trans le, fun h => (event_mono _ (sub h)).trans (k.2.2 h)⟩
theorem Seldom.or : Seldom μ E ε → Seldom μ F ε' → Seldom μ (fun h => E h ∪ F h) (ε + ε') := fun ⟨f, a, b, c⟩ ⟨g, a', b', c'⟩ =>
  ⟨_, a.add a', (MeasureTheory.lintegral_add_left a _).trans_le (add_le_add b b'), fun h => (MeasureTheory.measure_union_le ..).trans (add_le_add (c h) (c' h))⟩
theorem Seldom.some [Fintype ι] {E : ι → Hash → Set Ω} (k : ∀ i, Seldom μ (E i) ε) : Seldom μ (fun h => {ω | ∃ i, ω ∈ E i h}) (Fintype.card ι * ε) := by
  choose g a b c using k
  refine ⟨fun h => ∑ i, g i h, Finset.measurable_sum _ fun i _ => a i, (MeasureTheory.lintegral_finsetSum _ fun i _ => a i).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => b i).trans_eq (nsmul_eq_mul ..)), fun h => ?_⟩
  exact (event_mono _ fun ω _ m => Set.mem_iUnion.2 m).trans ((MeasureTheory.measure_iUnion_fintype_le _ fun i => E i h).trans (Finset.sum_le_sum fun i _ => c i h))
theorem Seldom.chance {α : Type} {a : RA α} {G} (k : Seldom μ E ε) (le : ∀ h, eventProbability (a.run h) G ≤ eventProbability μ (E h)) : Chance a G ≤ ε :=
  let ⟨_, _, b, c⟩ := k; (MeasureTheory.lintegral_mono fun h => (le h).trans (c h)).trans b
theorem Seldom.of {α : Type} {a : RA α} {G} (k : Chance a G ≤ ε) (le : ∀ h, eventProbability μ (E h) ≤ eventProbability (a.run h) G) : Seldom μ E ε := ⟨_, FlashProve.Proof.measurable_run G a, k, le⟩
theorem within : Within table (Given.list.map Prod.fst) := fun _ n => by_contra fun m => n (held.1 m)
/-- **The end of a thread misses a list** that was found without its salt. -/
theorem thread_rare {a : RA Ω} (quiet : a.QueryBound 0) {set : Ω → Bytes → Ω} (anew : lawOf a = (lawOf a).bind fun ω => (lawOf (drawBytes 32)).map (set ω)) (d : Ω → DA (Thread × List Digest)) {q s}
    (few : ∀ ω, Few (d ω) q fun y => y.1.Fine 42 ∧ y.2.length ≤ s) (k : ∀ h, ∀ ω ∈ (lawOf a).support, ∀ salt, salt.length = 32 → set ω salt ∈ E h → let y := (d ω).evaluate h; y.1.last h salt ∈ y.2) :
    Seldom (lawOf a) E ((44 * (size + q + s + 42) : ℕ) * δ) := by
  let N := size + q + s + 42
  let rest (y : Thread × List Digest) : RA Bool := if y.1.Fine 42 ∧ y.2.length ≤ s then (drawBytes 32).bind fun salt => (chained (y.1.1 salt) y.1.2).asExperimentStep.bind fun c => .done (decide (c ∈ y.2)) else .done false
  let pre := a.bind fun ω => (d ω).asExperimentStep
  refine .of (a := (Keys.logged pre (Given.list.map Prod.fst)).bind fun r => rest r.1) (G := {true}) ?_ fun h => ?_
  · rw [prob_eq_lrun]
    refine Keys.after (N := size + q) (fun r T w n => ?_) _ _ _ (0 + q) (ManyProofsKit.qb_bind quiet fun _ => FewAlg.queryBound (few _)) within (by simp [size])
    simp only [rest]; split; swap; · exact event_none fun _ m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun
    obtain ⟨⟨one, each, short⟩, small⟩ := ‹_ ∧ _›
    let B : Set Bytes := {salt | ∃ y ∈ r.2, y = r.1.1.1 salt}
    have hit : eventProbability (lawOf (drawBytes 32)) B ≤ N * δ := (some_of (Fits := fun y => {salt | y = r.1.1.1 salt}) (fun y => (Twin.drawBytes_le fun _ u _ v a b => one _ _ a b (u.symm.trans v)).trans_eq (by norm_num)) _).trans
      (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
    have law n (k : Bytes → RA Bool) : lrun ((drawBytes n).bind k) T = (lawOf (drawBytes n)).bind fun salt => lrun (k salt) T := by rw [Twin.lawOf_drawBytes, PMF.bind_map]; rfl
    rw [law, event_bind]
    refine (expect_more (g := B.indicator 1) (c := (43 : ℕ) * (N * δ)) fun salt _ => ?_).trans ((add_le_add_left ((event_eq ..).symm.trans_le hit) _).trans_eq (by simp only [N]; push_cast; ring))
    by_cases c : salt ∈ B; · exact (event_le_one ..).trans (by simp [c])
    exact ((chain_rare (N := N) (by omega) _ _ r.2 T each w (fun m => c ⟨_, m, rfl⟩) (by omega)).trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)).trans le_add_self
  rw [Ride.run_bind, show (fun r : _ × _ => (rest r.1).run h) = (fun y => (rest y).run h) ∘ Prod.fst from rfl, ← PMF.bind_map, Keys.logged_run, Ride.run_bind, run_quiet h (fun _ _ => false) _ quiet]
  simp only [run_step, PMF.bind_bind, PMF.pure_bind]
  conv_lhs => rw [anew]
  rw [event_bind, event_bind]
  refine expect_mono_support _ fun ω m => ?_
  simp only [rest, if_pos (Keys.few_at (few ω)), Ride.run_bind, run_step, PMF.pure_bind, run_quiet h (fun _ _ => false) _ (Twin2.drawBytes_quiet 32)]
  exact (event_map' ..).trans_le (le_of_le_of_eq (event_mono _ fun salt u v => by exact decide_eq_true (k h ω m salt (length_of_drawBytes u) v)) (event_map' _ (fun x => decide (((d ω).evaluate h).1.last h x ∈ ((d ω).evaluate h).2)) {true}).symm)
theorem Thread.Fine.mono {y : Thread} {n} (k : y.Fine n) : y.Fine (n + 1) := ⟨k.1, k.2.1, k.2.2.trans (Nat.le_succ n)⟩
theorem each_anew {n} {α : Fin n → Type} {β : Type} {f : ∀ i, RA (α i)} (j) {ν : PMF β} {set : α j → β → α j} (e : (f j).run h = ((f j).run h).bind fun a => ν.map (set a)) :
    (RandomizedOracleAlgorithm.each f).run h = ((RandomizedOracleAlgorithm.each f).run h).bind fun g => ν.map fun b => update g j (set (g j) b) := by
  conv_rhs => rw [each_first (g := f) j fun _ _ => rfl]
  conv_lhs => rw [each_first (g := f) j fun _ _ => rfl, e]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, update_self, update_idem]
  exact congrArg _ (funext fun a => PMF.bind_comm ..)
theorem salt_anew {α : Type} (a : RA α) {trees leaves i} (m : i ∈ List.range 8 ×ˢ List.range trees ×ˢ List.range leaves) : lawOf (withSalts a trees leaves 32) = (lawOf (withSalts a trees leaves 32)).bind fun r => (lawOf (drawBytes 32)).map fun s => (r.1, update r.2 i s) := by
  rw [drawn_withSalts]; conv_lhs => rw [saltLaw, tableOver_fresh m, ← saltLaw, ite_self]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
/-- The price of one thread, after this many queries, against a list as long as the table. -/
def strand (once size : ℕ) : ℕ := 44 * (size + (4 * once + 2 ^ 42) + (size + 1) + 42)
theorem list_anew {n m} (lt : m < n) : lawOf (drawList n 32) = (lawOf (drawList n 32)).bind fun a => (lawOf (drawBytes 32)).map (update a m) := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [Kits.drawList_succ]
    by_cases e : m = n
    · subst e; simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, update_idem, PMF.bind_const]
    conv_lhs => rw [ih (by omega)]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, update_comm e]
    exact congrArg _ (funext fun _ => PMF.bind_comm ..)
end FlashProve.Compiler.Star.At
