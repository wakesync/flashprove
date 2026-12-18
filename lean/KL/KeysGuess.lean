-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysGuess.lean: the statement of a renewed copy can't be foretold. -/
import KL.KeysLinked
import KL.KeysBare
import KL.KeysToyRun
import KL.KitsEnds
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Ride Counted Function
open Star hiding k
open Kits hiding k
open HashCore.Hide.Twin2 (tagged_use)
open HashCore (bitsOfBytes bitsOfBytes_injective)
open HashCore.ZK (lrun askL Ans prob_eq_lrun)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "δ" => (1 / 2 ^ 256 : ℝ≥0∞)
variable {α β : Type} {h : Hash}
theorem digestBytes_injective : Injective digestBytes := HashCore.Hide.Twin2.Proof.digestBytes_injective
/-! ## Runs with the list of their inputs -/
def logged : RA α → List BitString → RA (α × List BitString)
  | .done a, l => .done (a, l)
  | .sample n k, l => .sample n fun i => logged (k i) l
  | .query y k, l => .query y fun d => logged (k d) (y :: l)
theorem logged_bind (f : α → RA β) : ∀ (a : RA α) l, logged (a.bind f) l = (logged a l).bind fun r => logged (f r.1) r.2
  | .done _, _ => rfl
  | .sample _ k, l => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun i => logged_bind f (k i) l)
  | .query y k, _ => congrArg (RandomizedOracleAlgorithm.query y) (funext fun d => logged_bind f (k d) _)
theorem logged_run : ∀ (a : RA α) l, ((logged a l).run h).map (·.1) = a.run h
  | .done _, _ => PMF.pure_map ..
  | .sample _ k, l => (PMF.map_bind ..).trans (congrArg _ (funext fun i => logged_run (k i) l))
  | .query _ k, _ => logged_run (k _) _
theorem logged_in {ok} : ∀ {a : RA α} {l r}, Avoids h ok a → r ∈ ((logged a l).run h).support → r.1 ∈ (a.run h).support ∧ l ⊆ r.2 ∧ ∀ y ∈ r.2, y ∈ l ∨ ok y
  | .done _, _, _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨(PMF.mem_support_pure_iff ..).2 rfl, fun _ => id, fun _ => .inl⟩
  | .sample _ _, _, _, u, m => let ⟨i, v, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (logged_in (u i) m).imp_left fun w => (PMF.mem_support_bind_iff ..).2 ⟨i, v, w⟩
  | .query _ _, _, _, u, m => have k := logged_in u.2 m; ⟨k.1, fun _ c => k.2.1 (.tail _ c), fun y c => (k.2.2 y c).elim (fun c => (List.mem_cons.1 c).elim (fun e => .inr (e ▸ u.1)) .inl) .inr⟩
theorem avoids_all : ∀ a : RA α, Avoids h (fun _ => True) a
  | .done _ => trivial
  | .sample _ k => fun i => avoids_all (k i)
  | .query _ k => ⟨trivial, avoids_all (k _)⟩
/-- The table holds no answer outside the list. -/
def Within (T : Ans) (l : List BitString) : Prop := ∀ y ∉ l, T y = none
theorem Within.ask {T l} (k : Within T l) (y) : ∀ z ∈ (askL T y).support, Within z.2 (y :: l) := fun z m x n => by
  have ⟨a, b⟩ := not_or.1 (mt List.mem_cons.2 n)
  unfold askL at m; split at m
  · cases (PMF.mem_support_pure_iff ..).1 m; exact k x b
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact (update_of_ne a ..).trans (k x b)
theorem after {rest : α × List BitString → RA β} {E ε N} (k : ∀ r T, Within T r.2 → r.2.length ≤ N → eventProbability (lrun (rest r) T) E ≤ ε) :
    ∀ (a : RA α) l T q, a.QueryBound q → Within T l → l.length + q ≤ N → eventProbability (lrun ((logged a l).bind rest) T) E ≤ ε
  | .done _, _, _, _, _, w, n => k _ _ w (le_self_add.trans n)
  | .sample _ a, _, _, _, b, w, n => (event_bind ..).trans_le ((expect_mono _ fun i => after k (a i) _ _ _ (b i) w n).trans_eq (expect_const ..))
  | .query _ _, _, _, 0, b, _, _ => b.elim
  | .query y a, _, _, q + 1, b, w, n => (event_bind ..).trans_le ((expect_mono_support _ fun z m => after k (a _) _ _ q (b _) (w.ask y z m) (by simp; omega)).trans_eq (expect_const ..))
theorem one_digest {E : Set Digest} (one : ∀ a ∈ E, ∀ b ∈ E, a = b) : eventProbability (unif Digest) E ≤ δ := by
  obtain rfl | ⟨a, m⟩ := E.eq_empty_or_nonempty; · simp [eventProbability]
  exact (event_mono _ (F := {a}) fun b _ u => one b u a m).trans_eq ((PMF.toOuterMeasure_apply_singleton ..).trans (by simp only [PMF.uniformOfFintype_apply, Digest, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div]; norm_cast))
theorem some_of {Ω : Type} {μ : PMF Ω} {Fits : α → Set Ω} {c} (one : ∀ y, eventProbability μ (Fits y) ≤ c) : ∀ l : List α, eventProbability μ {ω | ∃ y ∈ l, ω ∈ Fits y} ≤ l.length * c
  | [] => event_none nofun
  | y :: l => (event_mono _ (F := Fits y ∪ {ω | ∃ y ∈ l, ω ∈ Fits y}) (by rintro _ - ⟨_, m, u⟩; exact (List.mem_cons.1 m).elim (fun e => .inl (e ▸ u)) fun m => .inr ⟨_, m, u⟩)).trans
    ((MeasureTheory.measure_union_le ..).trans ((add_le_add (one y) (some_of one l)).trans_eq (by simp [add_mul, add_comm])))
theorem fresh {T l y} (w : Within T l) (new : y ∉ l) (k : Digest → RA β) : lrun (.query y k) T = (unif Digest).bind fun d => lrun (k d) (update T y (some d)) := by
  rw [lrun, askL, w y new]; exact PMF.bind_map ..
/-! ## The path from the first leaf to the root -/
def climbed : Bytes → List Bytes → DA Bytes
  | c, [] => pure c
  | c, b :: l => hash (c ++ b) >>= (climbed · l)
theorem climb_rare {W : Bytes → Prop} {N : ℕ} (rare : eventProbability (unif Digest) {d | W (digestBytes d)} ≤ N * δ) : ∀ (bs : List Bytes) x l T, Within T l → bitsOfBytes x ∉ l → l.length + bs.length ≤ N →
    eventProbability (lrun ((hash x >>= (climbed · bs)).asExperimentStep.bind fun c => .done (decide (W c))) T) {true} ≤ (bs.length + 1 : ℕ) * (N * δ)
  | [], x, l, T, w, new, n => by
    erw [fresh w new]; rw [List.length_nil, Nat.zero_add, Nat.cast_one, one_mul]
    exact (event_map' _ (fun d => decide (W (digestBytes d))) _).trans_le ((event_mono _ fun _ _ => of_decide_eq_true).trans rare)
  | b :: bs, x, l, T, w, new, n => by
    erw [fresh w new, event_bind]
    let B : Set Digest := {d | ∃ y ∈ bitsOfBytes x :: l, y = bitsOfBytes (digestBytes d ++ b)}
    have few : eventProbability (unif Digest) B ≤ N * δ := (some_of (Fits := fun y => {d | y = bitsOfBytes (digestBytes d ++ b)}) (fun y => one_digest fun _ u _ v =>
      digestBytes_injective (List.append_cancel_right (bitsOfBytes_injective (u.symm.trans v)))) _).trans (mul_le_mul_left (Nat.cast_le.2 (by simp at n ⊢; omega)) _)
    refine (expect_more (g := B.indicator 1) (c := (bs.length + 1 : ℕ) * (N * δ)) fun d _ => ?_).trans ((add_le_add_left ((event_eq ..).symm.trans_le few) _).trans_eq (by simp [add_mul, add_comm]))
    by_cases c : d ∈ B; · exact (event_le_one ..).trans (by simp [c])
    exact (climb_rare rare bs _ (bitsOfBytes x :: l) _ (fun y n => (update_of_ne (not_or.1 (mt List.mem_cons.2 n)).1 ..).trans (w y (not_or.1 (mt List.mem_cons.2 n)).2)) (fun m => c ⟨_, m, rfl⟩) (by simp at n ⊢; omega)).trans le_add_self
def up : ℕ → List Bytes → DA (List Bytes)
  | k + 1, b :: l => do pure (b :: (← up k (← levelAbove l)))
  | _, _ => pure []
theorem top_up : ∀ (k : ℕ) (c : Bytes) (l : List Bytes), top ((levelsAbove k (c :: l)).evaluate h) = (climbed c ((up k l).evaluate h)).evaluate h
  | 0, _, _ => rfl
  | k + 1, c, l => by
    have some k (l : List Bytes) : (levelsAbove k l).evaluate h ≠ [] := by cases k <;> simp [levelsAbove, evaluate_bind]
    have e : top ((levelsAbove (k + 1) (c :: l)).evaluate h) = top ((levelsAbove k ((levelAbove (c :: l)).evaluate h)).evaluate h) := by
      simp only [levelsAbove, evaluate_bind, evaluate_pure, top]; obtain ⟨_, _, e⟩ := List.exists_cons_of_ne_nil (some k _); rw [e]; rfl
    rw [e]; obtain _ | ⟨b, l⟩ := l
    · exact (top_up k c []).trans (by cases k <;> rfl)
    simp only [levelAbove, up, climbed, evaluate_bind, evaluate_pure, top_up k]
theorem few_up : ∀ (k : ℕ) (l : List Bytes), Few (up k l) l.length fun r => r.length ≤ k
  | 0, _ | _ + 1, [] => by rw [up]; exacts [done (Nat.zero_le _), nofun]
  | k + 1, b :: l => step (few_above l) (fun r e => step (few_up k r) (fun _ u => done (Nat.succ_le_succ u)) (by simp; omega)) (by simp; omega)
/-- What stands beside the path; it doesn't read the first leaf. -/
def beside (shape : TreeShape) (leaf : Leaves) : DA (List Bytes) := do
  let others ← (List.range' 1 (shape.leaves - 1)).mapM fun place => shape.rule.hash place (leaf place).1 (leaf place).2
  if shape.InFours then do pure ((others.take 3).flatten :: (← up (Nat.clog 2 (shape.leaves / 4)) (← levelOfFours (others.drop 3)))) else up (Nat.clog 2 shape.leaves) others
theorem root_beside {shape : TreeShape} (some : 0 < shape.leaves) (leaf) : ((shape.build leaf).evaluate h).root = (shape.rule.hash 0 (leaf 0).1 (leaf 0).2 >>= (climbed · ((beside shape leaf).evaluate h))).evaluate h := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero some.ne'
  simp only [TreeShape.build, beside, e, List.range_eq_range', List.range'_succ, List.mapM_cons, evaluate_bind, evaluate_pure, Nat.add_sub_cancel, Nat.zero_add]
  have l : (((List.range' 1 n).mapM fun place => shape.rule.hash place (leaf place).1 (leaf place).2).evaluate h).length = n := by simp
  generalize DeterministicOracleAlgorithm.evaluate h (List.mapM _ _) = o at l
  split <;> simp only [levels, evaluate_bind, evaluate_pure]; swap; · rw [top_up, List.length_cons, l]
  have four := (‹shape.InFours›).2.1; rw [e, ← l] at four
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, o⟩⟩⟩ <;> try simp at four
  have := (levelOfFours_facts h o).1
  simp only [levelOfFours, evaluate_bind, evaluate_pure, top_up, climbed, List.length_cons, this, ← l]
  simp [show (o.length + 1 + 1 + 1 + 1) / 4 = o.length / 4 + 1 by omega]
theorem few_fours : ∀ l : List Bytes, Few (levelOfFours l) (l.length / 4) fun r => r.length = l.length / 4
  | [] | [_] | [_, _] | [_, _, _] => done (by simp)
  | a :: b :: c :: d :: l => step (few_hash _) (fun _ _ => step (few_fours l) (fun _ e => done (by simp [e]; omega)) (by simp; omega)) (by simp; omega)
theorem few_beside {shape : TreeShape} (salted : shape.rule.saltLength ≠ 0) (leaf) : Few (beside shape leaf) (2 * shape.leaves) fun r => r.length ≤ Nat.clog 2 shape.leaves + 1 := by
  refine step (few_mapM (c := 1) fun _ _ => by cases e : shape.rule <;> simp [e, LeafRule.saltLength] at salted; exact few_hash _) (fun o e => ?_) (by simp; omega)
  simp only [List.length_range'] at e ⊢; split
  · exact step (few_fours _) (fun r u => step (few_up _ r) (fun _ v => done (Nat.succ_le_succ (v.trans (Nat.clog_mono_right _ (Nat.div_le_self ..))))) (by simp at u ⊢; omega)) (by simp; omega)
  · exact mono (few_up _ o) (fun _ => Nat.le_succ_of_le) (by omega)
/-! ## The guess -/
/-- That a renewed copy's statement is one of s strings, which were fixed with Q queries. -/
def guessBound (leaves Q s : ℕ) : ℝ≥0∞ := ((Nat.clog 2 leaves + 3) * (Q + 2 * leaves + Nat.clog 2 leaves + 1) + s : ℕ) * δ
/-- The input names this root. -/
def Names (l : List BitString) (root : Bytes) : Prop := ∃ y ∈ l, ∃ values, y = bitsOfBytes (tagged 9 (littleEndian 4 1 ++ root ++ values))
theorem root_rare {shape : TreeShape} (salted : shape.rule.saltLength ≠ 0) {pre : RA α} {Q} (few : pre.QueryBound Q) (leaf : α → Leaves) {leaves} (small : shape.leaves ≤ leaves) :
    VerifiableInference.Prob ((logged (pre.bind fun u => (beside shape (leaf u)).asExperimentStep.bind fun bs => .done (u, bs)) []).bind fun r => (drawBytes 32).bind fun salt =>
      (shape.rule.hash 0 salt (leaf r.1.1 0).2 >>= (climbed · (r.1.2.take (Nat.clog 2 leaves + 1)))).asExperimentStep.bind fun c => .done (decide (Names r.2 c))) {true} ≤ guessBound leaves Q 0 := by
  rw [prob_eq_lrun]
  refine after (N := Q + 2 * leaves) (fun r T w n => ?_) _ _ _ _ (ManyProofsKit.qb_bind few fun _ => qb_done (FewAlg.queryBound (few_le (mono (few_beside salted _) (fun _ _ => trivial) le_rfl) (Nat.mul_le_mul_left 2 small))) _) (fun _ _ => rfl) (Nat.zero_add _).le
  let N := Q + 2 * leaves + Nat.clog 2 leaves + 1
  obtain ⟨tree, padded, e⟩ : ∃ tree padded, shape.rule = .salted tree padded := by cases e : shape.rule <;> simp_all [LeafRule.saltLength]
  have up : (r.2.length : ℝ≥0∞) * δ ≤ N * δ := mul_le_mul_left (Nat.cast_le.2 (by omega)) _
  have rare : eventProbability (unif Digest) {d | Names r.2 (digestBytes d)} ≤ N * δ := ((some_of (Fits := fun y => {d | ∃ v, y = bitsOfBytes (tagged 9 (littleEndian 4 1 ++ digestBytes d ++ v))})
    (fun y => one_digest fun _ ⟨_, u⟩ _ ⟨_, v⟩ => digestBytes_injective (List.append_cancel_left (List.append_inj (tagged_use (by decide) (by decide) (bitsOfBytes_injective (u.symm.trans v))).2 (by simp [length_digestBytes])).1)) _).trans up)
  let input (salt : Bytes) := tagged 1 ((leaf r.1.1 0).2 ++ (if padded then List.replicate ((64 - (leaf r.1.1 0).2.length % 64) % 64) 0 else []) ++ salt ++ littleEndian 4 0 ++ littleEndian 2 (leafMark tree 0))
  let B : Set Bytes := {salt | ∃ y ∈ r.2, y = bitsOfBytes (input salt)}
  have hit : eventProbability (lawOf (drawBytes 32)) B ≤ N * δ := (some_of (Fits := fun y => {salt | y = bitsOfBytes (input salt)}) (fun y => (Twin.drawBytes_le fun _ u _ v _ _ =>
    List.append_cancel_left (List.append_cancel_right (List.append_cancel_right (tagged_use (by decide) (by decide) (bitsOfBytes_injective (u.symm.trans v))).2))).trans_eq (by norm_num)) _).trans up
  have law n (k : Bytes → RA Bool) : lrun ((drawBytes n).bind k) T = (lawOf (drawBytes n)).bind fun salt => lrun (k salt) T := by rw [Twin.lawOf_drawBytes, PMF.bind_map]; rfl
  rw [law, event_bind]
  have short := List.length_take_le (Nat.clog 2 leaves + 1) r.1.2
  refine (expect_more (g := B.indicator 1) (c := (Nat.clog 2 leaves + 2 : ℕ) * (N * δ)) fun salt _ => ?_).trans ((add_le_add_left ((event_eq ..).symm.trans_le hit) _).trans_eq (by simp only [guessBound, N]; push_cast; ring))
  by_cases c : salt ∈ B; · exact (event_le_one ..).trans (by simp [c])
  rw [e]
  exact ((climb_rare rare _ (input salt) r.2 T w (fun m => c ⟨_, m, rfl⟩) (by omega)).trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)).trans le_add_self
theorem few_at {Q : α → Prop} : ∀ {x : DA α} {n}, Few x n Q → Q (x.evaluate h)
  | .done _, _, k => k
  | .query _ n, _, k => few_at (x := n _) (k.2 _)
theorem release_bare {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once) (x u) : Only h (¬HasUse [9] ·) (A.release x u) :=
  bare.1.release (part := A.part.salted) [] _ g.stock.plain (fun _ _ _ => (g.stock.even ..).salted _) (bare (h := h)).2
theorem Store.Good.names {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once) (x) (d : A.Drawn × Salts) : ∃ values, ((A.release x d).evaluate h).namesFile 1 =
    littleEndian 4 1 ++ ((A.part.copy.2.build (A.part.copy.2.salted ((A.committer x d.1).copy [] 1) (d.2 ⟨1, 1, ·⟩))).evaluate h).root ++ values := by
  have one : A.part.copies = 1 := g.stock.plain.2.2.2
  simp only [Store.release, Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil]
  exact ⟨_, rfl⟩
/-- **The statement of a renewed copy is none of s strings that were fixed before**, but for guessBound. -/
theorem guess {A : Store} {R : A.Renewal} {trees leaves room spare opens abort once} (good : R.Good trees leaves room spare opens abort once) (x) {X : RA (A.Made × List Bytes)} {Q s} (few : X.QueryBound Q)
    (short : ∀ h, ∀ u ∈ (X.run h).support, u.2.length ≤ s) : VerifiableInference.Prob (X.bind fun u => (R.relink trees leaves x u.1).bind fun a =>
      (statementOf A.part.indexLength a.2.commitment a.2.weightsFile (a.2.namesFile 1)).asExperimentStep.bind fun M => .done (decide (M ∈ u.2))) {true} ≤ guessBound leaves Q s := by
  have g := good.later.stock; have quiet := good.first.stock.draw
  let input (a : A.Made) := bitsOfBytes (tagged 9 (a.2.namesFile 1))
  let both : RA ((A.Made × List Bytes) × A.Made) := X.bind fun u => (R.relink trees leaves x u.1).bind fun a => .done (u, a)
  let P : RA (Bool × Bool) := (logged both []).bind fun r => .query (input r.1.2) fun d => .done (decide (input r.1.2 ∈ r.2), decide (input r.1.2 ∉ r.2 ∧ digestBytes d ∈ (r.1.1.2.take s).map (·.drop 64)))
  have first : VerifiableInference.Prob P {b | b.2} ≤ s * δ := by
    rw [prob_eq_lrun]
    refine after (fun r T w _ => ?_) _ _ _ _ (ManyProofsKit.qb_bind few fun _ => qb_done (ManyProofsKit.qb_bind (withSalts_noQuery quiet ..) fun f => FewAlg.queryBound (Q := Any)
      (step (g.asks ..).1 (fun _ _ => done trivial) le_rfl)) _) (fun _ _ => rfl) le_rfl
    by_cases c : input r.1.2 ∈ r.2
    · exact event_none fun b m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; by cases (PMF.mem_support_pure_iff ..).1 m; simp [c]
    rw [fresh w c]
    refine (event_map' _ _ _).trans_le ((event_mono _ fun d _ m => ?_).trans ((some_of (Fits := fun y => {d | y = digestBytes d}) (fun y => one_digest fun _ u _ v => digestBytes_injective (u.symm.trans v))
      ((r.1.1.2.take s).map (·.drop 64))).trans (mul_le_mul_left (Nat.cast_le.2 (by simp)) _)))
    exact ⟨_, (of_decide_eq_true m).2, rfl⟩
  let leaf (u : (A.Made × List Bytes) × A.Drawn × Salts) : Leaves := A.part.copy.2.salted ((A.committer x (R.renew u.1.1.1.1 u.2.1)).copy [] 1) (u.2.2 ⟨1, 1, ·⟩)
  have second : VerifiableInference.Prob P {b | b.1} ≤ guessBound leaves Q 0 := by
    refine (prob_mono fun h => ?_).trans (root_rare g.plain.2.1 (pre := X.bind fun u => (withSalts A.draw trees leaves 32).bind fun f => .done (u, f)) (Q := Q) (ManyProofsKit.qb_bind few fun _ => qb_done (withSalts_noQuery quiet ..) _) leaf g.table.2.2.2)
    have still {γ : Type} : ∀ (a : RA γ) l, a.QueryBound 0 → logged a l = a.bind fun v => .done (v, l) := fun a l => by
      induction a with
      | done => exact fun _ => rfl
      | query => exact False.elim
      | sample _ _ ih => exact fun b => congrArg _ (funext fun i => ih i (b i))
    have law : (withSalts A.draw trees leaves 32).run h = (lawOf A.draw).bind fun d => (saltLaw trees leaves 32).map (d, ·) := (run_quiet _ _ _ (withSalts_noQuery quiet ..)).trans (drawn_withSalts ..)
    simp only [P, both, Store.Renewal.relink, logged_bind, Ride.assoc, still _ _ (withSalts_noQuery quiet ..), Ride.run_bind, event_bind, RandomizedOracleAlgorithm.bind, logged, law, expect_bind, expect_map]
    refine expect_mono _ fun r => expect_mono _ fun d => ?_
    conv_lhs => rw [saltLaw, tableOver_fresh (index := (1, 1, 0)) (by have : 2 ≤ trees ∧ 2 ≤ leaves ∧ _ := g.table; simp; omega), ← saltLaw, expect_bind]
    refine expect_mono _ fun σ => ?_
    rw [expect_map, expect_swap, if_neg one_ne_zero, run_quiet h _ _ (Twin2.drawBytes_quiet 32)]
    refine expect_mono _ fun salt => ?_
    let σ' := update σ (1, 1, 0) salt; let root := ((A.part.copy.2.build (leaf (r.1, d, σ'))).evaluate h).root
    by_cases c : Names r.2 root
    · refine (expect_le_one _ fun _ => event_le_one ..).trans ((expect_const _ 1).ge.trans (expect_mono_support _ fun a m => ?_))
      obtain ⟨e, sub, -⟩ := logged_in (avoids_all _) m
      rw [run_step, PMF.mem_support_pure_iff] at e
      have same : beside A.part.copy.2 (leaf (r.1, d, σ')) = beside A.part.copy.2 (leaf (r.1, d, σ)) := by
        have congr {f g : ℕ → DA Bytes} (l : List ℕ) (e : ∀ p ∈ l, f p = g p) : l.mapM f = l.mapM g := by
          induction l with
          | nil => rfl
          | cons a l ih => rw [List.mapM_cons, List.mapM_cons, e a (.head _), ih fun p m => e p (.tail _ m)]
        unfold beside; rw [congr _ fun p m => ?_]
        simp only [leaf, σ', TreeShape.salted, update_of_ne (show (1, 1, p) ≠ (1, 1, 0) by have := List.mem_range'_1.1 m; simp; omega)]
      have long := few_at (h := h) (few_beside g.plain.2.1 (leaf (r.1, d, σ)))
      have : root = _ := root_beside (shape := A.part.copy.2) (g.small x (r.1.1.1.1, d) ⟨default, default, default⟩).2.2.2.1.2.1 _
      rw [same] at this
      rw [run_step, expect_pure, e, List.take_of_length_le (long.trans (Nat.succ_le_succ (Nat.clog_mono_right _ g.table.2.2.2)))]
      refine ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ u => ((PMF.mem_support_pure_iff ..).1 u).trans (decide_eq_true ?_)).ge
      obtain ⟨y, m, c⟩ := c
      exact ⟨y, sub m, (this.trans (by simp only [leaf, σ', TreeShape.salted, update_self]; rfl) :) ▸ c⟩
    refine (expect_mono_support _ fun a m => event_none fun b u yes => c ?_).trans ((expect_const _ 0).le.trans zero_le)
    have off : Only h (¬HasUse [9] ·) (R.relinked x r.1.1 (d, σ')) := only_bind.2 ⟨release_bare good.later x _, only_pure _⟩
    obtain ⟨e, -, new⟩ := logged_in (ok := (¬HasUse [9] ·)) (.step off) m
    rw [run_step, PMF.mem_support_pure_iff] at e; cases (PMF.mem_support_pure_iff ..).1 u
    refine ⟨_, (new _ (of_decide_eq_true yes)).resolve_right (not_not.2 ⟨9, .head _, _, rfl⟩), ?_⟩
    simp only [input, e, Store.Renewal.relinked, evaluate_bind, evaluate_pure]
    exact (good.later.names (h := h) x _).imp fun _ u => congrArg (bitsOfBytes <| tagged 9 ·) u
  refine (prob_mono (b := P) (F := {b | b.1} ∪ {b | b.2}) fun h => ?_).trans ?_
  · have e : (both.run h) = _ := (logged_run both []).symm
    simp only [P, Ride.run_bind, event_bind, run_step, expect_pure]
    refine le_of_eq_of_le (b := expect (both.run h) fun r => eventProbability (PMF.pure (decide ((statementOf A.part.indexLength r.2.2.commitment r.2.2.weightsFile (r.2.2.namesFile 1)).evaluate h ∈ r.1.2))) {true})
      (by simp only [both, Ride.run_bind, expect_bind, RandomizedOracleAlgorithm.run, expect_pure]) ?_
    rw [e, expect_map]
    refine expect_mono_support _ fun r m => ?_
    obtain ⟨u, v, w⟩ := mem_bind (logged_in (avoids_all _) m).1; obtain ⟨_, -, w⟩ := mem_map_run w
    simp only [RandomizedOracleAlgorithm.run, Twin.event_pure, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_union, Set.mem_ofPred_eq]
    split; swap; · exact zero_le
    rename_i yes
    refine (if_pos (or_iff_not_imp_left.2 fun n => ⟨n, List.mem_map.2 ⟨_, by rwa [List.take_of_length_le (by rw [w]; exact short h u v)], ?_⟩⟩)).ge
    simp only [statementOf, evaluate_bind, evaluate_pure]
    exact List.drop_left' (by simp [length_digestBytes])
  rw [prob_eq_lrun] at *
  exact (MeasureTheory.measure_union_le ..).trans ((add_le_add second first).trans_eq (by simp only [guessBound]; push_cast; ring))
end FlashProve.Compiler.Keys
