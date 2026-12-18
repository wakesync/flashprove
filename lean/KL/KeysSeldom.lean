-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysSeldom.lean: the statement of a renewed copy seldom meets another, and is seldom asked before it is shown. -/
import KL.KeysSplit
import KL.KeysGuess
import KL.KeysGuard
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report : Type} {h : Hash}
theorem always_at {α : Type} {P : α → Prop} : ∀ {x : RA α}, x.Always P → ∀ a ∈ (x.run h).support, P a
  | .done _, u, _, m => Proof.mem_done m ▸ u
  | .query _ _, u, a, m => always_at (u _) a m
  | .sample _ _, u, a, m => let ⟨d, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; always_at (u d) a m
theorem each_again {n} {α : Fin n → Type} {β : Type} {f : ∀ i, RA (α i)} (j) {ν : PMF β} {set : α j → β → α j} (e : (f j).run h = ((f j).run h).bind fun a => ν.map (set a)) :
    (each f).run h = ((each f).run h).bind fun g => ν.map fun b => update g j (set (g j) b) := by
  conv_rhs => rw [each_first (g := f) j fun _ _ => rfl]
  conv_lhs => rw [each_first (g := f) j fun _ _ => rfl, e]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, update_self, update_idem]
  exact congrArg _ (funext fun a => PMF.bind_comm ..)
theorem ahead_again {Y β : Type} {first : RA Y} {link : Y → ℕ → RA Y} {ν : Y → PMF β} {set : Y → β → Y} (e : ∀ y i, (link y i).run h = ((link y i).run h).bind fun a => (ν y).map (set a)) {N n} (one : 1 ≤ n) (le : n ≤ N) :
    (aheadOf first link N).run h = ((aheadOf first link N).run h).bind fun f => (ν (f 0)).map fun b => update f n (set (f n) b) := by
  have c : n - 1 < N ∧ n ≠ 0 := by omega
  simp only [aheadOf, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, ne_eq, not_true, and_false, dite_false]
  refine congrArg _ (funext fun y => ?_)
  conv_lhs => rw [each_again (f := fun i : Fin N => link y (i + 1)) ⟨n - 1, c.1⟩ (e y _), PMF.bind_bind]
  refine congrArg _ (funext fun g => (PMF.bind_map ..).trans (congrArg _ (funext fun b => congrArg PMF.pure (funext fun i => ?_))))
  by_cases u : i = n
  · subst u; simp only [update_self, dif_pos c]
  simp only [update_of_ne u]; exact dite_congr rfl (fun k => update_of_ne (fun e => by have := congrArg Fin.val e; have := k.2; simp at *; omega) ..) fun _ => rfl
variable (K : Keys V Report) (budget : LinkBudget)
/-- The queries of all that is made ahead, and of one batch. -/
def aheadCost (once : ProverSizes) : ℕ := (budget.links + 1) * ((K.n + 2) * once.start + 2 * (K.n + 1))
def lateError (sizes once : ProverSizes) (asks b q : ℕ) : ℝ≥0∞ :=
  budget.links * guessBound K.leaves (K.aheadCost budget once + (q + b * (6 * sizes.slots + 2 * asks + 6))) ((budget.links + 1) * (K.n + 1) + q)
variable {K}
/-- The strings that the statement of link n must miss. -/
def Ahead.others (v : Ahead K) (side : Option (Fin K.n)) (n : ℕ) (l : List BitString) : List Bytes := (List.range n).map (v.said · side) ++
  ((List.range (budget.links + 1)).flatMap fun i => ((List.finRange K.n).filter fun k => some k ≠ side ∧ side ≠ none).map fun k => v.said i (some k)) ++ l.map fun y => if c : First y then realIn side.isSome c.choose else []
variable {budget} {R : K.Links} {x : K.Secrets} {bounds sizes once asks opens} (g : R.Good budget x bounds sizes once asks opens)
include g
theorem ahead_cost (z) : (R.ahead budget z).QueryBound (K.aheadCost budget once) := by
  have said (y : K.Kept) (s) : (y.said s).asExperimentStep.QueryBound 2 := by cases s <;> exact FewAlg.queryBound (few_statement ..)
  refine qb_mono _ (ManyProofsKit.qb_bind (ahead_asks (c := (K.n + 2) * once.start) (qb_mono _ (ManyProofsKit.qb_bind (g.keys.model.asks _) fun _ => ManyProofsKit.qb_bind (qb_each fun j => (g.keys.guard j).asks _) fun _ =>
    qb_done (FewAlg.queryBound (few_strings _)) _) (by have := g.keys.pieces; nlinarith)) fun _ _ => qb_mono _ (ManyProofsKit.qb_bind (g.model.asks ..) fun _ => qb_done (qb_each fun j => (g.guard j).asks ..) _) (by nlinarith))
    fun _ => qb_done (qb_each fun _ => ManyProofsKit.qb_bind (said ..) fun _ => qb_done (qb_each fun _ => said ..) _) _) (le_of_eq (by unfold aheadCost; ring))
theorem seldom_at {F : Type} {c : Star.Layer K.face} {put} {shown : K.Kept → F} {begin} (batch : ∀ s b, (c.batch s b).QueryBound (6 * sizes.slots + 2 * asks + 6)) (part : ∀ s i a, (c.part s i a).QueryBound 0) (z side) {admits b q p}
    (run : Run (K.face.withLinks F) ⟨admits, b, q, p⟩) {A : Store} {S : A.Renewal} (good : S.Good K.trees K.leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once) (root) (get : K.Kept → A.Made) (set : K.Kept → A.Made → K.Kept)
    (anew : ∀ h y, (R.relink z y).run h = ((R.relink z y).run h).bind fun κ => ((S.relink K.trees K.leaves root (get y)).run h).map (set κ))
    (here : ∀ κ a, (set κ a).said side = statementOf A.part.indexLength a.2.commitment a.2.weightsFile (a.2.namesFile 1)) (there : ∀ κ a s, s ≠ side → (set κ a).said s = κ.said s) :
    VerifiableInference.Prob ((R.ahead budget z).bind fun v => if v.Meets budget side then .done true else
      flagged ((early c put shown budget).world (earlyStart c put shown budget (.done v.kept) begin)) (fun σ => v.Early budget side σ.1) run) {true} ≤ K.lateError budget sizes once asks b q := by
  let U (v : Ahead K) := upTo c budget put shown begin run v.kept
  let T (n : ℕ) : RA Bool := (R.ahead budget z).bind fun v => (U v n).bind fun l => .done (decide (v.said n side ∈ v.others budget side n l))
  have one n (m : n ∈ Finset.Icc 1 budget.links) : VerifiableInference.Prob (T n) {true} ≤ guessBound K.leaves (K.aheadCost budget once + (q + b * (6 * sizes.slots + 2 * asks + 6))) ((budget.links + 1) * (K.n + 1) + q) := by
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 m
    refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · _) ?_) (guess good root (X := (R.ahead budget z).bind fun v => (U v n).bind fun l => .done (get (v.kept 0), v.others budget side n l))
      (ManyProofsKit.qb_bind (ahead_cost g z) fun _ => qb_done (upTo_asks c budget put shown begin run (fun _ _ _ _ => batch ..) part ..) _) fun h u m => ?_); swap
    · obtain ⟨v, -, m⟩ := mem_bind m; obtain ⟨l, a, rfl⟩ := mem_map_run m
      have : l.length ≤ q := always_at (upTo_short c budget put shown begin run v.kept n) l a
      have := List.length_filter_le (fun k => decide (some k ≠ side ∧ side ≠ none)) (List.finRange K.n)
      simp only [Ahead.others, List.length_append, List.length_map, List.length_range, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange] at this ⊢; nlinarith
    simp only [T, Ride.run_bind, R.ahead_eq, PMF.bind_map, PMF.bind_bind, comp_def, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    conv_lhs => rw [ahead_again (ν := fun y => (S.relink K.trees K.leaves root (get y)).run h) (fun y _ => anew h y) lo hi, PMF.bind_bind]
    refine congrArg _ (funext fun f => (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun a => ?_)) (PMF.bind_comm ..)))
    simp only [comp_apply, U]
    rw [upTo_below c budget put shown begin run lo fun i lt => update_of_ne lt.ne ..]
    refine congrArg _ (funext fun l => congrArg PMF.pure (decide_eq_decide.2 (iff_of_eq (congrArg₂ Membership.mem ?_ ?_))))
    · refine congrArg (· ++ _) (congrArg₂ _ (List.map_congr_left fun i m => by simp only [update_of_ne (List.mem_range.1 m).ne]) (List.flatMap_congr fun i _ => List.map_congr_left fun j u => ?_))
      by_cases e : i = n; swap; · simp only [update_of_ne e]
      subst e; simp only [update_self, if_pos (Nat.lt_succ_of_le hi), there _ _ _ (of_decide_eq_true (List.mem_filter.1 u).2).1]
    · simp only [update_self, if_pos (Nat.lt_succ_of_le hi), here]
  refine le_trans ((MeasureTheory.lintegral_mono fun h => ?_).trans_eq (MeasureTheory.lintegral_finset_sum _ fun n _ => FlashProve.Proof.measurable_run {true} (T n))) ((Finset.sum_le_card_nsmul _ _ _ one).trans_eq (by simp [lateError]))
  simp only [T, Ride.run_bind, event_bind]
  refine (expect_mono _ fun v => ?_).trans_eq (expect_sum ..)
  simp only [← event_bind, ← Ride.run_bind]
  split
  · obtain ⟨n, lo, hi, e⟩ := ‹v.Meets budget side›
    refine (event_le_one ..).trans (le_trans ?_ (Finset.single_le_sum (f := fun n => eventProbability (((U v n).bind fun l => .done (decide (v.said n side ∈ v.others budget side n l))).run h) {true}) (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨lo, hi⟩)))
    refine ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun t m => ?_).ge
    obtain ⟨l, -, rfl⟩ := mem_map_run m
    refine decide_eq_true (List.mem_append_left _ (List.mem_append.2 (e.imp (fun ⟨j, lt, e⟩ => List.mem_map.2 ⟨j, List.mem_range.2 lt, e.symm⟩) fun ⟨i, le, j, a, b, e⟩ => List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le le), ?_⟩)))
    exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true ⟨a, b⟩⟩, e.symm⟩
  have := flagged_le c budget put shown begin run v.kept (fun n y => ∃ data, y = first data ∧ realIn side.isSome data = v.said n side) h
  refine le_trans (le_of_eq (congrArg (fun bad => eventProbability ((flagged _ bad run).run h) _) (funext₂ fun σ y => propext
    ⟨fun ⟨d, a, n, b, c, e⟩ => ⟨n, b, c, d, a, e⟩, fun ⟨n, b, c, d, a, e⟩ => ⟨d, a, n, b, c, e⟩⟩))) (this.trans (Finset.sum_le_sum fun n _ => ?_))
  rw [Ride.run_map, event_map']
  refine Iop.Proof.event_mono fun l _ ⟨y, m, d, a, e⟩ => decide_eq_true (List.mem_append_right _ (List.mem_map.2 ⟨y, m, ?_⟩))
  have c : First y := ⟨d, a⟩
  rw [dif_pos c, ← e, first_inj (c.choose_spec.symm.trans a)]
theorem seldom_on {F : Type} {c : Star.Layer K.face} {put} {shown : K.Kept → F} {begin} (batch : ∀ s b, (c.batch s b).QueryBound (6 * sizes.slots + 2 * asks + 6)) (part : ∀ s i a, (c.part s i a).QueryBound 0) (z side) {admits b q p}
    (run : Run (K.face.withLinks F) ⟨admits, b, q, p⟩) : VerifiableInference.Prob ((R.ahead budget z).bind fun v => if v.Meets budget side then .done true else
      flagged ((early c put shown budget).world (earlyStart c put shown budget (.done v.kept) begin)) (fun σ => v.Early budget side σ.1) run) {true} ≤ K.lateError budget sizes once asks b q := by
  obtain _ | k := side
  · refine seldom_at g batch part z none run g.model z.1 (·.2.1) (fun κ a => (κ.1, a, κ.2.2)) (fun h y => ?_) (fun _ _ => rfl) fun _ _ s n => by cases s; exacts [absurd rfl n, rfl]
    simp only [Links.relink, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]; exact PMF.bind_comm ..
  refine seldom_at g batch part z (some k) run (g.guard k) (z.2 k) (·.2.2 k) (fun κ a => (κ.1, κ.2.1, update κ.2.2 k a)) (fun h y => ?_) (fun _ _ => by simp only [Kept.said, update_self]; rfl) fun _ _ s n => ?_
  · simp only [Links.relink, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => ?_)
    conv_lhs => rw [each_again k (set := fun _ b => b) ((PMF.bind_const ..).symm.trans (congrArg _ (funext fun _ => (PMF.map_id _).symm))), PMF.bind_bind]
    exact congrArg _ (funext fun _ => PMF.bind_map ..)
  · obtain _ | j := s; · rfl
    simp only [Kept.said, update_of_ne fun e : j = k => n (congrArg some e)]
/-- **Both bad events are rare**, in the service's world and in the program's. -/
theorem seldom (z side) {b q p} (run : Run K.linked ⟨K.takes, b, q, p⟩) :
    VerifiableInference.Prob ((R.ahead budget x).bind fun v => if v.Meets budget side then .done true else flagged (K.servedEarly budget x (.done v.kept)) (fun σ => v.Early budget side σ.1) run) {true} ≤ K.lateError budget sizes once asks b q ∧
    VerifiableInference.Prob ((R.ahead budget z).bind fun v => if v.Meets budget side then .done true else flagged (K.madeEarly budget x z (.done v.kept)) (fun σ => v.Early budget side σ.1) run) {true} ≤ K.lateError budget sizes once asks b q := by
  refine ⟨seldom_on (c := plainly (K.service x)) g (fun s b => ?_) (fun _ _ _ => trivial) x side run, seldom_on (c := (K.program z).layer (K.told x)) g (fun s b => qb_done (qb_done (qb_mono _ (Guard.few_draft g.keys ..) (by omega)) _) _) (fun s i a => ?_) z side run⟩
  · have small := ((g.keys.desk b.mode.1).plain b.mode.2).2.2.1
    exact qb_done (qb_mono _ (ManyProofsKit.qb_bind (withSalts_noQuery ((g.keys.desk b.mode.1).quiet _) ..) fun t => qb_done (FewAlg.queryBound (few_proveOn (n := asks) (fun _ _ _ c _ _ _ =>
      few_run (((g.keys.desk b.mode.1).turn _ _ _ _ _ _ _ _ c).2) ..) ..)) _) (by show 0 + (6 * ((K.desk b.mode.1).Q b.mode.2).slots + _ + _) ≤ _; omega)) _
  · simp only [Program.layer]; cases s.2[i]?; exacts [trivial, qb_done (qb_done (Guard.opening_quiet ..) _) _]
end FlashProve.Compiler.Keys
