-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRequestRootTurns
import Proofs.Closed.Scores
import Proofs.Family.ClosedTwins
import Proofs.Further.ReferenceLate

/-! Requests under a reference commitment, where each submission names its own commitment to weights. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Closed
open Statements MeasureTheory Proofs.Front Proofs.Core Proofs.Picked Proofs.Extra.Sharp Proofs.Steps Proofs.MasterSound Proofs.Extra.Equal Proofs.Further.Reference
open KL.Visit (Bench Stays)
open KL.Bond (Ids rowsOf)

/-- A yes of the check without R on the last log is a loss in the implementation's games in turns. -/
abbrev Benched {M : Type} (check : Commitment → Commitment → M → DeterministicAlgorithm Bool) (R : Ids → Trace → M → Prop) : Prop :=
  Bench (fun c m => (check c.1 c.2 m).toSrc) fun log l => ∃ y ∈ l, y.2.2 = true ∧ ¬ R y.1 log y.2.1

theorem inTurns_le (n k : ℕ) : KL.Visit.errorInTurns n (k + 1) ≤ errorForManyCommitments 1 n (k + 1) := by
  refine le_add_right ?_
  unfold errorForAnyProtocol KL.Visit.errorInTurns KL.stringError KL.setupError FlashProve.Compiler.collisionError
  dsimp only
  rw [Nat.mul_comm (k + 1)]
  generalize ((n + 2 ^ 49 * (k + 1) : ℕ) : ℝ≥0∞) = m
  have one : (1 : ℝ≥0∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
  generalize ((k + 1 : ℕ) : ℝ≥0∞) = j at one
  have e : (24 / 2 ^ 124 + 7 / 5 / 2 ^ 125 : ℝ≥0∞) ≤ (2 ^ 119)⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]; norm_num
  have a : 24 * j / 2 ^ 124 + 7 / 5 / 2 ^ 125 ≤ j / 2 ^ 119 :=
    calc _ ≤ j * (24 / 2 ^ 124) + j * (7 / 5 / 2 ^ 125) := add_le_add (by rw [mul_comm, mul_div_assoc]) (le_mul_of_one_le_left' one)
      _ ≤ _ := by rw [← mul_add, div_eq_mul_inv j]; exact mul_le_mul' le_rfl e
  have b : 3 * (8 * (m + 1) * (m + 2) / 2 ^ 256) ≤ 32 * (m + 1) * (m + 2) / 2 ^ 256 := by rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc]; gcongr; norm_num
  calc _ = n / 2 ^ 128 + (24 * j / 2 ^ 124 + 7 / 5 / 2 ^ 125) + 3 * (8 * (m + 1) * (m + 2) / 2 ^ 256) + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add le_rfl a) b) le_rfl) le_rfl

/-- Both checks stand in the games in turns, and two passes under one commitment give Good on the first log. -/
def Ready {M M' : Type} (tie : Commitment → Commitment → M' → DeterministicAlgorithm Bool) (check : Commitment → Commitment → M → DeterministicAlgorithm Bool) (Good : Ids → Trace → M → Prop) : Prop :=
  ∃ R' R p p', Benched tie R' ∧ Benched check R ∧ ∀ C c Q later π m, Stays [p] c.1 Q later → Stays [p'] c.2 Q later → R' (C, c.1) later π → R (C, c.2) later m → Good c Q m
theorem Ready.idle {M M' : Type} (a : M' → False) (b : M → False) {tie : _ → _ → M' → _} {check : _ → _ → M → _} {Good} : Ready tie check Good := by
  have k {M : Type} (a : M → False) (check) : Benched (M := M) check fun _ _ _ => True :=
    (Bench.shut (Sent := M) (Lost := fun _ _ => False) fun _ _ => id).map (·, ·) (fun _ _ => id) (fun _ _ _ m => (a m).elim) fun _ _ ⟨_, _, _, no⟩ => no trivial
  exact ⟨_, _, 0, 0, k a _, k b _, fun _ _ _ _ π => (a π).elim⟩

theorem late_of {j} {M M' : Fin j → Type} {tie : ∀ i, _ → _ → M' i → _} {check : ∀ i, _ → _ → M i → _} {Good : ∀ i, Ids → Trace → M i → Prop} (ready : ∀ i, Ready (M' := M' i) (tie i) (check i) (Good i)) {Cs : Type} (ids : Cs → Fin j → Ids)
    {respond : Cs → (Σ i, Commitment × (M' i ⊕ M i)) → DeterministicAlgorithm Bool} (e' : ∀ c i C π, respond c ⟨i, C, .inl π⟩ = tie i C (ids c i).1 π) (e : ∀ c i C m, respond c ⟨i, C, .inr m⟩ = check i C (ids c i).2 m)
    {Won : Cs → Trace → List ((Σ i, Commitment × (M' i ⊕ M i)) × Bool) → Prop}
    (won : ∀ c Q run, Won c Q run → ∃ i C π m, (⟨i, C, .inl π⟩, true) ∈ run ∧ (⟨i, C, .inr m⟩, true) ∈ run ∧ ¬ Good i (ids c i) Q m)
    {n n' k} (first : Bounded n (Cs × {a : AdaptiveAdversary (Σ i, Commitment × (M' i ⊕ M i)) Bool // a.Bound n' k})) : Prob (do
      let y ← first.1.withTrace
      let run ← y.1.2.1.run (respond y.1.1)
      pure (Won y.1.1 y.2 run)) {won | won} ≤ 2 * j * errorForManyCommitments 1 (n + n') k := by
  by_cases none : k = 0 ∨ j = 0
  · refine le_of_eq_of_le ((lintegral_congr fun h => ?_).trans lintegral_zero) zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    rintro _ ⟨y, -, l, m, rfl⟩ w
    obtain ⟨i, _, _, _, u, -⟩ := won _ _ _ w
    obtain rfl | rfl := none; swap; · exact i.elim0
    cases Family.Twins.silent y.1.2.2 l m; cases u
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (not_or.1 none).1; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (not_or.1 none).2
  choose R' R p p' a b join using ready
  let Lost (c : Cs) Q (run : List ((Σ i, Commitment × (M' i ⊕ M i)) × Bool)) := ∃ i C π m, (⟨i, C, .inl π⟩, true) ∈ run ∧ (⟨i, C, .inr m⟩, true) ∈ run ∧ ¬ Good i (ids c i) Q m
  refine le_trans (prob_le_src fun h => ?_) ((KL.Visit.under_le (ι := Fin (j + 1) ⊕ Fin (j + 1)) (C := Cs) (X := Σ i, Commitment × (M' i ⊕ M i)) (Sent := Sum.elim M' M) (Seen := fun _ => Bool)
    (answer := fun | .inl i => fun c m => (tie i c.1 c.2 m).toSrc | .inr i => fun c m => (check i c.1 c.2 m).toSrc)
    (Lost := fun | .inl i => fun log l => ∃ y ∈ l, y.2.2 = true ∧ ¬ R' i y.1 log y.2.1 | .inr i => fun log l => ∃ y ∈ l, y.2.2 = true ∧ ¬ R i y.1 log y.2.1)
    (fun | .inl i => a i | .inr i => b i) (fun x => x.2.2.elim (fun _ => .inl x.1) fun _ => .inr x.1) (fun c x => (x.2.1, x.2.2.elim (fun _ => (ids c x.1).1) fun _ => (ids c x.1).2)) (fun | ⟨_, _, .inl π⟩ => π | ⟨_, _, .inr m⟩ => m) (fun _ => id)
    (all := fun c x => (respond c x).toSrc) (by rintro h c ⟨i, C, x | x⟩; exacts [by rw [e']; rfl, by rw [e]; rfl]) (fun c => .ofFn (ids c · |>.1) ++ .ofFn (ids c · |>.2)) (.ofFn p ++ .ofFn p') (t := j + 1 + (j + 1)) (more := 2 * j + 1)
    (by simp; omega) (fun _ => ⟨by simp, by simp only [List.length_append, List.length_ofFn, le_refl]⟩) (by simp only [List.length_append, List.length_ofFn]; omega)
    (Won := Lost) (fun c log later sent seen stay fine ⟨i, C, π, m, u, v, no⟩ => ?_) ((RandomizedAlgorithm.queryBound_toSrc ..).2 first.2) (party := fun x => party some (fun _ => id) false x.1)
    (fun x => party_bound _ _ _ _ x.2 le_rfl) (fun y r => Lost y.1.1 y.2 r) (E := {won | won}) fun _ _ => id).trans (mul_le_mul' (by norm_cast) (inTurns_le ..)))
  · rw [RandomizedAlgorithm.run_bind, step, RandomizedAlgorithm.run_withTrace_toSrc]
    refine bind_le _ fun ⟨⟨c, x⟩, Q⟩ => ?_
    simp only [RandomizedAlgorithm.run_bind, step, RandomizedAlgorithm.run_pure, VerifiableInference.RandomizedOracleAlgorithm.run, bind_pure_measure]
    refine party_run some (fun _ => id) false h _ _ nofun (by rintro m _ ⟨⟩; exact (DeterministicAlgorithm.evaluate_toSrc ..).symm) x.1 _ _ fun run run' u w => ?_
    have keep y (m : (y, true) ∈ run) : (y, true) ∈ run' := by
      have := (u _ m).2 y rfl; rwa [DeterministicAlgorithm.evaluate_toSrc, ← (u _ m).1] at this
    obtain ⟨i, C, π, m, a, b, no⟩ := won _ _ _ w
    exact ⟨i, C, π, m, keep _ a, keep _ b, no⟩
  obtain ⟨_, x, u⟩ := List.mem_map.1 u; obtain ⟨rfl, u⟩ := Prod.mk.inj u; obtain ⟨_, y, v⟩ := List.mem_map.1 v; obtain ⟨rfl, v⟩ := Prod.mk.inj v
  have mem {α} (f : Fin (j + 1) → α) : f i ∈ List.ofFn f := List.mem_ofFn.2 ⟨i, rfl⟩
  exact no (join i C _ _ later π m ((stay _ (List.mem_append_left _ (mem _))).less (List.cons_subset.2 ⟨List.mem_append_left _ (mem p), nofun⟩)) ((stay _ (List.mem_append_right _ (mem _))).less (List.cons_subset.2 ⟨List.mem_append_right _ (mem p'), nofun⟩))
    (not_not.1 fun z => fine (.inl i) [((C, (ids c i).1), π)] (List.forall_mem_singleton.2 ⟨_, x, rfl⟩) ⟨_, .head _, u, z⟩) (not_not.1 fun z => fine (.inr i) [((C, (ids c i).2), m)] (List.forall_mem_singleton.2 ⟨_, y, rfl⟩) ⟨_, .head _, v, z⟩))

theorem found_stays {at' C Q later} (k : Stays at' C Q later) (h : KL.Klv.Half) {frame rows code} (m : frame.length ∈ at') : ∀ x ∈ found frame rows code C later, x ∈ found frame rows code C Q :=
  k (KL.Klv.Half.committed { h with frame, rows, code } false) (fun o => some (valueOf rows code o)) trivial m
theorem tensorsIn_stays {at' C Q later} (k : Stays at' C Q later) (h : KL.Klv.Half) {M : ReferenceFormat} (m : M.label.length ∈ at') : ∀ x ∈ tensorsIn M C later, x ∈ tensorsIn M C Q := fun _ u => by
  obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 u; exact Option.mem_map_of_mem _ (found_stays k h m y v)
theorem under_stays {at' C Q later} (k : Stays at' C Q later) {V : ParsedVerifierDescription} {g} (m : (V.format g).loose.label.length ∈ at') : ∀ x ∈ tensorsUnder V g C later, x ∈ tensorsUnder V g C Q := fun _ u => by
  obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨w, v, e⟩ := Option.map_eq_some_iff.1 (mem_secretIn.1 v)
  exact Option.mem_map_of_mem _ (mem_secretIn.2 (Option.map_eq_some_iff.2 ⟨w, found_stays k (V.contents 0).schedules.model m w v, e⟩))

attribute [local irreducible] decides HolographicProtocol.verify HolographicProtocol.readOpenings in
theorem requestBench {V : ParsedVerifierDescription} {s : SpecOnTensors} {par : BatchShapes} (fits : Says s par V) {I : KeyedIOP ProverDescription}
    (is : ∃ a b c d, I = ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩) :
    Benched (fun C C' (m : ProofRequest × I.iop.Proof × Bytes) => decides (I.iop.checkAll C C' m.1 m.2.1 m.2.2))
      fun c Q m => TrueAt (tensorsUnder V false) (tensorsUnder V true) s I (par.longest (I.iop.indexOf m.2.1.layout)) c.1 c.2 (fun _ : Fin 1 => c.2) Q m.1 := by
  obtain ⟨a, b, c, d, rfl⟩ := is
  let K := V.rooms; have formed := V.roomsFormedOnce
  have all := KL.Final.OnRequests.Proof.bench (KL.Final.Rooms.Once.Proof.kin K formed) ⟨0⟩
    (fun a b => ⟨(K.alike a).programs.1.trans (K.alike b).programs.1.symm, (K.alike a).programs.2.1.trans (K.alike b).programs.2.1.symm⟩) (variants := ([·])) (fun _ => by simp) K.onceBitCheckSome
    (KL.Final.OnRequests.Proof.pick _) id (fun m x => (m, x)) (fun h ruled c π => let a := KL.Final.OnRequests.Proof.atRoom K formed h c π
      ⟨fun p o => (Core.rule_idle _ ruled).trans (a.1 p o), fun y => (Core.rule_idle _ ruled).trans (a.2 y)⟩) (fun _ => rfl) (fun c log => some (c, log)) (fun c _ => some c)
    (fun v t p o (r : K.Places × ℕ) => ∃ w ∈ (K.setup r.1.1).extractor v.1 v.2, (K.setup r.1.1).ValidOutput w p o ∧ ∃ g ∈ (K.setup r.1.1).safeguardExtractor t v.2, (K.setup r.1.1).IsVerdict w g p o r.2)
    fun _ _ _ _ _ _ _ w x g y u v => ⟨_, rfl, _, rfl, w, x, u, g, y, v⟩
  refine all.map (X := ProofRequest × V.iop.Proof × Bytes) (R := Bool) (fun c m => (c, m.1.score :: m.1.prompt, m.1.output, V.srcProof m.2.1, [m.2.2]))
    (fun _ m seen => V.iop.Allows m.2.1.1 (m.1.score :: m.1.prompt) ∧ (m.1.score :: m.1.prompt, true) ∈ seen.1 ∧ seen.2 (slotNumber m.2.1.2.2.slotString) = some (V.placementEquiv m.2.1.1, m.1.bits)) (fun h _ c ⟨r, π, opening⟩ => ?_) ?_
  · rw [DeterministicAlgorithm.evaluate_toSrc, Bool.eq_iff_iff, checkAll_reads, decide_eq_true_iff, VerifiableInference.evaluate_answer]
    refine and_congr_right' (and_assoc.symm.trans (and_congr ?_ ?_))
    · exact and_comm.trans ((V.bitCheckTest_iff h c _ _ π).symm.trans ⟨fun e => List.mem_singleton.2 (congrArg _ e.symm), fun e => (Prod.mk.inj (List.mem_singleton.1 e)).2.symm⟩)
    · refine .trans ?_ (Eq.congr_left (congrFun (V.readSome_eq h c π [opening]) _).symm)
      exact ⟨fun e => Option.mem_map_of_mem _ e, fun e => let ⟨_, u, v⟩ := Option.map_eq_some_iff.1 e; (Prod.mk.inj v).2 ▸ u⟩
  rintro log l ⟨_, m, yes, no⟩; obtain ⟨⟨c, ⟨r, π, opening⟩, seen⟩, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨allowed, took, read⟩ := of_decide_eq_true yes
  refine ⟨_, List.mem_map_of_mem m', _, took, _, (congrArg seen.2 (V.bitCheckSlot_eq π)).trans read, ?_⟩
  rintro ⟨_, ⟨⟩, _, ⟨⟩, w, found, valid, rest⟩
  exact no (true_of fits π.1 allowed found valid fun _ => rest)

attribute [local irreducible] decides HolographicProtocol.checkAll in
theorem twinBench {V} (t : ClosedTwin V) : Benched (fun C M (m : Unit × ProofRequest × ProofStrings × Bytes) => decides (t.E.iop.checkAll C M m.2.1 (m.1, {}, m.2.2.1) m.2.2.2))
    fun c Q m => ∀ W ∈ ClosedTwin.own V c.1 Q, ∃ W' ∈ t.tensors c.2 Q, sameWeightsRelation.IsValid (comparedBy V (some t.E)) W W' m.2.1 := by
  have all := KL.Final.Proof.twinBench (setup := V.rooms.setup 0) (root := t.contents) t.formed (e := rowsOf (V.contents 0).schedules.model) (value := id) fun _ _ w m => ⟨w, m, (KL.Bond.rows_clip m).symm⟩
  refine all.map (fun c m => (c, given ⟨m.2.1.score :: m.2.1.prompt, m.2.1.output, m.2.2.1, [m.2.2.2]⟩)) (fun _ m yes => decide (m.2.1.bits = 0) && (decide (m.2.2.1.Suit t.E.iop) && yes)) (fun h _ c m => ?_) ?_
  · rw [DeterministicAlgorithm.evaluate_toSrc, Bool.eq_iff_iff, checkAll_iff (P := t.E.iop) (fun _ => trivial) t.slots (bits_zero t.bits ()), check_eq t.E (V.rooms.setup 0).kernel.bareKinds id]
    exact (Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff .rfl)).symm
  rintro log l ⟨_, m, yes, no⟩; obtain ⟨⟨c, x, seen⟩, m', rfl⟩ := List.mem_map.1 m
  refine ⟨_, List.mem_map_of_mem m', (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 yes).2).2, fun tied => no fun W mW => ?_⟩
  obtain ⟨u, mu, rfl⟩ := Option.map_eq_some_iff.1 ((tensorsIn_eq (lists_told (files := V) none) c.1 log).symm.trans mW)
  obtain ⟨v, mv, weighs⟩ := tied u mu
  obtain ⟨matrix, -, rfl⟩ := (lists t.E).extracts mv
  have agrees := agrees_of_weighs (some t.E) (matrix := matrix) weighs
  rw [MasterComparison.Agrees, if_neg (by simp), ← tensorsOf_filter] at agrees
  refine ⟨_, (tensorsIn_eq (lists t.E) c.2 log).trans (Option.mem_map_of_mem _ mv), fun layer name m => agrees layer name ?_⟩
  refine (em _).imp_right fun no => ?_
  obtain ⟨x, a, b⟩ := List.mem_map.1 (m _ (if_neg no))
  exact ⟨x, a, Prod.mk.inj b⟩

abbrev _root_.Proofs.Family.LateReady (T : ExplicitSameWeights) (P : HolographicProtocol) (s : KL.Dsl.Spec) (X : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
  Ready T.accepts (fun C C' (m : ProofRequest × P.Proof × Bytes) => decides (P.checkAll C C' m.1 m.2.1 m.2.2)) fun c Q m => ∃ M ∈ X c.1 Q, ∃ B ∈ E' c.2 Q, ∃ z, encode s z = m.1 ∧ classRelation.Holds s M B z

attribute [local irreducible] decides HolographicProtocol.checkAll Prob SpecOnTensors.Holds in
theorem _root_.Proofs.ClosedTwin.lateReady {c : Closed} (t : ClosedTwin c.V) (whole : (t.protocol c.files).compared = none) (on domain) :
    Family.LateReady (t.explicit on domain) c.separated.iop c.spec.resolvedText t.reference c.constraints := by
  have tie : Benched (t.explicit on domain).accepts fun x Q _ => ∀ W ∈ c.tensors false x.1 Q, W ∈ t.tensors x.2 Q := by
    have k (J : KeyedIOP (ProverDescription × KL.Klv.Scrolls)) (e : ∃ a b c w g p, J = ⟨t.E.iop, a, b, c, w, g, p⟩) (domain) : Benched (Family.Twins.twin J (ClosedTwin.reader c) on domain).accepts fun x Q _ => ∀ W ∈ c.tensors false x.1 Q, W ∈ t.tensors x.2 Q := by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := e
      refine (twinBench t).map (·, ·) (fun _ _ => id) (fun _ _ _ ⟨_, _, _, _⟩ => rfl) ?_
      rintro log l ⟨_, m, yes, no⟩; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      refine ⟨_, List.mem_map_of_mem m', yes, fun tied => no fun W mW => ?_⟩
      obtain ⟨W', a, e⟩ := tied W ((ClosedTwin.own_eq ..).symm.trans mW)
      rw [show comparedBy c.V (some t.E) = none from whole] at e
      exact (show W = W' from funext₂ fun l n => e l n nofun) ▸ a
    obtain ⟨_, _, _, _, _, e⟩ := t.published c.files
    exact k _ ⟨_, _, _, _, _, _, e⟩ domain
  refine ⟨_, _, t.E.reference.label.length, (c.V.format true).loose.label.length, tie, requestBench (tells c).1 (tells c).2.1, fun C x Q later π m a b tied ⟨_, v, d, _, e⟩ => ?_⟩
  obtain ⟨g, f, z⟩ := e ⟨0, rfl⟩
  exact ⟨_, Option.mem_map_of_mem _ (tensorsIn_stays a (c.V.contents 0).schedules.model (.head _) _ (tied _ d)), _, Option.mem_map_of_mem _ (under_stays b (.head _) _ f), c.holds z⟩

/-- Several protocols under one reference commitment, each with its commitment to a safeguard. -/
def _root_.Proofs.Family.LateGames {j} (T : Fin j → ExplicitSameWeights) (P : Fin j → HolographicProtocol) (s : Fin j → KL.Dsl.Spec) (X : Fin j → Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Fin j → Commitment → Trace → Option KL.Eval.ConstraintSet) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ n n' k (c : Bounded n ((Commitment × (Fin j → Commitment)) × {a : AdaptiveAdversary (Σ i, Commitment × (((T i).iop.BatchLayout × ProofRequest × ProofStrings × Bytes) ⊕ ProofRequest × (P i).Proof × Bytes)) Bool // a.Bound n' k})),
    Prob (do
      let (((C₀, C'), a), Q) ← c.val.withTrace
      let run ← a.val.run fun
        | ⟨i, C, .inl π₀⟩ => (T i).accepts C C₀ π₀
        | ⟨i, C, .inr (r, π, o)⟩ => decides ((P i).checkAll C (C' i) r π o)
      pure (∃ i C π₀ r rest, (⟨i, C, .inl π₀⟩, true) ∈ run ∧ (⟨i, C, .inr (r, rest)⟩, true) ∈ run ∧
        ¬ ∃ M ∈ X i C₀ Q, ∃ B ∈ E' i (C' i) Q, ∃ z, encode (s i) z = r ∧ classRelation.Holds (s i) M B z)) {won | won} ≤ ε (n + n') k
attribute [local irreducible] decides HolographicProtocol.checkAll Prob ExplicitSameWeights.accepts in
theorem _root_.Proofs.Family.lateGames {j T P s X E'} (ready : ∀ i : Fin j, Family.LateReady (T i) (P i) (s i) (X i) (E' i)) : Family.LateGames T P s X E' fun n k => 2 * j * errorForManyCommitments 1 n k := fun _ _ _ first =>
  le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ⟨⟨⟨_, _⟩, a⟩, _⟩ => congrArg₂ (a.1.run · >>= ·) (by funext ⟨_, _, x⟩; rcases x with _ | ⟨_, _, _⟩ <;> rfl) rfl))
    (late_of ready (fun (c : Commitment × (Fin j → Commitment)) i => (c.1, c.2 i))
      (respond := fun c x => x.2.2.elim ((T x.1).accepts x.2.1 c.1) fun m => decides ((P x.1).checkAll x.2.1 (c.2 x.1) m.1 m.2.1 m.2.2)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (Won := fun c Q run => ∃ i C π₀ r rest, (⟨i, C, .inl π₀⟩, true) ∈ run ∧ (⟨i, C, .inr (r, rest)⟩, true) ∈ run ∧ ¬ ∃ M ∈ X i c.1 Q, ∃ B ∈ E' i (c.2 i) Q, ∃ z, encode (s i) z = r ∧ classRelation.Holds (s i) M B z)
      (fun _ _ _ ⟨i, C, π₀, _, _, a, b, no⟩ => ⟨i, C, π₀, _, a, b, no⟩) first)

end Proofs.Closed
