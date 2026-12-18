-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedLate.lean: the games of KL/PickedGame where one more digest comes with the message. It is read in the log of all the cheater's queries, and the named digests in the log up to their naming. -/
import KL.PickedGame
set_option autoImplicit false
noncomputable section
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference KL.AnyFiles MeasureTheory
open HashCore hiding Bytes
open HashCore.Game
open CommitAndProve (OracleAlgorithm prob)
open RandomizedOracleAlgorithm (ofCommitAndProve)
open Keyed.Proof.Sound
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- One more query, which names these digests. -/
def marked {α : Type} (told : List Commitment) (b : OracleAlgorithm 256 α) : OracleAlgorithm 256 α := .query (bitsOfBytes (OneLog.row told)) fun _ => b
/-- Game, where message and claim may also read the later log. -/
def LateGame (most : ℕ) {X : Type} (Wrong : Hash → List Commitment → QueryLog → QueryLog → X → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (loud all b : ℕ) (C St Answer : Type) (first : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer), Asks (ofCommitAndProve first) loud all → (∀ c, (prover c).QueryBound b) →
    ∀ (name : C × St → List Commitment) (sent : (C × St) × QueryLog → Answer × QueryLog → Option X), (∀ c, (name c).length ≤ most) →
      ∫⁻ hash, prob (stages hash first fun c => (marked (name c) (prover c)).withTrace) {z | ∃ x ∈ sent z.1 z.2, Wrong hash (name z.1.1) z.1.2 (z.1.2 ++ z.2.2) x} ∂uniformRandomOracle ≤ ε (loud + b) (all + b)
theorem LateGame.via {most X Y Wrong ε ε'} (g : LateGame most (X := X) Wrong ε) {Wrong' : Hash → List Commitment → QueryLog → QueryLog → Y → Prop} (f : Y → X) (sub : ∀ h c log later y, Wrong' h c log later y → Wrong h c log later (f y)) (le : ∀ q n, ε q n ≤ ε' q n) :
    LateGame most Wrong' ε' := fun l n b C St A first prover x y name sent few => by
  refine (le_trans (lintegral_mono fun _ => CommitAndProve.prob_mono _ ?_) (g l n b C St A first prover x y name (fun c r => (sent c r).map f) few)).trans (le ..)
  exact fun _ ⟨_, m, k⟩ => ⟨_, Option.mem_map_of_mem f m, sub _ _ _ _ _ k⟩
/-- **A game from two late games**, if at each later log a win is one in either; the first is a test beside a claim on the logs. -/
theorem LateGame.either {most X Y Z Wrong Wrong' ε ε'} (g : LateGame most (X := X) Wrong ε) (g' : LateGame most (X := Y) Wrong' ε') (test : X → Det Bool) (Claim : List Commitment → QueryLog → QueryLog → X → Prop)
    (form : ∀ h told log later x, Wrong h told log later x ↔ (test x).evaluate h = true ∧ Claim told log later x) {Bad : Hash → List Commitment → QueryLog → Z → Prop} (one : Z → X) (two : Z → Y)
    (sub : ∀ h told log later z, Bad h told log z → Wrong h told log later (one z) ∨ Wrong' h told log later (two z)) : Game most Bad fun q n => ε q n + ε' q n := fun l n b C St A first prover x y name sent few => by
  let P c := (marked (name c) (prover c)).withTrace
  let E (hash : Hash) : Set (((C × St) × QueryLog) × A × QueryLog) := {z | ∃ x ∈ (sent z.1 z.2.1).map one, Wrong hash (name z.1.1) z.1.2 (z.1.2 ++ z.2.2) x}
  let run : OracleAlgorithm 256 Prop := first.withTrace.bind fun c => (P c.1).bind fun a => ((sent c a.1).map one).elim (.pure False) fun x => (test x).asExperimentStep.toCommitAndProve.bind fun yes => .pure (yes = true ∧ Claim (name c.1) c.2 (c.2 ++ a.2) x)
  have same hash : prob (stages hash first P) (E hash) = prob (run.run hash) {p | p} := by
    simp only [run, stages, CommitAndProve.run_bind, CommitAndProve.prob_bind, CommitAndProve.prob_pure, E, Set.mem_setOf_eq, form]
    refine congrArg _ (funext fun c => congrArg _ (funext fun a => ?_))
    cases (sent c a.1).map one <;> simp [OracleAlgorithm.run, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, CommitAndProve.prob_pure]
  have m : Measurable fun hash => prob (stages hash first P) (E hash) := funext same ▸ CommitAndProve.measurable_prob_run run _
  refine le_trans (lintegral_mono fun hash => ?_) ((lintegral_add_left m _).trans_le (add_le_add (g l n b C St A first prover x y name (fun c a => (sent c a.1).map one) few) (g' l n b C St A first prover x y name (fun c a => (sent c a.1).map two) few)))
  have plain c : (prover c).run hash = ((P c).run hash).map (·.1) := by
    rw [← RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, ← RandomizedOracleAlgorithm.run_ofCommitAndProve]; exact (run_withQueryLog_fst hash (ofCommitAndProve (marked (name c) (prover c)))).symm
  have e : stages hash first prover = (stages hash first P).map fun z => (z.1, z.2.1) := by simp only [stages, plain, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
  rw [e, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  refine le_trans (CommitAndProve.prob_mono _ ?_) (measure_union_le (μ := PMF.toOuterMeasure _) ..)
  rintro z ⟨u, e, k⟩; exact (sub _ _ _ _ _ k).imp (⟨_, Option.mem_map_of_mem _ e, ·⟩) (⟨_, Option.mem_map_of_mem _ e, ·⟩)
open OneLog in
/-- game_at, with a second mark after the message. -/
theorem late_at {Name X R : Type} [DecidableEq Name] (Z : Family Name) {k t V : ℕ} (few : ∀ x, (Z.X x).length ≤ k) {Fine : Game.Fn → Prop} {string B}
    (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {answer ruled : X → Det R} (own : X → Commitment) {bad : List Commitment → QueryLog → QueryLog → X → R → Prop} (hv : ∀ x, (answer x).asExperimentStep.QueryBound V)
    (same : ∀ h x, endRule.on h = h → (ruled x).evaluate h = (answer x).evaluate h)
    (cover : ∀ q h c log later x qs H, (∀ d ∈ c, Ended Z.X q h d log qs H) → Ended Z.X q h (own x) later qs H → Game.Good Z.X H → Fine (short (fn h)) → Logged h H (Compiler.asks h (answer x)) → bad c log later x ((answer x).evaluate h) →
      ¬ Z.Clean (short (fn h)) H ∧ ((Compiler.asks h (answer x)).map (Z.weight (short (fn h)) H)).sum ≤ B) :
    LateGame (8 + t) (fun h c log later x => bad c log later x ((ruled x).evaluate h)) fun q n => q * Z.bound + B + string + collisionErrorAt (k + t) (n + V + 1) + 1 / 2 ^ 250 := by
  intro loud all pq C St A first prover hc hp name sent brief
  let last (answer : X → Det R) (a : (C × St) × QueryLog) : Alg Prop := (ofCommitAndProve (marked (name a.1) (prover a.1))).withQueryLog.bind fun y => (sent a y).elim (.done False) fun x =>
    .query (bitsOfBytes (row [own x])) fun _ => (answer x).asExperimentStep.bind fun r => .done (bad (name a.1) a.2 (a.2 ++ y.2) x r)
  have runs (answer h) : eventProbability (((ofCommitAndProve first).withQueryLog.bind (last answer)).run h) {p | p} = prob (stages h first fun c => (marked (name c) (prover c)).withTrace) {z | ∃ x ∈ sent z.1 z.2, bad (name z.1.1) z.1.2 (z.1.2 ++ z.2.2) x ((answer x).evaluate h)} := by
    refine .trans ?_ (prob_stages h first _ (fun c y => ∃ x ∈ sent c y, bad (name c.1) c.2 (c.2 ++ y.2) x ((answer x).evaluate h)) {p | p})
    simp only [last, through_run_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, eventProbability_eq]
    refine congrArg (prob · _) (congrArg _ (funext fun c => congrArg _ (funext fun y => ?_)))
    cases sent c y <;> simp [through_run_bind, through_run_step, run_done, RandomizedOracleAlgorithm.run]
  rw [← funext (runs ruled)]
  refine (endRule_rare.prob (a₀ := (ofCommitAndProve first).withQueryLog.bind (last answer)) (fun h e => ?_) _).trans (add_le_add ?_ le_rfl)
  · simp only [last, through_run_bind]
    refine congrArg _ (funext fun c => congrArg _ (funext fun y => ?_))
    cases sent c y <;> simp [through_run_bind, through_run_step, same h _ e, RandomizedOracleAlgorithm.run]
  obtain ⟨Φ, Ψ, fair, bound, spent⟩ := Z.fair (((loud + pq : ℕ) : ℝ≥0∞) * Z.bound + B)
  let a' : Alg Prop := (ofCommitAndProve first).withQueryLog.bind (last answer)
  have hp' c := (RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 (hp c)
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c log xs y more zs, Reach h (ofCommitAndProve first) [] c xs ∧ (preimage log = preAt (logOf h xs) ∧ preimage (log ++ more) = preAt (logOf h zs)) ∧ Reach h (ofCommitAndProve (prover c)) (bitsOfBytes (row (name c)) :: xs) y zs ∧
      ((r = False ∧ ys = zs) ∨ ∃ x u, Reach h (answer x).asExperimentStep (bitsOfBytes (row [own x]) :: zs) u ys ∧ r = bad (name c) log (log ++ more) x u) := fun h r ys e => by
    obtain ⟨⟨c, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨⟨y, more⟩, zs, e2, e⟩ := reach_bind (a := (ofCommitAndProve (marked (name c) (prover c))).withQueryLog) e
    obtain ⟨e1, e0⟩ := reach_log e1; obtain ⟨e2, e0'⟩ := reach_log e2
    refine ⟨c, log, xs, y, more, zs, e1, ⟨by rw [← preimage_eq, e0]; simp, by rw [← preimage_eq, e0', e0]; simp⟩, e2, ?_⟩
    generalize sent (c, log) (y, more) = o at e
    rcases o with _ | x; · exact .inl e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind (a := (answer x).asExperimentStep) (xs := bitsOfBytes (row [own x]) :: zs) e
    exact .inr ⟨x, u, e3, rfl⟩
  refine (fair_prob_le (X := fun x => Z.X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (k := max 5 (k + t)) (N := all + pq + V + 1 + 1) (fun x => le_max_of_le_right (by simpa using few x)) fair bound {g | ¬ Fine g}
    (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨c, log, xs, y, more, zs, b, -, d, f⟩ := cut h r ys e
    have := (b.bound hc.few).2; have := (d.bound (hp' c)).2
    have : ys.length ≤ zs.length + 1 + V := by obtain ⟨-, rfl⟩ | ⟨x, u, f, -⟩ := f; exacts [by omega, (f.bound (hv x)).2]
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, log, xs, y, more, zs, b, e0, d, ⟨rfl, -⟩ | ⟨x, u, f, rfl⟩⟩ := cut h r ys e; · exact m.elim
    obtain ⟨rfl, l1, ac1⟩ := reach_asks _ _ f
    have s3 := suffix_logOf (h := h) (reach_suffix f)
    have s2 := suffix_logOf (h := h) ((reach_suffix d).trans ((List.suffix_cons _ _).trans (reach_suffix f)))
    have good : Game.Good Z.X _ := good_less (fun _ => List.subset_append_left ..) k
    have account (φ : Game.Log → ℝ≥0∞) (top) (t : Bytes → ℝ≥0∞) (z : ∀ τ, φ τ ≤ top) (quiet : ∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) (le : ∀ τ, τ <:+ logOf h ys → φ τ ≤ t (site τ)) :
        sumL φ (logOf h ys) ≤ (loud + pq : ℕ) * top + ((Compiler.asks h (answer x)).map t).sum := by
      have one : sumL φ (logOf h xs) ≤ loud * top := by simpa [logOf, mkLog, sumL] using hc.pays h _ _ _ b φ top z quiet
      have two told xs : sumL φ (logOf h (bitsOfBytes (row told) :: xs)) ≤ sumL φ (logOf h xs) := by
        rw [logOf_bytes, Game.push]
        split; · exact le_rfl
        rw [sumL, quiet _ (by simp only [site, List.headD_cons]; rw [use_even (by rw [row_length]; omega)]; omega), zero_add]
      refine ((ac1 φ t le).trans (add_le_add ((two ..).trans ((sumL_reach z (hp' c) d).trans (add_le_add ((two ..).trans one) le_rfl))) le_rfl)).trans_eq ?_
      rw [Nat.cast_add]; ring
    have all told (few : told.length ≤ 8 + t) log xs (e0 : preimage log = preAt (logOf h xs)) (s2 : logOf h (bitsOfBytes (row told) :: xs) <:+ logOf h ys) : ∀ d ∈ told, Ended Z.X (loud + pq) h d log (Compiler.asks h (answer x)) (logOf h ys) := fun d' md => by
      rw [logOf_bytes] at s2
      refine ⟨good, of_logOf ys, l1, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, account⟩
      have pl := row_places (X := Z.X) (t := t) few md
      have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
      have k' := k.mono s2
      unfold Game.push at q' k'
      split at q'; · exact q'
      rw [if_neg ‹_›] at k'
      refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
      rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
    obtain ⟨shown, cost⟩ := cover _ h _ log _ x _ _ (all _ (brief c) _ _ e0.1 s2) (all [own x] (by rw [List.length_singleton]; omega) _ _ e0.2 s3 _ (.head _)) good (not_not.1 nt) l1 m
    exact by_contra fun n => shown fun τ s b => n (spent _ _ τ ((account _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl cost)) s b)
  · rw [collisionAt_eq]
    exact (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans_eq (by ring)
variable {N O V I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig} {Known : I → AnyFiles.Step → Game.Log → Prop}
/-- Missed, where the model's digest is read in the later log. -/
def MissedLate (M : I → AnyFiles.Member N O V) (c : Commitment × Commitment) (log later : QueryLog) : AnyFiles.Sent I → List (Option (ℕ × V)) → Prop
  | .inl (i, a, b), _ => ¬((a.isSome → ((M i).model.extractor (M i).extract c.1 later).isSome) ∧ (b.isSome → ((M i).guard.extractor (M i).extract' c.2 log).isSome))
  | .inr (i, p, o, π, _), found => π.1.safeguardCommitment = c.2 ∧ ¬∃ w ∈ (M i).model.extractor (M i).extract c.1 later, ∃ g ∈ (M i).guard.extractor (M i).extract' c.2 log,
      (M i).claim w p o ∧ ∀ v, some (number ((π.1.client.drop 1).take 4), v) ∈ found → (M i).IsRight w g p o v
open Counted in
/-- memberGame, where the first digest comes with the message. -/
theorem memberLate [Inhabited O] (R : Roster M round total fine more Known) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields tests t : ℕ} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any)
    (passes : ∀ i, (∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (gives : ∀ i σ a data copy, ((M i).tied σ false a data copy → ((M i).extract a).isSome) ∧ ((M i).tied σ true a data copy → ((M i).extract' a).isSome))
    (gate : I → Det Bool) (tested : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H) :
    LateGame (8 + t) (fun h told log later (x : (Commitment × Commitment) × AnyFiles.Sent I) => (x.1.2 ∈ told ∧ (gate (who x.2)).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks M x.1 x.2), MissedLate M x.1 log later x.2 r)
      fun q n => q * round + (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (n + (tests + (queries + 35 + 2 ^ 32 * 34)) + 1) + 1 / 2 ^ 250 := by
  let Z := family M round fine more Known
  have short' c x : Few (checks M c x) (queries + 35 + 2 ^ 32 * 34) Any := by
    obtain ⟨i, a, b⟩ | ⟨i, p, o, π, y⟩ := x; · exact few_le (brief ..) (by omega)
    have s := R.slots i; have := Nat.clog_le_of_le_pow s; have := List.length_take_le (M i).slots y
    have rest b : Few ((M i).protocol.clientRest false p o π.1 b) 35 Any := few_le (few_rest (M i).protocol.toProtocol false p o π.1 b) (by show _ + Nat.clog 2 (M i).slots ≤ _; omega)
    have reads b file : Few ((M i).protocol.slotRead b file).run 34 Any := FewAlg.mono (a := 2 + Nat.clog 2 (M i).slots) (fun _ _ => trivial) (show FewAlg _ _ _ from few_slotRead (protocol := (M i).protocol.toProtocol) b file) (by omega)
    rw [checks]
    exact Counted.step (few ..) (fun b _ => Counted.step (rest b) (fun _ _ => Counted.mono (liftC (few_mapM (m := Det) fun file _ => reads b file)) (fun _ _ => trivial) (by omega)) (by omega)) (by omega)
  refine (late_at Z (k := 10 + fields) (t := t) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (B := tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) (V := tests + (queries + 35 + 2 ^ 32 * 34))
    (answer := fun x : (Commitment × Commitment) × AnyFiles.Sent I => gate (who x.2) >>= fun g => (checks M x.1 x.2).run >>= fun r => pure (g, r)) (ruled := fun x => gate (who x.2) >>= fun g => (checks M x.1 x.2).run.underRule endRule >>= fun r => pure (g, r))
    (·.1.1) (bad := fun told log later x r => (x.1.2 ∈ told ∧ r.1 = true) ∧ ∃ u ∈ r.2, MissedLate M x.1 log later x.2 u)
    (fun x => FewAlg.queryBound (Q := Any) (FewAlg.bind (tested _) (fun _ _ => FewAlg.bind (short' ..) (fun _ _ => trivial) (by omega)) (by omega))) (fun h x e => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, e])
    fun q h told log later ⟨c, x⟩ qs H all one good ok logged yes => ?_).via id (fun h told log later x k => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, id]; exact k) fun _ _ => le_rfl
  simp only [evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil, logged_append] at logged yes ⊢
  obtain ⟨⟨among, open'⟩, u, yes, no⟩ := yes
  have two := all c.2 among
  have known := opens _ h H logged.1 open'
  have p i := R.priced i (pieceOf (short (fn h)))
  have does := Check.does_of_at (c := checks M c x) yes
  suffices k : ¬ Z.Clean (short (fn h)) H ∧ (¬ Z.Clean (short (fn h)) H → Check.Costs h H (Z.weight (short (fn h)) H) (checks M c x) (4 * round + total + 3 * (1 / 2 ^ 256))) from
    ⟨k.1, by rw [List.map_append, List.sum_append]; exact add_le_add (atMost (tested _) (fun _ => iSup₂_le fun _ _ => Family.price_le ..) h) (k.2 k.1 logged.2)⟩
  replace logged := logged.2
  generalize Compiler.asks h (checks M c x).run = qs at does logged; clear all yes
  obtain ⟨i, a, b⟩ | ⟨i, pr, o, π, y⟩ := x
  · refine ⟨fun clean => no ?_, fun bad => ?_⟩
    · simp only [checks, Check.does_bind] at does
      obtain ⟨_, _, _, r1, ⟨_, _, _, r2, -, rfl⟩, rfl⟩ := does
      simp only [logged_append] at logged
      refine ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 s
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r1; exact (R.lone_shows i good known ok clean one (logged_append.1 logged.1).1).1 (passes i).1 (fun _ _ _ => (gives i _ _ _ _).1) r
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r2; exact (R.lone_shows i good known ok clean two (logged_append.1 logged.2.1).1).2 (passes i).2 (fun _ _ _ => (gives i _ _ _ _).2) r
    · have k := R.lone_costs (h := h) i good known bad
      refine (Check.costs_bind (f := fun _ => _) ?_ fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (k c.1 []).2.2
      · cases a; exacts [fun _ => zero_le, Check.costs_last (k ..).1 fun _ _ _ => le_rfl]
      · cases b; exacts [fun _ => zero_le, Check.costs_last (k ..).2.1 fun _ _ _ => le_rfl]
  refine ⟨fun clean => no.2 ?_, fun bad => Check.costs_last (R.costs i good known bad _ _) fun b _ _ => (Family.weight_silent _ _ H ?_).le⟩
  · simp only [checks, Check.does_bind, Check.does_liftM] at does
    obtain ⟨⟨root, outcome⟩, _, _, r1, ⟨_, _, _, r2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := does
    simp only [logged_append] at logged
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good r2 logged.2.1
    obtain ⟨-, z, z', ⟨mz, mz'⟩, w, ew, all⟩ := R.shows i good known one.of ok clean r1 logged.1
    have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
    obtain ⟨g, eg, right⟩ := all _ lt _ s pr rfl holds
    refine ⟨w, (one.extractor _ _ ((p i).1 false).1.1 mz.1 mz.2).trans ew, g, (two.extractor _ _ ((p i).1 true).1.1 (no.1 ▸ mz'.1) mz'.2).trans eg, right.1, fun v mem => right.2 v ?_⟩
    rw [evaluate_mapM] at mem; obtain ⟨file, mf, ef⟩ := List.mem_map.1 mem
    exact ((slot_read (protocol := (M i).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => logged.2.2 y (by rw [asks_mapM]; exact List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _ s
  · rw [Check.asked_bind]
    refine silent_append.2 ⟨rest_silent (M i).protocol.toProtocol false pr _ _ b h, ?_⟩
    cases Check.at h ((M i).protocol.clientRest false pr o π.1 b); · exact silent_nil
    rw [Option.elim_some, show Check.asked h (liftM _) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2, asks_mapM]
    exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M i).protocol.toProtocol b file h y hy
end KL.Picked
