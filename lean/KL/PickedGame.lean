-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedGame.lean: one message after a first stage in which a cheater and honest steps take turns. Only queries that can be steps of a transcript pay for a lucky round; all count for collisions. After KL/KeyedKitsGame and KL/PathsAfter. -/
import KL.KeyedKitsGame
import KL.PickedNotion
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
variable {α β : Type}
/-- At most `all` queries, which pay as `loud` ones do. -/
structure Asks (a : Alg α) (loud all : ℕ) : Prop where
  few : a.QueryBound all
  pays : ∀ h xs r ys, Reach h a xs r ys → ∀ (φ : Game.Log → ℝ≥0∞) top, (∀ τ, φ τ ≤ top) → (∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) → sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + loud * top
namespace Asks
theorem of {a : Alg α} {n} (few : a.QueryBound n) : Asks a n n := ⟨few, fun _ _ _ _ e _ _ t _ => sumL_reach t few e⟩
theorem mono {a : Alg α} {l n l' n'} (k : Asks a l n) (u : l ≤ l') (v : n ≤ n') : Asks a l' n' :=
  ⟨ManyProofsKit.qb_mono v k.few, fun h xs r ys e φ top t z => (k.pays h xs r ys e φ top t z).trans (by gcongr)⟩
theorem bind {a : Alg α} {f : α → Alg β} {l n l' n'} (k : Asks a l n) (next : ∀ x, Asks (f x) l' n') : Asks (a.bind f) (l + l') (n + n') :=
  ⟨ManyProofsKit.qb_bind k.few fun x => (next x).few, fun h xs r ys e φ top t z => by
    obtain ⟨v, zs, x, y⟩ := reach_bind e
    exact (((next v).pays h _ _ _ y φ top t z).trans (add_le_add (k.pays h _ _ _ x φ top t z) le_rfl)).trans_eq (by rw [Nat.cast_add]; ring)⟩
theorem done (x : α) : Asks (.done x) 0 0 := of trivial
/-- An honest step, of whose queries few aren't silent. -/
theorem step {a : Det α} {l n : ℕ} (few : FewAlg a n Any) (paid : ∀ h H (W : Bytes → ℝ≥0∞) top, (∀ y, W y ≤ top) → (∀ qs, Silent qs → (qs.map W).sum = 0) → Logged h H (Compiler.asks h a) → ((Compiler.asks h a).map W).sum ≤ l * top) :
    Asks a.asExperimentStep l n := ⟨few.queryBound, fun h xs r ys e φ top t z => by
  obtain ⟨-, lg, ac⟩ := reach_asks _ _ e
  refine (ac φ (fun y => if use y ≠ 2 ∧ use y ≠ 44 then 0 else top) fun τ _ => ?_).trans (add_le_add le_rfl (paid h _ _ top (fun y => ?_) (fun qs s => List.sum_eq_zero (List.forall_mem_map.2 fun y m => if_pos (s y m))) lg))
  · split; exacts [(z τ ‹_›).le, t τ]
  · split; exacts [zero_le, le_rfl]⟩
end Asks
theorem atMost {a : Det α} {n} (few : FewAlg a n Any) {W : Bytes → ℝ≥0∞} {top} (le : ∀ y, W y ≤ top) (h) : ((Compiler.asks h a).map W).sum ≤ n * top :=
  (List.sum_le_card_nsmul _ top (List.forall_mem_map.2 fun _ _ => le _)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact asks_le few)
/-- **A game on digests after any first stage.** Up to `most` digests are named, and one message follows, or none. The chance that it is wrong is measurable and small. -/
def Game (most : ℕ) {X : Type} (Wrong : Hash → List Commitment → QueryLog → X → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (loud all b : ℕ) (C St Answer : Type) (first : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer), Asks (ofCommitAndProve first) loud all → (∀ c, (prover c).QueryBound b) →
    ∀ (name : C × St → List Commitment) (sent : (C × St) × QueryLog → Answer → Option X), (∀ c, (name c).length ≤ most) →
      ∫⁻ hash, prob (stages hash first prover) {z | ∃ x ∈ sent z.1 z.2, Wrong hash (name z.1.1) z.1.2 x} ∂uniformRandomOracle ≤ ε (loud + b) (all + b)
theorem Game.via {most X Y Wrong ε ε'} (g : Game most (X := X) Wrong ε) {Wrong' : Hash → List Commitment → QueryLog → Y → Prop} (f : Y → X) (sub : ∀ h c log y, Wrong' h c log y → Wrong h c log (f y)) (le : ∀ q n, ε q n ≤ ε' q n) :
    Game most Wrong' ε' := fun l n b C St A first prover x y name sent few =>
  by
  refine (le_trans (lintegral_mono fun _ => CommitAndProve.prob_mono _ ?_) (g l n b C St A first prover x y name (fun c r => (sent c r).map f) few)).trans (le ..)
  exact fun _ ⟨_, m, k⟩ => ⟨_, Option.mem_map_of_mem f m, sub _ _ _ _ k⟩
open OneLog in
/-- Keyed.Proof.OneGame.gameOn_at, after any first stage. The answer reads the hash function as it is where the rule changes nothing. -/
theorem game_at {Name X R : Type} [DecidableEq Name] (Z : Family Name) {k t V : ℕ} (few : ∀ x, (Z.X x).length ≤ k) {Fine : Game.Fn → Prop} {string B}
    (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {answer ruled : X → Det R} {bad : List Commitment → QueryLog → X → R → Prop} (hv : ∀ x, (answer x).asExperimentStep.QueryBound V)
    (same : ∀ h x, endRule.on h = h → (ruled x).evaluate h = (answer x).evaluate h)
    (cover : ∀ q h c log x qs H, (∀ d ∈ c, Ended Z.X q h d log qs H) → Game.Good Z.X H → Fine (short (fn h)) → Logged h H (Compiler.asks h (answer x)) → bad c log x ((answer x).evaluate h) →
      ¬ Z.Clean (short (fn h)) H ∧ ((Compiler.asks h (answer x)).map (Z.weight (short (fn h)) H)).sum ≤ B) :
    Game (8 + t) (fun h c log x => bad c log x ((ruled x).evaluate h)) fun q n => q * Z.bound + B + string + collisionErrorAt (k + t) (n + V) + 1 / 2 ^ 250 := by
  intro loud all pq C St A first prover hc hp name sent brief
  let last (answer : X → Det R) (a : (C × St) × QueryLog) : Alg Prop := (ofCommitAndProve (prover a.1)).bind fun y => (sent a y).elim (.done False) fun x => (answer x).asExperimentStep.bind fun r => .done (bad (name a.1) a.2 x r)
  have runs (answer h) : eventProbability (((ofCommitAndProve first).withQueryLog.bind (last answer)).run h) {p | p} = prob (stages h first prover) {z | ∃ x ∈ sent z.1 z.2, bad (name z.1.1) z.1.2 x ((answer x).evaluate h)} := by
    refine .trans ?_ (prob_stages h first prover (fun c y => ∃ x ∈ sent c y, bad (name c.1) c.2 x ((answer x).evaluate h)) {p | p})
    simp only [last, through_run_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, eventProbability_eq]
    refine congrArg (prob · _) (congrArg _ (funext fun c => congrArg _ (funext fun y => ?_)))
    cases sent c y <;> simp [through_run_bind, through_run_step, run_done]
  rw [← funext (runs ruled)]
  refine (endRule_rare.prob (a₀ := (ofCommitAndProve first).withQueryLog.bind (last answer)) (fun h e => ?_) _).trans (add_le_add ?_ le_rfl)
  · simp only [last, through_run_bind]
    refine congrArg _ (funext fun c => congrArg _ (funext fun y => ?_))
    cases sent c y <;> simp [through_run_bind, through_run_step, same h _ e]
  obtain ⟨Φ, Ψ, fair, bound, spent⟩ := Z.fair (((loud + pq : ℕ) : ℝ≥0∞) * Z.bound + B)
  let a' : Alg Prop := (ofCommitAndProve first).withQueryLog.bind fun a => .query (bitsOfBytes (row (name a.1))) fun _ => last answer a
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' {p | p}) ?_
  · refine congrArg (eventProbability · _) (run_congr (fun _ => ?_) _)
    rfl
  have hp' c := (RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 (hp c)
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c log xs y zs, Reach h (ofCommitAndProve first) [] c xs ∧ preimage log = preAt (logOf h xs) ∧ Reach h (ofCommitAndProve (prover c)) (bitsOfBytes (row (name c)) :: xs) y zs ∧
      ((r = False ∧ ys = zs) ∨ ∃ x u, Reach h (answer x).asExperimentStep zs u ys ∧ r = bad (name c) log x u) := fun h r ys e => by
    obtain ⟨⟨c, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨y, zs, e2, e⟩ := reach_bind (a := ofCommitAndProve (prover c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    refine ⟨c, log, xs, y, zs, e1, by rw [← preimage_eq, e0]; simp, e2, ?_⟩
    generalize sent (c, log) y = o at e
    rcases o with _ | x; · exact .inl e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind (a := (answer x).asExperimentStep) e
    exact .inr ⟨x, u, e3, rfl⟩
  refine (fair_prob_le (X := fun x => Z.X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (k := max 5 (k + t)) (N := all + pq + V + 1) (fun x => le_max_of_le_right (by simpa using few x)) fair bound {g | ¬ Fine g}
    (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨c, log, xs, y, zs, b, -, d, f⟩ := cut h r ys e
    have := (b.bound hc.few).2; have := (d.bound (hp' c)).2
    have : ys.length ≤ zs.length + V := by obtain ⟨-, rfl⟩ | ⟨x, u, f, -⟩ := f; exacts [Nat.le_add_right .., (f.bound (hv x)).2]
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, log, xs, y, zs, b, e0, d, ⟨rfl, -⟩ | ⟨x, u, f, rfl⟩⟩ := cut h r ys e; · exact m.elim
    obtain ⟨rfl, l1, ac1⟩ := reach_asks _ _ f
    have s2 := suffix_logOf (h := h) ((reach_suffix d).trans (reach_suffix f))
    rw [logOf_bytes] at s2
    have good : Game.Good Z.X _ := good_less (fun _ => List.subset_append_left ..) k
    have account (φ : Game.Log → ℝ≥0∞) (top) (t : Bytes → ℝ≥0∞) (z : ∀ τ, φ τ ≤ top) (quiet : ∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) (le : ∀ τ, τ <:+ logOf h ys → φ τ ≤ t (site τ)) :
        sumL φ (logOf h ys) ≤ (loud + pq : ℕ) * top + ((Compiler.asks h (answer x)).map t).sum := by
      have one : sumL φ (logOf h xs) ≤ loud * top := by simpa [logOf, mkLog, sumL] using hc.pays h _ _ _ b φ top z quiet
      have two : sumL φ (logOf h (bitsOfBytes (row (name c)) :: xs)) ≤ sumL φ (logOf h xs) := by
        rw [logOf_bytes, Game.push]
        split; · exact le_rfl
        rw [sumL, quiet _ (by simp only [site, List.headD_cons]; rw [use_even (by rw [row_length]; omega)]; omega), zero_add]
      refine ((ac1 φ t le).trans (add_le_add ((sumL_reach z (hp' c) d).trans (add_le_add (two.trans one) le_rfl)) le_rfl)).trans_eq ?_
      rw [Nat.cast_add]; ring
    have all : ∀ d ∈ name c, Ended Z.X (loud + pq) h d log (Compiler.asks h (answer x)) (logOf h ys) := fun d' md => by
      refine ⟨good, of_logOf ys, l1, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, account⟩
      have pl := row_places (X := Z.X) (t := t) (brief c) md
      have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
      have k' := k.mono s2
      unfold Game.push at q' k'
      split at q'; · exact q'
      rw [if_neg ‹_›] at k'
      refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
      rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
    obtain ⟨shown, cost⟩ := cover _ h _ log x _ _ all good (not_not.1 nt) l1 m
    exact by_contra fun n => shown fun τ s b => n (spent _ _ τ ((account _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl cost)) s b)
  · rw [collisionAt_eq]
    exact (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans_eq (by ring)
variable {N O V I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig} {Known : I → AnyFiles.Step → Game.Log → Prop}
/-- The member of a message. -/
def who : AnyFiles.Sent I → I := Sum.elim (·.1) (·.1)
open Counted in
/-- **One message at a member of the prover's choice**, under two of the named digests, if the member passes its gate. -/
theorem memberGame [Inhabited O] (R : Roster M round total fine more Known) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields tests t : ℕ} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any)
    (passes : ∀ i, (∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (gives : ∀ i σ a data copy, ((M i).tied σ false a data copy → ((M i).extract a).isSome) ∧ ((M i).tied σ true a data copy → ((M i).extract' a).isSome))
    (gate : I → Det Bool) (tested : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H) :
    Game (8 + t) (fun h told log (x : (Commitment × Commitment) × AnyFiles.Sent I) => ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (gate (who x.2)).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks M x.1 x.2), Missed M x.1 log x.2 r)
      fun q n => q * round + (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (n + (tests + (queries + 35 + 2 ^ 32 * 34))) + 1 / 2 ^ 250 := by
  let Z := family M round fine more Known
  have short' c x : Few (checks M c x) (queries + 35 + 2 ^ 32 * 34) Any := by
    obtain ⟨i, a, b⟩ | ⟨i, p, o, π, y⟩ := x; · exact few_le (brief ..) (by omega)
    have s := R.slots i; have := Nat.clog_le_of_le_pow s; have := List.length_take_le (M i).slots y
    have rest b : Few ((M i).protocol.clientRest false p o π.1 b) 35 Any := few_le (few_rest (M i).protocol.toProtocol false p o π.1 b) (by show _ + Nat.clog 2 (M i).slots ≤ _; omega)
    have reads b file : Few ((M i).protocol.slotRead b file).run 34 Any := FewAlg.mono (a := 2 + Nat.clog 2 (M i).slots) (fun _ _ => trivial) (show FewAlg _ _ _ from few_slotRead (protocol := (M i).protocol.toProtocol) b file) (by omega)
    rw [checks]
    exact Counted.step (few ..) (fun b _ => Counted.step (rest b) (fun _ _ => Counted.mono (liftC (few_mapM (m := Det) fun file _ => reads b file)) (fun _ _ => trivial) (by omega)) (by omega)) (by omega)
  refine (game_at Z (k := 10 + fields) (t := t) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (B := tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) (V := tests + (queries + 35 + 2 ^ 32 * 34))
    (answer := fun x : (Commitment × Commitment) × AnyFiles.Sent I => gate (who x.2) >>= fun g => (checks M x.1 x.2).run >>= fun r => pure (g, r)) (ruled := fun x => gate (who x.2) >>= fun g => (checks M x.1 x.2).run.underRule endRule >>= fun r => pure (g, r))
    (bad := fun told log x r => ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ r.1 = true) ∧ ∃ u ∈ r.2, Missed M x.1 log x.2 u)
    (fun x => FewAlg.queryBound (Q := Any) (FewAlg.bind (tested _) (fun _ _ => FewAlg.bind (short' ..) (fun _ _ => trivial) (by omega)) (by omega))) (fun h x e => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, e])
    fun q h told log ⟨c, x⟩ qs H all good ok logged yes => ?_).via id (fun h told log x k => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, id]; exact k) fun _ _ => le_rfl
  simp only [evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil, logged_append] at logged yes ⊢
  obtain ⟨⟨among, open'⟩, u, yes, no⟩ := yes
  have one := all c.1 among.1; have two := all c.2 among.2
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
/-- What it takes to open a commitment. -/
structure Opening where
  Secret : Type
  part : Committed ℕ Secret
  pieces : List Bytes
  extract : Oracle → Option Secret
  opens : part.Opens extract ∧ part.publicFiles = []
  few : ∀ secret coins, FewAlg (part.commit pieces secret coins) (2 ^ 48) Any
/-- **An opening of any named digest, under any frame and code,** is to the extracted secret, short of a collision. -/
theorem openGame {t : ℕ} (part : I → Opening) : Game (8 + t) (fun h told log (x : Σ i, (part i).Secret × (part i).part.Randomness) => let P := part x.1; let c := (P.part.commit P.pieces x.2.1 x.2.2).evaluate (endRule.on h)
    c ∈ told ∧ P.part.extractor P.extract c log ≠ some x.2.1) fun _ n => collisionErrorAt (10 + t) (n + 2 ^ 48) + 1 / 2 ^ 250 := by
  refine (game_at (Name := ℕ) ⟨AnyFiles.places fun _ => [], 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 10) (t := t) (fun _ => le_rfl) (Fine := fun _ => True) (string := 0) (B := 0) (by simp)
    (answer := fun x : Σ i, (part i).Secret × (part i).part.Randomness => (part x.1).part.commit (part x.1).pieces x.2.1 x.2.2) (ruled := fun x => ((part x.1).part.commit (part x.1).pieces x.2.1 x.2.2).underRule endRule)
    (bad := fun told log x c => c ∈ told ∧ (part x.1).part.extractor (part x.1).extract c log ≠ some x.2.1) (fun x => FewAlg.queryBound ((part _).few ..)) (fun h x e => by rw [evaluate_underRule, e]) ?_).via id
      (fun h told log x k => by simpa only [evaluate_underRule, id] using k) fun q n => by simp
  rintro q h c log ⟨i, w, r⟩ qs H all - - l ⟨among, no⟩
  refine (no ?_).elim
  have ended := all _ among
  obtain ⟨root, m, reads⟩ := commit_opens (part i).opens.1 ended.good l
  have e : (part i).part.input h root.bytes = tagged 7 ((part i).part.frame ++ root.bytes) := by simp [Committed.input, Committed.fileHashes, (part i).opens.2]
  have n : (part i).part.frame.length + 32 * (part i).part.publicFiles.length + 32 = (unH ((part i).part.input h root.bytes)).length := by simp [e, unH_tagged, (part i).opens.2, Dig.length_bytes]
  rw [ended.extractor _ _ (part i).opens.1.1 m (AnyFiles.last_mem (more := fun _ => []) (o := 32) (by decide) n), digAt_input _ h root.length_bytes, Dig.ofBytes_bytes, reads]
end KL.Picked
