-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsAfter.lean: one proof after an honest first step, whose queries count for collisions and pay their own price. After KL/AnySide, KL/AnyAt and KL/KeyedTight. -/
import KL.AnyAt
import KL.KeyedTight
set_option autoImplicit false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open Keyed.Proof (lone)
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
local notation "Det" => DeterministicOracleAlgorithm
variable {N O V I P X : Type} [DecidableEq N] {h : Hash} {H : Game.Log}
theorem gameAfter (Z : Family N) {k : ℕ} (few : ∀ x, (Z.X x).length ≤ max 5 k) {Fine : Game.Fn → Prop} {string B : ℝ≥0∞} (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string)
    {R State : Type} {w cq pq v : ℕ} {pre : Det P} {committer : P → Alg ((Commitment × Commitment) × State)} {prover : State → Alg X} {answer : Commitment × Commitment → X → Det R} {bad : Commitment × Commitment → QueryLog → X → R → Prop}
    (hw : pre.asExperimentStep.QueryBound w) (hc : ∀ p, (committer p).QueryBound cq) (hp : ∀ s, (prover s).QueryBound pq) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound v)
    (cover : ∀ h c log x H, (∀ d ∈ [c.1, c.2], Ended Z.X (cq + pq) h d log (Compiler.asks h pre ++ Compiler.asks h (answer c x)) H) → Fine (short (fn h)) → bad c log x ((answer c x).evaluate h) →
      ¬ Z.Clean (short (fn h)) H ∧ ((Compiler.asks h pre ++ Compiler.asks h (answer c x)).map (Z.weight (short (fn h)) H)).sum ≤ B) :
    Prob ((pre.asExperimentStep.bind committer).withQueryLog.bind fun a => (prover a.1.2).bind fun x => (answer a.1.1 x).asExperimentStep.bind fun r => .done (bad a.1.1 a.2 x r)) {p | p}
      ≤ ((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B + string + collisionErrorAt k (w + (cq + pq) + v) := by
  obtain ⟨Φ, Ψ, fair, bound, spent⟩ := Z.fair (((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B)
  let a' : Alg Prop := (pre.asExperimentStep.bind committer).withQueryLog.bind fun a => .query (bitsOfBytes ((digOfDigest a.1.1.1).bytes ++ (digOfDigest a.1.1.2).bytes)) fun _ =>
    (prover a.1.2).bind fun x => (answer a.1.1 x).asExperimentStep.bind fun r => .done (bad a.1.1 a.2 x r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' {p | p}) ?_
  · refine congrArg (eventProbability · _) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ p c st log us xs x zs u, Reach h pre.asExperimentStep [] p us ∧ Reach h (committer p) us (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h (prover st) (bitsOfBytes ((digOfDigest c.1).bytes ++ (digOfDigest c.2).bytes) :: xs) x zs ∧ Reach h (answer c x).asExperimentStep zs u ys ∧ r = bad c log x u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨x, zs, e2, e⟩ := reach_bind (a := prover st) e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind (a := (answer c x).asExperimentStep) e
    obtain ⟨e1, e0⟩ := reach_log e1
    obtain ⟨p, us, a, b⟩ := reach_bind e1
    exact ⟨p, c, st, log, us, xs, x, zs, u, a, b, by rw [← preimage_eq, e0]; simp, e2, e3, rfl⟩
  refine (fair_prob_le (N := w + (cq + pq) + v + 1) few fair bound {g | ¬ Fine g} (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨p, c, st, log, us, xs, x, zs, u, a, b, -, d, f, -⟩ := cut h r ys e
    have := (a.bound hw).2; have := (b.bound (hc p)).2; have := (d.bound (hp st)).2; have := (f.bound (hv c x)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨p, c, st, log, us, xs, x, zs, u, a, b, e0, d, f, rfl⟩ := cut h r ys e
    obtain ⟨-, l0, ac0⟩ := reach_asks _ _ a; obtain ⟨rfl, l1, ac1⟩ := reach_asks _ _ f
    have s2 := suffix_logOf (h := h) ((reach_suffix d).trans (reach_suffix f))
    rw [logOf_bytes] at s2
    have s0 := (suffix_logOf (h := h) (reach_suffix b)).trans ((suffix_push _ _ _).trans s2)
    have both : ∀ d ∈ [c.1, c.2], Ended Z.X (cq + pq) h d log (Compiler.asks h pre ++ Compiler.asks h (answer c x)) (logOf h ys) := fun d' md => by
      refine ⟨k, of_logOf ys, logged_append.2 ⟨fun y q => s0.subset (l0 y q), l1⟩, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, fun φ top t z quiet le => ?_⟩
      · have pl : digOfDigest d' ∈ Game.places Z.X ((digOfDigest c.1).bytes ++ (digOfDigest c.2).bytes) := by
          rcases List.mem_pair.1 md with rfl | rfl
          exacts [(both_places _ _).1, (both_places _ _).2.1]
        have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
        have k' := k.mono s2
        unfold push at q' k'
        split at q'
        · exact q'
        · next n =>
          rw [if_neg n] at k'
          refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
          rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
      · have one : sumL φ (logOf h us) ≤ ((Compiler.asks h pre).map t).sum := by simpa [logOf, mkLog, sumL] using ac0 φ t fun τ q => le τ (q.trans s0)
        have two : sumL φ (logOf h (bitsOfBytes ((digOfDigest c.1).bytes ++ (digOfDigest c.2).bytes) :: xs)) ≤ sumL φ (logOf h xs) := by
          rw [logOf_bytes, push]
          split
          · exact le_rfl
          · rw [sumL, quiet _ (by simp only [site, List.headD_cons]; rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]
        refine ((ac1 φ t le).trans (add_le_add ((sumL_reach z (hp st) d).trans (add_le_add (two.trans ((sumL_reach z (hc p) b).trans (add_le_add one le_rfl))) le_rfl)) le_rfl)).trans_eq ?_
        rw [List.map_append, List.sum_append, Nat.cast_add]; ring
    obtain ⟨shown, cost⟩ := cover h c log x _ both (not_not.1 nt) m
    by_contra n
    exact shown fun τ s b => n (spent _ _ τ (((both _ List.mem_cons_self).account _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl cost)) s b)
  · rw [collisionAt_eq]
    refine (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans (le_of_eq ?_)
    ring
open Keyed.Proof.Sound in
/-- After an honest first step a party names two commitments and then sends one message. With chance at most ε it is wrong at the hash function behind the rule. -/
def After (pre : Det P) (Wrong : Hash → Commitment × Commitment → QueryLog → X → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (a b : ℕ) (C St Answer : Type) (committer : P → CommitAndProve.OracleAlgorithm 256 (C × St)) (prover : C × St → CommitAndProve.OracleAlgorithm 256 Answer), (∀ p, (committer p).QueryBound a) → (∀ c, (prover c).QueryBound b) →
    ∀ (name : C × St → Commitment × Commitment) (sent : C × St → Answer → X),
      ∫⁻ hash, CommitAndProve.prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) {z | Wrong (endRule.on hash) (name z.1.1) z.1.2 (sent z.1.1 z.2)} ∂uniformRandomOracle ≤ ε (a + b)
theorem After.via {pre : Det P} {Wrong ε ε'} (k : After (X := X) pre Wrong ε) {Y : Type} {Wrong' : Hash → Commitment × Commitment → QueryLog → Y → Prop} (f : Y → X) (sub : ∀ h c log y, Wrong' h c log y → Wrong h c log (f y)) (le : ∀ q, ε q ≤ ε' q) :
    After pre Wrong' ε' := fun a b C St A committer prover x y name sent =>
  (le_trans (lintegral_mono fun _ => CommitAndProve.prob_mono _ fun _ => sub _ _ _ _) (k a b C St A committer prover x y name fun c r => f (sent c r))).trans (le _)
open Keyed.Proof.Sound in
theorem renamed {K C St : Type} (name : C × St → K) (committer : P → CommitAndProve.OracleAlgorithm 256 (C × St)) : ∀ pre : Det P,
    committerOf name (pre.asExperimentStep.toCommitAndProve.bind committer) = pre.asExperimentStep.bind fun p => committerOf name (committer p)
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => renamed name committer (k d))
/-- The check of a one-time file, if there is one. -/
def perhaps {S : Type} (part : Committed N S) (pieces : List Bytes) (c : Commitment) (file : Option Bytes) : Check Unit := file.elim (pure ()) fun f => lone part pieces c f >>= fun _ => pure ()
def perhapsBy {S : Type} (K : Option (Key N)) (part : Committed N S) (pieces : List Bytes) (c : Commitment) (file : Option Bytes) : Check Unit := file.elim (pure ()) fun f => loneBy K part pieces c f >>= fun _ => pure ()
/-- One-time files alone, or all files of a request. -/
abbrev Sent (I : Type) : Type := (I × Option Bytes × Option Bytes) ⊕ I × List Token × List Token × (ProofFiles × LinkFiles) × List Bytes
variable (M : I → Member N O V)
def checks (c : Commitment × Commitment) : Sent I → Check (List (Option (ℕ × V)))
  | .inl (i, a, b) => perhapsBy ((M i).onceKey false) (M i).model (M i).pieces c.1 a >>= fun _ => perhapsBy ((M i).onceKey true) (M i).guard (M i).pieces c.2 b >>= fun _ => pure []
  | .inr (i, p, o, π, y) => (M i).batch (c.1, π.1.safeguardCommitment) π.1 π.2 >>= fun b => (M i).protocol.clientRest false p o π.1 b >>= fun _ => liftM ((y.take (M i).slots).mapM fun file => ((M i).protocol.slotRead b file).run)
def Missed (c : Commitment × Commitment) (log : QueryLog) : Sent I → List (Option (ℕ × V)) → Prop
  | .inl (i, a, b), _ => ¬((a.isSome → ((M i).model.extractor (M i).extract c.1 log).isSome) ∧ (b.isSome → ((M i).guard.extractor (M i).extract' c.2 log).isSome))
  | .inr (i, p, o, π, _), found => π.1.safeguardCommitment = c.2 ∧ ¬∃ w ∈ (M i).model.extractor (M i).extract c.1 log, ∃ g ∈ (M i).guard.extractor (M i).extract' c.2 log,
      (M i).claim w p o ∧ ∀ v, some (number ((π.1.client.drop 1).take 4), v) ∈ found → (M i).IsRight w g p o v
variable {M} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig}
local notation "Z" => family M round fine more fun (_ : I) (_ : Step) (_ : Game.Log) => True
variable (R : Roster M round total fine more fun _ _ _ => True) (good : Game.Good (places more) H)
include R
include good in
/-- The sample of a key costs its error, at any root. -/
theorem Roster.sample_costs (bad : ¬ (Z).Clean (short (fn h)) H) {i s k} (e : k ∈ (M i).keyAt s) {r : Bytes} (l : r.length = 32) (lg : Logged h H (Compiler.asks h (k.part.point r))) :
    ((Compiler.asks h (k.part.point r)).map ((Z).weight (short (fn h)) H)).sum ≤ k.error := by
  have K := R.keysAt i s k e
  have a : Reading.asked h ((sampling N).start "sample3" (r ++ k.frame) []) [] = Compiler.asks h (k.part.point r) := (does_sampling (part := k.part) r []).2
  rw [← a] at lg ⊢
  simpa using (Z).start_costs good bad [] (rounds := sampling N) (roots := []) (errors := [k.error]) (by simp) ⟨by decide, by simpa [family] using K.1.2.1, fun _ => trivial⟩ (R.pointed good e (K.2.1 _ fun _ => trivial) l _) lg
open Counted in
theorem Roster.few_checks {c i p o π y n} (few : Few ((M i).batch (Prod.fst c, (Prod.fst π).safeguardCommitment) π.1 π.2) n Any) : Few (checks M c (.inr (i, p, o, π, y))) (n + 35 + 2 ^ 32 * 34) Any := by
  have s := R.slots i; have := Nat.clog_le_of_le_pow s; have := List.length_take_le (M i).slots y
  have rest b : Few ((M i).protocol.clientRest false p o π.1 b) 35 Any := few_le (few_rest (M i).protocol.toProtocol false p o π.1 b) (by show _ + Nat.clog 2 (M i).slots ≤ _; omega)
  have reads b file : Few ((M i).protocol.slotRead b file).run 34 Any := FewAlg.mono (a := 2 + Nat.clog 2 (M i).slots) (fun _ _ => trivial) (show FewAlg _ _ _ from few_slotRead (protocol := (M i).protocol.toProtocol) b file) (by omega)
  rw [checks]
  exact Counted.step few (fun b _ => Counted.step (rest b) (fun _ _ => Counted.mono (liftC (few_mapM (m := Det) fun file _ => reads b file)) (fun _ _ => trivial) (by omega)) (by omega)) (by omega)
open Counted Keyed.Proof.Sound in
/-- **One message at a member of the prover's choice.** -/
theorem Roster.after [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields w : ℕ} {extra} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any)
    (passes : ∀ i, (∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (gives : ∀ i σ a data copy, ((M i).tied σ false a data copy → ((M i).extract a).isSome) ∧ ((M i).tied σ true a data copy → ((M i).extract' a).isSome))
    {pre : Det P} (short' : FewAlg pre w Any) (paid : ∀ h H, Game.Good (places more) H → ¬ (Z).Clean (short (fn h)) H → Logged h H (Compiler.asks h pre) → ((Compiler.asks h pre).map ((Z).weight (short (fn h)) H)).sum ≤ extra) :
    After pre (fun h c log x => ∃ r ∈ Check.at h (checks M c x), Missed M c log x r)
      fun q => q * round + (extra + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields) (w + q + (queries + 35 + 2 ^ 32 * 34)) + 1 / 2 ^ 250 := by
  intro a b C St A committer prover x y name sent
  have game := gameAfter (Z) (k := 10 + fields) (fun x => ((List.length_append ..).trans_le (add_le_add le_rfl (narrow x))).trans (le_max_right ..)) (Fine := fun g => fine (pieceOf g)) rare (B := extra + (4 * round + total + 3 * (1 / 2 ^ 256))) (v := queries + 35 + 2 ^ 32 * 34)
    (answer := fun c x => (checks M c x).run) (bad := fun c log x r => ∃ u ∈ r, Missed M c log x u) short'.queryBound (fun p => committerOf_bound name (x p)) (proverOf_bound sent y) (fun c x => FewAlg.queryBound (Q := fun r => ∀ u ∈ r, Any u) ?_) fun h c log x H both ok ⟨u, yes, no⟩ => ?_
  · refine le_trans (le_of_eq (lintegral_congr fun hash => .symm ?_)) ((endRule_rare.prob (a := (committerOf name (pre.asExperimentStep.toCommitAndProve.bind committer)).withQueryLog.bind fun a => (proverOf sent prover a.1.2).bind fun x =>
      ((checks M a.1.1 x).run.underRule endRule).asExperimentStep.bind fun r => .done (∃ u ∈ r, Missed M a.1.1 a.2 x u)) (fun h e => by simp only [renamed, through_run_bind, through_run_step, evaluate_underRule, e]) _).trans (add_le_add game le_rfl))
    simp only [through_run_bind, through_run_step, run_done, PMF.pure_bind, evaluate_underRule]
    exact run_renamed hash name sent _ prover (fun c log x => ∃ u ∈ Check.at (endRule.on hash) (checks M c x), Missed M c log x u) _
  · obtain ⟨i, a, b⟩ | ⟨i, p, o, π, y⟩ := x
    exacts [few_le (brief ..) (by omega), R.few_checks (few ..)]
  have one := both c.1 (by simp); have two := both c.2 (by simp); have good : Game.Good (places more) H := one.good
  obtain ⟨l0, logged⟩ := logged_append.1 one.logged
  have p i := R.priced i (pieceOf (short (fn h)))
  have does := Check.does_of_at (c := checks M c x) yes
  suffices k : ¬ (Z).Clean (short (fn h)) H ∧ (¬ (Z).Clean (short (fn h)) H → Check.Costs h H ((Z).weight (short (fn h)) H) (checks M c x) (4 * round + total + 3 * (1 / 2 ^ 256))) from
    ⟨k.1, by rw [List.map_append, List.sum_append]; exact add_le_add (paid h H good k.1 l0) (k.2 k.1 logged)⟩
  generalize Compiler.asks h (checks M c x).run = qs at does logged; clear l0 both yes
  obtain ⟨i, a, b⟩ | ⟨i, pr, o, π, y⟩ := x
  · refine ⟨fun clean => no ?_, fun bad => ?_⟩
    · simp only [checks, Check.does_bind] at does
      obtain ⟨_, _, _, r1, ⟨_, _, _, r2, -, rfl⟩, rfl⟩ := does
      simp only [logged_append] at logged
      refine ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 s
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r1; exact (R.lone_shows i good (fun _ => trivial) ok clean one (logged_append.1 logged.1).1).1 (passes i).1 (fun _ _ _ => (gives i _ _ _ _).1) r
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r2; exact (R.lone_shows i good (fun _ => trivial) ok clean two (logged_append.1 logged.2.1).1).2 (passes i).2 (fun _ _ _ => (gives i _ _ _ _).2) r
    · have k := R.lone_costs (h := h) i good (fun _ => trivial) bad
      refine (Check.costs_bind (f := fun _ => _) ?_ fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (k c.1 []).2.2
      · cases a; exacts [fun _ => zero_le, Check.costs_last (k ..).1 fun _ _ _ => le_rfl]
      · cases b; exacts [fun _ => zero_le, Check.costs_last (k ..).2.1 fun _ _ _ => le_rfl]
  refine ⟨fun clean => no.2 ?_, fun bad => Check.costs_last (R.costs i good (fun _ => trivial) bad _ _) fun b _ _ => (Family.weight_silent _ _ H ?_).le⟩
  · simp only [checks, Check.does_bind, Check.does_liftM] at does
    obtain ⟨⟨root, outcome⟩, _, _, r1, ⟨_, _, _, r2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := does
    simp only [logged_append] at logged
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good r2 logged.2.1
    obtain ⟨-, z, z', ⟨mz, mz'⟩, w, ew, all⟩ := R.shows i good (fun _ => trivial) one.of ok clean r1 logged.1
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
end KL.AnyFiles
