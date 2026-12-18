-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsGame.lean: one game over the members of a family, for a one-time file alone or all checks of a request. Any number of commitments are told, and the message may follow the committer's queries. After KL/KeyedTight, KL/PathsAfter and KL/FinalAnyMet (bindsAny). -/
import KL.PathsAfter
import KL.PolicyGame
noncomputable section
namespace KL.Keyed.Proof.OneGame
open FlashProve FlashProve.Compiler VerifiableInference KL.AnyFiles
open HashCore hiding Bytes
open HashCore.Game
open scoped ENNReal Classical
section
variable {P C X R : Type}
/-- After an honest first step a party names commitments. It then sends one message, which may follow all queries so far and is answered. What the answer shows is bad with chance at most ε. -/
def GameOn (pre : DeterministicOracleAlgorithm P) (answer : C → X → DeterministicOracleAlgorithm R) (bad : C → QueryLog → X → R → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ cq pq (St : Type) (committer : P → RandomizedOracleAlgorithm (C × St)), (∀ p, (committer p).QueryBound cq) → ∀ prover : St → QueryLog → RandomizedOracleAlgorithm X, (∀ st log, (prover st log).QueryBound pq) →
    Prob ((pre.asExperimentStep.bind committer).withQueryLog.bind fun a => (prover a.1.2 a.2).bind fun x => (answer a.1.1 x).asExperimentStep.bind fun r => .done (bad a.1.1 a.2 x r)) {p | p} ≤ ε (cq + pq)
variable {pre : DeterministicOracleAlgorithm P} {answer : C → X → DeterministicOracleAlgorithm R} {bad : C → QueryLog → X → R → Prop} {ε : ℕ → ℝ≥0∞}
theorem GameOn.ruled (g : GameOn pre answer bad ε) : GameOn pre (fun c x => (answer c x).underRule endRule) bad fun q => ε q + 1 / 2 ^ 250 := fun cq pq St com hc prover hp =>
  (endRule_rare.prob (fun h e => by simp only [through_run_bind, through_run_step, evaluate_underRule, e]) _).trans (add_le_add (g cq pq St com hc prover hp) le_rfl)
theorem GameOn.more {ε'} (g : GameOn pre answer bad ε) (le : ∀ q, ε q ≤ ε' q) : GameOn pre answer bad ε' := fun a b c d e f k => (g a b c d e f k).trans (le _)
theorem GameOn.via {Y : Type} {answer' : C → Y → DeterministicOracleAlgorithm R} {bad' : C → QueryLog → Y → R → Prop} (g : GameOn pre answer bad ε) (f : Y → X)
    (same : ∀ h c y, (answer' c y).evaluate h = (answer c (f y)).evaluate h) (worse : ∀ c log y r, bad' c log y r → bad c log (f y) r) : GameOn pre answer' bad' ε := fun a b St committer few prover few' => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (g a b St committer few (fun s log => (prover s log).bind fun y => .done (f y)) fun s log => VerifiableInference.queryBound_map _ _ _ (few' s log))
  generalize pre.asExperimentStep.bind committer = first
  simp only [same, through_run_bind, through_run_step, run_done, PMF.pure_bind, PMF.bind_bind, eventProbability_eq, CommitAndProve.prob_bind, CommitAndProve.prob_pure]
  refine CommitAndProve.expect_mono _ fun c => CommitAndProve.expect_mono _ fun y => ?_
  split_ifs with u v <;> first | exact le_rfl | exact zero_le | exact (v (worse _ _ _ _ u)).elim
open Sound in
/-- The same in the terms of the notion. -/
theorem GameOn.rare (g : GameOn pre answer bad ε) {D St Answer : Type} {committer : P → CommitAndProve.OracleAlgorithm 256 (D × St)} {prover : D × St → CommitAndProve.OracleAlgorithm 256 Answer} {a b}
    (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b) (name : D × St → C) (sent : (D × St) × QueryLog → Answer → X) :
    Rare (pre.asExperimentStep.toCommitAndProve.bind committer) prover (fun hash c x => bad (name c.1) c.2 (sent c x) ((answer (name c.1) (sent c x)).evaluate hash)) (ε (a + b)) := by
  refine .of_prob (g a b _ _ (fun p => committerOf_bound name (few p)) (fun c log => proverOf (fun c => sent (c, log)) prover c) fun c log => proverOf_bound _ few' c) fun hash => ?_
  rw [← AnyFiles.renamed]
  refine .trans ?_ (prob_stages hash _ prover (fun c x => bad (name c.1) c.2 (sent c x) ((answer (name c.1) (sent c x)).evaluate hash)) {p | p})
  generalize pre.asExperimentStep.toCommitAndProve.bind committer = first
  simp only [proverOf, committerOf, through_run_bind, through_run_step, run_done, run_withQueryLog_map, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve,
    RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, eventProbability_eq]
open OneLog MeasureTheory in
/-- AnyFiles.gameAfter with any number of told commitments, as OneLog.games. -/
theorem gameOn_at {Name : Type} [DecidableEq Name] (Z : Family Name) {k t w V : ℕ} (few : ∀ x, (Z.X x).length ≤ k) {Fine : Game.Fn → Prop} {string extra B}
    (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) (told : C → List Commitment) (brief : ∀ c, (told c).length ≤ 8 + t) (hw : FewAlg pre w Any) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ q h c log x qs H, (∀ d ∈ told c, Ended Z.X q h d log qs H) → Game.Good Z.X H → Fine (short (fn h)) → Logged h H (Compiler.asks h (answer c x)) → bad c log x ((answer c x).evaluate h) → ¬ Z.Clean (short (fn h)) H)
    (paid : ∀ h H, Game.Good Z.X H → ¬ Z.Clean (short (fn h)) H → Logged h H (Compiler.asks h pre) → ((Compiler.asks h pre).map (Z.weight (short (fn h)) H)).sum ≤ extra)
    (costs : ∀ h c x H, Game.Good Z.X H → ¬ Z.Clean (short (fn h)) H → Logged h H (Compiler.asks h (answer c x)) → ((Compiler.asks h (answer c x)).map (Z.weight (short (fn h)) H)).sum ≤ B) :
    GameOn pre answer bad fun q => q * Z.bound + (extra + B) + string + collisionErrorAt (k + t) (w + q + V) := by
  intro cq pq St committer hc prover hp
  obtain ⟨Φ, Ψ, fair, bound, spent⟩ := Z.fair (((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + (extra + B))
  let a' : Alg Prop := (pre.asExperimentStep.bind committer).withQueryLog.bind fun a => .query (bitsOfBytes (row (told a.1.1))) fun _ =>
    (prover a.1.2 a.2).bind fun x => (answer a.1.1 x).asExperimentStep.bind fun r => .done (bad a.1.1 a.2 x r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' {p | p}) ?_
  · refine congrArg (eventProbability · _) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ p c st log us xs x zs u, Reach h pre.asExperimentStep [] p us ∧ Reach h (committer p) us (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h (prover st log) (bitsOfBytes (row (told c)) :: xs) x zs ∧ Reach h (answer c x).asExperimentStep zs u ys ∧ r = bad c log x u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨x, zs, e2, e⟩ := reach_bind (a := prover st log) e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind (a := (answer c x).asExperimentStep) e
    obtain ⟨e1, e0⟩ := reach_log e1
    obtain ⟨p, us, a, b⟩ := reach_bind e1
    exact ⟨p, c, st, log, us, xs, x, zs, u, a, b, by rw [← preimage_eq, e0]; simp, e2, e3, rfl⟩
  refine (fair_prob_le (X := fun x => Z.X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (k := max 5 (k + t)) (N := w + (cq + pq) + V + 1) (fun x => le_max_of_le_right (by simpa using few x)) fair bound {g | ¬ Fine g}
    (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨p, c, st, log, us, xs, x, zs, u, a, b, -, d, f, -⟩ := cut h r ys e
    have := (a.bound hw.queryBound).2; have := (b.bound (hc p)).2; have := (d.bound (hp st log)).2; have := (f.bound (hv c x)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨p, c, st, log, us, xs, x, zs, u, a, b, e0, d, f, rfl⟩ := cut h r ys e
    obtain ⟨-, l0, ac0⟩ := reach_asks _ _ a; obtain ⟨rfl, l1, ac1⟩ := reach_asks _ _ f
    have s2 := suffix_logOf (h := h) ((reach_suffix d).trans (reach_suffix f))
    rw [logOf_bytes] at s2
    have s0 := (suffix_logOf (h := h) (reach_suffix b)).trans ((suffix_push _ _ _).trans s2)
    have good : Game.Good Z.X _ := good_less (fun _ => List.subset_append_left ..) k
    have l0' : Logged h (logOf h ys) (Compiler.asks h pre) := fun y q => s0.subset (l0 y q)
    have account (φ : Game.Log → ℝ≥0∞) (top) (t : Bytes → ℝ≥0∞) (z : ∀ τ, φ τ ≤ top) (quiet : ∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) (le : ∀ τ, τ <:+ logOf h ys → φ τ ≤ t (site τ)) :
        sumL φ (logOf h ys) ≤ (cq + pq : ℕ) * top + ((Compiler.asks h pre ++ Compiler.asks h (answer c x)).map t).sum := by
      have one : sumL φ (logOf h us) ≤ ((Compiler.asks h pre).map t).sum := by simpa [logOf, mkLog, sumL] using ac0 φ t fun τ q => le τ (q.trans s0)
      have two : sumL φ (logOf h (bitsOfBytes (row (told c)) :: xs)) ≤ sumL φ (logOf h xs) := by
        rw [logOf_bytes, Game.push]
        split; · exact le_rfl
        rw [sumL, quiet _ (by simp only [site, List.headD_cons]; rw [use_even (by rw [row_length]; omega)]; omega), zero_add]
      refine ((ac1 φ t le).trans (add_le_add ((sumL_reach z (hp st log) d).trans (add_le_add (two.trans ((sumL_reach z (hc p) b).trans (add_le_add one le_rfl))) le_rfl)) le_rfl)).trans_eq ?_
      rw [List.map_append, List.sum_append, Nat.cast_add]; ring
    have all : ∀ d ∈ told c, Ended Z.X (cq + pq) h d log (Compiler.asks h pre ++ Compiler.asks h (answer c x)) (logOf h ys) := fun d' md => by
      refine ⟨good, of_logOf ys, logged_append.2 ⟨l0', l1⟩, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, account⟩
      have pl := row_places (X := Z.X) (t := t) (brief c) md
      have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
      have k' := k.mono s2
      unfold Game.push at q' k'
      split at q'; · exact q'
      rw [if_neg ‹_›] at k'
      refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
      rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
    have shown := cover _ h c log x _ _ all good (not_not.1 nt) l1 m
    refine by_contra fun n => shown fun τ s b => n (spent _ _ τ ((account _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl ?_)) s b)
    rw [List.map_append, List.sum_append]; exact add_le_add (paid h _ good shown l0') (costs h c x _ good shown l1)
  · rw [collisionAt_eq]
    exact (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans_eq (by ring)
end
variable {N O I : Type} [DecidableEq N] {more : Bytes → List Dig}
abbrev Said : Type := List (List Token × Bool) × List (Option (ℕ × ℕ))
/-- A one-time file, checked alone. -/
def alone {S : Type} (part : Committed N S) (pieces : List Bytes) (c : Commitment) (file : Bytes) : DeterministicOracleAlgorithm Said := (lone part pieces c file).run >>= fun r => pure ([([], r.isSome)], [])
def aloneBy {S : Type} (K : Option (AnyFiles.Key N)) (part : Committed N S) (pieces : List Bytes) (c : Commitment) (file : Bytes) : DeterministicOracleAlgorithm Said := (loneBy K part pieces c file).run >>= fun r => pure ([([], r.isSome)], [])
variable (m : AnyFiles.Member N O ℕ)
/-- The file of the weights (false) or of the safeguard (true), or all checks of a request. -/
def memberAnswer (c : Commitment × Commitment) : (Bool × Bytes) ⊕ Asked Unit → DeterministicOracleAlgorithm Said
  | .inl (false, file) => aloneBy (m.onceKey false) m.model m.pieces c.1 file
  | .inl (true, file) => aloneBy (m.onceKey true) m.guard m.pieces c.2 file
  | .inr x => m.protocol.thenAll (m.batch (c.1, x.files.safeguardCommitment) x.files x.links) false [x.prompt] x.output x.files (OwnSlot.padded m.slots x.evidence)
variable {Mode W G : Type} (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option G) (Valid : Mode → W → List Token → List Token → Prop) (IsVerdict : Mode → W → G → List Token → List Token → ℕ → Prop) in
/-- The file passes and nothing is extracted, or the request passes and is wrong. -/
def lost (c : Commitment × Commitment) (log : QueryLog) : (Bool × Bytes) ⊕ Asked Mode → Said → Prop
  | .inl (false, _), r => ([], true) ∈ r.1 ∧ e c.1 log = none
  | .inl (true, _), r => ([], true) ∈ r.1 ∧ e' c.2 log = none
  | .inr x, r => bad e e' Valid IsVerdict c log (.inr x) r
variable {P C : Type} {t w : ℕ} (told : C → List Commitment) (count : ∀ c, (told c).length ≤ 8 + t) {pre : DeterministicOracleAlgorithm P} (first : FewAlg pre w Any)
include count first
open Counted in
/-- **The one game over all members.** The prover names the member with its message, and the member names two of the told commitments. -/
theorem memberGame [Inhabited O] {M : I → AnyFiles.Member N O ℕ} {round total fine Known} (R : Roster M round total fine more Known) (known : ∀ i k H, Known i k H)
    (under : C → I → Commitment × Commitment) (among : ∀ c i, (under c i).1 ∈ told c ∧ (under c i).2 ∈ told c)
    {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {fields Q : ℕ} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) Q Any) (brief : ∀ i c file, Few (loneBy ((M i).onceKey false) (M i).model (M i).pieces c file) Q Any ∧ Few (loneBy ((M i).onceKey true) (M i).guard (M i).pieces c file) Q Any)
    (passes : ∀ i index, (∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (found : ∀ i σ a d x, ((M i).tied σ false a d x → ((M i).extract a).isSome) ∧ ((M i).tied σ true a d x → ((M i).extract' a).isSome)) {extra}
    (paid : ∀ h H, let Z := family M round fine more Known; Game.Good Z.X H → ¬ Z.Clean (short (fn h)) H → Logged h H (Compiler.asks h pre) → ((Compiler.asks h pre).map (Z.weight (short (fn h)) H)).sum ≤ extra) :
    GameOn pre (fun c (x : I × ((Bool × Bytes) ⊕ Asked Unit)) => memberAnswer (M x.1) (under c x.1) x.2)
      (fun c log x => lost ((M x.1).model.extractor (M x.1).extract) ((M x.1).guard.extractor (M x.1).extract') (fun _ => (M x.1).claim) (fun _ => (M x.1).IsRight) (under c x.1) log x.2)
      fun q => q * round + (extra + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (w + q + (Q + 1 * 35 + 2 ^ 32 * 34)) := by
  refine gameOn_at (family M round fine more Known) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare told count first ?_ ?_ paid ?_
  · rintro c ⟨i, ⟨_ | _, file⟩ | x⟩
    · exact FewAlg.queryBound (Q := Any) (FewAlg.bind (brief i ..).1 (fun _ _ => trivial) (by omega))
    · exact FewAlg.queryBound (Q := Any) (FewAlg.bind (brief i ..).2 (fun _ _ => trivial) (by omega))
    exact thenAll_bound (protocol := (M i).protocol.toProtocol) (rest := fun _ => pure ()) (FewAlg.queryBound (show Few ((M i).batch ((under c i).1, x.files.safeguardCommitment) x.files x.links >>= fun _ => pure ()) Q Any from
      Counted.step (a := Q) (P := Any) (few ..) (fun _ _ => Counted.done trivial) le_rfl)) ⟨R.slots _, le_rfl⟩ le_rfl
  · rintro q h d log ⟨i, x⟩ qs H all good ok l yes
    have ended := all _ (among d i).1; have ended' := all _ (among d i).2
    dsimp only at l yes
    generalize under d i = cs at ended ended' l yes; obtain ⟨c, c'⟩ := cs
    have p := R.priced i (pieceOf (short (fn h)))
    rcases x with ⟨_ | _, file⟩ | ⟨u, pr, o, files, links, evidence⟩
    iterate 2
      intro nb; obtain ⟨yes, no⟩ := yes
      simp only [memberAnswer, aloneBy, asks_bind, asks_pure, List.append_nil, evaluate_bind, evaluate_pure, List.mem_singleton, Prod.mk.injEq, true_and] at l yes
      obtain ⟨r, run⟩ := Option.isSome_iff_exists.1 yes.symm
      first
        | have := (R.lone_shows i good (known i · H) ok nb ended l).1 (passes i · |>.1) (fun _ _ _ => (found ..).1) (Check.does_of_at run); rw [no] at this; cases this
        | have := (R.lone_shows i good (known i · H) ok nb ended' l).2 (passes i · |>.2) (fun _ _ _ => (found ..).2) (Check.does_of_at run); rw [no] at this; cases this
    obtain ⟨⟨mem, rfl⟩, no⟩ := yes
    dsimp only [memberAnswer] at mem no l
    rw [thenAll_evaluate] at mem no
    rw [thenAll_asks] at l
    rcases eb : Check.at h ((M i).batch (c, files.safeguardCommitment) files links) with _ | ⟨root, outcome⟩
    · rw [eb] at mem; cases mem
    rw [eb, Option.elim_some] at mem no l
    rw [logged_append, logged_append] at l
    intro nb
    obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 (Prod.mk.inj (List.mem_singleton.1 mem)).2.symm
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good (Check.does_of_at pass) fun y hy => l.2.1 y (List.mem_flatMap.2 ⟨pr, .head _, hy⟩)
    obtain ⟨-, y, y', ⟨my, my'⟩, w, ew, each⟩ := R.shows i good (known i · H) ended.of ok nb (Check.does_of_at eb) l.1
    have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
    obtain ⟨g, eg, right⟩ := each _ lt _ s pr rfl holds
    refine no ⟨w, (ended.extractor _ _ (p.1 false).1.1 my.1 my.2).trans ew, g, (ended'.extractor _ _ (p.1 true).1.1 my'.1 my'.2).trans eg, right.1, fun u hu => right.2 u ?_⟩
    obtain ⟨vs, hm, hl⟩ := Option.bind_eq_some_iff.1 hu
    have listed := mem_of_lookup_nat hl
    dsimp only at hm
    by_cases z : (OwnSlot.padded (M i).slots evidence).length = (M i).slots
    swap
    · rw [if_neg z, List.take_nil, List.mapM_nil] at hm
      obtain rfl : [] = vs := Option.some.inj hm
      cases listed
    rw [if_pos z, ← List.map_take, option_mapM_id] at hm
    rw [if_pos z] at l
    obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ listed
    exact ((slot_read (protocol := (M i).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_of_mem_take mf, hy⟩)).2 _ _ s
  rintro h c ⟨i, x⟩ H good shown l
  have k := R.lone_costs (h := h) i good (known i · H) shown
  rcases x with ⟨_ | _, file⟩ | x
  iterate 2
    simp only [memberAnswer, aloneBy, asks_bind, asks_pure, List.append_nil] at l ⊢
    first | exact ((k ..).1 l).trans (le_self_add.trans (k 0 []).2.2) | exact ((k ..).2.1 l).trans (le_add_self.trans (k 0 []).2.2)
  dsimp only [memberAnswer] at l ⊢
  rw [thenAll_asks] at l ⊢
  rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]
  · exact R.costs i good (known i · H) shown _ _ (logged_append.1 l).1
  cases Check.at h ((M i).batch ((under c i).1, x.files.safeguardCommitment) x.files x.links) with
  | none => exact silent_nil
  | some b =>
    refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (M i).protocol.toProtocol false p _ _ b h y hy, ?_⟩
    split; exacts [fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M i).protocol.toProtocol b file h y hy, silent_nil]
/-- **An opening of any told commitment** is to the extracted secret, short of a collision. -/
theorem openGame {S : I → Type} (part : ∀ i, Committed N (S i)) (pieces : I → List Bytes) (extract : ∀ i, Oracle → Option (S i)) (opens : ∀ i, (part i).Opens (extract i)) (none : ∀ i, (part i).publicFiles = [])
    (under : C → I → Commitment) (among : ∀ c i, under c i ∈ told c) {Q} (few : ∀ i w r, FewAlg ((part i).commit (pieces i) w r) Q Any) :
    GameOn pre (fun (_ : C) (x : Σ i, S i × (part i).Randomness) => (part x.1).commit (pieces x.1) x.2.1 x.2.2) (fun c log x r => r = under c x.1 ∧ (part x.1).extractor (extract x.1) (under c x.1) log ≠ some x.2.1)
      fun q => collisionErrorAt (10 + t) (w + q + Q) := by
  have free {g H} (l : List Bytes) : (l.map (Family.weight g (⟨AnyFiles.places fun _ => [], 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ : Family N) H)).sum ≤ 0 :=
    (List.sum_le_card_nsmul _ (0 : ℝ≥0∞) (List.forall_mem_map.2 fun _ _ => iSup₂_le fun _ _ => Family.price_le ..)).trans_eq (smul_zero _)
  refine (gameOn_at (Name := N) ⟨AnyFiles.places fun _ => [], 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 10) (fun _ => le_rfl) (Fine := fun _ => True) (string := 0) (extra := 0) (B := 0) (by simp) told count first
    (fun _ x => FewAlg.queryBound (few ..)) ?_ (fun _ _ _ _ _ => free _) fun _ _ _ _ _ _ _ => free _).more fun q => by simp
  · rintro q h c log ⟨i, w, r⟩ qs H all - - l ⟨same, no⟩
    refine (no ?_).elim
    have ended := all _ (among c i)
    obtain ⟨root, m, reads⟩ := commit_opens (opens i) ended.good l
    rw [show _ = under c i from same] at m
    have e : (part i).input h root.bytes = tagged 7 ((part i).frame ++ root.bytes) := by simp [Committed.input, Committed.fileHashes, none i]
    have n : (part i).frame.length + 32 * (part i).publicFiles.length + 32 = (unH ((part i).input h root.bytes)).length := by simp [e, unH_tagged, none i, Dig.length_bytes]
    rw [ended.extractor _ _ (opens i).1 m (AnyFiles.last_mem (more := fun _ => []) (o := 32) (by decide) n), digAt_input _ h root.length_bytes, Dig.ofBytes_bytes, reads]
end KL.Keyed.Proof.OneGame
