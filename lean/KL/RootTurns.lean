-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootTurns.lean: the games for many proofs under a root, with commitments and twins at any time. After KL/PolicyGame. -/
import KL.PolicyGame
import KL.WalkNear
import KL.NamedAny
import KL.BondGame
noncomputable section
namespace KL.Visit
open KL.Bond KL.OneLog FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
variable {Sent Seen Offer Shown Files Rows C : Type} {sites : ℕ} (hold : Fin sites → Commitment → Commitment → Files → Test) (rows : Reader Rows) (variants : List Token → List (List Token))
/-- A proof gets its answer, a twin its decision. -/
def amid (other : Offer → DeterministicOracleAlgorithm Shown) (answer : Sent → DeterministicOracleAlgorithm Seen) : Sent ⊕ Offer → DeterministicOracleAlgorithm (Seen ⊕ Shown)
  | .inl sent => do pure (.inl (← answer sent))
  | .inr offer => do pure (.inr (← other offer))
/-- The root is told. Then, in any order, the prover names a site and a commitment to the weights with a twin, and names these with a proof. It sees every answer.
It wins if no choice of weights, one for each site and commitment, has the claim for all proofs that pass under a commitment whose twin passes. Twins count as checks. -/
def SoundUnderRoot (system : Fin sites → ArgumentSystem) (claim : ∀ site, Rows → (system site).Weights → List Token → List Token → Prop) (ε : (queries checks : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries proverQueries checks : ℕ) (State : Type) (teller : RandomizedOracleAlgorithm (Commitment × State)), teller.QueryBound tellerQueries →
    ∀ prover : State → AdaptiveParty ((Σ site, Commitment × List Token × List Token × (system site).Proof) ⊕ Fin sites × Commitment × Files) (List (List Token × Bool) ⊕ Bool),
      (∀ state, (prover state).Bound proverQueries checks) →
      Prob (do
          let ((root, state), queryLog) ← teller.withQueryLog
          let turns ← (prover state).interact (amid (fun (site, own, files) => hold site root own files)
            fun ⟨site, own, prompt, output, proof⟩ => checkEach ((system site).verify own · output proof) (variants prompt))
          pure (rows root queryLog, turns))
        {(told, turns) | ∀ one : ∀ site, Commitment → Option (system site).Weights, ∃ site own files prompt output proof each variant,
          (.inr (site, own, files), .inr true) ∈ turns ∧ (.inl ⟨site, own, prompt, output, proof⟩, .inl each) ∈ turns ∧ (variant, true) ∈ each ∧
          ¬ ∃ x ∈ told, ∃ weights ∈ one site own, claim site x weights variant output}
        ≤ ε (tellerQueries + proverQueries) checks
/-- The same for verdicts. The commitment to each site's safeguard is told with the root. -/
def VerdictsSoundUnderRoot {Weights Safeguard : Fin sites → Type} (bitCheck : Fin sites → BitCheck) (safeguard : ∀ site, Reader (Safeguard site))
    (IsRight : ∀ site, Rows → Weights site → Safeguard site → List Token → List Token → (bitCheck site).Reading → Prop) (ε : (queries checks : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries providerQueries checks : ℕ) (State : Type) (teller : RandomizedOracleAlgorithm ((Commitment × (Fin sites → Commitment)) × State)), teller.QueryBound tellerQueries →
    ∀ provider : State → AdaptiveParty ((Σ site, Commitment × List Token × List Token × (bitCheck site).ClientFiles × (bitCheck site).Evidence) ⊕ Fin sites × Commitment × Files)
        ((Σ site, List (List Token × Bool) × (ℕ → Option (bitCheck site).Reading)) ⊕ Bool), (∀ state, (provider state).Bound providerQueries checks) →
      Prob (do
          let (((root, guards), state), queryLog) ← teller.withQueryLog
          let turns ← (provider state).interact (amid (fun (site, own, files) => hold site root own files)
            fun ⟨site, own, sent⟩ => do pure ⟨site, ← (bitCheck site).answer variants (own, guards site) sent⟩)
          pure (rows root queryLog, fun site => safeguard site (guards site) queryLog, turns))
        {(told, told', turns) | ∀ one : ∀ site, Commitment → Option (Weights site), ∃ site own files prompt output given evidence each readings variant,
          (.inr (site, own, files), .inr true) ∈ turns ∧ (.inl ⟨site, own, prompt, output, given, evidence⟩, .inl ⟨site, each, readings⟩) ∈ turns ∧ (variant, true) ∈ each ∧
          ∃ r ∈ readings ((bitCheck site).slot given), ¬ ∃ x ∈ told, ∃ weights ∈ one site own, ∃ guard ∈ told' site, IsRight site x weights guard variant output r}
        ≤ ε (tellerQueries + providerQueries) checks
/-- The same by name. Client's check and bit check may be under two commitments to the weights, and a twin passes for one of them. -/
def VerdictsSoundByNameUnderRoot {Weights Safeguard : Fin sites → Type} {bitCheck : Fin sites → BitCheck} (naming : ∀ site, ByName.Naming (bitCheck site)) (safeguard : ∀ site, Reader (Safeguard site))
    (IsRight : ∀ site, Rows → Weights site → Safeguard site → List Token → List Token → (bitCheck site).Reading → Prop) (ε : (queries checks : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries providerQueries checks : ℕ) (State : Type) (teller : RandomizedOracleAlgorithm ((Commitment × (Fin sites → Commitment)) × State)), teller.QueryBound tellerQueries →
    ∀ provider : State → AdaptiveParty ((Σ site, Commitment × ByName.Handed (bitCheck site)) ⊕ Fin sites × Commitment × Files) ((Σ site, ByName.Seen (bitCheck site)) ⊕ Bool),
      (∀ state, (provider state).Bound providerQueries checks) →
      Prob (do
          let (((root, guards), state), queryLog) ← teller.withQueryLog
          let turns ← (provider state).interact (amid (fun (site, own, files) => hold site root own files)
            fun ⟨site, own, handed⟩ => do pure ⟨site, ← (naming site).answer variants (own, guards site) handed⟩)
          pure (rows root queryLog, fun site => safeguard site (guards site) queryLog, turns))
        {(told, told', turns) | ∀ one : ∀ site, Commitment → Option (Weights site), ∃ site own own' files handed handed' seen seen',
          (.inr (site, own', files), .inr true) ∈ turns ∧ (.inl ⟨site, own, handed⟩, .inl ⟨site, seen⟩) ∈ turns ∧ (.inl ⟨site, own', handed'⟩, .inl ⟨site, seen'⟩) ∈ turns ∧
          ByName.Fooled (fun weights guard prompt output reading => ∃ x ∈ told, IsRight site x weights guard prompt output reading) (one site own') (told' site) [(handed, seen), (handed', seen')]}
        ≤ ε (tellerQueries + providerQueries) checks
/-- For one family: a lucky round, each check of any site, collisions, the rule that ends a search for work, a poor string. -/
def errorInTurns (queries checks : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 24 * checks / 2 ^ 124 + 3 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + stringError

variable {hold rows variants}
theorem fair_all {ι : Type} (Z : ι → Book) (B : ι → ℝ≥0∞) (s : Finset ι) : ∃ Φ Ψ, FairMean Φ Ψ ∧ (∀ g L, sumL (Ψ g) L ≤ ∑ i ∈ s, B i) ∧
    ∀ i ∈ s, ∀ g L τ, sumL ((Z i).Z.price g) L ≤ B i → τ <:+ L → (Z i).Z.Bad g τ → 1 ≤ sumL (Φ g) L := by
  induction s using Finset.induction with
  | empty => exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ => le_rfl, fun _ => le_rfl⟩, fun _ L => by induction L <;> simp_all [sumL], nofun⟩
  | insert i s new ih =>
    obtain ⟨Φ, Ψ, a, b, c⟩ := ih; obtain ⟨Φ', Ψ', a', b', c'⟩ := (Z i).Z.fair (B i)
    refine ⟨fun g τ => Φ' g τ + Φ g τ, fun g τ => Ψ' g τ + Ψ g τ, fun x L => ?_, fun g L => by rw [sumL_add, Finset.sum_insert new]; exact add_le_add (b' ..) (b ..), fun j m g L τ u v w => ?_⟩
    · obtain ⟨R, u, v⟩ := a x L; obtain ⟨R', u', v'⟩ := a' x L
      exact ⟨fun d g => R' d g + R d g, fun d g => by rw [Game.avg_add, Game.avg_add]; exact add_le_add (u' d g) (u d g), fun g => by rw [Game.avg_add, Game.avg_add]; exact add_le_add (v' g) (v g)⟩
    · rw [sumL_add]; obtain rfl | m := Finset.mem_insert.1 m; exacts [le_add_right (c' _ _ _ u v w), le_add_left (c j m _ _ _ u v w)]
/-- What the queries cost a family that has a bad moment. -/
def Pays {α : Type} (b : Book) (most : ℝ≥0∞) (x : DeterministicOracleAlgorithm α) : Prop :=
  ∀ h H, Game.Good b.Z.X H → ¬ b.Z.Clean (short (fn h)) H → Logged h H (Compiler.asks h x) → ((Compiler.asks h x).map (b.Z.weight (short (fn h)) H)).sum ≤ most
theorem games {ι : Type} [Fintype ι] (Z : ι → Book) {Y : Compiler.Bytes → List Dig} {k} (sub : ∀ i x, (Z i).Z.X x ⊆ Y x) (few : ∀ x, (Y x).length ≤ max 5 k)
    {Fine : Game.Fn → Prop} {string} (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {C State : Type} (told : C → List Commitment) (placed : ∀ c x, ∀ i < (told c).length, digAt x (32 * i) ∈ places Y x) (some : ∀ c, told c ≠ []) {cq pq V n : ℕ} {A : ι → ℝ≥0∞}
    {committer : Game.Alg (C × State)} {party : State → AdaptiveParty Sent Seen} {answer : C → Sent → DeterministicOracleAlgorithm Seen} {Won : C → QueryLog → List (Sent × Seen) → Prop}
    (hc : committer.QueryBound cq) (hp : ∀ s, (party s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V ∧ ∀ i, Pays (Z i) (A i) (answer c x))
    (cover : ∀ h c log (sent : List _) qs H, (∀ i, ∀ d ∈ told c, Ended (Z i).Z.X (cq + pq) h d log qs H) → Fine (short (fn h)) → (∀ x ∈ sent, Logged h H (Compiler.asks h (answer c x))) →
      Won c log (sent.map fun x => (x, (answer c x).evaluate h)) → ∃ i, ¬ (Z i).Z.Clean (short (fn h)) H) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.2).interact (answer a.1.1)).bind fun r => .done (Won a.1.1 a.2 r)) {p | p}
      ≤ ∑ i, ((cq + pq : ℕ) * (Z i).Z.bound + n * A i) + string + collisionErrorAt k (cq + pq + n * V) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := fair_all Z (fun i => (cq + pq : ℕ) * (Z i).Z.bound + n * A i) Finset.univ
  let all (l : List Commitment) := l.flatMap (digOfDigest · |>.bytes)
  have long l : (all l).length = 32 * l.length := by simp [all, Dig.length_bytes, mul_comm]
  let a' : Game.Alg Prop := committer.withQueryLog.bind fun a => .query (bitsOfBytes (all (told a.1.1))) fun _ =>
    ((party a.1.2).interact (answer a.1.1)).bind fun r => .done (Won a.1.1 a.2 r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' {p | p}) ?_
  · refine congrArg (eventProbability · _) (run_congr (fun _ => ?_) _)
    rfl
  have cut h r ys (e : Game.Reach h a' [] r ys) : ∃ c st log xs u, Game.Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Game.Reach h ((party st).interact (answer c)) (bitsOfBytes (all (told c)) :: xs) u ys ∧ r = Won c log u := by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (party st).interact (answer c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, xs, u, e1, by rw [← preimage_eq, e0]; simp, e2, rfl⟩
  refine (fair_prob_le (N := cq + pq + n * V + 1) few fair bound {g | ¬ Fine g} (fun h r ys e => ?_) fun h r ys e won nt k => ?_).trans ?_
  · obtain ⟨c, st, log, xs, u, e1, -, e2, -⟩ := cut h r ys e
    obtain ⟨-, -, -, len, -⟩ := party_path (hv c · |>.1) (hp st) e2
    have := (e1.bound hc).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, xs, u, e1, e0, e2, rfl⟩ := cut h r ys e
    obtain ⟨sent, rfl, l, -, lg, ac⟩ := party_path (hv c · |>.1) (hp st) e2
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    have both i : ∀ d ∈ told c, Ended (Z i).Z.X (cq + pq) h d log (sent.flatMap fun x => Compiler.asks h (answer c x)) (logOf h ys) := fun d md => by
      refine ⟨good_less (sub i) k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, fun φ top w t z p => ?_⟩
      · have pl : digOfDigest d ∈ places Y (all (told c)) := by
          obtain ⟨a, b, e⟩ := List.append_of_mem md
          have := placed c (all (told c)) a.length (by simp [e])
          rwa [show digAt _ _ = digOfDigest d by rw [e]; simp only [all, List.flatMap_append, List.flatMap_cons]; exact Game.digAt_eq _ _ _ (long a)] at this
        have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
        have k' := k.mono s2
        unfold Game.push at q' k'
        split at q'; · exact q'
        rw [if_neg ‹_›] at k'
        refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
        rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
      · rw [Nat.cast_add, add_mul]
        refine (ac φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
        have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
        rw [logOf_bytes, Game.push]
        split; · exact first
        rw [sumL, z _ (by simp only [site, List.headD_cons]; rw [use_even (by rw [long]; omega)]; omega), zero_add]; exact first
    have each x (mx : x ∈ sent) : Logged h (logOf h ys) (Compiler.asks h (answer c x)) := fun y hy => lg y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨i, shown⟩ := cover h c log sent _ _ both (not_not.1 nt) each won
    refine by_contra fun no => shown fun τ s b => no (bad i (Finset.mem_univ i) _ _ τ ?_ s b)
    refine ((both i _ (List.head_mem (some c))).account _ _ _ ((Z i).Z.price_le _) (fun _ => (Z i).Z.price_silent _) fun _ => (Z i).Z.price_le_weight _).trans (add_le_add le_rfl ?_)
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    exact (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => (hv c x).2 i _ _ (good_less (sub i) k) shown (each x mx))).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr)
  · rw [collisionAt_eq]
    exact (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans_eq (by ring)
/-- A family without errors, which only marks places. -/
def marks (at' : List ℕ) : Book := ⟨Unit, ⟨fun y => at'.map (digAt y), 0, fun _ _ => ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩, 0, fun _ _ _ _ _ => le_rfl⟩
/-- The final log, as a list of queries: all commitments are read under it. -/
theorem lastLog {X h H} (good : Game.Good X H) (of : Of (fn h) H) : ∃ log, preimage log = preAt H ∧ ∀ {Y}, Game.Good Y H → ∀ c, Ended Y H.length h c log [] H := by
  have e : logOf h (H.map (bitsOfBytes ·.1)) = H := by
    induction H with
    | nil => rfl
    | cons x H ih => rw [List.map_cons, logOf_bytes, ih good.2.2 fun a b m => of a b (.tail _ m), Game.push, if_neg good.1, ← of x.1 x.2 (.head _)]
  have p := preimage_eq h (H.map (bitsOfBytes ·.1)); rw [e] at p
  refine ⟨_, p, fun g c => ⟨g, of, logged_nil, ⟨H, List.suffix_rfl, p, fun _ => id⟩, fun φ top w t _ _ => ?_⟩⟩
  clear * - t; induction H with
  | nil => exact zero_le
  | cons x H ih => rw [sumL, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]; exact (add_le_add ih (t _)).trans_eq (by simp)
/-- What a later log shows under the commitment, the first shows too. -/
def Stays (at' : List ℕ) (c : Commitment) (log later : QueryLog) : Prop := ∀ ⦃N A F : Type⦄ (part : Committed N A) (x : Oracle → Option F), part.anchor.2.Regular →
  part.frame.length + 32 * part.publicFiles.length ∈ at' → ∀ z ∈ part.extractor x c later, z ∈ part.extractor x c log
theorem stays {at' q h c log later qs H} (first : Ended (marks at').Z.X q h c log qs H) (last : Ended (marks at').Z.X H.length h c later [] H) (e : preimage later = preAt H) : Stays at' c log later := fun _ _ _ part x ok m z found => by
  obtain ⟨y, a, -⟩ := Option.bind_eq_some_iff.1 found
  rw [e, ofBits_digest, preAt_toNat] at a
  exact ((first.extractor part x ok (pre_some a) (List.mem_map_of_mem m)).trans (last.extractor part x ok (pre_some a) (List.mem_map_of_mem m)).symm).trans found
theorem Paced.free {α at'} {x : DeterministicOracleAlgorithm α} (k : Paced x) : Pays (marks at') 0 x := fun h H good _ lg => let ⟨_, k⟩ := k; (k _ _ _ h H 0 good (fun _ _ _ _ _ _ => le_rfl) lg).trans_eq (by simp [checkLabels])
/-- Few places, and what any check costs. -/
def Book.Mild (b : Book) : Prop := (∀ x, (b.Z.X x).length ≤ 32) ∧ b.Z.bound ≤ 1 / 2 ^ 128 ∧ ∀ ⦃α : Type⦄ (x : DeterministicOracleAlgorithm α), Paced x → Pays b ((384 : ℕ) / 2 ^ 128) x
/-- What the games ask of a kind of checks: a loss, under any commitments and on the last log, shows a bad moment. -/
def Bench (answer : Ids → Sent → DeterministicOracleAlgorithm Seen) (Lost : QueryLog → List (Ids × Sent × Seen) → Prop) : Prop :=
  ∃ (b : Book) (Fine : Game.Fn → Prop) (plain : Ids → Sent → DeterministicOracleAlgorithm Seen), b.Mild ∧ ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ stringError ∧
    (∀ c x, (∀ h, endRule.on h = h → (answer c x).evaluate h = (plain c x).evaluate h) ∧ FewAlg (plain c x) (2 ^ 49) Any ∧ Paced (plain c x)) ∧ ∀ h log q H (sent : List (Ids × Sent)),
    (∀ d, Ended b.Z.X q h d log [] H) → Fine (short (fn h)) → (∀ x ∈ sent, Logged h H (Compiler.asks h (plain x.1 x.2))) → Lost log (sent.map fun x => (x.1, x.2, (plain x.1 x.2).evaluate h)) → ¬ b.Z.Clean (short (fn h)) H
theorem Bench.shut {Lost : QueryLog → List (Ids × Sent × Bool) → Prop} (never : ∀ log (l : List (Ids × Sent)), ¬ Lost log (l.map fun x => (x.1, x.2, false))) : Bench (fun _ _ => .done false) Lost :=
  ⟨marks [], fun _ => True, _, ⟨fun _ => Nat.zero_le _, zero_le, fun _ _ k h H a b c => (k.free h H a b c).trans zero_le⟩, by simp, fun _ _ => ⟨fun _ _ => rfl, trivial, fun _ => [], fun _ _ _ _ _ _ _ _ _ _ => zero_le⟩, fun _ _ _ _ _ _ _ _ y => (never _ _ y).elim⟩
theorem Bench.map {X R : Type} {answer : Ids → Sent → DeterministicOracleAlgorithm Seen} {Lost} (bench : Bench answer Lost) (down : Ids → X → Ids × Sent) (up : Ids → X → Seen → R)
    {all : Ids → X → DeterministicOracleAlgorithm R} (same : ∀ h, endRule.on h = h → ∀ c x, (all c x).evaluate h = up c x ((answer (down c x).1 (down c x).2).evaluate h)) {Lost' : QueryLog → List (Ids × X × R) → Prop}
    (less : ∀ log (l : List (Ids × X × Seen)), Lost' log (l.map fun y => (y.1, y.2.1, up y.1 y.2.1 y.2.2)) → Lost log (l.map fun y => ((down y.1 y.2.1).1, (down y.1 y.2.1).2, y.2.2))) : Bench all Lost' := by
  obtain ⟨b, Fine, plain, mild, rare, d, shows⟩ := bench
  refine ⟨b, Fine, fun c x => plain (down c x).1 (down c x).2 >>= fun s => pure (up c x s), mild, rare, fun c x => ⟨fun h r => by rw [same h r, evaluate_bind, (d ..).1 h r]; rfl, (d ..).2.1.bind (fun _ _ => trivial) le_rfl, (d ..).2.2.map _⟩,
    fun h log q H sent ended fine lg lost => shows h log q H (sent.map fun x => down x.1 x.2) ended fine (List.forall_mem_map.2 fun x m => (logged_append.1 (asks_bind .. ▸ lg x m :)).1) ?_⟩
  simp only [evaluate_bind, evaluate_pure] at lost
  simpa only [List.map_map, Function.comp_def] using less log (sent.map fun x => (x.1, x.2, (plain (down x.1 x.2).1 (down x.1 x.2).2).evaluate h)) (by simpa only [List.map_map, Function.comp_def] using lost)
/-- **Several kinds of checks on one log**, each under commitments that it names. -/
theorem under_le {ι X R State ρ : Type} [Fintype ι] {Sent Seen : ι → Type} {answer : ∀ i, Ids → Sent i → DeterministicOracleAlgorithm (Seen i)} {Lost : ∀ i, QueryLog → List (Ids × Sent i × Seen i) → Prop} (desks : ∀ i, Bench (answer i) (Lost i))
    (who : X → ι) (ids : C → X → Ids) (down : ∀ x, Sent (who x)) (up : ∀ x, Seen (who x) → R) {all : C → X → DeterministicOracleAlgorithm R} (same : ∀ h c x, (all c x).evaluate h = up x ((answer _ (ids c x) (down x)).evaluate h))
    (told : C → List Commitment) (at' : List ℕ) {t more} (card : Fintype.card ι = more + 1) (few : ∀ c, told c ≠ [] ∧ (told c).length ≤ t) (room : at'.length + t + 11 ≤ 16 * (more + 1)) {Won : C → QueryLog → List (X × R) → Prop}
    (caught : ∀ c log later (sent : List X) (seen : ∀ i, Ids → Sent i → Seen i), (∀ d ∈ told c, Stays at' d log later) →
      (∀ i (l : List (Ids × Sent i)), (∀ y ∈ l, ∃ x ∈ sent, (⟨who x, ids c x, down x⟩ : Σ i, Ids × Sent i) = ⟨i, y⟩) → ¬ Lost i later (l.map fun y => (y.1, y.2, seen i y.1 y.2))) → ¬ Won c log (sent.map fun x => (x, up x (seen _ (ids c x) (down x)))))
    {cq pq n} {committer : Game.Alg (C × State)} (hc : committer.QueryBound cq) {party : State → AdaptiveParty X R} (hp : ∀ s, (party s).Bound pq n)
    (res : (C × State) × QueryLog → List (X × R) → ρ) {E} (wins : ∀ a r, res a r ∈ E → Won a.1.1 a.2 r) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.2).interact (all a.1.1)).bind fun r => .done (res a r)) E ≤ (more + 1 : ℕ) * errorInTurns (cq + pq) n := by
  choose b Fine plain small rare d shows using desks
  let marked := marks (at' ++ (List.range t).map (32 * ·))
  let Z (i : Option ι) := i.elim marked b
  let run (c) (x : X) := plain _ (ids c x) (down x) >>= fun r => pure (up x r)
  have p := games Z (Y := fun x => marked.Z.X x ++ Finset.univ.toList.flatMap fun i => (b i).Z.X x) (k := at'.length + t + 32 * (more + 1)) (by
      rintro (_ | i) x y k; exacts [List.mem_append_left _ k, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, by simp, k⟩)]) (fun x => by
      rw [List.length_append, List.length_flatMap]
      exact le_max_of_le_right (add_le_add (by simp [marked, marks]) ((List.sum_le_card_nsmul _ 32 (List.forall_mem_map.2 fun i _ => (small _).1 x)).trans_eq (by simp [card]; ring)))) (Fine := fun g => ∀ i, Fine i g) (string := (more + 1) * stringError) (by
      refine le_trans (lintegral_mono fun h => ?_) ((lintegral_finsetSum Finset.univ fun i _ => ?_).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => rare i).trans_eq (by simp [card])))
      · beta_reduce; split; swap; · exact zero_le
        obtain ⟨i, k⟩ := not_forall.1 ‹_›; exact (if_pos k).ge.trans (Finset.single_le_sum (f := fun i => if ¬ Fine i (short (fn h)) then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (Finset.mem_univ i))
      · exact measurable_of_local (Set.finite_range fun y : Sh => bitsOfBytes y.1) fun u v e => by rw [show short (fn u) = short (fn v) from congrArg ext (funext fun y => congrArg digOfDigest (e _ ⟨y, rfl⟩))]) told
    (fun c x i lt => extra_mem (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (lt.trans_le (few c).2))))))) (few · |>.1)
    (V := 2 ^ 49) (A := fun i => (i.elim 0 fun _ => 384 : ℕ) / 2 ^ 128) (answer := run) (party := fun s => (party s).map id fun _ => id) (Won := Won) hc (fun s => (hp s).map _ _) (fun c x => ⟨FewAlg.queryBound (Q := Any) ((d ..).2.1.bind (fun _ _ => trivial) le_rfl), fun i => by
        have k : Paced (run c x) := (d ..).2.2.map _
        rcases i with _ | _; exacts [fun h H a b c => (k.free h H a b c).trans zero_le, (small _).2.2 _ k]⟩) (by
      intro h c log sent qs H ended fine lg won
      have first i := ended i _ (List.head_mem (few c).1); obtain ⟨later, e, last⟩ := lastLog (first .none).good (first .none).of
      simp only [run, evaluate_bind, evaluate_pure] at won
      refine by_contra fun no => caught c log later _ (fun i c x => (plain i c x).evaluate h) (fun z mz _ _ _ part x ok m => stays (ended .none z mz) (last (first .none).good z) e part x ok (List.mem_append_left _ m))
        (fun i l of lost => no ⟨some i, shows i h later _ H l (last (first (some _)).good) (fine _) (fun y m => ?_) lost⟩) won
      obtain ⟨x, k, ⟨⟩⟩ := of y m
      exact (logged_append.1 (asks_bind .. ▸ lg x k :)).1)
  obtain ⟨T, mT, le, off⟩ := endRule_rare
  refine le_trans ?_ ((add_le_add p le).trans ?_)
  · unfold Prob
    rw [← lintegral_indicator_one mT, ← lintegral_add_right _ (measurable_one.indicator mT)]
    refine lintegral_mono fun h => ?_
    by_cases t : h ∈ T
    · rw [Set.indicator_of_mem t]
      exact le_add_left (((PMF.toOuterMeasure _).mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
    refine le_add_right ?_
    have e c x : (all c x).evaluate h = (run c x).evaluate h := by rw [same, (d ..).1 h (off h t)]; simp only [run, evaluate_bind, evaluate_pure]
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (fun _ => id) h _ _ (e _) _ _ _ fun r k => ?_
    have := wins _ _ k; simp only [e] at this; exact this
  · have crash N : collisionErrorAt (at'.length + t + 32 * (more + 1)) N ≤ ((more + 1) * 3) * collisionError N := by
      rw [← Final.collisionAsForOneProof (fields := 1) (by omega), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]
      gcongr; norm_cast; rw [show max 5 1 + 11 = 16 from rfl]; omega
    have e : ((2 : ℝ≥0∞) ^ 124)⁻¹ = 16 * (2 ^ 128)⁻¹ := by
      rw [show (2 : ℝ≥0∞) ^ 128 = 16 * 2 ^ 124 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [Fintype.sum_option]
    refine (add_le_add (add_le_add (add_le_add (add_le_add (le_of_eq (b := 0) (by simp [Z, marked, marks]))
      (Finset.sum_le_card_nsmul _ _ _ fun i _ => add_le_add (mul_le_mul_right (small i).2.1 _) (le_refl (n * ((384 : ℕ) / 2 ^ 128) : ℝ≥0∞)))) le_rfl) (crash _)) le_rfl).trans ((le_self_add (b := (more * (1 / 2 ^ 250) : ℝ≥0∞))).trans_eq ?_)
    simp only [errorInTurns, div_eq_mul_inv, e, Finset.card_univ, card, nsmul_eq_mul]; generalize ((2 : ℝ≥0∞) ^ 128)⁻¹ = u; push_cast; ring
def Replies (A : ArgumentSystem) (e : Commitment → QueryLog → Option A.Weights) (claim : A.Weights → List Token → List Token → Prop) (c : Commitment) (log : QueryLog) (x : List Token × List Token × A.Proof) (each : List (List Token × Bool)) : Prop :=
  ∃ p, (p, true) ∈ each ∧ ¬ ∃ w, e c log = some w ∧ claim w p x.2.1
def Readings {An W G : Type} (A : BitCheck An) (e : Commitment → QueryLog → Option W) (e' : An → QueryLog → Option G) (right : W → G → List Token → List Token → A.Reading → Prop) (c : Commitment × An) (log : QueryLog)
    (x : List Token × List Token × A.ClientFiles × A.Evidence) (s : List (List Token × Bool) × (ℕ → Option A.Reading)) : Prop := ∃ p, (p, true) ∈ s.1 ∧ ∃ r ∈ s.2 (A.slot x.2.2.1), ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, right w g p x.2.1 r
/-- The twin passes, and some weights under the site's commitment aren't those of rows under the root. -/
def Untied {W : Type} (rows : Reader Rows) (e : Reader W) (Same : Rows → W → Prop) (c : Ids) (log : QueryLog) (_ : Files) (passes : Bool) : Prop := passes = true ∧ ¬ ∀ w ∈ e c.1 log, ∃ x ∈ rows c.2 log, Same x w
variable {last : ℕ} {hold : Fin (last + 1) → Commitment → Commitment → Files → Test} {W : Fin (last + 1) → Type} {e : ∀ i, Reader (W i)} {Same : ∀ i, Rows → W i → Prop}
  (twins : ∀ i, Bench (fun c : Ids => hold i c.2 c.1) fun log l => ∃ y ∈ l, Untied rows (e i) (Same i) y.1 log y.2.1 y.2.2) {place : ℕ} (still : ∀ c log later, Stays [place] c log later → ∀ x ∈ rows c later, x ∈ rows c log)
theorem Stays.less {a b c log later} (k : Stays b c log later) (sub : a ⊆ b) : Stays a c log later := fun _ _ _ part x ok m => k part x ok (sub m)
include still
theorem replies_under {A : Fin (last + 1) → ArgumentSystem} {e : ∀ i, Reader (A i).Weights} {Same : ∀ i, Rows → (A i).Weights → Prop} {claim : ∀ i, (A i).Weights → List Token → List Token → Prop}
    (twins : ∀ i, Bench (fun c : Ids => hold i c.2 c.1) fun log l => ∃ y ∈ l, Untied rows (e i) (Same i) y.1 log y.2.1 y.2.2)
    (desks : ∀ i, Bench (fun c (x : _ × _ × (A i).Proof) => checkEach ((A i).verify c.1 · x.2.1 x.2.2) (variants x.1)) fun log l => ∃ y ∈ l, Replies (A i) (e i) (claim i) y.1.1 log y.2.1 y.2.2) :
    SoundUnderRoot hold rows variants A (fun i x w prompt output => Same i x w ∧ claim i w prompt output) fun q n => (2 * last + 1 + 1 : ℕ) * errorInTurns q n := fun _ _ _ _ _ hc _ hp => by
  refine le_trans (le_of_eq (by rfl)) (under_le (ι := Fin (last + 1) ⊕ Fin (last + 1)) (Sent := Sum.elim (fun i => _ × _ × (A i).Proof) fun _ => Files) (Seen := Sum.elim (fun _ => List (List Token × Bool)) fun _ => Bool)
    (answer := fun | .inl i => fun c x => checkEach ((A i).verify c.1 · x.2.1 x.2.2) (variants x.1) | .inr i => fun c => hold i c.2 c.1)
    (Lost := fun | .inl i => fun log l => ∃ y ∈ l, Replies (A i) (e i) (claim i) y.1.1 log y.2.1 y.2.2 | .inr i => fun log l => ∃ y ∈ l, Untied rows (e i) (Same i) y.1 log y.2.1 y.2.2)
    (fun | .inl i => desks i | .inr i => twins i)
    (Sum.elim (.inl ·.1) (.inr ·.1)) (fun c => Sum.elim (·.2.1, c) (·.2.1, c)) (fun | .inl x => x.2.2 | .inr x => x.2.2) (fun | .inl _ => .inl | .inr _ => .inr)
    (all := fun c => amid (fun x => hold x.1 c x.2.1 x.2.2) fun x : Σ i, Commitment × _ × _ × (A i).Proof => checkEach ((A x.1).verify x.2.1 · x.2.2.2.1 x.2.2.2.2) (variants x.2.2.1)) (by rintro h c (x | x) <;> exact evaluate_bind ..)
    ([·]) [place] (t := 1) (by simp; omega) (fun _ => ⟨List.cons_ne_nil _ _, le_rfl⟩) (by simp; omega)
    (Won := fun c log r => ∀ one : ∀ i, Commitment → Option (A i).Weights, ∃ i own files p o π each v, (.inr (i, own, files), .inr true) ∈ r ∧ (.inl ⟨i, own, p, o, π⟩, .inl each) ∈ r ∧ (v, true) ∈ each ∧
      ¬ ∃ x ∈ rows c log, ∃ w ∈ one i own, Same i x w ∧ claim i w v o) (fun c log later sent seen stay fine won => ?_) hc hp (fun a r => (rows a.1.1 a.2, r)) fun _ _ => id)
  obtain ⟨i, own, f, p, o, π, each, v, a, b, yes, no⟩ := won fun i c => e i c later
  obtain ⟨_, a, u⟩ := List.mem_map.1 a; obtain ⟨rfl, u⟩ := Prod.mk.inj u; obtain ⟨_, b, u'⟩ := List.mem_map.1 b; obtain ⟨rfl, u'⟩ := Prod.mk.inj u'
  obtain ⟨w, found, valid⟩ := not_not.1 fun k => fine (.inl i) [_] (List.forall_mem_singleton.2 ⟨_, b, rfl⟩) ⟨_, .head _, v, (congrArg (fun l : List (List Token × Bool) => (v, true) ∈ l) (Sum.inl.inj u')).mpr yes, k⟩
  obtain ⟨x, m, same⟩ := not_not.1 (fun k => fine (.inr i) [_] (List.forall_mem_singleton.2 ⟨_, a, rfl⟩) ⟨_, .head _, Sum.inr.inj u, k⟩) w found
  exact no ⟨x, still _ _ _ (stay c (.head _)) x m, w, found, same, valid⟩
include twins in
theorem verdicts_under {G : Fin (last + 1) → Type} {A : Fin (last + 1) → BitCheck} {g : ∀ i, Reader (G i)} {right : ∀ i, W i → G i → List Token → List Token → (A i).Reading → Prop}
    (desks : ∀ i, Bench ((A i).answer variants) fun log l => ∃ y ∈ l, Readings (A i) (e i) (g i) (right i) y.1 log y.2.1 y.2.2)
    {places : Fin (last + 1) → ℕ} (steady : ∀ i c log later, Stays [places i] c log later → ∀ x ∈ g i c later, x ∈ g i c log) :
    VerdictsSoundUnderRoot hold rows variants A g (fun i x w s prompt output r => Same i x w ∧ right i w s prompt output r) fun q n => (2 * last + 1 + 1 : ℕ) * errorInTurns q n := fun _ _ _ _ _ hc _ hp => by
  refine le_trans (le_of_eq (by rfl)) (under_le (ι := Fin (last + 1) ⊕ Fin (last + 1)) (Sent := Sum.elim (fun i => _ × _ × (A i).ClientFiles × (A i).Evidence) fun _ => Files) (Seen := Sum.elim (fun i => List (List Token × Bool) × (ℕ → Option (A i).Reading)) fun _ => Bool)
    (answer := fun | .inl i => (A i).answer variants | .inr i => fun c => hold i c.2 c.1)
    (Lost := fun | .inl i => fun log l => ∃ y ∈ l, Readings (A i) (e i) (g i) (right i) y.1 log y.2.1 y.2.2 | .inr i => fun log l => ∃ y ∈ l, Untied rows (e i) (Same i) y.1 log y.2.1 y.2.2) (fun | .inl i => desks i | .inr i => twins i)
    (X := (Σ i, Commitment × _ × _ × (A i).ClientFiles × (A i).Evidence) ⊕ _) (Sum.elim (.inl ·.1) (.inr ·.1)) (fun c : Commitment × (Fin (last + 1) → Commitment) => Sum.elim (fun x => (x.2.1, c.2 x.1)) (·.2.1, c.1))
    (fun | .inl x => x.2.2 | .inr x => x.2.2) (fun | .inl x => fun s => .inl ⟨x.1, s⟩ | .inr _ => .inr)
    (all := fun c => amid (fun x => hold x.1 c.1 x.2.1 x.2.2) fun x => do pure ⟨x.1, ← (A x.1).answer variants (x.2.1, c.2 x.1) x.2.2⟩) (by rintro h c (x | x) <;> simp only [amid, evaluate_bind, evaluate_pure] <;> rfl)
    (fun c => c.1 :: List.ofFn c.2) (place :: List.ofFn places) (t := last + 2) (by simp; omega) (fun _ => ⟨List.cons_ne_nil _ _, by simp⟩) (by simp; omega)
    (Won := fun c log r => ∀ one : ∀ i, Commitment → Option (W i), ∃ i own files p o π ev each readings v, (.inr (i, own, files), .inr true) ∈ r ∧ (.inl ⟨i, own, p, o, π, ev⟩, .inl ⟨i, each, readings⟩) ∈ r ∧ (v, true) ∈ each ∧
      ∃ y ∈ readings ((A i).slot π), ¬ ∃ x ∈ rows c.1 log, ∃ w ∈ one i own, ∃ s ∈ g i (c.2 i) log, Same i x w ∧ right i w s v o y) (fun c log later sent seen stay fine won => ?_) hc hp
    (fun a r => (rows a.1.1.1 a.2, fun i => g i (a.1.1.2 i) a.2, r)) fun _ _ => id)
  obtain ⟨i, own, f, p, o, π, ev, each, rs, v, a, b, yes, y, read, no⟩ := won fun i c => e i c later
  obtain ⟨_, a, u⟩ := List.mem_map.1 a; obtain ⟨rfl, u⟩ := Prod.mk.inj u; obtain ⟨_, b, u'⟩ := List.mem_map.1 b; obtain ⟨rfl, u'⟩ := Prod.mk.inj u'
  replace u' : seen (.inl i) (own, c.2 i) (p, o, π, ev) = (each, rs) := eq_of_heq (Sigma.mk.inj (Sum.inl.inj u')).2
  obtain ⟨w, found, s, found', valid⟩ := not_not.1 fun k => fine (.inl i) [_] (List.forall_mem_singleton.2 ⟨_, b, rfl⟩) ⟨_, .head _, show Readings _ _ _ _ _ _ _ (seen (.inl i) (own, c.2 i) (p, o, π, ev)) from u' ▸ ⟨v, yes, y, read, k⟩⟩
  obtain ⟨x, m, same⟩ := not_not.1 (fun k => fine (.inr i) [_] (List.forall_mem_singleton.2 ⟨_, a, rfl⟩) ⟨_, .head _, Sum.inr.inj u, k⟩) w found
  exact no ⟨x, still _ _ _ ((stay c.1 (.head _)).less (by simp)) x m, w, found, s, steady i _ _ _ ((stay _ (.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩))).less (List.cons_subset.2 ⟨.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩), List.nil_subset _⟩)) s found', same, valid⟩
include twins in
theorem names_under {G : Fin (last + 1) → Type} {A : Fin (last + 1) → BitCheck} {naming : ∀ i, ByName.Naming (A i)} {g : ∀ i, Reader (G i)} {right : ∀ i, W i → G i → List Token → List Token → (A i).Reading → Prop}
    (desks : ∀ i, Bench ((naming i).answer variants) fun log l => ∃ x ∈ l, ∃ y ∈ l, x.1.2 = y.1.2 ∧ ByName.Fooled (right i) (e i y.1.1 log) (g i y.1.2 log) [x.2, y.2])
    {places : Fin (last + 1) → ℕ} (steady : ∀ i c log later, Stays [places i] c log later → ∀ x ∈ g i c later, x ∈ g i c log) :
    VerdictsSoundByNameUnderRoot hold rows variants naming g (fun i x w s prompt output r => Same i x w ∧ right i w s prompt output r) fun q n => (2 * last + 1 + 1 : ℕ) * errorInTurns q n := fun _ _ _ _ _ hc _ hp => by
  refine le_trans (le_of_eq (by rfl)) (under_le (ι := Fin (last + 1) ⊕ Fin (last + 1)) (Sent := Sum.elim (fun i => ByName.Handed (A i)) fun _ => Files) (Seen := Sum.elim (fun i => ByName.Seen (A i)) fun _ => Bool)
    (answer := fun | .inl i => (naming i).answer variants | .inr i => fun c => hold i c.2 c.1)
    (Lost := fun | .inl i => fun log l => ∃ x ∈ l, ∃ y ∈ l, x.1.2 = y.1.2 ∧ ByName.Fooled (right i) (e i y.1.1 log) (g i y.1.2 log) [x.2, y.2] | .inr i => fun log l => ∃ y ∈ l, Untied rows (e i) (Same i) y.1 log y.2.1 y.2.2)
    (fun | .inl i => desks i | .inr i => twins i) (X := (Σ i, Commitment × ByName.Handed (A i)) ⊕ _) (Sum.elim (.inl ·.1) (.inr ·.1))
    (fun c : Commitment × (Fin (last + 1) → Commitment) => Sum.elim (fun x => (x.2.1, c.2 x.1)) (·.2.1, c.1)) (fun | .inl x => x.2.2 | .inr x => x.2.2) (fun | .inl x => fun s => .inl ⟨x.1, s⟩ | .inr _ => .inr)
    (all := fun c => amid (fun x => hold x.1 c.1 x.2.1 x.2.2) fun x => do pure ⟨x.1, ← (naming x.1).answer variants (x.2.1, c.2 x.1) x.2.2⟩) (by rintro h c (x | x) <;> simp only [amid, evaluate_bind, evaluate_pure] <;> rfl)
    (fun c => c.1 :: List.ofFn c.2) (place :: List.ofFn places) (t := last + 2) (by simp; omega) (fun _ => ⟨List.cons_ne_nil _ _, by simp⟩) (by simp; omega)
    (Won := fun c log r => ∀ one : ∀ i, Commitment → Option (W i), ∃ i own own' files x y s s', (.inr (i, own', files), .inr true) ∈ r ∧ (.inl ⟨i, own, x⟩, .inl ⟨i, s⟩) ∈ r ∧ (.inl ⟨i, own', y⟩, .inl ⟨i, s'⟩) ∈ r ∧
      ByName.Fooled (fun w s p o v => ∃ x ∈ rows c.1 log, Same i x w ∧ right i w s p o v) (one i own') (g i (c.2 i) log) [(x, s), (y, s')])
    (fun c log later sent seen stay fine won => ?_) hc hp (fun a r => (rows a.1.1.1 a.2, fun i => g i (a.1.1.2 i) a.2, r)) fun _ _ => id)
  obtain ⟨i, own, own', f, x, y, s, s', a, b, d, p, o, π, u₁, sh, ev, u₂, t, t', v, m₁, m₂, yes, has, eq, no⟩ := won fun i c => e i c later
  obtain ⟨_, a, u⟩ := List.mem_map.1 a; obtain ⟨rfl, u⟩ := Prod.mk.inj u; obtain ⟨_, a', u'⟩ := List.mem_map.1 b; obtain ⟨rfl, u'⟩ := Prod.mk.inj u'; obtain ⟨_, b', u''⟩ := List.mem_map.1 d; obtain ⟨rfl, u''⟩ := Prod.mk.inj u''
  obtain rfl : seen (.inl i) (own, c.2 i) x = s := eq_of_heq (Sigma.mk.inj (Sum.inl.inj u')).2
  obtain rfl : seen (.inl i) (own', c.2 i) y = s' := eq_of_heq (Sigma.mk.inj (Sum.inl.inj u'')).2
  refine fine (.inl i) [((own, c.2 i), x), ((own', c.2 i), y)] (List.forall_mem_cons.2 ⟨⟨_, a', rfl⟩, List.forall_mem_singleton.2 ⟨_, b', rfl⟩⟩) ⟨_, .head _, _, .tail _ (.head _), rfl, p, o, π, u₁, sh, ev, u₂, t, t', v, m₁, m₂, yes, has, eq,
    no.imp_right fun ⟨r, got, no⟩ => ⟨r, got, fun ⟨w, found, s, found', valid⟩ => no ?_⟩⟩
  obtain ⟨x, m, same⟩ := not_not.1 (fun k => fine (.inr i) [_] (List.forall_mem_singleton.2 ⟨_, a, rfl⟩) ⟨_, .head _, Sum.inr.inj u, k⟩) w found
  exact ⟨w, found, s, steady i _ _ _ ((stay _ (.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩))).less (List.cons_subset.2 ⟨.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩), List.nil_subset _⟩)) s found', x, still _ _ _ ((stay c.1 (.head _)).less (by simp)) x m, same, valid⟩
end KL.Visit
