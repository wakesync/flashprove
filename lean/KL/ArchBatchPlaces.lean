-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPlaces.lean: the root in the shared part holds one request at each place. Two clients that pass at one place have the same words, reply and bits, or the hash function shows a collision. No line-up is named.
The score isn't hashed, so two scores may pass at one place. -/
import KL.ArchBatchSystem
noncomputable section
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted HashCore HashCore.Game MeasureTheory
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing (Argument CheatsAtMost Extractor)
open Keyed.Proof.Sound
open scoped ENNReal Classical
local notation "Bytes" => Compiler.Bytes
local notation "Det" => DeterministicOracleAlgorithm
/-- Words and reply are equal, and so are the bits where both requests have some. -/
def Asked.Same (one other : Asked) : Prop := one.content = other.content ∧ ∀ a ∈ one.bits, ∀ b ∈ other.bits, a = b
section
variable {W S : Type} (P : Protocol W S ℕ)
/-- A slot hashes all words of the prompt but the first, and what passes fits the fields in which it is hashed. -/
structure Slotted : Prop where
  form : P.prompts = AnyFiles.form'
  slots : P.slots ≤ 2 ^ 32
  words : ∀ outcome slot masks mask prompt output, P.holds false outcome slot masks mask prompt output → ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32
/-- A client's checks after that of the batch. -/
def ownCheck (asked : Asked) (own : Own) (found : Bytes × P.Outcome) : Check Unit := asClient P false (asked.score :: asked.words) asked.reply own.1 found >>= fun _ =>
  asked.bits.elim (pure ()) fun bits => P.readSome own.2 found >>= fun verdicts => guard (verdicts.lookup (placeOf own) = some bits)
/-- Those of two clients, after one check of the batch. -/
def pairCheck (batch : Check (Bytes × P.Outcome)) (one other : Asked × Own) : Check Unit := batch >>= fun found => ownCheck P one.1 one.2 found >>= fun _ => ownCheck P other.1 other.2 found
variable {P} {h : Hash} {H : Game.Log}
theorem ownCheck_iff {asked own found} : Check.at h (ownCheck P asked own found) = some () ↔ Check.at h (asClient P false (asked.score :: asked.words) asked.reply own.1 found) = some () ∧
    ∀ bits ∈ asked.bits, ∃ verdicts, Check.at h (P.readSome own.2 found) = some verdicts ∧ verdicts.lookup (placeOf own) = some bits := by
  unfold ownCheck
  rcases asked.bits with _ | bits <;> simp only [Option.elim, Check.at_bind, Check.at_guard, Check.at_pure, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.mem_def, reduceCtorEq, Option.some.injEq, and_true, forall_eq', IsEmpty.forall_iff, implies_true]
  exacts [⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩, ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩]
theorem asked_within {α β : Type} {f : α → Check β} {a y} : ∀ {l : List α} {r qs}, Check.Does h (l.mapM f) r qs → a ∈ l → y ∈ Compiler.asks h (f a).run → y ∈ qs
  | _ :: _, _, _, reads, m, hy => by
    rw [List.mapM_cons] at reads
    obtain ⟨_, _, _, first, more', rfl⟩ := Check.does_bind.1 reads
    obtain ⟨_, _, _, more, -, rfl⟩ := Check.does_bind.1 more'
    rcases List.mem_cons.1 m with rfl | m
    exacts [List.mem_append_left _ (first.2 ▸ hy), List.mem_append_right _ (List.mem_append_left _ (asked_within more m hy))]
variable (slotted : Slotted P)
include slotted
theorem few_own (asked own found) : Few (ownCheck P asked own found) (35 + 2 ^ 32 * 34) Any := by
  have log : Nat.clog 2 P.slots ≤ 32 := Nat.clog_le_of_le_pow slotted.slots; have := slotted.slots
  have reads file : Few (P.slotRead found file) 34 Any := few_le (few_slotRead (protocol := P) found file) (by omega)
  refine Counted.step (few_asClient ..) (fun _ _ => ?_) (by omega)
  obtain _ | bits := asked.bits; · exact done trivial
  refine Counted.step (a := 2 ^ 32 * 34) (P := Any) (Counted.step (a := 0) (P := fun _ => own.2.length ≤ P.slots) (by unfold guard; split; exacts [done ‹_›, failC]) (fun _ le => Counted.mono (few_mapM fun file _ => reads file) (fun _ _ => trivial) ?_) (Nat.zero_le _)) (fun _ _ => Counted.mono (guardC _) (fun _ _ => trivial) (Nat.zero_le _)) (by omega)
  have : own.2.length * 34 ≤ 2 ^ 32 * 34 := Nat.mul_le_mul_right _ (le.trans slotted.slots); omega
theorem few_pair {batch : Check (Bytes × P.Outcome)} {n} (few : Few batch n Any) (one other) : Few (pairCheck P batch one other) (n + 2 ^ 40) Any :=
  Counted.step few (fun _ _ => Counted.step (few_own slotted ..) (fun _ _ => few_le (few_own slotted ..) (by omega)) (by omega)) (by omega)
theorem own_sealed {X} (good : Game.Good X H) {asked own root outcome qs} (run : Check.Does h (ownCheck P asked own (root, outcome)) () qs) (logged : Logged h H qs) :
    ∃ e, SealedAt P.prompts (fun _ => True) P.slots (P.maskLength outcome) H (Dig.ofBytes root) (placeOf own) e ∧ (e.prompt, e.output) = asked.content ∧ ∀ bits ∈ asked.bits, P.verdict outcome (placeOf own) e.verdictMasks = some bits := by
  obtain ⟨_, q, q', client, rest, rfl⟩ := Check.does_bind.1 run; rw [logged_append] at logged
  obtain ⟨-, -, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := P) (files := { CodeToy.Argument.noFiles with client := own.1 }) good client logged.1
  have s := sealed (Fits := fun _ => True) (slotted.form ▸ ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, slotted.words _ _ _ _ _ _ holds⟩)
  refine ⟨_, s, Prod.ext ?_ rfl, fun bits e => ?_⟩
  · show P.prompts.sealed _ = _; rw [slotted.form]; rfl
  rw [e] at rest
  obtain ⟨verdicts, _, _, read, looked, rfl⟩ := Check.does_bind.1 rest
  obtain ⟨_, _, _, short, reads, rfl⟩ := Check.does_bind.1 read
  obtain ⟨file, m, pass⟩ := (mem_of_mapM ((Check.at_mapM ..).symm.trans reads.1)).2 _ (mem_of_lookup_nat (Check.does_guard.1 looked).1)
  refine ((slot_read (protocol := P) (Check.does_of_at pass)).2 _ H good fun y hy => logged.2 y ?_).2 _ _ s
  exact List.mem_append_left _ (List.mem_append_right _ (asked_within reads m hy))
/-- **One request at a place**, where the log shows no collision. -/
theorem pair_same {X} (good : Game.Good X H) {batch one other qs} (run : Check.Does h (pairCheck P batch one other) () qs) (logged : Logged h H qs) (place : placeOf one.2 = placeOf other.2) : one.1.Same other.1 := by
  obtain ⟨⟨root, outcome⟩, _, _, -, two, rfl⟩ := Check.does_bind.1 run
  obtain ⟨_, _, _, a, b, rfl⟩ := Check.does_bind.1 two
  simp only [logged_append] at logged
  obtain ⟨e, s, u, v⟩ := own_sealed slotted good a logged.2.1; obtain ⟨e', s', u', v'⟩ := own_sealed slotted good b logged.2.2
  rw [place] at s v; cases s.unique s'
  exact ⟨u.symm.trans u', fun x y z w => Option.some.inj ((v x y).symm.trans (v' z w))⟩
end
theorem collision_mono {x y : ℕ} (le : x ≤ y) : collisionError x ≤ collisionError y := by unfold collisionError; gcongr
/-- After an honest first step, a check passes on what is bad only by a collision. -/
theorem rareAfter {P C St Answer : Type} {pre : Det P} {w a b v} (short : FewAlg pre w Any) {committer : P → OracleAlgorithm 256 (C × St)} {prover : C × St → OracleAlgorithm 256 Answer} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
    (check : C × St → Answer → Check Unit) (brief : ∀ c x, Few (check c x) v Any) (Bad : Answer → Prop) (cover : ∀ h H c x qs, Game.Good (fun _ => []) H → Check.Does h (check c x) () qs → Logged h H qs → ¬Bad x) :
    ∫⁻ hash, prob (stages hash ((Indexed.reading endRule pre).bind committer) prover) {z | Check.at (endRule.on hash) (check z.1.1 z.2) = some () ∧ Bad z.2} ∂uniformRandomOracle ≤ collisionError (a + b + (w + v)) + 1 / 2 ^ 250 := by
  let rest (rule : Det (Option Unit) → Det (Option Unit)) (c : (C × St) × C × St) := (proverOf (fun _ x => x) prover c.2).bind fun x => (rule (check c.1 x).run).asExperimentStep.bind fun r => .done (r = some () ∧ Bad x)
  let run (first : Det P) rule : RandomizedOracleAlgorithm Prop := (first.asExperimentStep.bind fun p => committerOf id (committer p)).bind (rest rule)
  have unlogged {α β} (m : RandomizedOracleAlgorithm α) : ∀ (k : α → RandomizedOracleAlgorithm β), (m.withQueryLog.bind fun z => k z.1) = m.bind k := by
    induction m with
    | done => exact fun _ => rfl
    | query x n ih => exact fun k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => (Ride.assoc ..).trans (ih d k))
    | sample x n ih => exact fun k => congrArg (RandomizedOracleAlgorithm.sample x) (funext fun d => ih d k)
  have game := fair_prob_le (X := fun _ => []) (k := 5) (N := a + b + (w + v) + 1) (fun _ => by simp) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) (a := run pre id) (E := {p | p}) ∅ (fun h r ys e => ?_) fun h r ys e m _ good => ?_
  · rw [collision_eq] at game
    refine le_trans (le_of_eq (lintegral_congr fun hash => .symm ?_)) ((endRule_rare.prob (a := run (pre.underRule endRule) (·.underRule endRule)) (a₀ := run pre id)
      (fun h e => by simp only [run, rest, through_run_bind, through_run_step, evaluate_underRule, e, id]) {p | p}).trans (add_le_add (game.trans (by simp)) le_rfl))
    simp only [run, ← AnyFiles.renamed]; rw [← unlogged]
    simp only [rest, through_run_bind, through_run_step, run_done, PMF.pure_bind, evaluate_underRule]
    exact run_renamed hash id (fun _ x => x) _ prover (fun c _ x => Check.at (endRule.on hash) (check c x) = some () ∧ Bad x) _
  all_goals
    obtain ⟨c, xs, e1, e⟩ := reach_bind e
    obtain ⟨x, zs, e2, e⟩ := reach_bind (a := proverOf (fun _ x => x) prover c.2) e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind (a := (check c.1 x).run.asExperimentStep) e
  · obtain ⟨p, us, e0, e1⟩ := reach_bind e1
    have := (e0.bound short.queryBound).2; have := (e1.bound (committerOf_bound id (few p))).2; have := (e2.bound (proverOf_bound _ few' _)).2
    have := (e3.bound (FewAlg.queryBound (Q := fun r => ∀ u ∈ r, Any u) (brief c.1 x))).2
    simp only [List.length_nil] at *; omega
  · obtain ⟨rfl, l, -⟩ := reach_asks _ _ e3
    exact (cover h _ c.1 x _ good (Check.does_of_at m.1) l m.2).elim
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
section
variable {X : Sealing (Indexed.paired modes place)}
variable (X part) in
/-- The check of the batch on these heads. It reads no client's part. -/
def sharedCheck (mode : Mode × Tag) (sealed : Bytes) (model safeguard : Sealed) (shared : Shared) : Check (Bytes × (modes.at (place mode)).Outcome) :=
  (liftM (Indexed.onHeads part model safeguard (proofFor shared ([], []))) : Check _) >>= fun q => (X.key mode sealed).batch (model.1, safeguard.1) q.1 q.2
theorem few_shared {n} (few : ∀ mode sealed cs files kept, Few ((X.key mode sealed).batch cs files kept) n Any) (mode sealed model safeguard shared) : Few (sharedCheck part X mode sealed model safeguard shared) (4 + n) Any :=
  have keep {A} (p : Committed modes.Name A) c f : FewAlg (p.keep c f) 2 Any := FewAlg.bind (few_hash _) (fun _ _ => few_digest _) (by omega)
  Counted.step (a := 4) (P := Any) (liftC (FewAlg.bind (keep ..) (fun _ _ => FewAlg.bind (keep ..) (fun _ _ => trivial) le_rfl) (by omega))) (fun _ _ => few_le (few ..) (by omega)) (by omega)
theorem passes_own {h mode sealed model safeguard shared} {asked : Asked} {own} (yes : Check.at h (Indexed.checkRequest X part Fits mode sealed asked.score model safeguard asked.request (proofFor shared own)) = some ()) :
    ∃ found, Check.at h (sharedCheck part X mode sealed model safeguard shared) = some found ∧ Check.at h (ownCheck (modes.at (place mode)) asked own found) = some () := by
  obtain ⟨-, found, batch, rest⟩ := Indexed.Proof.request_iff.1 yes
  refine ⟨found, ?_, ownCheck_iff.2 rest⟩
  simp only [sharedCheck, Check.at_bind, Check.at_liftM, Option.bind_some, Indexed.onHeads, evaluate_bind, evaluate_pure] at batch ⊢; exact batch
theorem passes_pair {h mode sealed model safeguard shared} {one other : Asked × Own} (a : Check.at h (Indexed.checkRequest X part Fits mode sealed one.1.score model safeguard one.1.request (proofFor shared one.2)) = some ())
    (b : Check.at h (Indexed.checkRequest X part Fits mode sealed other.1.score model safeguard other.1.request (proofFor shared other.2)) = some ()) :
    Check.at h (pairCheck _ (sharedCheck part X mode sealed model safeguard shared) one other) = some () := by
  obtain ⟨found, x, a⟩ := passes_own a; obtain ⟨_, y, b⟩ := passes_own b; cases x.symm.trans y
  simp only [pairCheck, Check.at_bind, x, a, b, Option.bind_some]
end
variable {Y : Outer (Indexed.paired modes place)} {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode} {index : Det (Key → Paths.Indexed Tag)}
  {model safeguard inner turns} {first n : ℕ} (slotted : ∀ mode, Slotted (modes.at (place mode))) (short : FewAlg (Once.both index Y.make) first Any) (few : ∀ mode sealed cs files kept, Few ((Y.inner.key mode sealed).batch cs files kept) n Any)
include slotted short few
/-- **No two unlike requests pass at one place of one shared part.** -/
theorem onePerPlace : let X := batched Y part Fits provider key index model safeguard inner turns; let A := X.argument
    CheatsAtMost A X.extractor (fun keys cm cm' (x : Key × Shared × (Asked × Own) × Asked × Own) =>
      (A.verify (keys.2 x.1).2 cm cm' x.2.2.1.1 (proofFor x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm cm' x.2.2.2.1 (proofFor x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
      (fun _ _ x => placeOf x.2.2.1.2 = placeOf x.2.2.2.2 ∧ ¬x.2.2.1.1.Same x.2.2.2.1) fun a b => collisionError (a + b + (first + (4 + n + 2 ^ 40))) + 1 / 2 ^ 250 := by
  intro X A
  let check h (made : Key → Paths.Indexed Tag) cm cm' name shared (one : Asked × Own) := (Check.at (endRule.on h) (Indexed.checkRequest Y.inner part Fits (key name, (made name).tag) (made name).sealed one.1.score cm cm' one.1.request (proofFor shared one.2))).isSome
  refine Indexed.Proof.cheats_of (A := A) (step := Once.both index Y.make) (keys := fun made => (ahead Y part Fits provider key index).keys (((), ()), fun name => ((key name, made.1 name), key name, (made.1 name).tag, (made.1 name).sealed)) (Y.keys made.2)) ?_
    (tells := fun h made cm cm' x => check h made.1 cm cm' x.1 x.2.1 x.2.2.1 && check h made.1 cm cm' x.1 x.2.1 x.2.2.2) (fun hash made cm cm' x => ?_) fun a b St committer prover u v => ?_
  · simp only [A, X, batched, CommitKeys.batched, CommitKeys.argument, indexedBy, ahead, Once.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
  · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  refine le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (rareAfter short u (fun c => v c.2.2)
    (fun c (x : Key × Shared × (Asked × Own) × Asked × Own) => let made := c.2.2.1.1 x.1; pairCheck _ (sharedCheck part Y.inner (key x.1, made.tag) made.sealed c.1 c.2.1 x.2.1) x.2.2.1 x.2.2.2) (fun _ _ => few_pair (slotted _) (few_shared few ..) ..)
    (fun x => placeOf x.2.2.1.2 = placeOf x.2.2.2.2 ∧ ¬x.2.2.1.1.Same x.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _) good run logged bad.1))
  rintro z ⟨-, yes, bad⟩
  replace yes := (Bool.and_eq_true ..).mp yes
  exact ⟨passes_pair (isSome_unit.1 yes.1) (isSome_unit.1 yes.2), bad⟩
/-- **The same on a link.** -/
theorem onePerPlaceOn : let X := (batched Y part Fits provider key index model safeguard inner turns).byKey
    X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => collisionError (a + b + (first + (4 + n + 2 ^ 40))) + 1 / 2 ^ 250 := by
  intro X
  let check h (made : Key → Paths.Indexed Tag) (cm cm' : Sealed) (l : Bytes × Bytes) name shared (one : Asked × Own) := (Check.at (endRule.on h) (Indexed.checkRequest Y.inner part Fits (key name, (made name).tag) (made name).sealed one.1.score (cm.1, l.1) (cm'.1, l.2) one.1.request (proofFor shared one.2))).isSome
  refine Indexed.Proof.cheats_of (A := X.argument) (step := Once.both index Y.make) (keys := fun made => (ahead Y part Fits provider key index).keys (((), ()), fun name => ((key name, made.1 name), key name, (made.1 name).tag, (made.1 name).sealed)) (Y.keys made.2)) ?_
    (tells := fun h made cm cm' x => check h made.1 cm cm' x.1 x.2.1 x.2.2.1 x.2.2.2.1 && check h made.1 cm cm' x.1 x.2.1 x.2.2.1 x.2.2.2.2) (fun hash made cm cm' x => ?_) fun a b St committer prover u v => ?_
  · simp only [X, CommitAndProve.Preprocessing.Batched.byKey, batched, CommitKeys.batched, CommitKeys.argument, indexedBy, ahead, Once.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
  · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  refine le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (rareAfter short u (fun c => v c.2.2)
    (fun c (z : (Bytes × Bytes) × Key × Shared × (Asked × Own) × Asked × Own) => let x := z.2; let made := c.2.2.1.1 x.1; pairCheck _ (sharedCheck part Y.inner (key x.1, made.tag) made.sealed (c.1.1, z.1.1) (c.2.1.1, z.1.2) x.2.1) x.2.2.1 x.2.2.2) (fun _ _ => few_pair (slotted _) (few_shared few ..) ..)
    (fun z => let x := z.2; placeOf x.2.2.1.2 = placeOf x.2.2.2.2 ∧ ¬x.2.2.1.1.Same x.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _) good run logged bad.1))
  rintro z ⟨-, yes, bad⟩
  replace yes := (Bool.and_eq_true ..).mp yes
  exact ⟨passes_pair (isSome_unit.1 yes.1) (isSome_unit.1 yes.2), bad⟩
/-- Both, at the error of the single theorem. -/
theorem sameAtPlaces (small : first ≤ 2 ^ 53 + 2 ^ 50 ∧ n ≤ 2 ^ 50) : let X := (batched Y part Fits provider key index model safeguard inner turns).byKey; let ε a b := Final.indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε :=
  have le a b : collisionError (a + b + (first + (4 + n + 2 ^ 40))) + 1 / 2 ^ 250 ≤ Final.indexedError (a + b) :=
    (add_le_add (collision_mono (by obtain ⟨x, y⟩ := small; generalize a + b = q; omega)) le_rfl).trans (Final.Keyed.Proof.opensWithin (first := 2 ^ 54) le_rfl (a + b))
  ⟨fun a b St c p u v => (onePerPlace (inner := inner) (turns := turns) slotted short few a b St c p u v).trans (le a b), fun a b St c p u v => (onePerPlaceOn (inner := inner) (turns := turns) slotted short few a b St c p u v).trans (le a b)⟩
end KL.Keyed.InBatches
