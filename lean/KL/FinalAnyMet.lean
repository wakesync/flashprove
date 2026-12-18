-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyMet.lean: the game of KL/FinalAny binds, and an honest committer can play it. -/
import KL.FinalAny
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- After committing, one names files and opens the commitment under them. If their tie passes, their extractor has found this secret in the committer's queries. -/
def BindsAtAnyFiles {Secret Randomness : Picked → Type} (commit : ∀ picked, Secret picked → Randomness picked → DeterministicOracleAlgorithm Commitment)
    (extractor : ∀ picked, Commitment → QueryLog → Option (Secret picked)) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries openerQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)), committer.QueryBound committerQueries →
    ∀ opener : State → RandomizedOracleAlgorithm (Σ picked, Secret picked × Randomness picked), (∀ state, (opener state).QueryBound openerQueries) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let ⟨picked, secret, randomness⟩ ← opener state
          let tied ← picked.tie.asExperimentStep
          let recomputed ← (commit picked secret randomness).asExperimentStep
          pure (tied = true ∧ recomputed = commitment ∧ extractor picked commitment queryLog ≠ some secret))
        {won | won} ≤ ε (committerQueries + openerQueries)
/-- The same for other files with a tie. -/
def BindsAtTied {Files : Type} (tie : Files → DeterministicOracleAlgorithm Bool) {Secret Randomness : Files → Type} (commit : ∀ picked, Secret picked → Randomness picked → DeterministicOracleAlgorithm Commitment)
    (extractor : ∀ picked, Commitment → QueryLog → Option (Secret picked)) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries openerQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)), committer.QueryBound committerQueries →
    ∀ opener : State → RandomizedOracleAlgorithm (Σ picked, Secret picked × Randomness picked), (∀ state, (opener state).QueryBound openerQueries) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let ⟨picked, secret, randomness⟩ ← opener state
          let tied ← (tie picked).asExperimentStep
          let recomputed ← (commit picked secret randomness).asExperimentStep
          pure (tied = true ∧ recomputed = commitment ∧ extractor picked commitment queryLog ≠ some secret))
        {won | won} ≤ ε (committerQueries + openerQueries)
def digits (x : Bytes) : DeterministicOracleAlgorithm Bytes := do pure (Bridge.hex (← Compiler.hash x))
/-- What a batch's program names: the digest of its text, and a frame of its index that holds the digest alone. -/
def keying (T : Papers) (statement : Option String) (ix : DeterministicOracleAlgorithm Bytes := Compiler.hash (indexBytes T)) : DeterministicOracleAlgorithm (Bytes × Bytes) := do
  let said ← statement.toList.mapM fun x => digits (tagged 9 x.toUTF8.toList)
  let named ← ix
  pure (said.flatten, if T.index = {} then [] else 59 :: (" indexed as ".toUTF8.toList ++ Bridge.hex named))
def guardFraming (T : Papers) (layout : Bridge.Setup) (part : Option String) : DeterministicOracleAlgorithm Bytes := do
  let said ← part.toList.mapM fun x => digits (tagged 9 x.toUTF8.toList)
  pure (said.flatMap (", states ".toUTF8.toList ++ ·) ++ ", laid as ".toUTF8.toList ++ (← digits (reading T layout true)))
def modelFraming (T : Papers) (layout : Bridge.Setup) (part : Option String) : DeterministicOracleAlgorithm Bytes := do
  let said ← part.toList.mapM fun x => digits (tagged 9 x.toUTF8.toList)
  pure (0 :: said.flatMap (", states ".toUTF8.toList ++ ·) ++ ", laid as ".toUTF8.toList ++ (← digits (reading T layout false)))
def firstUnder (texts : Sources) (T : Papers) (part zeros : ℕ) : DeterministicOracleAlgorithm Bytes := do pure (List.replicate zeros 0 ++ Bridge.hex (← Tie.firstDigest texts T part))

namespace Proof
open HashCore HashCore.Game in
theorem bindsBy {P : Type} (T : P → Papers) (laid : P → Bridge.Setup) (text model : P → Option String) (gate : P → DeterministicOracleAlgorithm Bool) (brief : ∀ p, Few (gate p) 200 Any) {S R : P → Type} (g : Bool)
    (under : ∀ p c l, AnyFiles.Told Tie.spelled (gate p) (Tie.halfAt (T p) g).frame c l → Tie.Under (T p) (laid p) (text p) g c l (bif g then none else model p)) (part : ∀ p, Committed ℕ (S p)) (pieces : P → List Compiler.Bytes) (tape : ∀ p, R p → (part p).Randomness) (extract : ∀ p, Oracle → Option (S p)) (opens : ∀ p, (part p).Opens (extract p))
    (frame : ∀ p, (part p).frame = (Tie.halfAt (T p) g).frame ∧ (part p).publicFiles = []) (few : ∀ p w t, Few ((part p).commit (pieces p) w t) (2 ^ 48) Any) :
    BindsAtTied gate (fun p w t => ((part p).commit (pieces p) w (tape p t)).underRule endRule) (fun p c l => if Tie.Under (T p) (laid p) (text p) g c l (bif g then none else model p) then (part p).extractor (extract p) c l else none)
      fun q => 4 * collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := fun cq pq St committer hc opener ho => by
  let answer (x : Σ p, S p × R p) : DeterministicOracleAlgorithm (Bool × Commitment) := do pure (← gate x.1, ← (part x.1).commit (pieces x.1) x.2.1 (tape _ x.2.2))
  have := AnyFiles.game (Name := ℕ) ⟨AnyFiles.places Tie.spelled, 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 52) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (Tie.spelled_few x)))
    (Fine := fun _ => True) (string := 0) (B := 0) (by simp) id id (n := 1) (V := 200 + 2 ^ 48) (party := fun _ s => once (opener s)) (answer := fun _ => answer)
    (res := fun c log r => ∃ x ∈ r, x.2.1 = true ∧ x.2.2 = c ∧ (if Tie.Under (T x.1.1) (laid x.1.1) (text x.1.1) g c log (bif g then none else model x.1.1) then (part x.1.1).extractor (extract x.1.1) c log else none) ≠ some x.1.2.1)
    (E := {won | won}) hc (fun _ s => once_bound _ _ (ho s)) (fun _ x => FewAlg.queryBound (Q := Any) (Counted.step (brief _) (fun _ _ => Counted.step (few ..) (fun _ _ => Counted.done trivial) (by omega)) (by omega)))
    fun h c s log sent H _ both _ ⟨_, m, yes, same, no⟩ => (no ?_).elim
  · refine (endRule_rare.prob (fun h k => ?_) _).trans (add_le_add (this.trans ?_) le_rfl)
    · simp only [once_eq, answer, bind, pure, through_run_bind, through_run_step, through_evaluate_bind, evaluate_underRule, k, PMF.pure_bind, ManyProofsKit.run_done, List.mem_singleton, exists_eq_left]; rfl
    · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc, mul_zero, zero_add, zero_add, zero_add]; gcongr <;> norm_num
  obtain ⟨⟨p, w, t⟩, mx, rfl⟩ := List.mem_map.1 m
  have ended := both c (.head _); have lg : Logged h H (Compiler.asks h (answer ⟨p, w, t⟩)) := fun z k => ended.logged z (List.mem_flatMap.2 ⟨_, mx, k⟩)
  simp only [answer, asks_bind, evaluate_bind, evaluate_pure, logged_append] at lg yes same ⊢
  obtain ⟨r, m, reads⟩ := commit_opens (opens p) ended.good lg.2.1
  rw [same] at m
  have e : (part p).input h r.bytes = tagged 7 ((Tie.halfAt (T p) g).frame ++ r.bytes) := by simp [Committed.input, Committed.fileHashes, frame p]
  obtain ⟨L, s, l, early⟩ := ended.first
  rw [if_pos (under _ _ _ ⟨h, L, H, ended.good, s, l, lg.1, yes, r.bytes, r.length_bytes, e ▸ early _ m⟩), ended.extractor _ _ (opens p).1 m
    (AnyFiles.last_mem (o := 32) (by decide) (by simp [e, unH_tagged, frame p, Dig.length_bytes])), digAt_input _ h r.length_bytes, Dig.ofBytes_bytes, reads]
theorem bindsAny {P : Type} (src : P → Sources) (T : P → Papers) (laid : P → Bridge.Setup) (text whole model : P → Option String) (tapes : ∀ p, ∀ part < 3, (tapesAt (T p) part).eraseDups.length ≤ 25) {S R : P → Type} (g : Bool) (part : ∀ p, Committed ℕ (S p)) (pieces : P → List Compiler.Bytes) (tape : ∀ p, R p → (part p).Randomness) (extract : ∀ p, Oracle → Option (S p)) (opens : ∀ p, (part p).Opens (extract p))
    (frame : ∀ p, (part p).frame = (Tie.halfAt (T p) g).frame ∧ (part p).publicFiles = []) (few : ∀ p w t, Few ((part p).commit (pieces p) w t) (2 ^ 48) Any) :
    BindsAtTied (fun p => Tie.tie (src p) (T p) (laid p) (text p) (whole p) (model p)) (fun p w t => ((part p).commit (pieces p) w (tape p t)).underRule endRule) (fun p c l => if Tie.Under (T p) (laid p) (text p) g c l (bif g then none else model p) then (part p).extractor (extract p) c l else none)
      fun q => 4 * collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := bindsBy T laid text model _ (fun p => few_le (Tie.tie_few (tapes p)) (by decide)) g (fun _ _ _ => Tie.under) part pieces tape extract opens frame few
theorem opened {N S} {scheme : Iop.Scheme N S} {one : Iop.SchemeLayout N} (decodes : scheme.Decodes) (regular : (scheme.word.2.tree one.word).Regular) : (scheme.dress one).salted.Opens scheme.extract :=
  ⟨regular, fun string secret r => ⟨(decodes string secret r.1).1, fun point p => ⟨((decodes string secret r.1).2 point p).1, (Iop.Proof.extract_sampled _ p _ _).trans ((decodes string secret r.1).2 point p).2⟩⟩⟩
theorem digit {x c} (m : c ∈ Bridge.hex x) : c ≠ 32 ∧ c ≠ 59 ∧ c ≠ 116 := by
  obtain ⟨z, -, k⟩ := List.mem_flatMap.1 m; clear m; revert c; obtain ⟨⟨z⟩⟩ := z; revert z; decide +kernel
/-- Such bytes pass the tie. -/
theorem passesBy {src T laid part statement model hash ix} (a : T.model.frame = (modelFraming T laid model).evaluate hash) (b : T.guard.frame = (guardFraming T laid part).evaluate hash)
    (c : T.model.bound = (firstUnder src T 0 128).evaluate hash) (d' : T.guard.bound = (firstUnder src T 1 128).evaluate hash) (e : T.describe = (firstUnder src T 2 64).evaluate hash)
    (f : (T.states, T.indexFrame) = (keying T statement ix).evaluate hash) : (Tie.tie src T laid part statement model ix).evaluate hash = true := by
  have long x : (Bridge.hex (HashCore.Game.fn hash x).bytes).length = 64 := Tie.hex_length _
  have last (a x) : Tie.ending (a ++ Bridge.hex (HashCore.Game.fn hash x).bytes) = Bridge.hex (HashCore.Game.fn hash x).bytes := by rw [Tie.ending, List.length_append, long, Nat.add_sub_cancel, List.drop_left]
  have w : ", states ".toUTF8.toList = [44, 32, 115, 116, 97, 116, 101, 115, 32] ∧ ", laid as ".toUTF8.toList = [44, 32, 108, 97, 105, 100, 32, 97, 115, 32] ∧ " indexed as ".toUTF8.toList = [32, 105, 110, 100, 101, 120, 101, 100, 32, 97, 115, 32] := by decide +kernel
  have d {c x} (k : c = 32 ∨ c = 59 ∨ c = 116) : c ∉ Bridge.hex x := fun m => by have := digit m; tauto
  simp only [digits, guardFraming, modelFraming, firstUnder, keying, Tie.firstDigest, evaluate_bind, evaluate_pure, evaluate_mapM, evaluate_hash', w, Prod.mk.injEq] at a b c d' e f
  simp only [Tie.tie, Tie.firstDigest, evaluate_bind, evaluate_pure, evaluate_mapM, evaluate_hash', decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true, indexNames, w, hashedFirst, Tie.halfAt, if_true,
    Bool.false_eq_true, if_false]
  refine ⟨⟨⟨?_, ?_⟩, f.1.trans (by rw [List.map_map]; rfl), ?_⟩, ⟨c ▸ (List.length_append ..).trans (by simp [long]), d' ▸ (List.length_append ..).trans (by simp [long]), e ▸ (List.length_append ..).trans (by simp [long])⟩,
    ⟨(congrArg Tie.ending c).trans (last ..), (congrArg Tie.ending d').trans (last ..), (congrArg Tie.ending e).trans (last ..)⟩, ⟨(congrArg Tie.ending a).trans (last ..), (congrArg Tie.ending b).trans (last ..)⟩, ?_⟩
  · rw [b]; cases part
    · exact iff_of_false nofun fun k => by simpa [d] using k.subset (show (116 : UInt8) ∈ _ by decide)
    · exact iff_of_true rfl ⟨[], _, by simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc]; rfl⟩
  · rw [b]; cases part; · simp
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_singleton]
    rw [Tie.statedIn, Nat.sub_eq_zero_of_le (by simp [long]), List.drop_zero, List.take_left' (by simp [long]), List.append_assoc, List.drop_left' (i := 9) rfl, List.take_left' (long _)]
  · cases model; · simp
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_singleton] at a ⊢
    rw [Says.modelFrame, a]; generalize hu : Bridge.hex (HashCore.Game.fn hash (tagged 9 _)).bytes = u; have lu : u.length = 64 := hu ▸ long _
    generalize hz : Bridge.hex (HashCore.Game.fn hash (reading T laid false)).bytes = z; have lz : z.length = 64 := hz ▸ long _
    simp [Tie.statedIn, lu, lz, List.take_append]
  · rw [f.2]
    by_cases z : T.index = {} <;> simp only [z, if_true, if_false]; · simp
    rw [List.splitOn_cons_eq_if_modifyHead, if_pos (beq_self_eq_true _), List.splitOn_eq_singleton (by simp [d])]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.prefix_append, if_true]
    rw [List.drop_left' (i := 12) rfl, List.splitOn_eq_singleton (d (.inl rfl))]; rfl
theorem tiePasses {src T laid part statement model hash} (a : T.model.frame = (modelFraming T laid model).evaluate hash) (b : T.guard.frame = (guardFraming T laid part).evaluate hash)
    (c : T.model.bound = (firstUnder src T 0 128).evaluate hash) (d : T.guard.bound = (firstUnder src T 1 128).evaluate hash) (e : T.describe = (firstUnder src T 2 64).evaluate hash)
    (f : (T.states, T.indexFrame) = (keying T statement).evaluate hash) : (Tie.tie src T laid part statement model).evaluate hash = true := passesBy a b c d e f
theorem digits_few (x) : Few (digits x) 1 Any := Counted.step (few_hash x) (fun _ _ => Counted.done trivial) le_rfl
theorem keying_fewer (T statement) {ix n} (few : Few ix n Any) : Few (keying T statement ix) (1 + n) Any :=
  Counted.step (few_le (few_mapM fun _ _ => digits_few _) (show _ ≤ 1 by cases statement <;> simp)) (fun _ _ => Counted.step few (fun _ _ => Counted.done trivial) (by omega)) (by omega)
theorem keying_few (T statement) : Few (keying T statement) 2 Any := keying_fewer T statement (few_hash _)
theorem guardFraming_few (T laid part) : Few (guardFraming T laid part) 2 Any :=
  Counted.step (few_le (few_mapM fun _ _ => digits_few _) (show _ ≤ 1 by cases part <;> simp)) (fun _ _ => Counted.step (digits_few _) (fun _ _ => Counted.done trivial) (by decide)) (by decide)
theorem modelFraming_few (T laid part) : Few (modelFraming T laid part) 2 Any :=
  Counted.step (few_le (few_mapM fun _ _ => digits_few _) (show _ ≤ 1 by cases part <;> simp)) (fun _ _ => Counted.step (digits_few _) (fun _ _ => Counted.done trivial) (by decide)) (by decide)
theorem firstUnder_few {src T part} (few : (tapesAt T part).eraseDups.length ≤ 25) (zeros) : Few (firstUnder src T part zeros) 34 Any := Counted.step (Tie.first_few few) (fun _ _ => Counted.done trivial) le_rfl
theorem batchUnder_few {src T} (few : (tapesAt T 2).eraseDups.length ≤ 25) (zeros) : Few (firstUnder src T 2 zeros) 31 Any := Counted.step (Tie.batch_few few) (fun _ _ => Counted.done trivial) le_rfl
end Proof

/-- **Binding, with the files named last.** -/
theorem anyFiles_bind : let error queries := 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250
    BindsAtAnyFiles (·.files.commit) Picked.weights error ∧ BindsAtAnyFiles (·.files.commitSafeguard) Picked.safeguard error := by
  have sizes (p : Picked) : let S := p.files.kernel; 41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
    intro S; have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Proof.renamed p).1.2
    have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces; omega
  have yes (p : Picked) := (Proof.renamed p).1.1.passes
  rw [show @BindsAtAnyFiles = @BindsAtTied _ Picked.tie from rfl]; unfold Picked.tie
  exact ⟨Proof.bindsAny Picked.texts (·.files.schedules) (·.files.layout) (·.part) (·.statement) (·.modelPart) (Proof.taken · |>.2.1) false (·.files.protocols.model) _ (fun _ => id) _ (fun p => Proof.opened (p.files.kernel.model.decodes (Guarded.sides (yes p)).1) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.files.kernel.model.sizes (Guarded.sides (yes p)).1).1) rfl (Nat.zero_le _) ..) (sizes p).1,
    Proof.bindsAny Picked.texts (·.files.schedules) (·.files.layout) (·.part) (·.statement) (·.modelPart) (Proof.taken · |>.2.1) true (·.files.safeguardPart) _ (fun _ => id) _ (fun p => Proof.opened (Guarded.index_decodes (yes p)) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.files.kernel.safe.sizes (Guarded.sides (yes p)).2).1) rfl (Nat.zero_le _) ..) (sizes p).2⟩
end
end KL.Final
