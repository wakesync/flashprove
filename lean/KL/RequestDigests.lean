-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestDigests.lean: the games on digests, the compiler's theorem and the single theorem's verifier, on requests with bits. -/
import KL.FinalRequest
import KL.RequestRoster
import KL.KeyedGJoinedTop
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool)
/-- Commit proofs pass under seals that are taken and nothing is extracted, or the verifier accepts a request that doesn't hold. -/
def WrongRequest (takes : (Bool → Indexed Tag) → Check Unit) (part : Committed modes.Name S) (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option S) (Holds : Mode → W → S → Request → Prop)
    (h : Hash) (c : Commitment × Commitment) (log : QueryLog) : ((Bool → Indexed Tag) × Option Bytes × Option Bytes) ⊕ Request × Y.Proof × Bytes → Prop
  | .inl (seals, a, b) => (Check.at h (takes seals) = some () ∧ Check.at h (Once.perhaps (Y.keys seals).1 modes.model modes.randomString c.1 a) = some () ∧ Check.at h (Once.perhaps (Y.keys seals).2 part modes.randomString c.2 b) = some ()) ∧
      ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
  | .inr (request, proof, opening) => Check.at h (Y.verifyRequest allows c request proof opening) = some () ∧ ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Holds proof.1.1 w g request
variable {Y allows}
theorem wrongRequest {P} {pre : DeterministicOracleAlgorithm P} {takes part e e' Valid IsVerdict ε} (k : AnyFiles.After pre (Y.Wrong takes part e e' Valid IsVerdict) ε) :
    AnyFiles.After pre (Y.WrongRequest allows takes part e e' fun m w g r => allows m r.prompt ∧ Valid m w r.prompt r.reply ∧ IsVerdict m w g r.prompt r.reply r.bits) ε := by
  refine k.via (.map id fun x => (x.1.prompt, x.1.reply, x.2.1, [x.2.2])) (fun h c log x => ?_) fun _ => le_rfl
  obtain x | ⟨r, π, y⟩ := x; · exact id
  rintro ⟨yes, no⟩
  simp only [verifyRequest, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at yes
  obtain ⟨_, ⟨a, -⟩, b, u, _, v, z, w, rfl, -⟩ := yes
  refine ⟨a.2, [some (Y.slot π, r.bits)], ?_, fun ⟨w, i, g, j, s, t⟩ => no ⟨w, i, g, j, a.1, s, t _ (.head _)⟩⟩
  have : ([y].take (modes.at π.1).slots) = [y] := List.take_of_length_le (slot_lt w)
  simp only [all, Option.mem_def, Check.at_bind, u, v, Option.bind_some, this, Check.at_liftM, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure]
  exact congrArg (some [·]) w
theorem wrongRequest_isMeasurable {C St Answer : Type} (takes part e e' Holds) (committer : CommitAndProve.OracleAlgorithm 256 (C × St)) (prover : C × St → CommitAndProve.OracleAlgorithm 256 Answer) (name : C × St → Commitment × Commitment) (sent : C × St → Answer → _) :
    Measurable fun hash => CommitAndProve.prob (Keyed.Proof.Sound.stages hash committer prover) {z | Y.WrongRequest allows takes part e e' Holds (endRule.on hash) (name z.1.1) z.1.2 (sent z.1.1 z.2)} := by
  let d (c : Commitment × Commitment) : ((Bool → Indexed Tag) × Option Bytes × Option Bytes) ⊕ Request × Y.Proof × Bytes → DeterministicOracleAlgorithm (Option Unit × Option Unit × Option Unit)
    | .inl (z, a, b) => do pure (← (takes z).run, ← (Once.perhaps (Y.keys z).1 modes.model modes.randomString c.1 a).run, ← (Once.perhaps (Y.keys z).2 part modes.randomString c.2 b).run)
    | .inr (r, π, y) => do pure (← (Y.verifyRequest allows c r π y).run, none, none)
  let P (c : Commitment × Commitment) (log : QueryLog) : ((Bool → Indexed Tag) × Option Bytes × Option Bytes) ⊕ Request × Y.Proof × Bytes → Option Unit × Option Unit × Option Unit → Prop
    | .inl (_, a, b), r => (r.1 = some () ∧ r.2.1 = some () ∧ r.2.2 = some ()) ∧ ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
    | .inr (r, π, _), x => x.1 = some () ∧ ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Holds π.1.1 w g r
  have same h c log x : Y.WrongRequest allows takes part e e' Holds h c log x = P c log x ((d c x).evaluate h) := by
    obtain ⟨_, _, _⟩ | ⟨_, _, _⟩ := x <;> simp only [d, P, evaluate_bind, evaluate_pure] <;> rfl
  simp only [same]
  exact Keyed.Indexed.Proof.measurable_read committer prover (fun z => d (name z.1.1) (sent z.1.1 z.2)) fun z => P (name z.1.1) z.1.2 (sent z.1.1 z.2)
end KL.Paths.Outer

namespace KL.IndexedIop.Onces
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted OnRequest
open scoped ENNReal Classical
variable {Mode W G : Type} {X : IndexedIop Mode W G ℕ} {O : X.Onces} {L : X.Layout} {D : OnceLayout Mode} {U : ServiceTypes} {proof : U.Package → ProofFiles}
  {claim : Mode → W → List Token → List Token → Prop} {IsRight : Mode → W → G → List Token → List Token → ℕ → Prop} {errors : Errors Mode} {S : X.RoundByRound claim IsRight errors} (T : O.RoundByRound S)
  {round total : ℝ≥0∞} {queries fields : ℕ} (R : O.Regular L D U proof S round total queries fields)
include R T
/-- **The compiled verifier of requests is sound over many proofs**, each with any mode, tags and seals, for the secrets that the library's extractors find. -/
theorem compiled_soundOnRequests [Inhabited X.Outcome] (allows) {variants : List Token → List (List Token)} {n} (few : ∀ prompt, (variants prompt).length ≤ n) :
    ((O.outer L D U proof).verifier allows).SoundForMany ((L.modes U proof).model.extractor X.model.extract) ((X.safeguard.dress L.safeguard).salted.extractor X.safeguard.extract)
      (fun mode weights safeguard request => allows mode request.prompt ∧ claim mode weights request.prompt request.reply ∧ IsRight mode weights safeguard request.prompt request.reply request.bits) variants (error round total errors.string queries fields n) := by
  obtain ⟨find, narrow, Q⟩ := Proof.roster T R; obtain ⟨_, _, B⟩ := R.batch
  refine (((O.outer L D U proof).follows allows).many (Paths.Outer.Plays.sound (M := Proof.member O L D T) (who := Proof.seat O L D U proof) (claim := fun _ _ _ => _root_.True) (right := fun w g p o r => claim r.1 w p o ∧ IsRight r.1 w g p o r.2)
    ⟨fun h c p o π => (Proof.plays T R h (c, c) π).1 p o, fun h cs π => (Proof.plays T R h cs π).2, fun π _ _ w a => ⟨w, a, fun p o b => ⟨trivial, fun _ g i => ⟨g, i, fun _ k => ⟨b, k⟩⟩⟩⟩⟩ Q ?_ few (Proof.few T R) narrow).2.2).imp fun _ _ _ _ => id
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun _ => ?_) <| ((lintegral_string B.pieces.2.2 (¬ S.Good ·)).trans (Iop.Proof.chance_distinct B.pieces.2.1 B.pieces.1 _)).trans_le S.string
  congr 1
end KL.IndexedIop.Onces

namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped ENNReal Classical
/-- **The verifier of requests is the compiler's output.** -/
theorem OnRequests.verifier_isCompiled (setup : Setup) : setup.compiledOnce = setup.outer ∧ setup.requestVerifier = (setup.compiledOnce.verifier fun _ => setup.allows).underRule endRule :=
  have e := (once_isCompiled setup).1; ⟨e, by rw [e]; rfl⟩
theorem Rooms.OnRequests.verifier_isCompiled {kinds} (rooms : Rooms kinds) : rooms.compiledOnce = rooms.outer ∧ rooms.requestVerifier = (rooms.compiledOnce.verifier fun places => (rooms.setup places.1).allows).underRule endRule :=
  have e := rooms.once_isCompiled.1; ⟨e, by rw [e]; rfl⟩
theorem OnRequests.Proof.ruled {A} {V : Verifier A} {variants G ε} (k : V.Always variants G ε) : (V.underRule endRule).Always variants G fun q n => ε q n + 1 / 2 ^ 250 :=
  Verifier.Always.offRule (U := V.underRule endRule) (verify := V.verify) k fun h z _ _ _ => (evaluate_underRule ..).trans (by rw [z])
theorem OnRequests.Proof.within_le {A} {V : Verifier A} {variants G ε ε'} (k : V.Always variants G ε) (le : ∀ q n, ε q n ≤ ε' q n) : V.Always variants G ε' := fun a b n St x y p q => (k a b n St x y p q).trans (le ..)
/-- **Many proofs, from the general theorem** (IndexedIop.Onces.compiled_soundOnRequests), at the error of soundnessForManyProofs. -/
theorem OnRequests.soundAsCompiled (setup : Setup) (formed : setup.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany := by
  obtain ⟨-, -, errors, sound, once, ⟨string, -⟩, regular⟩ := onceIop_isSound setup formed; have calls : setup.kernel.calls ≤ 2 ^ 48 := (Final.Proof.checked setup.accepted).2.1
  have : Inhabited setup.indexedIop.Outcome := inferInstanceAs (Inhabited (System.Outcome HashCore.F128.p128))
  have k := IndexedIop.Onces.compiled_soundOnRequests once regular (fun _ => setup.allows) few
  rw [(verifier_isCompiled setup).2]
  exact Proof.within_le (Proof.ruled k) fun q n => (add_le_add_left ((Once.Proof.summed (by omega)).trans_eq (by rw [string])) _).trans Keyed.Proof.wider
theorem Rooms.OnRequests.soundAsCompiled {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor rooms.Holds variants keyedErrorForMany := by
  obtain ⟨-, -, errors, sound, once, ⟨string, -⟩, regular⟩ := onceIop_isSound formed; have calls : (rooms.setup 0).kernel.calls ≤ 2 ^ 48 := (Final.Proof.checked (rooms.setup 0).accepted).2.1
  have : Inhabited rooms.indexed.Outcome := inferInstanceAs (Inhabited (System.Outcome HashCore.F128.p128))
  have k := IndexedIop.Onces.compiled_soundOnRequests once regular (fun places => (rooms.setup places.1).allows) few
  rw [show rooms.onceIop.outer rooms.indexedLayout rooms.onceLayout (rooms.setup 0).kernel.bareKinds id = rooms.outer from (verifier_isCompiled rooms).1] at k
  exact Final.OnRequests.Proof.within_le (Final.OnRequests.Proof.ruled k) fun q n => (add_le_add_left ((Final.Once.Proof.summed (by omega)).trans_eq (by rw [string])) _).trans Final.Keyed.Proof.wider
end KL.Final

namespace KL.Keyed
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical
theorem OnDigests.via {P D X Y β : Type} {pre : DeterministicOracleAlgorithm P} {Wrong : Hash → D → QueryLog → X → Prop} {ε} (k : OnDigests pre Wrong ε) {Wrong' : Hash → D → QueryLog → Y → Prop} (f : Y → X) (sub : ∀ h c log y, Wrong' h c log y → Wrong h c log (f y))
    (d : D → Y → DeterministicOracleAlgorithm β) (Q : D → QueryLog → Y → β → Prop) (same : ∀ h c log y, Wrong' h c log y = Q c log y ((d c y).evaluate h)) : OnDigests pre Wrong' ε := fun a b C St A committer prover x y name sent => by
  refine ⟨?_, le_trans (MeasureTheory.lintegral_mono fun _ => CommitAndProve.prob_mono _ fun _ => sub _ _ _ _) (k a b C St A committer prover x y name fun c r => f (sent c r)).2⟩
  simp only [same]
  exact Indexed.Proof.measurable_read _ prover (fun z => d (name z.1.1) (sent z.1 z.2)) fun z => Q (name z.1.1) z.1.2 (sent z.1 z.2)
attribute [local irreducible] blake2b PublicFiles.outer onceVerifier in
/-- **On a request with bits and its opening, the single theorem's verifier is the verifier of requests**, but for the test of score and temperature. -/
theorem Once.onceAccepts_iff (files : PublicFiles) (places tag sealed scoreClass) (model safeguard : Sealed × Bytes) (link words reply bits) (proof : Keyed.Proof) (opening) (one : proof.evidence = [opening]) :
    files.allows (scoreClass :: words) ∧ Once.OnceAccepts files places tag sealed scoreClass model safeguard link ⟨words, reply, some bits⟩ proof ↔ files.WellFormed (scoreClass :: words) reply ∧
      verifies files (model.1.1, safeguard.1.1) ⟨scoreClass :: words, reply, bits⟩ ((places, tag), sealed, whole model safeguard proof, linkFiles link) opening := by
  rw [verifies_iff, Once.OnceAccepts, one]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, ⟨c, rfl⟩, d _ rfl⟩, fun ⟨b, a, ⟨c, _⟩, d⟩ => ⟨a, b, c, by rintro _ ⟨⟩; exact d⟩⟩
variable [Lifetime]
/-- **The game on digests.** After the indexer the cheater names two digests, then brings all files, with heads, tags and seals. -/
theorem Once.OneSetup.soundOnDigests_onRequests {pp} (passes : Once.OneSetup.Passes pp) : AnyFiles.After (Once.both (Indexed.OneSetup.index passes.toPasses) pp.files.outer.make)
    (pp.files.outer.WrongRequest (fun _ => pp.files.allows) (takeBoth (pp.files.kernel.takeOnce pp.files.onceFrame)) pp.files.safeguardPart pp.files.extractor pp.files.safeguardExtractor fun _ => pp.files.Holds) indexedError :=
  Outer.wrongRequest (Once.OneSetup.soundOnDigests passes)
theorem Once.Rooms.soundOnDigests_onRequests {pp} (passes : Once.Rooms.Passes pp) : let rooms := passes.rooms; let first := rooms.setup 0
    AnyFiles.After (Once.both (Indexed.Rooms.index rooms fun name : pp.Key => name.1.1) rooms.outer.make) (rooms.outer.WrongRequest (fun m => (rooms.setup m.1).allows) (takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart
      rooms.extractor rooms.safeguardExtractor fun m w s => (rooms.setup m.1).Holds (w.at m.1) (s.at m.1)) indexedError := Outer.wrongRequest (Once.Rooms.soundOnDigests passes)
theorem Once.Any.soundOnDigests_onRequests {pp} (passes : Once.Any.Passes pp) : let keys := passes.keys; let first := keys.setup keys.base
    AnyFiles.After keys.outer.make (keys.outer.WrongRequest (fun m => (keys.setup m.1).allows) (takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart
      keys.extractor keys.safeguardExtractor fun m w s => (keys.setup m.1).Holds (w.at m.1) (s.at m.1)) indexedError := Outer.wrongRequest (Once.Any.soundOnDigests passes)
/-- Where first programs are tried in order, what passes in the room that ran holds in each room asked for it; score and temperature are tested in the room that ran. -/
theorem InOrder.Rooms.soundOnDigests_onRequests {order} {pp : Keyed.Rooms.PublicParameters} (passes : InOrder.Rooms.Passes order pp) : let rooms := passes.once.rooms; let first := rooms.setup 0; let For (ran asked : pp.Mode) := ran = asked ∨ ran = order pp asked
    AnyFiles.After (Once.both (Indexed.Rooms.index rooms fun name : pp.Key => name.1.1) rooms.outer.make) (rooms.outer.WrongRequest (fun m => (rooms.setup m.1).allows) (takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart rooms.extractor rooms.safeguardExtractor
      fun ran w s r => (rooms.setup ran.1).allows r.prompt ∧ (∀ asked, For ran asked → (rooms.setup asked.1).ValidOutput (w.at asked.1) r.prompt r.reply) ∧ ∀ asked, For ran asked → (rooms.setup asked.1).IsVerdict (w.at asked.1) (s.at asked.1) r.prompt r.reply r.bits) indexedError :=
  Outer.wrongRequest (InOrder.Rooms.soundOnDigests passes)
omit [Lifetime] in
/-- For one kit, at the model's digest and that of the kit's safeguard: a commit proof passes under seals that are taken and nothing is extracted, or the verifier accepts a request that doesn't hold in the proof's room. -/
def Beside.WrongRequest (J : Final.Beside) (h : Hash) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) :
    (Σ kit, ((Bool → Paths.Indexed Tag) × Bool × Bytes) ⊕ OnRequest.Request × (J.sets kit).KeyedProof × Bytes) → Prop
  | ⟨kit, .inl once⟩ => Beside.WrongOnDigests J h c log ⟨kit, .inl once⟩
  | ⟨kit, .inr (request, proof, opening)⟩ => let rooms := J.sets kit; let told := c.2 (J.guardOf kit); let room := proof.1.1.1
    Check.at h (rooms.outer.verifyRequest (fun m => (rooms.setup m.1).allows) (c.1, told) request proof opening) = some () ∧
      ¬∃ weights ∈ Sets.extractor J.sets c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor told log, (rooms.setup room).Holds ((weights.1 kit).at room) (safeguard.at room) request
omit [Lifetime] in
theorem Beside.wrongRequest {J : Final.Beside} {P} {pre : DeterministicOracleAlgorithm P} {ε} (k : OnDigests pre (Beside.WrongOnDigests J) ε) : OnDigests pre (Beside.WrongRequest J) ε := by
  let Y := Beside.outers J
  refine k.via (fun x => ⟨x.1, x.2.map id fun y => (y.1.prompt, y.1.reply, y.2.1, [y.2.2])⟩) (fun h c log x => ?_) (β := Option Unit × Option Unit)
    (fun c => fun | ⟨kit, .inl (z, false, f)⟩ => do pure (← (Beside.onceTakes J kit z).run, ← (Paths.Once.perhaps ((Y.outer kit).keys z).1 ((Beside.tagged J).modes kit).model ((Beside.tagged J).modes kit).randomString c.1 (some f)).run)
                  | ⟨kit, .inl (z, true, f)⟩ => do pure (← (Beside.onceTakes J kit z).run, ← (Paths.Once.perhaps ((Y.outer kit).keys z).2 ((Beside.tagged J).part kit) ((Beside.tagged J).modes kit).randomString (c.2 (J.guardOf kit)) (some f)).run)
                  | ⟨kit, .inr (r, π, y)⟩ => do pure (← ((J.sets kit).outer.verifyRequest (fun m => ((J.sets kit).setup m.1).allows) (c.1, c.2 (J.guardOf kit)) r π y).run, none))
    (fun c log => fun | ⟨kit, .inl (_, false, _)⟩, u => (u.1 = some () ∧ u.2 = some ()) ∧ (Sets.extractor J.sets c.1 log).map (·.1 kit) = none
                      | ⟨kit, .inl (_, true, _)⟩, u => (u.1 = some () ∧ u.2 = some ()) ∧ (J.sets kit).safeguardExtractor (c.2 (J.guardOf kit)) log = none
                      | ⟨kit, .inr (r, π, _)⟩, u => u.1 = some () ∧ ¬∃ w ∈ Sets.extractor J.sets c.1 log, ∃ s ∈ (J.sets kit).safeguardExtractor (c.2 (J.guardOf kit)) log, ((J.sets kit).setup π.1.1.1).Holds ((w.1 kit).at π.1.1.1) (s.at π.1.1.1) r) fun h c log x => ?_
  · obtain ⟨kit, x | ⟨r, π, y⟩⟩ := x; · exact id
    rintro ⟨yes, no⟩
    obtain ⟨⟨a, b⟩, u, v⟩ := (Outer.verify_iff ..).1 yes
    refine ⟨⟨b, u⟩, fun ⟨w, i, g, j, s, t⟩ => ?_⟩
    obtain ⟨w, n, rfl⟩ := Option.map_eq_some_iff.1 i
    exact no ⟨w, n, g, j, a, s, t _ ((congrArg (fun x : Check (List (ℕ × ℕ)) => (Check.at h x).bind _) (Outer.readSome_shared ..)).trans ((Outer.committed_iff ..).1 v))⟩
  obtain ⟨kit, ⟨_, _ | _, _⟩ | ⟨_, _, _⟩⟩ := x <;> simp only [evaluate_bind, evaluate_pure] <;> rfl
/-- **The games on digests for kits that share a commitment.** -/
theorem Joined.soundOnDigests_onRequests {copies : ℕ} {order} {pp : OwnCounts.PublicParameters} (passes : InOrder.OwnCounts.Passes copies order pp) :
    let J := passes.once.beside; let indexers := Once.both (Joined.index passes.once) (Beside.outers J).make
    OnDigests indexers (Beside.WrongRequest J) indexedError ∧ OnDigests indexers (Beside.OpensOtherModel J) indexedError ∧ OnDigests indexers (Beside.OpensOtherSafeguard J) indexedError :=
  (Joined.soundOnDigests passes).imp_left Beside.wrongRequest
end KL.Keyed
