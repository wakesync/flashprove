-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestRoot.lean: soundness on requests with bits under a root for the weights, for a setup, rooms and kits. The safeguard's own commitment is told. Reply, bits and the rule lie in one game. -/
import KL.RequestRootMove
import KL.FinalRequest
import KL.FinalRootOnce
noncomputable section
namespace KL.OnRequest
open FlashProve VerifiableInference KL.Final
variable {Key Rows Weights Safeguard : Type} {Of : Rows → Weights → Prop} {Holds : Key → Weights → Safeguard → Request → Prop}
/-- The accepted requests hold, and each record that passes the rule on their scores is near under these weights. -/
def TrueOfRows (Of : Rows → Weights → Prop) (Holds : Key → Weights → Safeguard → Request → Prop) (Gaps : Weights → Line → (ℕ → ℤ) → Prop)
    (rows : Option Rows) (weights : Option Weights) (safeguard : Option Safeguard) (accepted : Key → Request → Prop) : Prop :=
  AllHoldOfRows Of Holds rows weights safeguard accepted ∧
  ∀ record : Record, record.Passes → record.Backed (fun prompt reply => ∃ key bits, accepted key ⟨prompt, reply, bits⟩) → ∃ x ∈ rows, ∃ w ∈ weights, Of x w ∧ record.Near (Gaps w)
theorem AllHoldOfRows.rule {Gaps x y z accepted} (all : AllHoldOfRows Of Holds x y z accepted) {Valid : Weights → _ → _ → Prop} (valid : ∀ k w s r, Holds k w s r → Valid w r.prompt r.reply)
    (near : ∀ w (R : Record), R.Passes → R.Backed (Valid w) → R.Near (Gaps w)) : TrueOfRows Of Holds Gaps x y z accepted := ⟨all, fun R yes backed => by
  obtain ⟨_, _, _, _, m⟩ := Ruled.someLine yes backed; obtain ⟨r, a, w, b, of, -⟩ := all _ _ m
  exact ⟨r, a, w, b, of, near w R yes fun x m s e => (backed x m s e).imp fun _ => And.imp_right fun ⟨_, _, y⟩ => by
    obtain ⟨_, -, _, b', -, _, -, t⟩ := all _ _ y; cases Option.mem_unique b b'; exact valid _ _ _ _ t⟩⟩
end KL.OnRequest
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped ENNReal Classical
/-- **The Lean verifier under a root**, with BLAKE2b for the hash function. Root and safeguard's commitment are told; the proof names the commitment to the weights and brings the twin's files. -/
def verifiesUnderRoot (setup : Setup) (root : Bond.Root) (told : Commitment × Commitment) (request : OnRequest.Request) (own : Commitment) (given : Bond.Given × Tag × Bytes) (proof : setup.KeyedProof) (opening : Bytes) : Bool :=
  ((setup.requestVerifier.underRoot (twinToOnce setup root)).verify told request ((own, given), proof, opening)).evaluate blake2b
/-- It accepts just if the twin passes and the request is accepted under the named commitment. -/
theorem verifiesUnderRoot_eq (setup : Setup) (root told request own given proof opening) :
    verifiesUnderRoot setup root told request own given proof opening = ((twinToOnce setup root told.1 own given).evaluate blake2b && verifies setup (own, told.2) request proof opening) := Verifier.underRoot_eq ..
/-- **Sound under a root**: for one proof, which names the commitment and brings the twin, and for many after these are told, with one choice of weights for the run. -/
def SoundUnderTheRoot (setup : Setup) (root : Bond.Root) {Weights Safeguard : Type} (V : Verifier) (own : Weights → setup.Weights) (found : Bond.Reader Safeguard)
    (Holds : V.Key → Weights → Safeguard → OnRequest.Request → Prop) (Gaps : Weights → Line → (ℕ → ℤ) → Prop) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  let Of rows weights := OfTheRoot setup root rows (own weights)
  (V.underRoot (twinToOnce setup root)).Sound (rowsOfRoot root) found (fun key rows safeguard request => ∃ weights, Of rows weights ∧ Holds key weights safeguard request) (error · 1) ∧
  ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) →
    V.AlwaysAfterTwin (twinToOnce setup root) variants (fun told queryLog accepted => ∃ weights, TrueOfRows Of Holds Gaps (rowsOfRoot root told.1 queryLog) weights (found told.2 queryLog) accepted) error
namespace Proof
theorem nearAt (setup : Setup) (w) (R : Record) (y : R.Passes) (b : R.Backed (setup.ValidOutput w)) : R.Near (setup.Gaps w) := by simpa using Ruled.near y (at' := fun _ : Unit => ⟨setup, w⟩) b fun _ _ v => ⟨⟨(), v.1⟩, fun _ _ => v⟩
theorem nearIn {kinds} (rooms : Rooms kinds) (w) (R : Record) (y : R.Passes) (b : R.Backed (rooms.ValidOutput w)) : R.Near fun line gap => ∃ room, (rooms.setup room).Gaps (Rooms.Weights.at w room) line gap :=
  Ruled.near y (at' := fun r => ⟨rooms.setup r, Rooms.Weights.at w r⟩) b fun _ _ => id
theorem soundUnderTheRoot {setup : Setup} {root} (shaped : TwinFormed setup root) {W S} {V : Verifier} {own : W → setup.Weights} {e} {g : Bond.Reader S} {H Gaps ε} (k : Reads e (fun w => (own w).1) setup.schedules.model setup.schedules.model.shape)
    (still : Stable (rowsOfRoot root) (fun c l => some (g c l)) collisionError) (many : ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → V.SoundForMany e g H variants ε)
    {Valid : W → _ → _ → Prop} (valid : ∀ k w s r, H k w s r → Valid w r.prompt r.reply) (near : ∀ w (R : Record), R.Passes → R.Backed (Valid w) → R.Near (Gaps w)) : SoundUnderTheRoot setup root V own g H Gaps (withTwinOnce ε) :=
  have w := twinOnce_holds shaped k
  ⟨(many _ (by simp)).one.underRoot w still, fun v few => ((many v few).afterTwin w still growsOnce).imp fun _ _ _ => .imp fun _ all => all.rule valid near⟩
end Proof
/-- **For a setup.** After a yes the request holds, reply and bits, for weights of the root's rows and the extracted safeguard. -/
theorem OnRequests.soundnessUnderRoot (setup : Setup) (formed : setup.FormedOnce) (root : Bond.Root) (shaped : TwinFormed setup root) :
    SoundUnderTheRoot setup root setup.requestVerifier id setup.safeguardExtractor (fun _ => setup.Holds) setup.Gaps (withTwinOnce keyedErrorForMany) :=
  Final.Proof.soundUnderTheRoot shaped (Final.Proof.rows setup).1 (Final.Proof.still' setup) (soundnessForManyProofs setup formed) (fun _ _ _ _ h => h.2.1) (Final.Proof.nearAt setup)
/-- **For rooms.** One check of the twin, on the files of any one room, serves all rooms. -/
theorem Rooms.OnRequests.soundnessUnderRoot {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (room : rooms.Room) (root : Bond.Root) (shaped : TwinFormed (rooms.setup room) root) :
    SoundUnderTheRoot (rooms.setup room) root rooms.requestVerifier (fun weights : rooms.Weights => weights.at room) rooms.safeguardExtractor rooms.Holds
      (fun weights line gap => ∃ other, (rooms.setup other).Gaps (Rooms.Weights.at weights other) line gap) (withTwinOnce keyedErrorForMany) :=
  Final.Proof.soundUnderTheRoot shaped (Rooms.Proof.rows rooms room).1 (Final.Proof.still' (rooms.setup 0)) (soundnessForManyProofs rooms formed) (fun _ _ _ _ h => h.2.1) (Final.Proof.nearIn rooms)
/-- **What a request that holds gives**: at a score without gaps the tokens of the weights' function, and at the client's bar a reply near its own, in each room that takes the request. -/
theorem Rooms.Holds.gives {kinds} {rooms : Rooms kinds} {places weights safeguard score words reply bits} (holds : rooms.Holds places weights safeguard ⟨score :: words, reply, bits⟩) :
    (score % 7 = 0 → ∀ position (within : position < reply.length), rooms.nextToken weights (words ++ reply.take position) = some reply[position]) ∧
    ∀ room, (rooms.setup room).WellFormed (score :: words) reply → Entry.Bar (request (score :: words) reply) → Near (rooms.setup room) (weights.at room) (score :: words) reply :=
  Rooms.TrueOf.gives (found := none) (reading := none) ⟨holds.2.1, nofun⟩
attribute [local irreducible] PublicFiles.outer Rooms.outer
def Rooms.followsHeard {kinds} (s : Rooms kinds) : OnRequest.Follows s.requestVerifier (s.heardUnderKeys false) := ⟨fun π => (π.1, [π.2]), s.follows.allows, fun k b => some (some (k, b)), fun h c r π => by
  refine (s.follows.same h c r π).trans (and_congr_right' ?_)
  have a : (s.onceBitCheckSome.check c r.prompt r.reply π.1).evaluate h = decide ((s.onceVerify c.1 r.prompt r.reply π.1).evaluate h ∧ π.1.2.2.1.safeguardCommitment = c.2) := by
    rw [show (s.onceVerify c.1 r.prompt r.reply π.1).evaluate h = _ from (evaluate_underRule ..).trans (evaluate_bind ..)]; exact (evaluate_underRule ..).trans (evaluate_bind ..)
  refine (and_congr_left' ((iff_of_eq (congrArg (· = true) a)).trans decide_eq_true_iff)).trans (and_assoc.trans (and_congr_right' (.symm ?_)))
  refine (iff_of_eq (congrArg (· = _) (congrFun (evaluate_bind ..) _))).trans (Option.some_inj.trans (Option.ite_none_right_eq_some.trans (and_congr_right' Option.some_inj)))⟩
namespace Sets.UnderRoot
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (under : UnderRoot sets)
/-- A proof names a kit and a commitment to the weights, and brings that kit's twin. -/
abbrev requestVerifier : Verifier (Fin (last + 1) → Commitment) := Verifier.among fun kit => (sets kit).requestVerifier.underRoot (under.checkOnce kit)
/-- One choice of weights for each kit makes all requests hold that these kits accepted. If the root names its function, a pass of the rule on scores at kits with one function is true of the rows, wherever the gaps are read. -/
def RequestsHold (watched : Finset (Fin (last + 1))) (found : Option Rows) (told : Fin (last + 1) → Commitment) (queryLog : QueryLog) (accepted : (Σ kit, (sets kit).Places) → OnRequest.Request → Prop) : Prop :=
  (∃ weights : ∀ kit, Option (sets kit).Weights, ∀ kit ∈ watched, AllHoldOfRows (under.Of kit) (sets kit).Holds found (weights kit) ((sets kit).safeguardExtractor (told kit) queryLog) fun key => accepted ⟨kit, key⟩) ∧
  (¬(under.root 0).alone → ∀ (like : Fin (last + 1)) (record : Record), let Like kit := OneFunction ((sets kit).setup 0) ((sets like).setup 0)
    record.Passes → record.Backed (fun prompt reply => ∃ key bits, accepted key ⟨prompt, reply, bits⟩ ∧ key.1 ∈ watched ∧ Like key.1) →
      ∃ rows ∈ found, record.Near fun line gap => ∃ kit, Like kit ∧ ∃ weights, under.Of kit rows weights ∧ ∃ room, ((sets kit).setup room).Gaps (weights.at room) line gap)
/-- **One proof**, at the sum of the errors. The files needn't be kept. -/
theorem soundnessOnRequests (formed : ∀ kit, (sets kit).FormedOnce) (twins : under.TwinsFormed) : under.requestVerifier.Sound under.rows (fun told queryLog => some fun kit => (sets kit).safeguardExtractor (told kit) queryLog)
    (fun key rows found request => ∃ safeguard ∈ found key.1, ∃ weights, under.Of key.1 rows weights ∧ (sets key.1).Holds key.2 weights safeguard request) fun queries => (last + 1) * withTwinOnce keyedErrorForMany queries 1 := by
  let some kit := (Keyed.Proof.someProof (sets := sets) kit).some
  rw [show (fun queries => (last + 1) * withTwinOnce keyedErrorForMany queries 1) = fun q => ∑ _ : Fin (last + 1), withTwinOnce keyedErrorForMany q 1 from funext fun _ => by simp]
  exact Verifier.Sound.among (V := fun kit => (sets kit).requestVerifier.underRoot (under.checkOnce kit)) (H := fun kit key rows safeguard request => ∃ weights, under.Of kit rows weights ∧ (sets kit).Holds key weights safeguard request)
    (fun kit => ((default, ([], [], (some kit).2.2, []), (some kit).1.2, []), some kit, [])) fun kit => under.rows_eq kit ▸ (Rooms.OnRequests.soundnessUnderRoot (sets kit) (formed kit) (under.room kit) (under.root kit) (twins kit)).1
/-- If the root names its function, then at a score that allows no gap each token of the reply is the one that this function draws from the rows. -/
theorem holds_atExactScore (named : ¬(under.root 0).alone) {kit like} (same : OneFunction ((sets kit).setup 0) ((sets like).setup 0)) (rows : RootRows (under.root like)) {weights} (of : under.Of kit rows.1 weights)
    {key safeguard score words reply bits} (exact : score % 7 = 0) (holds : (sets kit).Holds key weights safeguard ⟨score :: words, reply, bits⟩) :
    ∀ position (within : position < reply.length), under.nextToken like rows (words ++ reply.take position) = some reply[position] :=
  Proof.drawn under like named exact rows words reply ⟨kit, decide_eq_true same, weights, of, holds.2.1⟩
theorem Proof.requestsHold {watched found told log accepted} (all : ∃ weights : ∀ kit, Option (sets kit).Weights, ∀ kit ∈ watched,
    AllHoldOfRows (under.Of kit) (sets kit).Holds found (weights kit) ((sets kit).safeguardExtractor (told kit) log) fun key => accepted ⟨kit, key⟩) : under.RequestsHold watched found told log accepted := ⟨all, fun named like R yes backed => by
  let Like kit := OneFunction ((sets kit).setup 0) ((sets like).setup 0)
  obtain ⟨one, all⟩ := all; obtain ⟨_, _, _, _, heard, ok, -⟩ := Ruled.someLine yes backed; obtain ⟨x, found, -⟩ := all _ ok _ _ heard
  have := Ruled.near yes (at' := fun i : Σ kit : {kit // Like kit}, {w // under.Of kit.1 x w} × (sets kit.1).Room => ⟨(sets i.1.1).setup i.2.2, i.2.1.1.at i.2.2⟩) backed fun p o ⟨v, _, heard, ok, same⟩ => by
    obtain ⟨_, m, w, -, of, _, -, -, ⟨⟨r, fit⟩, valid⟩, -⟩ := all _ ok _ _ heard; cases Option.mem_unique m found
    refine ⟨⟨⟨⟨v.1, same⟩, ⟨w, of⟩, r⟩, fit⟩, fun i fit' => (((under.kitsAgree named of i.2.1.2 r i.2.2).2 ?_).2 p o ⟨fit, fit'⟩).1.1 (valid r fit)⟩
    exact (moves _ r 0 (under.root 0)).2.2.trans (same.trans (i.1.2.symm.trans (moves _ 0 i.2.2 (under.root 0)).2.2))
  simp only [Sigma.exists, Subtype.exists, Prod.exists, exists_prop] at this
  exact ⟨x, found, by simpa only [exists_and_left] using this⟩⟩
variable (watched : Finset (Fin (last + 1))) (variants : List Token → List (List Token)) (kept : Kept sets) (formed : AllFormedOnce sets) (few : ∀ prompt, (variants prompt).length ≤ 42) (twins : under.TwinsFormed)
include kept formed few twins
/-- **Many proofs**, each with its kit, room and seals. Each kit whose yeses are watched costs the error of kept kits, at all checks, its twin and a term for collisions. -/
theorem soundnessOnManyRequests : Verifier.AlwaysUnderRoot (fun kit => (sets kit).requestVerifier) under.checkOnce variants
    (fun told queryLog => under.RequestsHold watched (under.rows told.1 queryLog) told.2 queryLog) (watched.card * withTwinOnce keyedErrorForMany · ·) := by
  let F := OnRequest.Follows.atSites (fun kit => (sets kit).followsHeard) (fun _ (y : List Bytes) => y) (fun _ y => y) fun _ _ => rfl
  refine (Verifier.underOpenRoot (r := under.rows) watched (Same := under.Of) (g := fun i => (sets i).safeguardExtractor) (H := fun i key w found q => ∃ s ∈ found, (sets i).Holds key w s q)
    (fun i => under.rows_eq i ▸ Final.Proof.twinOnce_holds (twins i) (Rooms.Proof.rows (sets i) (under.room i)).1) (fun i => Final.Proof.still' ((sets i).setup 0)) Final.Proof.growsOnce
    fun i => Verifier.Always.imp (F.many (Proof.onceAtSite kept formed false variants few i)) fun _ _ _ all key q m => ?_).imp (fun _ _ _ _ => Proof.requestsHold under) fun _ _ => le_rfl
  obtain ⟨_, -, _, ⟨⟩, u, k⟩ := all _ _ m; obtain ⟨w, a, k⟩ := k rfl; obtain ⟨s, b, t⟩ := (k rfl).2 _ rfl
  exact ⟨w, a, s, b, u, (k rfl).1, t _ rfl⟩
/-- **A published root.** If committing again gives the root, the same holds of the published rows. -/
theorem soundnessOnRequestsUnderPublishedRoot (kit) : Verifier.AlwaysUnderOpenRoot (fun kit => (sets kit).requestVerifier) under.checkOnce variants (under.opens kit)
    (fun published told queryLog => under.RequestsHold watched (some published.1.1) told.2 queryLog) fun queries checks => watched.card * withTwinOnce keyedErrorForMany queries checks + Final.soundnessError queries := by
  refine ((under.soundnessOnManyRequests watched variants kept formed few twins).published (Is := fun x c l => under.rows c l = some x.1.1) (fun q a ha => ?_) Rooted.grows.1).imp (fun _ _ _ _ k => k.1 ▸ k.2) fun _ _ => le_rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((under.binds kit).1 (a.bind fun x => .done x.2.2) q 0 _ a ha .done fun _ => trivial)
  simp only [opens, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, through_evaluate_bind]
  exact Bond.ep_bind_le fun x => ManyProofsKit.ep_pure_le fun ⟨ok, no⟩ => ⟨of_decide_eq_true ok, mt ((under.binds kit).2 ..).1 no⟩
end Sets.UnderRoot
end KL.Final
