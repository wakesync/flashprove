-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootOnce.lean: soundness under a root where batch, one-time files and the twin's check of the weights' file lie under keys. -/
import KL.FinalRootMore
import KL.FinalRootsOnce
import KL.BondOnceSound
import KL.FinalOnceSets
import KL.FinalOnceMore
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
section
variable (setup : Setup) (root : Bond.Root)
/-- The check of the setup's commitment against the root, with tag and seal of the weights' one-time index. -/
def twinToOnce : Commitment → Commitment → Bond.Given × Tag × Bytes → Test := comparesOnce setup (some root) false
abbrev twinAloneOnce := Bond.both (twinToOnce setup root) itself
/-- In the twin, the weights' one-time program has the form that a key asks, and the root's has no index. -/
def TwinFormed : Prop := root.FormedOnce setup.schedules false
/-- The error of the proofs, that of the twin under a key, and a term for collisions. -/
def withTwinOnce (error : ℕ → ℕ → ℝ≥0∞) (queries checks : ℕ) : ℝ≥0∞ := error (queries + 1) checks + twinError (queries + 1) + collisionError queries
/-- **1 and the rule under a root**: for one proof, which names the commitment and brings the twin, and for many after these are told. -/
def RepliesUnderRootOnce (system : ArgumentSystem) (own : system.Weights → setup.Weights) (Valid : system.Weights → List Token → List Token → Prop) (Gaps : system.Weights → Line → (ℕ → ℤ) → Prop) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  let Of rows weights := OfTheRoot setup root rows (own weights)
  (∀ {Coins : Type} (sample : RandomizedOracleAlgorithm Coins) lay prove, SoundForWith (Bond.rooted (fileAlone (File := Unit) sample lay fun _ _ => .done false) system (twinToOnce setup root) prove)
    (rowsOfRoot root) (fun rows prompt output => ∃ weights, Of rows weights ∧ Valid weights prompt output) (error · 1)) ∧
  ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → RepliesOnce system variants (twinToOnce setup root) (rowsOfRoot root) (fun rows weights prompt output => Of rows weights ∧ Valid weights prompt output) error ∧
    RuleSoundUnderRoot system variants (twinToOnce setup root) (rowsOfRoot root) Of Gaps error
/-- **3 under a root**, with the safeguard's own commitment told. -/
def VerdictsUnderRootOnce {W S : Type} (bitCheck : BitCheck) (own : W → setup.Weights) (found : Bond.Reader S) (IsReading : W → S → List Token → List Token → bitCheck.Reading → Prop) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  let Of rows weights := OfTheRoot setup root rows (own weights)
  VerdictsSound (Bond.under bitCheck (twinAloneOnce setup root)) (rowsOfRoot root) found (fun rows safeguard prompt output reading => ∃ weights, Of rows weights ∧ IsReading weights safeguard prompt output reading) (error · 1) ∧
  ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → VerdictsOnce bitCheck variants (twinAloneOnce setup root) (rowsOfRoot root) found
    (fun rows told weights safeguard prompt output reading => (Of rows weights ∧ told = safeguard) ∧ IsReading weights safeguard prompt output reading) error
variable {setup root} {ε : ℕ → ℕ → ℝ≥0∞}
namespace Proof
theorem growsOnce : Monotone twinError ∧ Monotone collisionError := ⟨twinError_grows, Rooted.grows.2⟩
/-- The setup's form gives the twin's, at a root without an index. -/
theorem twinFormed (formed : setup.FormedOnce) (taken : TakesRoot setup root) (plain : root.papers.guard.part.near = none ∧ root.papers.index.made = []) : TwinFormed setup root := by
  have v := (Root.vouched (owed setup) taken).1
  have no : ¬ (root.system setup.schedules false).hasIndex true := fun has => by have := has.symm.trans (congrArg Option.isSome plain.1); cases this
  refine ⟨⟨fun | true => fun has => (no has).elim | false => fun has => ?_, fun i _ => by rw [show (root.system setup.schedules false).index.made = [] from plain.2]; nofun⟩, no⟩
  have ran {A : System HashCore.F128.p128} (a : A.accepts) (s) : ∃ y, run (A.cfg false) (A.offline s).moves (A.start false) = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (System.tie_ok a false s)).1; ⟨y, e⟩
  have a := ran (Guarded.sides (checked setup.accepted).1.passes).1; have b := ran (Guarded.sides v.passes).1; have F := formed.2.1.1 false
  revert a F; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact fun a F =>
    (congrArg₂ (fun u v => Public.fitOnce u v _ _ _ _ = true) (opsOf_certs (a false).choose_spec (b false).choose_spec) (opsOf_certs (a true).choose_spec (b true).choose_spec)).mp (F has)
variable (shaped : TwinFormed setup root)
include shaped
theorem twinOnce_holds {W} {e : Bond.Reader W} {value} (k : Reads e value setup.schedules.model setup.schedules.model.shape) :
    Holds (twinToOnce setup root) (rowsOfRoot root) e (fun x w => root.Weighs setup.schedules setup.layout x (value w)) twinError := Bond.Root.twinOnce setup.kernel.bareKinds id (owed setup) shaped k
theorem underTwinOnce {W S} {e : Bond.Reader W} {value} (k : Reads e value setup.schedules.model setup.schedules.model.shape) {g : Bond.Reader S} : Bond.Ties (twinAloneOnce setup root) (rowsOfRoot root) g e g
    (fun x y w s => root.Weighs setup.schedules setup.layout x (value w) ∧ y = s) twinError := by simpa using (twinOnce_holds shaped k).both (holds_itself (e := g))
theorem repliesUnderRootOnce {A : ArgumentSystem} {own : A.Weights → setup.Weights} {e Valid Gaps} (k : Reads e (fun w => (own w).1) setup.schedules.model setup.schedules.model.shape)
    (many : ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → SoundAdaptiveAtEachWith A e Valid variants ε) (near : ∀ w (R : Record), R.Passes → R.Backed (Valid w) → R.Near (Gaps w)) :
    RepliesUnderRootOnce setup root A own Valid Gaps (withTwinOnce ε) := by
  have w := twinOnce_holds shaped k; have still := unwrap (still' (root := root) setup)
  refine ⟨fun s l p => replies (root := fileAlone s l _) (A := A) w still (soundFor_of_each (many _ (by simp)).oneProof) p, fun v few => ?_⟩
  have := repliesOnce (A := A) w still (many v few) growsOnce
  exact ⟨this, Ruled.underRoot this near⟩
theorem verdictsUnderRootOnce {W S} {A : BitCheck} {own : W → setup.Weights} {e} {g : Bond.Reader S} {Right} (k : Reads e (fun w => (own w).1) setup.schedules.model setup.schedules.model.shape) (still : Stable (rowsOfRoot root) g collisionError)
    (many : ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → VerdictsSoundAdaptiveAtEach A variants e g Right ε) : VerdictsUnderRootOnce setup root A own g Right (withTwinOnce ε) :=
  ⟨Says.read_imp (verdicts (underTwinOnce shaped k) still (oneReading (many _ (by simp)))) (by rintro _ _ _ _ _ ⟨w, _, ⟨a, rfl⟩, b⟩; exact ⟨w, a, b⟩), fun v few => verdictsOnce (underTwinOnce shaped k) still (many v few) growsOnce⟩
end Proof
end
/-- **1, 3 and the rule for a setup.** The bit check opens all slots, or some. -/
theorem Once.soundnessUnderRoot (setup : Setup) (formed : setup.FormedOnce) (root : Bond.Root) (shaped : TwinFormed setup root) (prover : setup.KeyedProver) : let error := withTwinOnce keyedErrorForMany
    RepliesUnderRootOnce setup root (setup.onceSystem prover) id setup.ValidOutput setup.Gaps error ∧ VerdictsUnderRootOnce setup root setup.onceBitCheck id setup.safeguardExtractor setup.IsOnceReading error ∧
    VerdictsUnderRootOnce setup root setup.onceBitCheckSome id setup.safeguardExtractor setup.IsOnceReading error :=
  have k := soundnessForManyProofs setup formed prover; have r := (Final.Proof.rows setup).1; have still := Final.Proof.unwrap (Final.Proof.still' (root := root) setup)
  ⟨Final.Proof.repliesUnderRootOnce shaped (A := setup.onceSystem prover) r (k · · |>.1) fun w _ y b => by simpa using Ruled.near y (at' := fun _ : Unit => ⟨setup, w⟩) b fun _ _ v => ⟨⟨(), v.1⟩, fun _ _ => v⟩,
    Final.Proof.verdictsUnderRootOnce shaped r still (k · · |>.2.1), Final.Proof.verdictsUnderRootOnce shaped r still (k · · |>.2.2)⟩
/-- **The same for rooms.** One check of the twin, on the files of any one room, serves all rooms. -/
theorem Rooms.Once.soundnessUnderRoot {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (room : rooms.Room) (root : Bond.Root) (shaped : TwinFormed (rooms.setup room) root) (prover : rooms.KeyedProver) :
    let setup := rooms.setup room; let own (weights : rooms.Weights) := weights.at room; let error := withTwinOnce keyedErrorForMany
    RepliesUnderRootOnce setup root (rooms.onceSystem prover) own rooms.ValidOutput (fun weights line gap => ∃ other, (rooms.setup other).Gaps (Rooms.Weights.at weights other) line gap) error ∧
    VerdictsUnderRootOnce setup root rooms.onceBitCheck own rooms.safeguardExtractor rooms.IsOnceReading error ∧ VerdictsUnderRootOnce setup root rooms.onceBitCheckSome own rooms.safeguardExtractor rooms.IsOnceReading error :=
  have k := soundnessForManyProofs rooms formed prover; have r := (Rooms.Proof.rows rooms room).1; have still := Final.Proof.unwrap (Final.Proof.still' (root := root) (rooms.setup 0))
  ⟨Final.Proof.repliesUnderRootOnce shaped (A := rooms.onceSystem prover) r (k · · |>.1) fun w _ y b => Ruled.near y (at' := fun r => ⟨rooms.setup r, Rooms.Weights.at w r⟩) b fun _ _ => id,
    Final.Proof.verdictsUnderRootOnce shaped r still (k · · |>.2.1), Final.Proof.verdictsUnderRootOnce shaped r still (k · · |>.2.2)⟩
attribute [local irreducible] PublicFiles.outer Rooms.outer
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
abbrev onceBitCheckOfSites (every : Bool) : BitCheck (Fin (last + 1) → Ids) := atSites (fun kit => (sets kit).heardUnderKeys every) fun _ (evidence : List Bytes) => evidence
namespace UnderRoot
variable {sets} (under : UnderRoot sets)
def checkOnce (kit) := twinToOnce ((sets kit).setup (under.room kit)) (under.root kit)
def TwinsFormed : Prop := ∀ kit, TwinFormed ((sets kit).setup (under.room kit)) (under.root kit)
/-- As UnderRoot.verify, under a key. -/
def onceVerify (fits : Fin (last + 1) → List Token → List Token → Bool) (root : Commitment) (prompt output : List Token) (proof : (Commitment × Bond.Given × Tag × Bytes) × KeyedProof sets) : Test := let kit := proof.2.1
  if fits kit prompt output then (under.checkOnce kit root proof.1.1 proof.1.2).bind fun passes => if passes then (sets kit).onceVerify proof.1.1 prompt output proof.2.2 else .done false else .done false
def onceSystem {Coins : Type} (sample : RandomizedOracleAlgorithm Coins) (commit : Rows → Coins → DeterministicOracleAlgorithm Commitment) (fits : Fin (last + 1) → List Token → List Token → Bool)
    (prove : Rows → Coins → List Token → List Token → RandomizedOracleAlgorithm ((Commitment × Bond.Given × Tag × Bytes) × KeyedProof sets)) : ArgumentSystem :=
  ⟨Rows, Unit, fun _ => (), Coins, _, fun _ _ => none, sample, commit, prove, under.onceVerify fits⟩
/-- The root's commitment under this kit's texts, and the verifier for kits with its function. -/
def onceSystemLike (like) (sample : RandomizedOracleAlgorithm (under.Coins like)) (prove : RootRows (under.root like) → under.Coins like → List Token → List Token → RandomizedOracleAlgorithm ((Commitment × Bond.Given × Tag × Bytes) × KeyedProof sets)) : ArgumentSystem :=
  ⟨RootRows (under.root like), Unit, fun _ => (), under.Coins like, _, fun _ _ => none, sample, commitRoot _ _, prove, under.onceVerify fun kit _ _ => OneFunction ((sets kit).setup 0) ((sets like).setup 0)⟩
/-- **1 for one proof**, at the sum of the errors. The files needn't be kept. -/
theorem onceSoundness (formed : ∀ kit, (sets kit).FormedOnce) (twins : under.TwinsFormed) {Coins : Type} (sample : RandomizedOracleAlgorithm Coins) (commit fits prove) : SoundForWith (under.onceSystem sample commit fits prove) under.rows
    (fun rows prompt output => ∃ kit, fits kit prompt output ∧ ∃ weights, under.Of kit rows weights ∧ (sets kit).ValidOutput weights prompt output) fun queries => (last + 1) * withTwinOnce keyedErrorForMany queries 1 := by
  let some kit := (Keyed.Proof.someProof (sets := sets) kit).some
  have each kit := Final.Proof.gated (fits kit) ((Rooms.Once.soundnessUnderRoot (sets kit) (formed kit) (under.room kit) (under.root kit) (twins kit) ((Sets.Proof.idle kit).1, fun _ _ _ _ => .done (some kit))).1.1 (.done ()) (fun _ _ => .done default)
    fun _ _ _ _ => .done ((default, ([], [], (some kit).2.2, []), (some kit).1.2, []), some kit))
  rw [show (fun queries => (last + 1) * withTwinOnce keyedErrorForMany queries 1) = fun q => ∑ _ : Fin (last + 1), withTwinOnce keyedErrorForMany q 1 from funext fun _ => by simp]
  refine Among.sound (B := under.onceSystem sample commit fits prove) (·.2.1) (fun j π => (π.1, Among.move some j π.2)) (fun _ _ _ π => ?_) ?_ each
  · rw [Among.move_self]; rfl
  · exact fun j c log x p o m v => ⟨x, under.rows_eq j ▸ m, j, v⟩
/-- **2 under a root that names its function.** -/
theorem onceSoundAndBinding (formed : ∀ kit, (sets kit).FormedOnce) (twins : under.TwinsFormed) (like) (named : ¬(under.root 0).alone) (sample prove) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) :
    SoundAndBinding (behind (under.onceSystemLike like sample prove) [scoreClass] (under.nextToken like)) fun queries => (last + 1) * withTwinOnce keyedErrorForMany queries 1 := by
  refine (behind_sound (A := under.onceSystemLike like sample prove) (words := [scoreClass]) (model := under.nextToken like) (e := rootExtractor (under.root like)) (claim := fun (x : RootRows _) p o => ∃ kit, decide (OneFunction ((sets kit).setup 0) ((sets like).setup 0)) ∧ ∃ w, under.Of kit x.1 w ∧ (sets kit).ValidOutput w p o)
    (fun a b S c d p q => ?_) (Proof.drawn under like named exact)).2 fun a b S c d p q => ((under.binds like).1 sample a b S c d p q).trans (le_trans ?_ (le_mul_of_one_le_left' le_add_self))
  · let some := (Keyed.Proof.someProof (sets := sets) like).some
    refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (under.onceSoundness formed twins (.done ()) (fun _ _ => .done default) (fun kit _ _ => OneFunction ((sets kit).setup 0) ((sets like).setup 0)) (fun _ _ _ _ => .done ((default, ([], [], some.2.2, []), some.1.2, []), ⟨like, some⟩)) a b S c d p q)
    simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
    exact Bond.ep_bind_le fun x => Bond.ep_bind_le fun y => ManyProofsKit.ep_pure_le fun ⟨yes, no⟩ => ⟨yes, fun ⟨r, m, k⟩ => no ⟨⟨r, rows_clip (under.rows_eq like ▸ m :)⟩, ((under.binds like).2 ..).2 m, k⟩⟩
  · refine le_add_right (le_add_left (le_trans ?_ (twinError_grows (Nat.le_succ _))))
    unfold Final.soundnessError Final.errorForMany twinError; rw [one_mul]
    gcongr _ + ?_ + ?_ + _ + _; swap; · simpa using le_mul_of_one_le_left' one_le_two
    rw [show (23 * (1 : ℕ) / 2 ^ 124 : ℝ≥0∞) = up (23 / 2 ^ 124) by simp [up], show (47 / 2 ^ 125 : ℝ≥0∞) = up (47 / 2 ^ 125) by simp [up]]
    exact up_mono (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
theorem Proof.onceAtSite (kept : Kept sets) (formed : AllFormedOnce sets) (every variants) (few : ∀ prompt, (variants prompt).length ≤ 42) (kit) : VerdictsSoundAdaptiveAtEach (onceBitCheckOfSites sets every) variants (fun _ _ => some ())
    (fun c l => some ((sets kit).extractor (c kit).1 l, (sets kit).safeguardExtractor (c kit).2 l)) (fun _ x p o v => v.1 = kit → ∃ w ∈ x.1, ∀ same : v.1 = kit, (sets kit).TrueOf w x.2 p o (same ▸ v.2)) keyedErrorForMany := by
  refine Among.follows (Once.Proof.watched kept formed every (·.2) (·.2 kit) few) (A := onceBitCheckOfSites sets every) (fun _ => id) (fun _ _ => true) some (fun _ _ _ _ => ⟨fun _ _ => rfl, rfl, funext fun _ => (Option.bind_fun_some _).symm⟩) ?_
  rintro c c' log p o ⟨i, r⟩ _ ⟨⟩ _ ⟨⟩ _ ⟨⟩ k
  exact ⟨_, rfl, _, rfl, by rintro ⟨⟩; exact (k rfl).imp fun _ => And.imp_right fun t _ => t⟩
end UnderRoot
end Sets
end KL.Final
