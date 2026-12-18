-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsGlue.lean: each run binds and is sound beside the others, from the games at the hash function. For any protocols under commit keys, any provider, and keys whose names have moved into request and proof. After KL/OnceSchemeSound. -/
import KL.ArchRunsAcross
import KL.ArchRunsCore
import KL.ArchFromKeyed
import KL.ArchRequest
import KL.OnceSchemeSound
noncomputable section
open scoped ENNReal Classical
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Architecture
open CommitAndProve.Preprocessing.Proof renaming bind_assoc → assoc, pure_bind → first
variable {I X Answer : Type} {P Keys : I → Type} {pre : ∀ i, DeterministicOracleAlgorithm (P i)} {W : Hash → Commitment × Commitment → List (Commitment × QueryLog) → QueryLog → X → Prop} {ε}
theorem Across.cheats (k : Across pre W ε) {index : ∀ i, OracleAlgorithm 256 (Option (Keys i))} (keys : ∀ i, P i → Keys i) (same : ∀ i, index i = (Keyed.Indexed.reading endRule (pre i)).bind fun made => .pure (some (keys i made)))
    {judge : Answer → OracleAlgorithm 256 Bool} {Wrong : Record 256 Keys Commitment → Trace 256 → Answer → Prop} (name : Answer → Commitment × Commitment) (sent : (∀ i, P i) → Answer → X)
    (sub : ∀ hash (made : ∀ i, P i) record last x, (∀ b ∈ record.begun, made b.1 = (pre b.1).evaluate (endRule.on hash) ∧ b.2 = keys b.1 (made b.1)) → Wrong record last x → true ∈ ((judge x).run hash).support →
      W (endRule.on hash) (name x) record.named last (sent made x)) : CheatsAcrossAtMost index judge Wrong ε := fun t n r S bound => by
  have some (i) : Nonempty (P i) := ⟨(pre i).evaluate fun _ => default⟩
  let madeIn (begun : List (Σ i, P i)) (i) : P i := Classical.epsilon fun m => ⟨i, m⟩ ∈ begun
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (k Answer t n r (S.recast keys id) (S.recast_bound bound) (fun _ => name) fun begun => sent (madeIn begun))
  have e := S.recast_run (index := indexers pre) (g := keys) (out := id) []
  have a : (fun i => (indexers pre i).bind fun x => .pure (x.map (keys i))) = index := funext fun i => by rw [same, indexers, assoc]; rfl
  rw [a] at e
  rw [across_eq, ← bind_pure_right (S.run index [])]
  erw [e]; rw [CommitAndProve.run_bind, expect_bind, prob_eq_expect]
  refine expect_on _ fun z m => ?_
  simp only [OracleAlgorithm.run, expect_pure]
  split; swap; · exact zero_le
  by_cases yes : true ∈ ((judge z.1).run f).support; swap
  · exact le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_singleton_right.2 yes)) zero_le
  have honest (b) (u : b ∈ z.2.1.begun) : b.2 = (pre b.1).evaluate (endRule.on f) := by
    have := Staging.given _ m b u
    rw [indexers, CommitAndProve.run_bind, Keyed.Indexed.Proof.run_reading, PMF.pure_bind] at this
    exact Option.some.inj ((PMF.mem_support_pure_iff ..).1 this)
  refine (prob_le_one ..).trans (if_pos (sub f _ _ _ _ (List.forall_mem_map.2 fun b u => ?_) ‹_› yes)).ge
  have := honest _ (Classical.epsilon_spec (p := fun m => (⟨b.1, m⟩ : Σ i, P i) ∈ z.2.1.begun) ⟨b.2, u⟩)
  exact ⟨this, congrArg _ ((honest b u).trans this.symm)⟩
theorem steadyBy_some {A} {e : Commitment → QueryLog → Option A} {named c log w} (k : w ∈ steadyBy e named c log) : ∀ earlier, (c, earlier) ∈ named → e c earlier = some w :=
  of_decide_eq_true (Option.filter_eq_some_iff.1 k).2
end KL.AnyFiles
namespace KL.Keyed.Once
open FlashProve FlashProve.Compiler VerifiableInference Paths AnyFiles Keyed.Proof.Sound Once.Proof
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing (Argument Linking Relation Extractor Moves RoomKeys)
open CommitAndProve.Preprocessing.Proof renaming bind_assoc → assoc
/-- The protocols of one run under commit keys, its indexers, extractors and claims. -/
structure Base where
  (M Mode Tag Weights Safeguard Key Made : Type)
  modes : Modes M Weights Safeguard ℕ
  place : Mode × Tag → M
  Y : Outer (Indexed.paired modes place)
  part : Committed modes.Name Safeguard
  has : modes.safeguard = some part
  Fits : M → List Token → List Token → Prop
  key : Key → Mode × ℕ
  takes : (Bool → Paths.Indexed Tag) → Check Unit
  model : Commitment → QueryLog → Option Weights
  safeguard : Commitment → QueryLog → Option Safeguard
  Valid : Mode → Weights → List Token → List Token → Prop
  IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop
  make : DeterministicOracleAlgorithm Made
  once : Made → Bool → Paths.Indexed Tag
  honest : ∀ h, Y.Honest h (once (make.evaluate h)) ∧ Check.at h (takes (once (make.evaluate h))) = some ()
namespace Base
variable (B : Base)
abbrev Sent : Type := ((Bool → Paths.Indexed B.Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × B.Y.Proof × List Bytes
abbrev Opened : Type := (B.Weights × B.modes.model.Randomness) ⊕ (B.Safeguard × B.part.Randomness)
/-- Files pass, and what is extracted at all namings is missing or wrong. -/
def Wrong (h : Hash) (c : Commitment × Commitment) (named : List (Commitment × QueryLog)) (log : QueryLog) : B.Sent → Prop :=
  B.Y.Wrong B.takes B.part (steadyBy B.model named) (steadyBy B.safeguard named) B.Valid B.IsVerdict h c log
/-- An opening to another value. -/
def Other (h : Hash) (c : Commitment × Commitment) (named : List (Commitment × QueryLog)) (log : QueryLog) (x : B.Opened) : Prop :=
  x.elim (fun y => (B.modes.model.commit B.modes.randomString y.1 y.2).evaluate h = c.1 ∧ steadyBy B.model named c.1 log ≠ some y.1)
    fun y => (B.part.commit B.modes.randomString y.1 y.2).evaluate h = c.2 ∧ steadyBy B.safeguard named c.2 log ≠ some y.1
/-- Step 5 passes, for the model or the block. -/
def StepFive (h : Hash) (made : B.Made) (block : Bool) (cm : Keyed.Sealed) (π : Bytes) : Prop :=
  Check.at h (bif block then checkUnder B.part B.modes.randomString (B.Y.keys (B.once made)).2 cm π else checkUnder B.modes.model B.modes.randomString (B.Y.keys (B.once made)).1 cm π) = some ()
/-- Step 7 passes under this name, and a seal that is taken. -/
def StepSeven (h : Hash) (made : B.Made) (name : B.Key) (own : B.Tag × Bytes) (cm cm' : Keyed.Sealed) (request : Request) (link : Option Keyed.Proof.Sound.Link) (proof : Keyed.Proof) : Prop :=
  Check.at h (B.Y.inner.take ((B.key name).1, own.1) own.2) = some () ∧
    lastStep B.part h (B.Y.keys (B.once made)) (Indexed.checkRequest B.Y.inner B.part B.Fits ((B.key name).1, own.1) own.2 (B.key name).2) cm cm' (some request) (.inr (link, proof)) = true
def Holds (name : B.Key) : B.Weights → B.Safeguard → Request → Prop := (relation B.key B.Valid B.IsVerdict fun _ _ => True).holds name
def alone (made : B.Made) (a b : Option Bytes) : B.Sent := .inl (B.once made, a, b)
def asked (made : B.Made) (name : B.Key) (own : B.Tag × Bytes) (model block : Keyed.Sealed × Bytes) (r : Request) (link : Option Keyed.Proof.Sound.Link) (proof : Keyed.Proof) : B.Sent :=
  .inr ((B.key name).2 :: r.words, r.reply, (((B.key name).1, own.1), B.Y.pack (B.key name).1 own.2 (B.once made), whole model block proof, linkFiles link), proof.evidence)
variable {B} {h : Hash} {made : B.Made} (good : made = B.make.evaluate h) {named : List (Commitment × QueryLog)} {log : QueryLog}
include good
theorem alone_wrong {cm : Keyed.Sealed} {π} : (B.StepFive h made false cm π → (∀ w, w ∉ steadyBy B.model named cm.1 log) → B.Wrong h (cm.1, cm.1) named log (B.alone made (some (cm.2 ++ π)) none)) ∧
    (B.StepFive h made true cm π → (∀ s, s ∉ steadyBy B.safeguard named cm.1 log) → B.Wrong h (cm.1, cm.1) named log (B.alone made none (some (cm.2 ++ π)))) :=
  have taken := good ▸ (B.honest h).2
  ⟨fun k no => ⟨⟨taken, loneFile k, rfl⟩, fun u => no _ (Option.get_mem (u.1 rfl))⟩, fun k no => ⟨⟨taken, rfl, loneFile k⟩, fun u => no _ (Option.get_mem (u.2 rfl))⟩⟩
variable {model block : Keyed.Sealed × Bytes} (one : B.StepFive h made false model.1 model.2) (two : B.StepFive h made true block.1 block.2)
include one two
theorem both_wrong (wrong : ¬∃ w ∈ steadyBy B.model named model.1.1 log, ∃ s, s ∈ steadyBy B.safeguard named block.1.1 log) :
    B.Wrong h (model.1.1, block.1.1) named log (B.alone made (some (model.1.2 ++ model.2)) (some (block.1.2 ++ block.2))) :=
  ⟨⟨good ▸ (B.honest h).2, loneFile one, loneFile two⟩, fun ⟨b, c⟩ => wrong ⟨_, Option.get_mem (b rfl), _, Option.get_mem (c rfl)⟩⟩
theorem asked_wrong {name own r link proof} (last : B.StepSeven h made name own model.1 block.1 r link proof) (wrong : ¬∃ w ∈ steadyBy B.model named model.1.1 log, ∃ s ∈ steadyBy B.safeguard named block.1.1 log, B.Holds name w s r) :
    B.Wrong h (model.1.1, block.1.1) named log (B.asked made name own model block r link proof) :=
  have k := lastStep_iff.1 last.2
  wrong_of B.has ((good ▸ (B.honest h).1 : B.Y.Honest h (B.once made)).own (_, _) _ last.1) last.1 ⟨one, two⟩ k.1 k.2 wrong
end Base
/-- **An argument plays a base**: its keys are made by the base's indexers, and its yeses are those of the base's checks. -/
structure Plays (B : Base) {Key Asked Shown : Type} (A : Argument 256 Key B.Weights B.Safeguard Asked) (L : Linking A) (E : Extractor A) (R : Relation Key B.Weights B.Safeguard Asked Shown) where
  sealed : A.Commitment → Keyed.Sealed
  file : A.CommitProof → Bytes
  coins : A.ModelCoins → B.modes.model.Randomness
  coins' : A.SafeguardsCoins → B.part.Randomness
  keys : B.Made → A.Keys
  index : A.index = (Indexed.reading endRule B.make).bind fun made => .pure (some (keys made))
  checks : ∀ hash made c π, (true ∈ ((A.verifyModel (keys made).1.1 c π).run hash).support → B.StepFive (endRule.on hash) made false (sealed c) (file π)) ∧
    (true ∈ ((A.verifySafeguards (keys made).1.2 c π).run hash).support → B.StepFive (endRule.on hash) made true (sealed c) (file π))
  opens : ∀ hash made c, (∀ w r, true ∈ ((A.opensModel (keys made).1.1 c w r).run hash).support → (B.modes.model.commit B.modes.randomString w (coins r)).evaluate (endRule.on hash) = (sealed c).1) ∧
    ∀ s r, true ∈ ((A.opensSafeguards (keys made).1.2 c s r).run hash).support → (B.part.commit B.modes.randomString s (coins' r)).evaluate (endRule.on hash) = (sealed c).1
  reads : ∀ made c, E.model (keys made).1.1 c = B.model (sealed c).1 ∧ E.safeguards (keys made).1.2 c = B.safeguard (sealed c).1
  name : Key → Asked → A.Proof → B.Key
  own : B.Made → Key → Asked → A.Proof → B.Tag × Bytes
  ask : Asked → Request
  link : L.Link × L.LinkProof → Keyed.Proof.Sound.Link
  sent : A.Proof → Keyed.Proof
  verify : ∀ hash made key c c' r l π, made = B.make.evaluate (endRule.on hash) → true ∈ ((L.argument.verify ((keys made).1, ((keys made).2 key).2) c c' (some r) (.inr (l, π))).run hash).support →
    B.StepSeven (endRule.on hash) made (name key r π) (own made key r π) (sealed c) (sealed c') (ask r) (l.map link) (sent π) ∧ ∀ w s, B.Holds (name key r π) w s (ask r) → R.holds key w s r
namespace Plays
theorem decided {hash} {check : Check Unit} (yes : true ∈ ((decides check).run hash).support) : Check.at (endRule.on hash) check = some () := by
  rw [run_decides] at yes; exact isSome_unit.1 ((PMF.mem_support_pure_iff ..).1 yes).symm
theorem opened {hash} {step : DeterministicOracleAlgorithm Commitment} {c} (yes : true ∈ ((ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← step) = c)))).run hash).support) : step.evaluate (endRule.on hash) = c :=
  of_decide_eq_true ((through_evaluate_bind ..).symm.trans ((PMF.mem_support_pure_iff ..).1 ((congrArg (true ∈ PMF.support ·) (run_step ..)).mp yes)).symm)
section
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (has : modes.safeguard = some part)
  (Fits : M → List Token → List Token → Prop) (key : Key → Mode × ℕ) (takes : (Bool → Paths.Indexed Tag) → Check Unit) (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard)
  (Valid : Mode → Weights → List Token → List Token → Prop) (IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop)
  (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
/-- The indexer makes a seal for each key, then those of the commit programs. -/
abbrev _root_.KL.Keyed.Once.Base.ahead (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)) : Base :=
  { M, Mode, Tag, Weights, Safeguard, Key, Made := _, modes, place, Y, part, has, Fits, key, takes, model, safeguard, Valid, IsVerdict, make := both index Y.make, once := Prod.snd, honest h := by rw [both_eq]; exact honest h }
/-- It makes those of the commit programs alone. -/
abbrev _root_.KL.Keyed.Once.Base.late : Base :=
  { M, Mode, Tag, Weights, Safeguard, Key, Made := _, modes, place, Y, part, has, Fits, key, takes, model, safeguard, Valid, IsVerdict, make := Y.make, once := id, honest }
variable (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) {Shown : Type} {R : Relation Key Weights Safeguard Request Shown}
  (right : ∀ name w s r, (relation key Valid IsVerdict fun _ _ => True).holds name w s r → R.holds name w s r)
theorem index_below {K W S Q P : Type} {A : Argument 256 K W S Q} {L : Linking A} {step : OracleAlgorithm 256 P} {keys : P → L.argument.Keys} (k : L.argument.index = step.bind fun made => .pure (some (keys made))) :
    A.index = step.bind fun made => .pure (some (CommitAndProve.Preprocessing.Proof.downKeys L (keys made))) := by
  have k := congrArg (OracleAlgorithm.bind · fun x => .pure (x.map (CommitAndProve.Preprocessing.Proof.downKeys L))) k
  refine (CommitAndProve.bind_pure_right _).symm.trans (.trans ?_ (k.trans (assoc ..)))
  exact (congrArg _ (funext fun x => by cases x <;> rfl)).trans (assoc ..).symm
def ahead (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)) (taken : ∀ h name, let made := index.evaluate h name; Check.at h (Y.inner.take ((key name).1, made.tag) made.sealed) = some ()) :
    let O := Once.ahead Y part Fits provider key index
    Plays (.ahead Y part has Fits key takes model safeguard Valid IsVerdict honest index) O.argument O.linking (O.extractor (Indexed.extractor Y.inner part Fits _ key index model safeguard)) R where
  sealed := id
  file := id
  coins := id
  coins' := id
  keys made := CommitAndProve.Preprocessing.Proof.downKeys _ (aheadKeys Y part Fits provider key index made)
  index := index_below index_ahead
  checks _ _ _ _ := ⟨decided, decided⟩
  opens _ _ _ := ⟨fun _ _ => opened, fun _ _ => opened⟩
  reads _ _ := ⟨rfl, rfl⟩
  name name _ _ := name
  own made name _ _ := ((made.1 name).tag, (made.1 name).sealed)
  ask := id
  link := id
  sent := id
  verify hash made name c c' r l π good yes := by
    obtain rfl := good.trans (both_eq ..)
    rw [run_ahead] at yes
    exact ⟨⟨taken _ name, by cases l <;> exact ((PMF.mem_support_pure_iff ..).1 yes).symm⟩, fun w s => right name w s r⟩
def late : let O := Once.late Y part Fits provider key
    Plays (.late Y part has Fits key takes model safeguard Valid IsVerdict honest) O.argument O.linking (O.extractor (Late.extractor Y.inner part Fits _ key model safeguard)) R where
  sealed := id
  file := id
  coins := id
  coins' := id
  keys made := CommitAndProve.Preprocessing.Proof.downKeys _ (lateKeys Y part Fits provider key made)
  index := index_below index_late
  checks _ _ _ _ := ⟨decided, decided⟩
  opens _ _ _ := ⟨fun _ _ => opened, fun _ _ => opened⟩
  reads _ _ := ⟨rfl, rfl⟩
  name name _ _ := name
  own _ _ _ π := π.1
  ask := id
  link := id
  sent π := π.2
  verify hash made name c c' r l π _ yes := by
    rw [run_late] at yes
    obtain ⟨linked, last⟩ := lastStep_iff.1 ((PMF.mem_support_pure_iff ..).1 yes).symm
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans last)
    exact ⟨⟨a, by cases l <;> exact lastStep_iff.2 ⟨linked, b⟩⟩, fun w s => right name w s r⟩
end
variable {B : Base} {Key Asked Shown : Type} {A : Argument 256 Key B.Weights B.Safeguard Asked} {L : Linking A} {E : Extractor A} {R : Relation Key B.Weights B.Safeguard Asked Shown} (P : Plays B A L E R)
theorem given (hash) : some (P.keys (B.make.evaluate (endRule.on hash))) ∈ (A.index.run hash).support := by
  rw [P.index, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; exact (PMF.mem_support_pure_iff ..).2 rfl
/-- Names that move into request and proof. -/
def moved {Room Told Shown' : Type} (X : Moves Key Asked Room Told) (K : RoomKeys A X.room) (faithful : K.Faithful) {R' : Relation Room B.Weights B.Safeguard Told Shown'}
    (sound : ∀ place x model safeguards, let name := X.key place x; X.allows (X.room name) x → R.holds name model safeguards (X.request x) → R'.holds (X.room name) model safeguards x) :
    Plays B (X.argument K) (X.linking K L) (X.extractor K E) R' :=
  { P with
    keys made := X.keys K (P.keys made)
    index := (congrArg (OracleAlgorithm.bind · _) P.index).trans (assoc ..)
    name _ x π := P.name (X.key π.1 x) (X.request x) π.2
    own made _ x π := P.own made (X.key π.1 x) (X.request x) π.2
    ask x := P.ask (X.request x)
    sent π := P.sent π.2
    verify := fun hash made ρ c c' x l π good yes => by
      have inner {below} (yes : true ∈ ((X.check K ⟨ρ, (K.made (P.keys made) ρ).2⟩ x π.1 below).run hash).support) :
          (X.room (X.key π.1 x) = ρ ∧ X.allows ρ x) ∧ true ∈ ((below ((P.keys made).2 (X.key π.1 x)).2).run hash).support := by
        unfold Moves.check at yes; split at yes; swap; · cases (PMF.mem_support_pure_iff ..).1 yes
        rename_i fits; refine ⟨fits, ?_⟩
        have e (ρ) (u : X.room (X.key π.1 x) = ρ) : K.verifier _ (u ▸ (K.made (P.keys made) ρ).2) = ((P.keys made).2 (X.key π.1 x)).2 := by subst u; exact congrArg Prod.snd (faithful hash _ (good ▸ P.given hash) _)
        exact e ρ fits.1 ▸ yes
      have k : (X.room (X.key π.1 x) = ρ ∧ X.allows ρ x) ∧ true ∈ ((L.argument.verify ((P.keys made).1, ((P.keys made).2 (X.key π.1 x)).2) c c' (some (X.request x)) (.inr (l, π.2))).run hash).support := by
        obtain _ | l := l; · exact inner (below := fun key => A.verify key c c' (X.request x) π.2) yes
        erw [CommitAndProve.run_bind] at yes
        obtain ⟨a, u, yes⟩ := (PMF.mem_support_bind_iff ..).1 yes
        erw [CommitAndProve.run_bind] at yes
        obtain ⟨b, v, yes⟩ := (PMF.mem_support_bind_iff ..).1 yes
        obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 ((PMF.mem_support_pure_iff ..).1 yes).symm
        replace v := inner (below := fun key => L.verifyOn key c c' l.1 (X.request x) π.2) v
        refine ⟨v.1, ?_⟩
        erw [CommitAndProve.run_bind]; refine (PMF.mem_support_bind_iff ..).2 ⟨_, u, ?_⟩
        erw [CommitAndProve.run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨_, v.2, (PMF.mem_support_pure_iff ..).2 rfl⟩
      obtain ⟨⟨rfl, allows⟩, k⟩ := k
      have := P.verify hash made _ c c' _ l π.2 good k
      exact ⟨this.1, fun w s u => sound _ _ _ _ allows (this.2 w s u)⟩ }
end Plays
end KL.Keyed.Once
namespace KL.Arch
open KL.Keyed KL.Keyed.Once FlashProve FlashProve.Compiler VerifiableInference AnyFiles CommitAndProve.Architecture
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing.Proof renaming bind_assoc → assoc
open FromKeyed (pair both)
/-- The steps that a form with or without links may choose. -/
structure Over {Key Request : Type} {Data : CommitAndProve.Architecture.Part 1 → Type} (A : Argument 256 Key Data Request) (Asked : Type) where
  (ProverKey VerifierKey Proof State : Type)
  index : OracleAlgorithm 256 (Option ((∀ part, A.CommitKey part) × (Key → ProverKey × VerifierKey)))
  named : VerifierKey → ∀ part, A.KeyName part
  commitModel : A.CommitKey none → Data none → OracleAlgorithm 256 ((A.Commitment × A.CommitProof × A.Coins none) × State)
  commitBlock : ∀ b, A.CommitKey (some b) → State → Data (some b) → OracleAlgorithm 256 ((A.Commitment × A.CommitProof × A.Coins (some b)) × State)
  prove : ProverKey → State → Asked → OracleAlgorithm 256 (Option Proof × State)
  verify : VerifierKey → (CommitAndProve.Architecture.Part 1 → A.Commitment) → Asked → Proof → OracleAlgorithm 256 Bool
def Over.argument {Key Request Asked : Type} {Data : CommitAndProve.Architecture.Part 1 → Type} {A : Argument 256 Key Data Request} (T : Over A Asked) : Argument 256 Key Data Asked := { T, A with }
section
variable {I : Type} {Key W S Asked Shown : I → Type} (A : ∀ i, CommitAndProve.Preprocessing.Argument 256 (Key i) (W i) (S i) (Asked i)) (L : ∀ i, CommitAndProve.Preprocessing.Linking (A i)) (E : ∀ i, CommitAndProve.Preprocessing.Extractor (A i))
  (R : ∀ i, CommitAndProve.Preprocessing.Relation (Key i) (W i) (S i) (Asked i) (Shown i)) (count : I → Budget Unit (Option Unit)) (name : ∀ i, (A i).Commitment → Commitment) (Shares : (Σ _ : I, CommitAndProve.Architecture.Part 1) → (Σ _ : I, CommitAndProve.Architecture.Part 1) → Prop)
/-- **Runs of arguments of KL/KeyedNotion**, in the shape of KL/ArchNotion, without links and with them. -/
def plainFamily : CommitAndProve.Architecture.Runs 256 I Commitment :=
  ⟨fun _ => 1, Key, Asked, Shown, _, fun i => FromKeyed.relation (R i), fun i => FromKeyed.argument (A i) (fun _ => ()) (count i), fun i => FromKeyed.extractor (fun _ => ()) (count i) (E i), name, Shares⟩
def linkedFamily : CommitAndProve.Architecture.Runs 256 I Commitment :=
  ⟨fun _ => 1, Key, fun i => Option (Asked i), fun i => Option (Shown i), _, fun i => (FromKeyed.relation (R i)).withLinks, fun i => (FromKeyed.links (fun _ => ()) (count i) (L i).byKey).argument fun _ => (), fun i => FromKeyed.extractor (fun _ => ()) (count i) (E i), name, Shares⟩
end
namespace Glue
variable {I : Type} {B : I → Base} {Key Asked Shown : I → Type} {A : ∀ i, CommitAndProve.Preprocessing.Argument 256 (Key i) (B i).Weights (B i).Safeguard (Asked i)} {L : ∀ i, CommitAndProve.Preprocessing.Linking (A i)}
  {E : ∀ i, CommitAndProve.Preprocessing.Extractor (A i)} {R : ∀ i, CommitAndProve.Preprocessing.Relation (Key i) (B i).Weights (B i).Safeguard (Asked i) (Shown i)} (P : ∀ i, Plays (B i) (A i) (L i) (E i) (R i))
  (count : I → Budget Unit (Option Unit)) (Shares : (Σ _ : I, CommitAndProve.Architecture.Part 1) → (Σ _ : I, CommitAndProve.Architecture.Part 1) → Prop) {ε : ℕ → ℕ → ℕ → ℝ≥0∞}
  (game : Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Sent) => (B x.1).Wrong h c named log x.2) ε) (opening : Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Opened) => (B x.1).Other h c named log x.2) ε)
section
variable {Told Shown' : I → Type} (T : ∀ i, Over (FromKeyed.argument (A i) (fun _ => ()) (count i)) (Told i)) (R' : ∀ i, Relation (Key i) (pair (B i).Weights (B i).Safeguard) (Told i) (Shown' i))
def family : CommitAndProve.Architecture.Runs 256 I Commitment :=
  ⟨fun _ => 1, Key, Told, Shown', _, R', fun i => (T i).argument, fun i => FromKeyed.extractor (fun _ => ()) (count i) (E i), fun i c => ((P i).sealed c).1, Shares⟩
variable {count T R'} (keys : ∀ i, (A i).Keys → (T i).argument.Keys) (ask : ∀ i, Told i → Option (Asked i)) (sent : ∀ i, (T i).Proof → (L i).argument.Proof)
  (index : ∀ i, (T i).index = (A i).index.bind fun k => .pure (k.map (keys i))) (named : ∀ i k key, (keys i k).1 = both k.1.1 k.1.2 ∧ (T i).named ((keys i k).2 key).2 = both k.1.1 k.1.2)
  (verify : ∀ i k key cm request proof, (T i).verify ((keys i k).2 key).2 cm request proof = (L i).argument.verify (k.1, (k.2 key).2) (cm none) (cm (some 0)) (ask i request) (sent i proof))
  (holds : ∀ i key w s request, (∀ r ∈ ask i request, (R i).holds key w s r) → (R' i).holds key (both w s) request) (first : ∀ i k, (keys i k).1 = both k.1.1 k.1.2)
include index in
theorem index_eq (i) : (T i).index = (Indexed.reading endRule (B i).make).bind fun made => .pure (some (keys i ((P i).keys made))) := (index i).trans ((congrArg (OracleAlgorithm.bind · _) (P i).index).trans (assoc ..))
include named in
theorem checks {i made} (part) (cm key π) {hash} (yes : true ∈ ((Runs.Checked.check (X := family P count Shares T R') ⟨⟨⟨i, keys i ((P i).keys made)⟩, part, cm⟩, key, π⟩).run hash).support) :
    (B i).StepFive (endRule.on hash) made part.isSome ((P i).sealed cm) ((P i).file π) := by
  have k : (Runs.Checked.check (X := family P count Shares T R') ⟨⟨⟨i, keys i ((P i).keys made)⟩, part, cm⟩, key, π⟩) = (FromKeyed.argument (A i) (fun _ => ()) (count i)).verifyCommit part (both _ _ part) cm π :=
    congrArg ((FromKeyed.argument (A i) (fun _ => ()) (count i)).verifyCommit part · cm π) (congrFun (named i _ key).2 part)
  rw [k] at yes
  cases part; exacts [((P i).checks ..).1 yes, ((P i).checks ..).2 yes]
include first in
theorem fixes {record : (family P count Shares T R').Record} {i made cm last} : let run : (family P count Shares T R').Begun := ⟨i, keys i ((P i).keys made)⟩
    (∀ w ∈ steadyBy (B i).model record.named ((P i).sealed cm).1 last, Runs.FixesOwn record ⟨run, none, cm⟩ w) ∧ ∀ b, ∀ s ∈ steadyBy (B i).safeguard record.named ((P i).sealed cm).1 last, Runs.FixesOwn record ⟨run, some b, cm⟩ s :=
  ⟨fun _ k c (e : ((P i).sealed c).1 = ((P i).sealed cm).1) tr told => (congrArg ((E i).model · c tr) (congrFun (first i _) none)).trans ((congrFun ((P i).reads made c).1 tr).trans (e ▸ steadyBy_some k tr told)),
    fun b _ k c (e : ((P i).sealed c).1 = ((P i).sealed cm).1) tr told => (congrArg ((E i).safeguards · c tr) (congrFun (first i _) (some b))).trans ((congrFun ((P i).reads made c).2 tr).trans (e ▸ steadyBy_some k tr told))⟩
include index named first
include game in
theorem member : (family P count Shares T R').CheatsAtMost Runs.Checked.check (fun record _ c => c.run ∈ record.begun ∧ ¬∃ value, Runs.FixesOwn record c.toCommitted value) ε := by
  refine game.cheats _ (index_eq P keys index) (fun c => (((P _).sealed c.commitment).1, ((P _).sealed c.commitment).1))
    (fun made c => ⟨c.run.1, let file := ((P _).sealed c.commitment).2 ++ (P _).file c.proof; c.part.elim ((B _).alone (made _) (some file) none) fun _ => (B _).alone (made _) none (some file)⟩) ?_
  rintro hash made record last ⟨⟨⟨i, own⟩, part, cm⟩, key, π⟩ good ⟨m, no⟩ yes
  obtain ⟨a, rfl⟩ : made i = _ ∧ own = keys i ((P i).keys (made i)) := good _ m
  have k := checks P Shares keys named part cm key π yes
  cases part
  · exact (Base.alone_wrong a).1 k fun _ u => no ⟨_, (fixes P Shares keys first).1 _ u⟩
  · exact (Base.alone_wrong a).2 k fun _ u => no ⟨_, (fixes P Shares keys first).2 _ _ u⟩
omit named in
include opening in
theorem opened : let X := family P count Shares T R'
    X.CheatsAtMost (fun x : Σ c : X.Committed, X.Data _ c.part × (X.argument _).Coins c.part => (X.argument _).opens _ (x.1.run.2.1 _) x.1.commitment x.2.1 x.2.2) (fun record _ x => x.1.run ∈ record.begun ∧ ¬Runs.FixesOwn record x.1 x.2.1) ε := by
  refine opening.cheats _ (index_eq P keys index) (fun x => (((P _).sealed x.1.commitment).1, ((P _).sealed x.1.commitment).1))
    (fun _ x => match x with | ⟨⟨run, none, _⟩, y⟩ => ⟨run.1, .inl (y.1, (P _).coins y.2)⟩ | ⟨⟨run, some _, _⟩, y⟩ => ⟨run.1, .inr (y.1, (P _).coins' y.2)⟩) ?_
  rintro hash made record last ⟨⟨⟨i, own⟩, part, cm⟩, y⟩ good ⟨m, no⟩ yes
  obtain ⟨-, rfl⟩ : made i = _ ∧ own = keys i ((P i).keys (made i)) := good _ m
  replace yes := (congrArg (fun k => true ∈ (((FromKeyed.argument (A i) (fun _ => ()) (count i)).opens part k cm y.1 y.2).run hash).support) (congrFun (first i ((P i).keys (made i))) part)).mp yes
  cases part
  · exact ⟨((P i).opens ..).1 _ _ yes, fun k => no ((fixes P Shares keys first).1 _ k)⟩
  · exact ⟨((P i).opens ..).2 _ _ yes, fun k => no ((fixes P Shares keys first).2 _ _ k)⟩
omit index named first in
def message {i} (made : (B i).Made) (key : Key i) (model block : Keyed.Sealed × Bytes) : Option (Asked i) → (L i).argument.Proof → (B i).Sent
  | some r, .inr (l, π) => (B i).asked made ((P i).name key r π) ((P i).own made key r π) model block ((P i).ask r) (l.map (P i).link) ((P i).sent π)
  | _, _ => (B i).alone made (some (model.1.2 ++ model.2)) (some (block.1.2 ++ block.2))
include game verify holds
theorem sound : let X := family P count Shares T R'
    X.CheatsAtMost Runs.Proved.check (fun record _ x => (x.run ∈ record.begun ∧ x.Own) ∧ ¬∃ data, (∀ part, Runs.FixesOwn record (x.committed part) (data part)) ∧ (X.relation _).holds x.key data x.request) ε := by
  intro X
  let files (c : X.Checked) : Bytes := (P _).file c.proof
  refine game.cheats _ (index_eq P keys index) (fun x => (((P _).sealed (x.commitments none)).1, ((P _).sealed (x.commitments (some (0 : Fin 1)))).1))
    (fun made x => ⟨x.run.1, message P (made _) x.key ((P _).sealed (x.commitments none), files (x.checked none)) ((P _).sealed (x.commitments (some (0 : Fin 1))), files (x.checked (some (0 : Fin 1)))) (ask _ x.request) (sent _ x.proof)⟩) ?_
  rintro hash made record last ⟨⟨i, own⟩, key, cm, checked, request, proof⟩ good ⟨⟨m, mine⟩, no⟩ yes
  obtain ⟨a, rfl⟩ : made i = _ ∧ own = keys i ((P i).keys (made i)) := good _ m
  have split {x y z : OracleAlgorithm 256 Bool} (k : true ∈ (((x.bind fun a => y.bind fun b => .pure (a && b)).bind fun a => z.bind fun b => .pure (a && b)).run hash).support) :
      true ∈ (x.run hash).support ∧ true ∈ (y.run hash).support ∧ true ∈ (z.run hash).support := by
    simp only [CommitAndProve.run_bind, PMF.mem_support_bind_iff, CommitAndProve.OracleAlgorithm.run, PMF.mem_support_pure_iff] at k
    obtain ⟨_, ⟨x, u, y, v, rfl⟩, z, w, yes⟩ := k
    cases x <;> cases y <;> cases z <;> first | exact ⟨u, v, w⟩ | cases yes
  obtain ⟨u, v, w⟩ := split ((congrArg (fun x : OracleAlgorithm 256 Bool => true ∈ ((x.bind _).run hash).support) (FromKeyed.allParts_one _)).mp yes)
  have own part (c : X.Checked) (e : c.toCommitted = ⟨⟨i, keys i ((P i).keys (made i))⟩, part, cm part⟩) (yes : true ∈ (c.check.run hash).support) :
      (B i).StepFive (endRule.on hash) (made i) part.isSome ((P i).sealed (cm part)) (files c) := by obtain ⟨_, key, _⟩ := c; cases e; exact checks P Shares keys named _ _ _ _ yes
  have one := own _ _ (mine none) u; have two := own _ _ (mine _) v
  replace w := (congrArg (fun x : OracleAlgorithm 256 Bool => true ∈ (x.run hash).support) (verify i _ key cm request proof)).mp w
  have wrong : ¬∃ w ∈ steadyBy (B i).model record.named ((P i).sealed (cm none)).1 last, ∃ s ∈ steadyBy (B i).safeguard record.named ((P i).sealed (cm (some (0 : Fin 1)))).1 last, ∀ r ∈ ask i request, (R i).holds key w s r :=
    fun ⟨w, b, s, c, d⟩ => no ⟨both w s, fun | none => (fixes P Shares keys first).1 _ b | some (0 : Fin 1) => (fixes P Shares keys first).2 _ _ c, holds i key w s request d⟩
  show (B i).Wrong _ _ _ _ (message P (made i) key _ _ (ask i request) (sent i proof))
  generalize ask i request = asked at w wrong; generalize sent i proof = shown at w
  rcases asked with _ | r
  · exact Base.both_wrong a one two fun ⟨w, b, s, c⟩ => wrong ⟨w, b, s, c, nofun⟩
  obtain _ | ⟨l, π⟩ := shown; · cases (PMF.mem_support_pure_iff ..).1 w
  have k := (P i).verify hash _ key _ _ r l π a w
  exact Base.asked_wrong (model := (_, _)) (block := (_, _)) a one two k.1 fun ⟨w, b, s, c, d⟩ => wrong ⟨w, b, s, c, by rintro _ ⟨⟩; exact k.2 w s d⟩
include opening
theorem family_isSound (rule : (family P count Shares T R').OneKey) : (family P count Shares T R').IsSound ε ε := by
  refine Runs.Beside.isSound ⟨member P Shares game keys index named first, opened P Shares opening keys index first, sound P Shares game keys ask sent index named verify holds first⟩ rule fun i f => ?_
  rw [show ((family P count Shares T R').argument i).index = _ from index i]; erw [CommitAndProve.Preprocessing.Proof.PrCoins_map]
  refine le_antisymm ((CommitAndProve.prob_mono _ (F := ∅) ?_).trans_eq MeasureTheory.measure_empty) zero_le
  rintro (_ | k) ⟨_, ⟨⟩, key, part, no⟩; exact no (congrFun ((named i k key).2.trans (first i k).symm) part)
end
include game opening
/-- **The games over runs**, from the rule and the two games at the hash function. -/
theorem isSound : let name i c := ((P i).sealed c).1
    ((plainFamily A E R count name Shares).OneKey → (plainFamily A E R count name Shares).IsSound ε ε) ∧ ((linkedFamily A L E R count name Shares).OneKey → (linkedFamily A L E R count name Shares).IsSound ε ε) := by
  let own i : (A i).Keys → _ := FromKeyed.keys (A i) fun _ => ()
  refine ⟨fun rule => ?_, fun rule => ?_⟩
  · let T i : Over (FromKeyed.argument (A i) (fun _ => ()) (count i)) (Asked i) := let X := FromKeyed.argument (A i) (fun _ => ()) (count i); ⟨X.ProverKey, X.VerifierKey, X.Proof, X.State, X.index, X.named, X.commitModel, X.commitBlock, X.prove, X.verify⟩
    exact family_isSound P Shares game opening (T := T) (R' := fun i => FromKeyed.relation (R i)) own (fun _ => some) (fun _ π => .inr (none, π)) (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ k => k _ rfl) (fun _ _ => rfl) rule
  let T i : Over (FromKeyed.argument (A i) (fun _ => ()) (count i)) (Option (Asked i)) := let X := (FromKeyed.links (fun _ => ()) (count i) (L i).byKey).argument fun _ => (); ⟨X.ProverKey, X.VerifierKey, X.Proof, X.State, X.index, X.named, X.commitModel, X.commitBlock, X.prove, X.verify⟩
  refine family_isSound P Shares game opening (T := T) (R' := fun i => (FromKeyed.relation (R i)).withLinks) (fun i k => ((own i k).1, fun key => ((((own i k).1, ()), ((own i k).2 key).1), (), ((own i k).2 key).2))) (fun _ => id) (fun _ => id)
    (fun i => (assoc ..).trans (congrArg _ (funext fun k => by cases k <;> rfl))) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ request proof => ?_) (fun _ _ _ _ _ => id) (fun _ _ => rfl) rule
  obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> rfl
end Glue
end KL.Arch
