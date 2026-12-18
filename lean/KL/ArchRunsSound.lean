-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsSound.lean: the games over runs for arguments that play a base and whose sides agree, and the base of one setup. -/
import KL.ArchRunsGlue
import KL.ArchRunsNamed
import KL.ArchRunsSetups
import KL.ArchKeySame
import KL.OnceSchemeTie
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Glue
open KL.Final KL.Keyed KL.Keyed.Once FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open CommitAndProve.Architecture (Budget FromKeyed.argument FromKeyed.extractor)
open CommitAndProve.Preprocessing (Named Moves RoomKeys Relation)
open CommitAndProve.Preprocessing.Proof renaming bind_assoc → assoc
/-- The side of a part, in the shape of KL/ArchNotion. -/
abbrev sideOfNamed {Key W S Asked Shown : Type} (N : Named 256 Key W S Asked Shown) (count : Budget Unit (Option Unit)) (part : Part) : CommitAndProve.Architecture.Side 256 :=
  (FromKeyed.argument N.argument (fun _ => ()) count).side (FromKeyed.extractor (fun _ => ()) count N.extractor) part
theorem side_moved {Key W S Asked Shown Room Told : Type} (N : Named 256 Key W S Asked Shown) (X : Moves Key Asked Room Told) (K : RoomKeys N.argument X.room) (count count' part) : sideOfNamed (N.moved X K) count part = sideOfNamed N count' part :=
  by
  refine CommitAndProve.Architecture.side_congr (A := FromKeyed.argument N.argument (fun _ => ()) count') (fun k => CommitAndProve.Architecture.FromKeyed.keys (X.argument K) (fun _ => ()) (X.keys K ((k.1 none, k.1 (some 0)), fun key => ((k.2 key).1.2, (k.2 key).2.2))))
    ?_ (fun _ => funext fun | none => rfl | some 0 => rfl) _ part
  refine (assoc N.argument.index _ _).trans (.trans ?_ (assoc N.argument.index _ _).symm)
  exact congrArg _ (funext fun k => by cases k <;> rfl)
/-- The digest of a commitment. -/
abbrev digest : Keyed.Sealed → Commitment := Prod.fst
variable {I : Type} {B : I → Base} {Key Asked Shown : I → Type} {N : ∀ i, Named 256 (Key i) (B i).Weights (B i).Safeguard (Asked i) (Shown i)} {R : ∀ i, Relation (Key i) (B i).Weights (B i).Safeguard (Asked i) (Shown i)}
/-- **Both games**, for arguments N' that equal those which play the bases. -/
theorem named_isSound (P : ∀ i, Plays (B i) (N i).argument (N i).linking (N i).extractor (R i)) (named : ∀ i, (fun c => ((P i).sealed c).1) ≍ digest) {ε}
    (game : Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Sent) => (B x.1).Wrong h c named log x.2) ε) (opening : Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Opened) => (B x.1).Other h c named log x.2) ε)
    (count : I → Budget Unit (Option Unit)) {Shares : (Σ _ : I, Part) → (Σ _ : I, Part) → Prop} (shares : Equivalence Shares) (sides : ∀ a b, Shares a b → (sideOfNamed (N a.1) (count a.1) a.2).Same (sideOfNamed (N b.1) (count b.1) b.2))
    {N' : ∀ i, Named 256 (Key i) (B i).Weights (B i).Safeguard (Asked i) (Shown i)} (same : ∀ i, N' i = N i) :
    (∃ name : ∀ i, (N' i).argument.Commitment → Commitment, ∀ i, name i ≍ digest) ∧ ∀ name : ∀ i, (N' i).argument.Commitment → Commitment, (∀ i, name i ≍ digest) →
      (plainFamily (N' · |>.argument) (N' · |>.extractor) R count name Shares).IsSound ε ε ∧ (linkedFamily (N' · |>.argument) (N' · |>.linking) (N' · |>.extractor) R count name Shares).IsSound ε ε := by
  obtain rfl := funext same
  refine ⟨⟨_, named⟩, fun name told => ?_⟩
  obtain rfl : name = _ := funext fun i => eq_of_heq ((told i).trans (named i).symm)
  have k := isSound P Shares game opening (count := count)
  refine ⟨k.1 ⟨shares, fun a b e => ⟨sides a b e, (named _).trans (named _).symm⟩⟩, k.2 ⟨shares, fun a b e => ⟨?_, (named _).trans (named _).symm⟩⟩⟩
  have := sides a b e
  exact (congrArg₂ CommitAndProve.Architecture.Side.Same (CommitAndProve.Architecture.Links.side_eq ..) (CommitAndProve.Architecture.Links.side_eq ..)).mpr this

/-! ## One setup -/

open Keyed.OneSetup (PublicParameters)
open Keyed.Once.Proof
variable [Lifetime]
section
variable {pp : PublicParameters} (passes : Passes pp)
abbrev outerOf (pp : PublicParameters) : Paths.Outer (Indexed.paired pp.files.tagged id) := pp.files.outer
/-- The base of one setup. -/
def setupBase : Base := let F := pp.files
  .ahead (modes := F.tagged) (outerOf pp) F.safeguardPart rfl (fun _ => F.WellFormed) pp.key (Paths.takeBoth (F.kernel.takeOnce F.onceFrame)) F.extractor F.safeguardExtractor (fun _ => F.ValidOutput) (fun _ => F.IsVerdict)
    (honestAt passes.formed.2.1 _ _ _ _) (Indexed.OneSetup.index passes.toPasses)
theorem making_few : let s := passes.toPasses.setup; let make := (setupBase passes).make; (FewAlg make (2 ^ 49) Any ∧ make.underRule endRule = make) ∧
    ∀ h, Compiler.asks h make = Compiler.asks h (s.sealing.make passes.toPasses.first) ++ Compiler.asks h s.outer.make := by
  intro s _
  have formed : s.FormedOnce := passes.formed
  have once := fewOnce formed.2.1 s.onceFrame
  refine ⟨⟨(few_both (Indexed.Proof.few_map _ (Indexed.Proof.fewIndex formed.1 _)) once.1).mono (fun _ => id) ?_, plain_both (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex formed.1 _).seq fun _ _ => trivial)) once.2⟩,
    fun h => (asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans (List.append_nil _)))⟩
  have := (Guarded.Formed.positive formed.1).2.1; have := s.kernel.index.length_pieces; have : _ + 2 * s.kernel.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked s.accepted).2.1
  show s.kernel.index.pieces.length + 41 * s.kernel.indexSizes.1 + 4 + 2 ^ 42 ≤ _; omega
/-- Any provider plays it. -/
def setupPlays (provider) {Shown} {R : Relation pp.Key pp.files.Weights pp.files.Safeguard Keyed.Request Shown} (right : ∀ name w s r, pp.relation.holds name w s r → R.holds name w s r) := let F := pp.files
  Plays.ahead (modes := F.tagged) (outerOf pp) F.safeguardPart rfl (fun _ => F.WellFormed) pp.key (Paths.takeBoth (F.kernel.takeOnce F.onceFrame)) F.extractor F.safeguardExtractor (fun _ => F.ValidOutput) (fun _ => F.IsVerdict)
    (honestAt passes.formed.2.1 _ _ _ _) provider right (Indexed.OneSetup.index passes.toPasses) fun h name => (Indexed.OneSetup.Proof.honest (passes := passes.toPasses) passes.formed.1 h name).taken
end
variable {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)}
theorem setupGames (kin : Final.Once.Proof.Kin fun i => (passes i).toPasses.setup) : let B i := setupBase (passes i)
    Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Sent) => (B x.1).Wrong h c named log x.2) runsError ∧ Across (fun i => (B i).make) (fun h c named log (x : Σ i, (B i).Opened) => (B x.1).Other h c named log x.2) runsError :=
  have k i := making_few (passes i)
  ⟨across kin (fun i => ⟨i, (passes i).toPasses.first⟩) (k · |>.1.1) (k · |>.1.2) (k · |>.2), opensAcross (f := fun i => (passes i).toPasses.setup) (k · |>.1.1) (k · |>.1.2)⟩
end KL.Arch.Glue
