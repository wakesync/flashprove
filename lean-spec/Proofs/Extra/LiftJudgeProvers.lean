-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftJudgeSource
import Proofs.Judges.Service

/-! A judge's honest provers write what the implementation's write, under any labels. -/

set_option maxHeartbeats 1000000
noncomputable section
namespace Proofs.Judges.Framed
open Statements Proofs.Prover Proofs.Writer
open Proofs.Plans (tapesOf)
open Top (tapeOf)
variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses}
local notation "U" => J.contents.schedules
local notation "K" => KL.Final.Judge.kernel (src J)
local notation "N" => KL.Says.Judging.meaning (KL.Final.Judge.settings (src J)) J.contents.schedules J.contents.layout
  (KL.Says.Judging.Asks (KL.Final.Judge.settings (src J)) J.contents.schedules)

section
variable (F : Frames J)
@[reducible] def iop : HolographicProtocol :=
  { J.iop with weights := { J.iop.weights with label := F.frame, proofLabel := F.proofFrame, index := F.w }
               safeguard := { J.iop.safeguard with label := F.frame', proofLabel := F.proofFrame', index := F.s }, describe := F.describe, indices := F.indices }
@[reducible] def provers (H : HonestProvers J.iop) (c : ClientRequest → List ℕ) : HonestProvers (iop F) :=
  { H with
    modelCommitter w ρ ρ' := { H.modelCommitter w ρ ρ' with }
    safeguardCommitter secrets ρ ρ' := { H.safeguardCommitter secrets ρ ρ' with }
    scoresToTry := c }
def asking : Frames J := { F with claim := (src J).settings.Asks U }
def base : KL.Names (K).Mode := ⟨F.proofFrame, F.proofFrame', F.frame, F.frame', fun _ => F.description⟩
abbrev front := F.description.length
abbrev outer := (K).outerAt (base F) (front F) F.indexFrame F.onceFrame
abbrev stamped (m : KL.Stamps) := (base F).stamped ((K).tagsOf m)
variable (h : Hash)
/-- What the judge's indexers make, the bytes with the tags, and the page's keys. -/
abbrev made : KL.Stamps := (outer F).make.evaluate (ruledHash h)
abbrev names := stamped F (made F h)
abbrev keys := (iop F).commitKeys (ruledHash h)
abbrev more (m : KL.Stamps) : Keyed.More := Keyed.pasting (outer F) (K).hasIndex m
abbrev sealingAt (y : KL.Names (K).Mode) := (K).sealingAt y (front F) F.indexFrame
abbrev indexingAt (y : KL.Names (K).Mode) := (K).indexingAt y (front F) F.indexFrame ()
theorem index_eq (p) : (iop F).index p = some (Iop.kernelIndex K () F.indexFrame) := byKernel% F.index

theorem sides : Under.Sides (iop F) ((K).named (base F)) (ruledHash h) (made F h) :=
  let F := asking F
  byKernel% (Under.sides_of (P := F.iop) (S := F.kernel) (h := ruledHash h) F.formedOnce F.weightsSide F.safeguardSide
    ⟨congrArg Encoding.indexer F.ew.symm, fun s => (congrArg (Encoding.Stamped · _ _ _ _ _ _ _ _) F.ew).mp s⟩ ⟨congrArg Encoding.indexer F.es.symm, fun s => (congrArg (Encoding.Stamped · _ _ _ _ _ _ _ _) F.es).mp s⟩ rfl)

theorem pasting : Keyed.Pasting (iop F) (more F (made F h)) (ruledHash h) := (sides F h).pasting ..

theorem points : Plans.Pointed (J.format false) (names F h).bound ((keys F h).1.sample.take 32) ∧ Plans.Pointed (J.format true) (names F h).guardBound ((keys F h).2.sample.take 32) :=
  have has g (a : (J.format g).index.isSome) : (K).hasIndex g := by
    cases g <;> exact Option.isSome_of_isSome_filter _ _ ((Option.isSome_map ..).symm.trans a)
  ⟨(sides F h).pointed (g := false) (has false) _, (sides F h).pointed (g := true) (has true) _⟩

theorem seals (p) : ((iop F).direct (keys F h)).Seals p () ((K).modesAt (names F h) (front F)) (sealingAt F (names F h)) :=
  have m := Under.Sides.matches (S := K) (x := base F) (P := iop F) (h := ruledHash h) (made := made F h) (byKernel% (sides F h))
  byKernel% (HolographicProtocol.Seals.mk (P := (iop F).direct (keys F h)) (p := p) (mode := ()) (ownFrames J).protocols.randomString _ _ _ _
    ((K).modesAt (names F h) (front F)).batch (byKernel% (sealingAt F (names F h))) (fun _ => Iop.outcomeOf) _ (index_eq F p) rfl
    m.1.1 m.1.2 m.2.1 m.2.2 (fun tag => have k := (asking F).batchMatches p tag; ⟨byKernel% k.1, byKernel% k.2, byKernel% k.3, byKernel% k.4, byKernel% k.5, byKernel% k.6, byKernel% k.7, byKernel% k.8, byKernel% k.9, byKernel% k.10, byKernel% k.11, byKernel% k.12⟩)
    (fun _ _ => ⟨by computes, by computes, by computes⟩)
    (fun tag _ point s options a b => byKernel% ((sameIndexed J p).rounds_eq (front F) tag point (FlashProve.Iop.isSecond options) s a.1 b.1))
    fun h' tag sealed => byKernel% ((sameIndexed J p).take_iff (P := iop F) (frame := F.indexFrame) rfl h' tag sealed))
end

variable (J) in
def labelled (x : DomainSeparators) : Frames J := let P := J.iop.under x
  ⟨x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0, x.indexLabel 0, x.specDigest 0, P.describe,
    fun p => congrArg (fun y : Bytes × Bytes => (x.batchLabel 0, y.2)) ((ownFrames J).same p), P.indices, List.getElem?_mapIdx.trans (congrArg (Option.map _) (Judges.index_eq J default)), fun _ => True, x.commitIndexLabels,
    P.weights.index, P.safeguard.index, Iop.reformed_encoding .., Iop.reformed_encoding ..⟩

theorem ready (plans : JudgeProverSetup J) (n s) : Batch.Ready ((Source.tagged (src J) n).at s) (planned plans) := by
  obtain ⟨⟨pass, hopes, -, far⟩, rare, -⟩ := KL.Klv.honest_plain (S := K) (Judges.Source.plans_honest (judge := src J) plans.accepted) rfl rfl rfl
  obtain ⟨yes, one, -⟩ := Source.tagged_ok n (formed J)
  exact ⟨yes, (one s).1, (one s).2, pass, (sane plans).slots, _, _, hopes, far, rare.trans_lt (by rw [one_div, ENNReal.inv_lt_one]; norm_num)⟩

variable (A : AreTables plans W) (placement : J.iop.BatchLayout) (secrets : J.iop.Secrets) (F : Frames J) (c : ClientRequest → List ℕ)
include A

theorem hands (h) : Batch.Hands ((provers F (plans.provers placement) c).direct (keys F h)) secrets ((K).named (names F h)) (planned plans) (W.named _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapeOf := by
  have u := usable A
  have k (drawn s) := Plans.commits_first (C := formatOf U false J.conditions.1) (C' := formatOf U true J.conditions.2)
    (secret := secrets.1) (secret' := secrets.2) (M := plans.matrix secrets false) (string := s) (trees := 2 ^ 26) (A.once secrets) rfl
    (Setup.arrayOf_apply _) (own_safeguard secrets s) (names F h) (points F h).1 (points F h).2 (u.model N J.conditions.1 s) (u.safe N J.conditions.2 s) (.inr rfl) drawn
  refine ⟨Batch.begins_named (begins A) _ ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, fun _ => Plans.run_sampleTwo .., fun _ _ => Plans.run_sample .., fun drawn s => Commits.direct ?_, fun drawn s => Commits.direct ?_⟩ <;>
    dsimp only [JudgeProverSetup.provers] <;> rw [Plans.tape_first, conditions_eq J]
  exacts [{ (k drawn s).1 with }, { (k drawn s).2 with }]

theorem linkHands (h) (links : KL.Klv.honestLinks U plans.description) :
    Batch.LinkHands ((provers F (plans.provers placement) c).direct (keys F h)) secrets ((K).named (names F h)) (planned plans) (W.named _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapesOf (plans.description.links (U).pair) := by
  have u := usable A
  have more := (KL.Klv.links_plain (S := K) (Judges.Source.plans_honest (judge := src J) plans.accepted) links rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  have k (drawn fresh s) := Plans.commits_link (C := formatOf U false J.conditions.1) (C' := formatOf U true J.conditions.2)
    (secret := secrets.1) (secret' := secrets.2) (M := plans.matrix secrets false) (string := s) (trees := 2 ^ 26) (L := plans.description.links (U).pair) (A.once secrets) rfl
    (Setup.arrayOf_apply _) (own_safeguard secrets s) (names F h) (points F h).1 (points F h).2 (u.modelLink N J.conditions.1 s more.2.1) (u.safeLink N J.conditions.2 s more.2.1) (.inr rfl) drawn fresh
  refine ⟨Batch.begins_named (S := (K).atLink) ((begins A).atLink more.2.1 more.2.2.2.1) (names F h) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, fun _ => Plans.run_sampleTwo .., fun drawn fresh s => Commits.direct ?_, fun drawn fresh s => Commits.direct ?_⟩ <;>
    dsimp only [JudgeProverSetup.provers] <;> rw [Plans.tape_link, conditions_eq J]
  exacts [{ (k drawn fresh s).1 with }, { (k drawn fresh s).2 with }]

theorem meets_tagged (n) : (Source.tagged (src J) n).Meets (planned plans) (W.tagged _) := Source.meets_tagged n plans.accepted A.meets (formed J)

theorem taggedBegins (n) : Batch.Begins (Source.tagged (src J) n) (planned plans) (W.tagged _) :=
  have k := (KL.Klv.honest_plain (S := K) (Judges.Source.plans_honest (judge := src J) plans.accepted) rfl rfl rfl).1
  have ok := Source.tagged_ok n (formed J)
  ⟨ok.1, k.1, fun s => (ok.2.1 s).1, (meets_tagged A n).1, (meets_tagged A n).2.1, k.2.2.1⟩

theorem beginsUnder (y n) : Batch.Begins (Source.under (src J) y n) (planned plans) (Source.tables W y n) :=
  byKernel% (Batch.begins_named (taggedBegins A n) ⟨y.bound, y.guardBound, y.frame, y.guardFrame, (Source.under (src J) y n).describe⟩ (V := (W.tagged _).named _) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩)

local notation "DIRECT" h => HonestProvers.held (HonestProvers.direct (provers F (JudgeProverSetup.provers plans placement) c) (keys F h))

theorem taggedHands (h) : Batch.Hands (DIRECT h) secrets (Source.under (src J) (names F h) (front F)) (planned plans) (Source.tables W _ _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapeOf :=
  (hands A placement secrets F c h).held.tagged (beginsUnder A _ _)

theorem taggedLinkHands (h) (links : KL.Klv.honestLinks U plans.description) : Batch.LinkHands (DIRECT h) secrets (Source.under (src J) (names F h) (front F)) (planned plans) (Source.tables W _ _)
    (secretsEquiv J secrets) (2 ^ 26) tapesOf tapesOf (plans.description.links (U).pair) :=
  (linkHands A placement secrets F c h links).held.tagged (
    have more := (KL.Klv.links_plain (S := K) (Judges.Source.plans_honest (judge := src J) plans.accepted) links rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
    (beginsUnder A _ _).atLink (KL.PairLinks.passes_named _ _ more.2.1) fun s => KL.Pair.toils_named _ _ (more.2.2.2.1 s))

theorem batches (n) (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (c : ∀ s, Batch.Copies J.format (plans.matrix secrets) (ρ'.getD ρ) s ((K).at s) (planned plans)
      (secretsEquiv J secrets).1.1 (W.load s (secretsEquiv J secrets)).2.1 drawn) :
    Batch.SpunBatches (plans.provers placement).held secrets (Source.tagged (src J) n) (planned plans) (W.tagged _) (secretsEquiv J secrets) (2 ^ 26) tapeOf (fun m => ((), m.2))
      (fun _ => Good J secrets.1) ρ ρ' drawn := by
  rintro ⟨p, tag⟩ texts good t
  obtain ⟨requests, rfl⟩ := Batch.texts_onto texts
  have ruled : 0 < (K).batch.rules.length := (some_branch plans).trans_eq (sane plans).branches
  have D : Batch.Describes J.parameters p K () := ⟨(ownFrames J).sameBatch, rfl, (KL.Final.Judge.Proof.sizes (src J)).1, (ownFrames J).arrays_eq p,
    fun _ lt => (ownFrames J).clientArrays_eq p lt, (ownFrames J).bitsReadArrays_eq p⟩
  have steers := Batch.steers (kernelOf J) (passes J) (sane plans).passes ruled
  rw [← format_eq J] at steers
  have k := Batch.runs_kernel (Valid := J.iop.ValidOutput secrets.1) (verdictAt := J.iop.bitsAt p secrets.1 secrets.2 (KL.System.texts requests))
    (tables := plans.batch secrets (KL.System.texts requests)) (D.tagged (formed J) rfl _ tag) rfl (steers.tagged _)
    (ready plans n) ((W.tagged _).at · (secretsEquiv J secrets)) (W.load · (secretsEquiv J secrets))
    requests (fun _ => (A.once secrets).branch) ruled (fun s => (meets_tagged A n).2.2 s _ _ _ (.inl ((A.admits _ _).2 good))) t
    (fun _ text _ => (relation_iff secrets.1 text.1 text.2).symm) (fun h => absurd h.1.1.2.2.2.1 (Nat.lt_irrefl 0))
    (fun _ slot _ => (congrFun₂ (A.verdict secrets p) _ slot).symm) drawn
    (fun s => ⟨(c s).1, (c s).2, (c s).3, (c s).4⟩)
    (fun s => .trans (Function.update_eq_self_iff.2 (A.settled secrets _ good s).rows.symm).symm
      (congrArg₂ (Function.update · KL.guardWts ·) (A.batch secrets _ s) ((A.once secrets).rows s)).symm) (Batch.enough_page _)
  exact ⟨k.entry, k.plays, k.accepts⟩

omit A in
theorem sealed (plans : JudgeProverSetup J) (h) : Keyed.Sealed (P := (iop F).direct (keys F h)) (sealingAt F (names F h)) (indexingAt F (names F h)) fun _ => () :=
  ⟨seals F h, fun h' p => have k := (sameIndexed J p).indexer_eq (index_eq F p) rfl h' ()
    ⟨KL.Spun.honestAt _ _ (formed J) .., byKernel% k.1, byKernel% k.2⟩, fun _ => (sane plans).slots⟩

omit A in
theorem fits (h) : Batch.SpunFits (P := ((iop F).direct (keys F h)).held) (Source.under (src J) (names F h) (front F)) (2 ^ 26) fun m => ((), m.2) :=
  ⟨⟨(default, KL.someTag)⟩, fun m => byKernel% ((seals F h m.1).held m.2), fun _ => rfl, Batch.enough_page _⟩

theorem batchesUnder (h) (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (k : ∀ s, Batch.Copies J.format (plans.matrix secrets) (ρ'.getD ρ) s ((K).at s) (planned plans) (secretsEquiv J secrets).1.1 (W.load s (secretsEquiv J secrets)).2.1 drawn) : Batch.SpunBatches (DIRECT h) secrets (Source.under (src J) (names F h) (front F)) (planned plans) (Source.tables W _ _) (secretsEquiv J secrets) (2 ^ 26) tapeOf (fun m => ((), m.2))
    (fun _ => Good J secrets.1) ρ ρ' drawn := byKernel% (batches A placement secrets (front F) ρ ρ' drawn k)

theorem realizes (h) : let y := names F h
    Realizes (T := (Source.under (src J) y (front F)).dressedTypes (planned plans)) (DIRECT h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1)
      (secretsEquiv J secrets) (Source.side (src J) plans.description W y (front F)).toStrategies (Source.side (src J) plans.description W y (front F)).sample :=
  Batch.spun_dressed (fits F h) (taggedHands A placement secrets F c h) (fun drawn => batchesUnder A placement secrets F c h _ none drawn (copies A secrets drawn)) _

theorem realizesLinks (h) (links : KL.Klv.honestLinks U plans.description) : let y := names F h
    RealizesLinks (T := (Source.under (src J) y (front F)).dressedTypes (planned plans)) (DIRECT h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1) (secretsEquiv J secrets)
      (Source.side (src J) plans.description W y (front F)).toStrategies (Source.side (src J) plans.description W y (front F)).sample (Source.renewals (src J) plans.description W y (front F)) :=
  Batch.spun_links (fits F h) (taggedHands A placement secrets F c h) (fun drawn => batchesUnder A placement secrets F c h _ none drawn (copies A secrets drawn))
    (taggedLinkHands A placement secrets F c h links) (fun drawn fresh => batchesUnder A placement secrets F c h _ (some _) _ fun s => (copies A secrets fresh s).renew drawn) _

end Proofs.Judges.Framed
