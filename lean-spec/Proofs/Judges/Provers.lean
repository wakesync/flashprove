-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Files
import Proofs.Judges.Source
import Proofs.Judges.Witnesses
import Proofs.Under.Sides

/-! A judge's honest provers write what the implementation's write. -/

set_option maxHeartbeats 1000000
noncomputable section
namespace Proofs.Judges
open Statements Proofs.Prover Proofs.Writer
open Proofs.Plans (tapesOf)
open Top (tapeOf)
variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses}
local notation "U" => J.contents.schedules
local notation "K" => KL.Final.Judge.kernel (src J)
local notation "N" => KL.Says.Judging.meaning (KL.Final.Judge.settings (src J)) J.contents.schedules J.contents.layout
  (KL.Says.Judging.Asks (KL.Final.Judge.settings (src J)) J.contents.schedules)

theorem formedOnce (J : Judge) : (src J).FormedOnce := J.formed

section
variable (J) (h : Hash)
/-- What the judge's indexers make, the bytes with the tags, and the page's keys. -/
abbrev made : KL.Stamps := (src J).outer.make.evaluate (ruledHash h)
abbrev names := (src J).stamped (made J h)
abbrev keys := J.iop.commitKeys (ruledHash h)
abbrev more (m : KL.Stamps) : Keyed.More := Keyed.pasting (src J).outer (K).hasIndex m
abbrev sealingAt (y : KL.Names (K).Mode) := (K).sealingAt y (U).describe.length (U).indexFrame
abbrev indexingAt (y : KL.Names (K).Mode) := (K).indexingAt y (U).describe.length (U).indexFrame ()

theorem sides : Under.Sides J.iop K (ruledHash h) (made J h) :=
  let F := ownFrames J
  byKernel% (Under.sides_of (P := J.iop) (S := F.kernel) (h := ruledHash h) F.formedOnce F.weightsSide F.safeguardSide
    ⟨congrArg Encoding.indexer F.ew.symm, fun s => (congrArg (Encoding.Stamped · _ _ _ _ _ _ _ _) F.ew).mp s⟩ ⟨congrArg Encoding.indexer F.es.symm, fun s => (congrArg (Encoding.Stamped · _ _ _ _ _ _ _ _) F.es).mp s⟩ rfl)

theorem pasting : Keyed.Pasting J.iop (more J (made J h)) (ruledHash h) := (sides J h).pasting ..

theorem points : Plans.Pointed (J.format false) (names J h).bound ((keys J h).1.sample.take 32) ∧ Plans.Pointed (J.format true) (names J h).guardBound ((keys J h).2.sample.take 32) :=
  have has g (a : (J.format g).index.isSome) : (K).hasIndex g := by
    cases g <;> exact Option.isSome_of_isSome_filter _ _ ((Option.isSome_map ..).symm.trans a)
  ⟨(sides J h).pointed (g := false) (has false) _, (sides J h).pointed (g := true) (has true) _⟩

theorem seals (p) : (J.iop.direct (keys J h)).Seals p () ((K).modesAt (names J h) (U).describe.length) (sealingAt J (names J h)) :=
  have m := Under.Sides.matches (S := K) (x := (K).ownNames) (P := J.iop) (h := ruledHash h) (made := made J h) (byKernel% (sides J h))
  byKernel% (HolographicProtocol.Seals.mk (P := J.iop.direct (keys J h)) (p := p) (mode := ()) (ownFrames J).protocols.randomString _ _ _ _
    ((K).modesAt (names J h) (U).describe.length).batch (byKernel% (sealingAt J (names J h))) (fun _ => Iop.outcomeOf) _ (index_eq J p) rfl
    m.1.1 m.1.2 m.2.1 m.2.2 (fun tag => have k := (ownFrames J).batchMatches p tag; ⟨byKernel% k.1, byKernel% k.2, byKernel% k.3, byKernel% k.4, byKernel% k.5, byKernel% k.6, byKernel% k.7, byKernel% k.8, byKernel% k.9, byKernel% k.10, byKernel% k.11, byKernel% k.12⟩)
    (fun _ _ => ⟨by computes, by computes, by computes⟩)
    (fun tag _ point s options a b => byKernel% ((sameIndexed J p).rounds_eq (U).describe.length tag point (FlashProve.Iop.isSecond options) s a.1 b.1))
    fun h' tag sealed => byKernel% ((sameIndexed J p).take_iff (P := J.iop) (frame := (U).indexFrame) rfl h' tag sealed))
end

theorem kernelOf (J : Judge) : Plans.KernelOf (plain J).schedules (src J).kernel := {}

theorem own_safeguard (secrets : J.iop.Secrets) (s) (r c) : plans.matrix secrets true s [c.1, r.1] = secrets.2.1 r c := by
  have a : r.1 < (J.format true).rows := r.2
  have b : c.1 < (J.format true).columns := c.2
  exact (if_pos (KL.In.pair (by omega) (by omega))).trans ((if_pos a).trans (Setup.arrayOf_apply _ r c))

theorem ready (plans : JudgeProverSetup J) (s) : Batch.Ready ((src J).taggedKernel.at s) (planned plans) := by
  obtain ⟨⟨pass, hopes, -, far⟩, rare, -⟩ := KL.Klv.honest_plain (S := K) (Source.plans_honest (judge := src J) plans.accepted) rfl rfl rfl
  obtain ⟨yes, one, -⟩ := Source.tagged_ok (formed J)
  exact ⟨yes, (one s).1, (one s).2, pass, (sane plans).slots, _, _, hopes, far, rare.trans_lt (by rw [one_div, ENNReal.inv_lt_one]; norm_num)⟩

variable (A : AreTables plans W) (placement : J.iop.BatchLayout) (secrets : J.iop.Secrets)
include A

theorem usable : Plans.Usable (plain J).schedules plans.description := ⟨⟨_, _, prepared J⟩, (sane plans).passes, Plans.ruled_of_meets A.meets⟩

theorem begins : Batch.Begins K (planned plans) W :=
  have k := (KL.Klv.honest_plain (S := K) (Source.plans_honest (judge := src J) plans.accepted) rfl rfl rfl).1
  have ok := Source.kernel_ok (src J)
  ⟨ok.1, k.1, fun s => (ok.2.1 s).1, A.meets.1, A.meets.2.1, k.2.2.1⟩

theorem hands (h) : Batch.Hands ((plans.provers placement).direct (keys J h)) secrets ((K).named (names J h)) (planned plans) (W.named _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapeOf := by
  have u := usable A
  have k (drawn s) := Plans.commits_first (C := formatOf U false J.conditions.1) (C' := formatOf U true J.conditions.2)
    (secret := secrets.1) (secret' := secrets.2) (M := plans.matrix secrets false) (string := s) (trees := 2 ^ 26) (A.once secrets) rfl
    (Setup.arrayOf_apply _) (own_safeguard secrets s) (names J h) (points J h).1 (points J h).2 (u.model N J.conditions.1 s) (u.safe N J.conditions.2 s) (.inr rfl) drawn
  refine ⟨Batch.begins_named (begins A) _ ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, fun _ => Plans.run_sampleTwo .., fun _ _ => Plans.run_sample .., fun drawn s => Commits.direct ?_, fun drawn s => Commits.direct ?_⟩ <;>
    dsimp only [JudgeProverSetup.provers] <;> rw [Plans.tape_first, conditions_eq J]
  exacts [(k drawn s).1, (k drawn s).2]

theorem linkHands (h) (links : KL.Klv.honestLinks U plans.description) :
    Batch.LinkHands ((plans.provers placement).direct (keys J h)) secrets ((K).named (names J h)) (planned plans) (W.named _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapesOf (plans.description.links (U).pair) := by
  have u := usable A
  have more := (KL.Klv.links_plain (S := K) (Source.plans_honest (judge := src J) plans.accepted) links rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  have k (drawn fresh s) := Plans.commits_link (C := formatOf U false J.conditions.1) (C' := formatOf U true J.conditions.2)
    (secret := secrets.1) (secret' := secrets.2) (M := plans.matrix secrets false) (string := s) (trees := 2 ^ 26) (L := plans.description.links (U).pair) (A.once secrets) rfl
    (Setup.arrayOf_apply _) (own_safeguard secrets s) (names J h) (points J h).1 (points J h).2 (u.modelLink N J.conditions.1 s more.2.1) (u.safeLink N J.conditions.2 s more.2.1) (.inr rfl) drawn fresh
  refine ⟨Batch.begins_named (S := (K).atLink) ((begins A).atLink more.2.1 more.2.2.2.1) (names J h) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, fun _ => Plans.run_sampleTwo .., fun drawn fresh s => Commits.direct ?_, fun drawn fresh s => Commits.direct ?_⟩ <;>
    dsimp only [JudgeProverSetup.provers] <;> rw [Plans.tape_link, conditions_eq J]
  exacts [(k drawn fresh s).1, (k drawn fresh s).2]

theorem meets_tagged : (src J).taggedKernel.Meets (planned plans) (W.tagged _) := Source.meets_tagged plans.accepted A.meets (formed J)

theorem taggedBegins : Batch.Begins (src J).taggedKernel (planned plans) (W.tagged _) :=
  have k := (KL.Klv.honest_plain (S := K) (Source.plans_honest (judge := src J) plans.accepted) rfl rfl rfl).1
  have ok := Source.tagged_ok (formed J)
  ⟨ok.1, k.1, fun s => (ok.2.1 s).1, (meets_tagged A).1, (meets_tagged A).2.1, k.2.2.1⟩

theorem beginsUnder (y) : Batch.Begins (Source.under (src J) y) (planned plans) (Source.tables W y) :=
  byKernel% (Batch.begins_named (taggedBegins A) ⟨y.bound, y.guardBound, y.frame, y.guardFrame, (Source.under (src J) y).describe⟩ (V := (W.tagged _).named _) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩)

local notation "DIRECT" h => HonestProvers.held (HonestProvers.direct (JudgeProverSetup.provers plans placement) (keys J h))

theorem taggedHands (h) : Batch.Hands (DIRECT h) secrets (Source.under (src J) (names J h)) (planned plans) (Source.tables W _) (secretsEquiv J secrets) (2 ^ 26) tapesOf tapeOf :=
  (hands A placement secrets h).held.tagged (beginsUnder A _)

theorem taggedLinkHands (h) (links : KL.Klv.honestLinks U plans.description) : Batch.LinkHands (DIRECT h) secrets (Source.under (src J) (names J h)) (planned plans) (Source.tables W _)
    (secretsEquiv J secrets) (2 ^ 26) tapesOf tapesOf (plans.description.links (U).pair) :=
  (linkHands A placement secrets h links).held.tagged (
    have more := (KL.Klv.links_plain (S := K) (Source.plans_honest (judge := src J) plans.accepted) links rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
    (beginsUnder A _).atLink (KL.PairLinks.passes_named _ _ more.2.1) fun s => KL.Pair.toils_named _ _ (more.2.2.2.1 s))

theorem copies (drawn : (K).Both (planned plans)) (s) : Batch.Copies J.format (plans.matrix secrets) (tapesOf drawn) s ((K).at s) (planned plans)
    (secretsEquiv J secrets).1.1 (W.load s (secretsEquiv J secrets)).2.1 drawn :=
  Batch.copies (usable A) N (format := J.format) (c := J.conditions.1) (c' := J.conditions.2) rfl rfl rfl ((A.once secrets).rows s).symm drawn

theorem batches (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (c : ∀ s, Batch.Copies J.format (plans.matrix secrets) (ρ'.getD ρ) s ((K).at s) (planned plans)
      (secretsEquiv J secrets).1.1 (W.load s (secretsEquiv J secrets)).2.1 drawn) :
    Batch.SpunBatches (plans.provers placement).held secrets (src J).taggedKernel (planned plans) (W.tagged _) (secretsEquiv J secrets) (2 ^ 26) tapeOf (fun m => ((), m.2))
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
    (ready plans) ((W.tagged _).at · (secretsEquiv J secrets)) (W.load · (secretsEquiv J secrets))
    requests (fun _ => (A.once secrets).branch) ruled (fun s => (meets_tagged A).2.2 s _ _ _ (.inl ((A.admits _ _).2 good))) t
    (fun _ text _ => (relation_iff secrets.1 text.1 text.2).symm) (fun h => absurd h.1.1.2.2.2.1 (Nat.lt_irrefl 0))
    (fun _ slot _ => (congrFun₂ (A.verdict secrets p) _ slot).symm) drawn
    (fun s => ⟨(c s).1, (c s).2, (c s).3, (c s).4⟩)
    (fun s => .trans (Function.update_eq_self_iff.2 (A.settled secrets _ good s).rows.symm).symm
      (congrArg₂ (Function.update · KL.guardWts ·) (A.batch secrets _ s) ((A.once secrets).rows s)).symm) (Batch.enough_page _)
  exact ⟨k.entry, k.plays, k.accepts⟩

omit A in
theorem sealed (plans : JudgeProverSetup J) (h) : Keyed.Sealed (P := J.iop.direct (keys J h)) (sealingAt J (names J h)) (indexingAt J (names J h)) fun _ => () :=
  ⟨seals J h, fun h' p => have k := (sameIndexed J p).indexer_eq (index_eq J p) rfl h' ()
    ⟨KL.Spun.honestAt _ _ (formed J) .., byKernel% k.1, byKernel% k.2⟩, fun _ => (sane plans).slots⟩

omit A in
theorem fits (J : Judge) (h) : Batch.SpunFits (P := (J.iop.direct (keys J h)).held) (Source.under (src J) (names J h)) (2 ^ 26) fun m => ((), m.2) :=
  ⟨⟨(default, KL.someTag)⟩, fun m => byKernel% ((seals J h m.1).held m.2), fun _ => rfl, Batch.enough_page _⟩

theorem batchesUnder (h) (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (c : ∀ s, Batch.Copies J.format (plans.matrix secrets) (ρ'.getD ρ) s ((K).at s) (planned plans) (secretsEquiv J secrets).1.1 (W.load s (secretsEquiv J secrets)).2.1 drawn) : Batch.SpunBatches (DIRECT h) secrets (Source.under (src J) (names J h)) (planned plans) (Source.tables W _) (secretsEquiv J secrets) (2 ^ 26) tapeOf (fun m => ((), m.2))
    (fun _ => Good J secrets.1) ρ ρ' drawn := byKernel% (batches A placement secrets ρ ρ' drawn c)

theorem realizes (h) : let y := names J h
    Realizes (T := (Source.under (src J) y).dressedTypes (planned plans)) (DIRECT h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1)
      (secretsEquiv J secrets) (Source.side (src J) plans.description W y).toStrategies (Source.side (src J) plans.description W y).sample :=
  Batch.spun_dressed (fits J h) (taggedHands A placement secrets h) (fun drawn => batchesUnder A placement secrets h _ none drawn (copies A secrets drawn)) _

theorem realizesLinks (h) (links : KL.Klv.honestLinks U plans.description) : let y := names J h
    RealizesLinks (T := (Source.under (src J) y).dressedTypes (planned plans)) (DIRECT h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1) (secretsEquiv J secrets)
      (Source.side (src J) plans.description W y).toStrategies (Source.side (src J) plans.description W y).sample (Source.renewals (src J) plans.description W y) :=
  Batch.spun_links (fits J h) (taggedHands A placement secrets h) (fun drawn => batchesUnder A placement secrets h _ none drawn (copies A secrets drawn))
    (taggedLinkHands A placement secrets h links) (fun drawn fresh => batchesUnder A placement secrets h _ (some _) _ fun s => (copies A secrets fresh s).renew drawn) _

end Proofs.Judges
