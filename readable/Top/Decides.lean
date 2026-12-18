-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Programs on descriptions that match a key of the text decide as this key. -/
import Top.Ruling
import Top.TwinKeys
import Conform.Matches
import Proofs.Extra.EqualRun
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Top
def Labels.open (N : Labels) : Free := let named g := Named.mk (N.label g) (N.proofLabel g) (N.indexLabel g) fun _ => True
  ⟨named false, named true, N.batchLabel, N.batchIndexLabel, N.files, .empty⟩
/-- **What a key decides**, under an index key and two commit keys. -/
def Key.decides (K : Key) (N : Labels) := ruling (K.seen.parameters N.open) K.shared
/-- **What a twin decides.** -/
def Key.compares (J : Key) (N : Labels) (C M : Commitment) (r : ProofRequest) (proof : ProofStrings) (opening : Bytes) : Bool :=
  (Statements.decides ((twinIop (J.seen.twinParameters N.open) ()).checkAll C M r ((), {}, proof) opening)).evaluate blake2bHash
variable {K : Key} {N : Labels} {T B}
theorem Key.decided [Conform.Circuits] (pp : SeparatedParameters flashProveChecker flashProveTranslator) {i} (read : KL.Main.papers (pp.description.raw i).texts = .ok (T, true))
    (named : N.on T false) (ok : Conform.whole N.files T K.seen fun _ => (Conform.prove ·)) : ∃ key x y,
    pp.published.translated.answerWithSlots i = K.decides N key x y ∧ ∀ build log, runVerifierWithSlots pp.description build log i = K.decides N key x y := by
  simp only [Labels.on, decide_eq_true_eq, List.cons.injEq, Bool.false_eq_true, false_or] at named
  simp only [Key.decides, Labels.open, named]; exact program_rules pp read ok
theorem unread (plain : K.safeguard.commit.index = none) (w l p a a' c u v v' f e C M r proof opening) :
    (twinIop (K.twinParameters ⟨w, ⟨l, p, a, c⟩, u, v, f, e⟩) ()).checkAll C M r ((), {}, proof) opening =
      (twinIop (K.twinParameters ⟨w, ⟨l, p, a', c⟩, u, v', f, e⟩) ()).checkAll C M r ((), {}, proof) opening := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, ⟨⟩, _⟩⟩ := K; cases plain; rfl
theorem unasked (P : HolographicProtocol) (v) : { P with ValidOutput := v }.checkAll = P.checkAll := rfl
attribute [local irreducible] Statements.decides HolographicProtocol.checkAll in
open Proofs.Extra.Equal in
theorem Key.compared [Conform.Circuits] (pp : SameWeightsParameters (L := flashProveSameWeightsChecker) flashProveTranslator flashProveSameWeightsTranslator)
    (read : KL.Main.papers (pp.description.raw 0).texts = .ok (T, true)) (read' : KL.Main.papers pp.sameWeights.raw.texts = .ok (B, true))
    (plain : K.safeguard.commit.index.isNone) (named : N.on (Conform.joined T B) true) (ok : Conform.twinned (Conform.prove ·) N.files (Conform.joined T B) K.seen) :
    ∃ x, ∀ C M r proof opening, let I := pp.published.translatedComparison
      I.passes 0 none proof (I.iop.checkAll C M r · opening) = K.compares N C M r { proof with weights.key := x, safeguard.key := {} } opening := by
  obtain ⟨V, E, k, -⟩ := reads pp
  have three : pp.published.referenceSeparators = ownThree E.contents := congrArg (Option.elim · _ _) k.parsed
  have e : pp.published.translatedComparison = interp pp.description pp.sameWeights V E := by
    refine (Reads.comparison (pp := pp.published) k).trans (Proofs.Core.under_self _ _ ?_)
    rw [three, show pp.published.separators = _ from k.own_labels]; exact Proofs.Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) nofun
  cases read.symm.trans (papers_of (k.chose.is.2 0)); cases read'.symm.trans k.papers
  obtain ⟨x, is⟩ := twin_ok E (fun _ => Conform.prove_ok) .empty ok
  let f (P : HolographicProtocol) C M r proof opening (y : Check Unit) := ∀ p, P.checkAll C M r (p, {}, proof) opening = y
  have all C M r proof opening := (congrArg (f · C M r proof opening _) is).mpr (fun p => congrFun (congrFun (congrFun₃ x.all C M r) ((), {}, proof)) opening) ()
  simp only [Labels.on, decide_eq_true_eq, List.cons.injEq] at named
  refine ⟨Proofs.Extra.EqualStamps.keyIn pp.sameWeights.raw.indexCommitments, fun C M r proof opening => ?_⟩
  let X := freeOf E.joint.schedules N.files .empty
  rw [e, Key.compares, show N.open = { X with safeguard.indexLabel := N.indexLabel true, indexLabel := N.batchIndexLabel } by simp only [Labels.open, named]; rfl]; rw [unasked] at all
  exact congrArg (Statements.decides · |>.evaluate _) ((all ..).symm.trans (unread (K := K.seen) (Option.isNone_iff_eq_none.1 plain) ..))
end Readable
