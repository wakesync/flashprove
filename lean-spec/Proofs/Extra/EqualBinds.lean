-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Decoding
import Proofs.Extra.EqualSound
import Proofs.Extra.EqualWhole

/-! Masters bind their openings, under labels that pass. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal

open KL KL.Final KL.Final.Proof KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game in
theorem bindsTold {P : Type} (gate : P → DeterministicOracleAlgorithm Bool) (brief : ∀ p, Few (gate p) 200 Any) {S : P → Type} (part : ∀ p, Committed ℕ (S p))
    (Under : P → Commitment → QueryLog → Prop) (under : ∀ p c l, AnyFiles.Told Tie.spelled (gate p) (part p).frame c l → Under p c l)
    (pieces : P → List Compiler.Bytes) (extract : ∀ p, Oracle → Option (S p)) (opens : ∀ p, (part p).Opens (extract p))
    (files : ∀ p, (part p).publicFiles = []) (few : ∀ p w t, Few ((part p).commit (pieces p) w t) (2 ^ 48) Any) :
    BindsAtTied gate (fun p w t => ((part p).commit (pieces p) w t).underRule endRule) (fun p c l => if Under p c l then (part p).extractor (extract p) c l else none)
      fun q => 4 * collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := fun cq pq St committer hc opener ho => by
  let answer (x : Σ p, S p × (part p).Randomness) : DeterministicOracleAlgorithm (Bool × Commitment) := do pure (← gate x.1, ← (part x.1).commit (pieces x.1) x.2.1 x.2.2)
  have := AnyFiles.game (Name := ℕ) ⟨AnyFiles.places Tie.spelled, 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 52) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (Tie.spelled_few x)))
    (Fine := fun _ => True) (string := 0) (B := 0) (by simp) id id (n := 1) (V := 200 + 2 ^ 48) (party := fun _ s => once (opener s)) (answer := fun _ => answer)
    (res := fun c log r => ∃ x ∈ r, x.2.1 = true ∧ x.2.2 = c ∧ (if Under x.1.1 c log then (part x.1.1).extractor (extract x.1.1) c log else none) ≠ some x.1.2.1)
    (E := {won | won}) hc (fun _ s => once_bound _ _ (ho s)) (fun _ x => FewAlg.queryBound (Q := Any) (Counted.step (brief _) (fun _ _ => Counted.step (few ..) (fun _ _ => Counted.done trivial) (by omega)) (by omega)))
    fun h c s log sent H _ both _ ⟨_, m, yes, eq0, no⟩ => (no ?_).elim
  · refine (endRule_rare.prob (fun h k => ?_) _).trans (add_le_add (this.trans ?_) le_rfl)
    · simp only [once_eq, answer, bind, pure, through_run_bind, through_run_step, through_evaluate_bind, evaluate_underRule, k, PMF.pure_bind, ManyProofsKit.run_done, List.mem_singleton, exists_eq_left]; rfl
    · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc, mul_zero, zero_add, zero_add, zero_add]; gcongr <;> norm_num
  obtain ⟨⟨p, w, t⟩, mx, rfl⟩ := List.mem_map.1 m
  have ended := both c (.head _); have lg : Logged h H (Compiler.asks h (answer ⟨p, w, t⟩)) := fun z k => ended.logged z (List.mem_flatMap.2 ⟨_, mx, k⟩)
  simp only [answer, asks_bind, evaluate_bind, evaluate_pure, logged_append] at lg yes eq0 ⊢
  obtain ⟨r, m, reads⟩ := commit_opens (opens p) ended.good lg.2.1
  rw [eq0] at m
  have e : (part p).input h r.bytes = tagged 7 ((part p).frame ++ r.bytes) := by simp [Committed.input, Committed.fileHashes, files p]
  obtain ⟨L, s, l, early⟩ := ended.first
  rw [if_pos (under _ _ _ ⟨h, L, H, ended.good, s, l, lg.1, yes, r.bytes, r.length_bytes, e ▸ early _ m⟩), ended.extractor _ _ (opens p).1 m
    (AnyFiles.last_mem (o := 32) (by decide) (by simp [e, unH_tagged, files p, Dig.length_bytes])), digAt_input _ h r.length_bytes, Dig.ofBytes_bytes, reads]

open Statements Proofs.Front Proofs.Core Proofs.MasterSound Proofs.Picked Proofs.MasterPicked Proofs.Iop
open KL.Bridge.Tie (Beneath)

/-- Equality files with a record that has their root. -/
abbrev Recorded := {z : (Σ V, SameWeightsVerifierDescription V) × KL.Final.BondedOnce false // z.2.1.root = z.1.2.contents}
def Recorded.framed (z : Recorded) : Framed := ⟨z.1.1.1, z.1.1.2, z.1.2.1.frame⟩
abbrev partOf (x : Framed) := ((later (framedKernel x).indexScheme).dress (framedKernel x).guardLayout).salted

open KL.Final.Once.Bonds KL.Final.Proof FlashProve.Compiler in
theorem recorded_binds : KL.Final.BindsAtTied (fun z : Recorded => z.1.2.1.tieOnce)
    (fun z w t => ((partOf z.framed).commit (framedKernel z.framed).index.pieces w t).underRule FlashProve.Compiler.endRule)
    (fun z c l => if Beneath z.1.2.1.frame z.1.2.1.layout c l then (partOf z.framed).extractor (framedKernel z.framed).indexScheme.extract c l else none) Picked.fixedBindingError := by
  have decodes {Secret} {s : FlashProve.Iop.Scheme ℕ Secret} (k : s.Decodes) : (later s).Decodes := fun string w r => k string w (r string)
  have brief (z : Recorded) : Few z.1.2.1.tieOnce 193 Any := Counted.step (tie_few _) (fun _ _ => Counted.step (KL.Bridge.Tie.onceTest_few (briefOf z.1.2)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)
  have under (b : KL.Final.Bonded false) c l : KL.AnyFiles.Told KL.Bridge.Tie.spelled b.tieOnce b.frame c l → Beneath b.frame b.layout c l := fun ⟨h, L, H, a, s, e, x, y, f⟩ =>
    let ⟨_, _, u, k, _⟩ := KL.Bridge.Tie.beneath (gate := b.tie) (frame := b.frame) ⟨h, L, H, a, s, e, (opens x y).1.1, (opens x y).1.2, f⟩
    k _ ((knows _ u.1 u.2).1 none).2.2.2.1
  have few (x : Framed) w t : Few ((partOf x).commit (framedKernel x).index.pieces w t) (2 ^ 48) Any :=
    few_le (KL.few_commit _ (KL.small_salted ((framedKernel x).safe.sizes (KL.Guarded.sides (framed_passes x)).2).1) rfl (Nat.zero_le _) ..) ((commit_calls _).2.trans (framed_calls x))
  have opens (x : Framed) : (partOf x).Opens (framedKernel x).indexScheme.extract := KL.Final.Proof.opened (decodes (KL.Guarded.index_decodes (framed_passes x))) trivial
  exact bindsTold (fun z : Recorded => z.1.2.1.tieOnce) (fun z => few_le (brief z) (by omega)) (fun z => partOf z.framed) (fun z => Beneath z.1.2.1.frame z.1.2.1.layout) (fun z => under z.1.2.1)
    (fun z => (framedKernel z.framed).index.pieces) (fun z => (framedKernel z.framed).indexScheme.extract) (fun z => opens z.framed) (fun _ => rfl) fun z => few z.framed

abbrev Opened := Σ z : Recorded, (framedKernel z.framed).safe.Weights × (partOf z.framed).Randomness
abbrev Opened.commit (z : Opened) := ((partOf z.1.framed).commit (framedKernel z.1.framed).index.pieces z.2.1 z.2.2).underRule FlashProve.Compiler.endRule
abbrev Opened.Found (z : Opened) (C Q) := (if Beneath z.1.1.2.1.frame z.1.1.2.1.layout C Q then (partOf z.1.framed).extractor (framedKernel z.1.framed).indexScheme.extract C Q else none) = some z.2.1

theorem sends_at {d e V E} (k : Reads d e V E) (x y alone) (g r) : ∃ z : Opened, z.1.1.2.1 = k.record x y alone ∧
    (∀ h, ((protocolOf (k.pick x y alone)).commitSafeguard g r).evaluate h = z.commit.evaluate h) ∧
    ∀ C Q, z.Found C Q → extractor (comparedBy V (some E)) C Q = some (tensorsOf E.reference.layout (arrayOf g.1)) := by
  let u : Framed := ⟨V, E, y.1⟩
  let S := framedKernel u
  have yes := framed_passes u
  let format : CommitmentFormat := { E.parameters.safeguard with label := y.1 }
  have e : format = Before.formatOf S.safe S.index.spare (fun _ => True) (S.feed · S.guardData) (papers E).guard.indexFrame :=
    (congrArg (fun f : CommitmentFormat => { f with label := y.1 }) (safeguard_eq E (meaning E))).trans (by unfolds)
  let equiv := Proofs.Setup.safeguardEquivOf (papers E) (sizes E) fun _ => True
  let tape (string : List Bytes) : S.indexScheme.Randomness := (tailsOf (r.1 string), fun s => spareOf S.guard.tail (r.1 s))
  refine ⟨⟨⟨(⟨V, E⟩, k.once x y alone), rfl⟩, equiv g, (tape, r.2)⟩, rfl, fun h => ?_, fun C Q mem => ?_⟩
  · refine (commitOf_eq (F := format) (pieces := S.index.pieces) (safeguard_shaped yes e) (safeguard_encodes yes rfl e _ _ (g := g)
      (g' := equiv g) (padding := r.1) (τ := tailsOf (r.1 (stringAt S.index.pieces h))) (rest := fun s => spareOf S.guard.tail (r.1 s))
      rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) r.2)).trans ?_
    exact (ruled_later S.indexScheme _ _ _ tape _ h).symm
  obtain ⟨told, mem⟩ := Option.ite_none_right_eq_some.1 mem
  obtain ⟨v, a, b⟩ := (KL.Bond.reads (framedPapers u) (meaning E) S.bareKinds id).2 C Q _ mem
  have same : arrayOf g.1 = v := (show arrayOf g.1 = (equiv g).1 from rfl).trans (b.trans (KL.Bond.rows_clip a))
  exact mem_extractor.2 ⟨V, some E, y.1, v, rfl, told_iff.2 ⟨told,
    KL.Cards.Rooted.rows_same (h := (framedPapers u).guard) (h' := stackOf (some E) y.1) rfl rfl rfl rfl ▸ a⟩, congrArg _ same⟩

theorem sends (pp : Params) : ∀ g r, (∃ h, pp.allSeparatorsPass.evaluate h = true) → ∃ z : Opened, (∀ h, pp.allSeparatorsPass.evaluate h = true → z.1.1.2.1.tieOnce.evaluate h = true ∧
    (pp.translatedComparison.iop.commitSafeguard g r).evaluate h = z.commit.evaluate h) ∧ ∀ C Q, z.Found C Q → extractor pp.compared C Q = some (pp.translatedComparison.safeguard g) := by
  obtain ⟨V, E, k, -, c⟩ := reads pp
  rw [c, k.comparison]
  rintro g r ⟨h, t⟩
  obtain ⟨alone, -⟩ := (k.labels _ _ h).1 t
  obtain ⟨z, a, b, d⟩ := sends_at k pp.separators pp.referenceSeparators alone g r
  exact ⟨z, fun h t => ⟨a ▸ ((k.labels _ _ h).1 t).2, b h⟩, d⟩

theorem binds (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n' (Σ pp : Params, (IndexKey × Tensors) × (oldSameWeightsArgument pp).constraints.Opening))) :
    Prob (do
      let ((M, opener), Q) ← committer.1.withTrace
      let ⟨pp, (key, W), opening⟩ ← opener.1
      let labelled ← pp.allSeparatorsPass.toRandomized
      let opens ← ((oldSameWeightsArgument pp).constraints.opens key (M, []) W opening).toRandomized
      pure (labelled = true ∧ opens = true ∧ extractor pp.compared M Q ≠ some W)) {won | won} ≤ bindingErrorForAnyProtocol (n + n') := by
  have all := binds_of (Files := Σ pp : Params, pp.translatedComparison.iop.Safeguard) (Secret := fun _ => Unit) (test := fun F => F.1.allSeparatorsPass)
    (commit := fun F _ r => F.1.translatedComparison.iop.commitSafeguard F.2 r)
    (extractor := fun F C Q => if extractor F.1.compared C Q = some (F.1.translatedComparison.safeguard F.2) then some () else none) recorded_binds fun F _ r some =>
      let ⟨z, a, b⟩ := sends F.1 F.2 r some; ⟨z.1, z.2.1, z.2.2, a, fun C Q m => if_pos (b C Q m)⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((all n n' _ committer.1 (fun o => (fun x => ⟨⟨x.1, x.2.2.1⟩, (), x.2.2.2⟩) <$> o.1) committer.2 fun o => (Games.queryBound_map ..).2 o.2).trans_eq (congrFun bindingError_eq _).symm)
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_le _ fun ⟨⟨C, o⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine bind_le _ fun ⟨pp, ⟨key, W⟩, w, r⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨rfl, e⟩ := opened won.2.1
  exact (if_pos ⟨won.1, e, fun k => won.2.2 (Option.ite_none_right_eq_some.1 k).1⟩).ge

end Proofs.Extra.Equal
