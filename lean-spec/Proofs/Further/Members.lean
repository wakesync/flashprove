-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Without
import Proofs.Extra.DeployFit
import Proofs.Further.MembersVariant
import Proofs.Goals.ExtraMembers
import Proofs.Pair.Headline

open scoped Proofs.Conditions

/-! Members are committed by batch provers, on shared commitments and in systems. -/

noncomputable section
open scoped Classical
namespace Proofs.Further
open Statements Proofs.Core Proofs.Front Proofs.Tie Proofs.Pair KL.Eval

/-- The tensors run as the model, and outside bf16 hold its written form. -/
def RunsAs (spec : KL.Dsl.Spec) (W : Tensors) (M : KL.Eval.LanguageModel) : Prop :=
  ∃ read ∈ spec.opened W, (eval spec read).Equivalent (eval spec M) ∧ ((KL.Final.writtenOf M).scheme ≠ .bf16 → KL.Final.writtenOf read = KL.Final.writtenOf M)
theorem floats {spec W N} (h : Runs spec W (.bf16 N)) : RunsAs spec W (.bf16 N) := let ⟨x, a, b⟩ := h; ⟨x, a, b, (absurd rfl ·)⟩

section
variable [KL.Final.Intake]
abbrev Sep := SeparatedParameters flashProveChecker flashProveTranslator

section
variable {s par files} (passes : checkVerifierDescription s par files) {V} (is : Is files V)
include passes is

def Laid (s : Statements.Spec) (V : ParsedVerifierDescription) : Prop :=
  (KL.Bridge.Formed (V.rooms.setup 0).schedules (V.rooms.setup 0).layout ∧ KL.Bridge.pairBlank (V.rooms.setup 0).schedules (V.rooms.setup 0).layout = []) ∧
    ∀ sets, List.Forall₂ (ConstraintSet.IsMember s.resolvedText) sets s.resolvedText.blocks →
      ∃ g : V.iop.Safeguard, List.Forall₂ (ConstraintSet.Alike s.resolvedText.vocab s.resolvedText.width) (s.resolvedText.blocksIn (safeguardOf V g)) sets

theorem laid_of_plans {data A} (plans : checkProverDescription files data = some A) : Laid s V :=
  have ok := (plans_give is plans).1
  ⟨ok.elim (KL.Final.Proof.formed ·.2) fun ok => KL.Final.Rooms.Proof.formedAt (V.rooms.setup 0) ((KL.Final.Rooms.Proof.sizes ok).2 0).2, (committed passes is plans).2⟩

theorem laid_of_planned {X first} (ok : V.rooms.Planned X first) : Laid s V := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  unfold Laid
  rw [← e]
  letI : Lifetime := ⟨2 ^ 22, le_rfl, by norm_num⟩
  obtain ⟨total, each⟩ := KL.Final.Rooms.Proof.sizes ok
  have total := Bool.eq_false_iff.2 total
  obtain ⟨_, -, -, -, -, g, -⟩ := KL.Final.Rooms.nothingIsEmpty _ _ ok (.inl (KL.Final.unfixed_ofRead read 0)) fun _ => []
  have sets := @KL.Final.Proof.blocksLaid _ _ _ _ _ _ read _ tie (g.at 0) fun Y m => by
    have ok := (of_decide_eq_true (total ▸ (each 0).2)).2; rw [show V.rooms.further 0 = _ from m] at ok
    exact ⟨_, _, (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).2⟩
  refine ⟨KL.Final.Rooms.Proof.formedAt _ (total ▸ (each 0).2), fun l m => ?_⟩
  obtain ⟨g, k⟩ := sets m
  refine ⟨V.safeguardEquiv.symm g, ?_⟩
  rw [← safeguard_eq V 0, Equiv.apply_symm_apply]; exact k

/-- The tensors run as the model, and in short bf16 also as a variant under the long text. -/
def Serves (s : Statements.Spec) (W : Tensors) (M : KL.Eval.LanguageModel) : Prop :=
  RunsAs s.resolvedText W M ∧ ∀ N, M = .bf16 N → s.proves ≠ some 1 → ∃ context softmax, RunsAs (textAt s (some 1)) W (.bf16 (Bf16.variant N context softmax))

theorem serves (laid : Laid s V) {M} (m : IsMember s.resolvedText M) : ∃ w : V.iop.Weights, Serves s (weightsOf V w) M := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  have back (w) : weightsOf V (V.weightsOf w) = w.tensors := by rw [← weights_eq V 0, show weightsIn V (V.weightsOf w) = w from Subtype.ext (V.arrayOf_weightsOf w)]; rfl
  have plain : ∃ w : V.iop.Weights, RunsAs s.resolvedText (weightsOf V w) M :=
    let ⟨w, M', a, b, c⟩ := Key.asWritten _ read tie laid.1 (e ▸ m); ⟨V.weightsOf w, M', by rw [back, ← e]; exact a, e ▸ b, c⟩
  obtain none | ⟨named, -, k⟩ := (of_decide_eq_true (plainly passes)).2
  · obtain ⟨w, r⟩ := plain
    refine ⟨w, r, ?_⟩; rintro N rfl -
    exact ⟨(N.ends : Bf16.Ends).context, (N.ends : Bf16.Ends).softmax, by rw [no_variants none _ s.proves, ← text_eq passes]; exact r⟩
  by_cases short : s.proves ≠ some 1 ∧ ∃ N, M = .bf16 N; swap
  · obtain ⟨w, r⟩ := plain; exact ⟨w, r, fun N a b => absurd ⟨b, N, a⟩ short⟩
  obtain ⟨short, N, rfl⟩ := short
  have zero : s.proves = some 0 := by simpa [short] using named
  obtain ⟨u, wa, k⟩ := (Option.any_eq_true ..).1 k
  obtain ⟨v, wb, k⟩ := (Option.any_eq_true ..).1 k
  obtain ⟨w, a, b⟩ := KL.Final.Proof.variantOfText read tie laid.1 (long := textAt s (some 1)) (s := u) (t := v) (by rw [e, text_eq passes, zero]; exact KL.Dsl.ok_of wa) (KL.Dsl.ok_of wb) (of_decide_eq_true k) N (e ▸ m)
  refine ⟨V.weightsOf w, floats (by rw [back, ← e]; exact a), ?_⟩; rintro _ ⟨⟩ -
  exact ⟨_, _, floats (back w ▸ b)⟩
end

theorem runs_congr {a b : KL.Dsl.Spec} (e : a.modelAlone = b.modelAlone) {W M} (h : RunsAs a W M) : RunsAs b W M := by
  rw [RunsAs, ← KL.Dsl.Spec.opened_congr e, ← show eval a = eval b from (congrArg eval e :)]; exact h

/-- The model that is read off weights. -/
abbrev held (pp : Sep) (w : pp.iop.Weights) := tensorReaders.model pp.spec.resolvedText (pp.translated.weights w)

theorem represents (pp : Sep) (laid : ∀ V, Is pp.description V → Laid pp.spec V) :
    (∀ w, IsMember pp.spec.resolvedText (held pp w) ∧ RunsAs pp.spec.resolvedText (pp.translated.weights w) (held pp w)) ∧
      (∀ M, IsMember pp.spec.resolvedText M → ∃ w, Serves pp.spec (pp.translated.weights w) M) ∧
      ∀ w M, RunsAs pp.spec.resolvedText (pp.translated.weights w) M → pp.Represents w M := by
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  have laid := laid V c.is
  let text := pp.spec.resolvedText
  suffices ∀ I, I = interp pp.description V pp.separators →
      (∀ w, IsMember text (tensorReaders.model text (I.weights w)) ∧ RunsAs text (I.weights w) (tensorReaders.model text (I.weights w))) ∧
      (∀ M, IsMember text M → ∃ w, Serves pp.spec (I.weights w) M) ∧
      ∀ w M, RunsAs text (I.weights w) M → ((KL.Final.writtenOf M).scheme ≠ .bf16 → KL.Final.writtenOf (tensorReaders.model text (I.weights w)) = KL.Final.writtenOf M) ∧ ∀ values, Statements.specRelation.AreConstraints pp.spec.served values →
        ∃ g, pp.spec.served.Equivalent M values (tensorReaders.model text (I.weights w)) ⟨tensorReaders.constraints text (I.safeguard g), []⟩ from this _ (c.tools _)
  rintro _ rfl
  refine ⟨fun w => let k := opened_at pp.passes c.is w; ⟨k.2.1, _, k.1, .refl _, fun _ => rfl⟩, fun M m => serves pp.passes c.is laid m, fun w M ⟨M', u, z, kept⟩ => ?_⟩
  have k := opened_at pp.passes c.is w; cases k.1.symm.trans u
  refine ⟨kept, fun ⟨blocks, X⟩ b => ?_⟩
  replace b := (served_constraints _).1 b
  obtain ⟨b, rfl⟩ := b
  obtain ⟨g, same⟩ := laid.2 _ b
  exact ⟨g, by rw [show pp.spec.served.resolvedText = _ from served_text _]; exact z.symm,
    funext fun r => propext ((valid_in pp.passes b).trans ((Key.valid_iff z k.2.2 b same ..).trans (served_iff pp.passes).symm))⟩

theorem some_weights (pp : Sep) (laid : ∀ V, Is pp.description V → Laid pp.spec V) (M) (m : Statements.specRelation.IsModel pp.spec.served M) : ∃ w, pp.Represents w M :=
  let ⟨_, a, b⟩ := represents pp laid; let ⟨w, z⟩ := a M ((served_model _).1 m); ⟨w, b w M z.1⟩

theorem carries {pp pp' : Sep} (laid : ∀ V, Is pp'.description V → Laid pp'.spec V) {M w} (h : Serves pp.spec (pp'.translated.weights w) M) (same : pp'.spec.part .model = pp.spec.part .model) :
    (pp'.spec.proves = pp.spec.proves → pp'.Represents w M) ∧ ∀ N, M = .bf16 N → pp.spec.proves ≠ some 1 → ∃ context softmax, pp'.Represents w (.bf16 (Bf16.variant N context softmax)) := by
  have all := (represents pp' laid).2.2 w
  have one (variant : pp'.spec.proves = pp.spec.proves) : pp'.Represents w M := all _ (runs_congr (by rw [text_eq pp'.passes, text_eq pp.passes, variant]; exact (model_at same _).symm) h.1)
  refine ⟨one, ?_⟩; rintro N rfl short
  by_cases long : pp'.spec.proves = some 1
  · obtain ⟨c, s, k⟩ := h.2 N rfl short
    exact ⟨c, s, all _ (runs_congr (by rw [text_eq pp'.passes, long]; exact (model_at same _).symm) k)⟩
  refine ⟨(N.ends : Bf16.Ends).context, (N.ends : Bf16.Ends).softmax, ?_⟩
  by_cases none : ∀ x ∈ pp.spec.families, x.variants = []
  · exact all _ (runs_congr (by rw [text_eq pp'.passes, text_eq pp.passes, no_variants none _ pp'.spec.proves]; exact (model_at same _).symm) h.1)
  have a := ((of_decide_eq_true (plainly pp.passes)).2.resolve_left none).1
  have b := ((of_decide_eq_true (plainly pp'.passes)).2.resolve_left ((part_text same).1 ▸ none)).1
  exact one ((show _ = some 0 by simpa [long] using b).trans (show _ = some 0 by simpa [short] using a).symm)

theorem extended (pp : ExtendedParameters flashProveTranslator flashProveExtendedProverCheck) (V) (is : Is pp.description V) : Laid pp.spec V :=
  laid_of_planned pp.passes is (Extra.Long.gives is pp.proverPasses).1

/-- The rows without systems. -/
theorem commitAllMembers :
    let K := flashProveChecker
    let T := flashProveTranslator
    let IsMember (pp : SeparatedParameters K T) :=
      Statements.specRelation.IsModel pp.spec.served
    let Carry (pp : SeparatedParameters K T) M
        (pp' : SeparatedParameters K T) w :=
      pp'.spec.part .model = pp.spec.part .model →
        (pp'.spec.proves = pp.spec.proves → pp'.Represents w M) ∧
        ∀ N, M = .bf16 N → pp.spec.proves ≠ some 1 → ∃ context softmax,
          pp'.Represents w (.bf16 (KL.Eval.Bf16.variant N context softmax))
    (∀ pp : BatchProverParameters K T, (pp.batchProvers .univ).Nonempty ∧
      ∀ M, IsMember pp.toSeparatedParameters M → ∃ w, pp.Represents w M) ∧
    (∀ (z : SharedParameters K T) i M,
      let pp j := (z.member j).toSeparatedParameters
      IsMember (pp i) M → ∃ weights : ∀ j, (pp j).iop.Weights,
        (z.provers {x | ∀ j, (x j).weights = weights j}).Nonempty ∧
        ∀ j, Carry (pp i) M (pp j) (weights j) ∧
          ∃ M', IsMember (pp j) M' ∧ (pp j).Represents (weights j) M') ∧
    (∀ (pp : ExtendedParameters T flashProveExtendedProverCheck) M,
      IsMember pp.toSeparatedParameters M → ∃ w, pp.Represents w M) := by
  intro K T IsMember Carry
  refine ⟨fun pp => ⟨?_, some_weights _ fun V is => laid_of_plans pp.passes is pp.proverPasses⟩, fun z i M => ?_, fun pp => some_weights _ (extended pp)⟩
  · obtain ⟨_, y, m, -⟩ := (Proved.flashProveIsComplete pp.unseparated).2.1
    exact ⟨_, _, ⟨y, m, rfl⟩, rfl⟩
  · intro pp m
    have laid j V is : Laid (pp j).spec V := laid_of_plans (z.member j).passes is (z.member j).proverPasses
    have all j := represents (pp j) (laid j)
    obtain ⟨w, e⟩ := (all i).2.1 M ((served_model _).1 m)
    obtain ⟨weights, rfl, J, specified⟩ := (Proved.sharedBatchProversAreCompleteAndHide.1 z).1 i w
    have g k : Nonempty (pp k).iop.Safeguard := by
      obtain ⟨_, y, m, -⟩ := (Proved.flashProveIsComplete (z.member k).unseparated).2.1
      obtain ⟨_, g, -⟩ := (Proved.secretsAreMembers (z.member k).unseparated _ ⟨y, m, rfl⟩).2.2.1
      exact ⟨g⟩
    have W j := ((Proved.sharedBatchProversAreCompleteAndHide.1 z).2.2.2 _ J specified).1 (fun k => (weights k, (g k).some)) (fun _ => rfl) i j
    exact ⟨weights, ⟨J, specified⟩, fun j => ⟨carries (laid j) (Eq.mp (congrArg (Serves _ · M) (W j)) e), _, (served_model _).2 ((all j).1 _).1, (all j).2.2 _ _ ((all j).1 _).2⟩⟩
end

theorem _root_.Proved.batchProversCommitAllMembers : delta% Statements.Goal.batchProversCommitAllMembers := by
  refine ⟨commitAllMembers.1, commitAllMembers.2.1, commitAllMembers.2.2, fun z uniform judges i M => ?_⟩
  intro pp c m
  obtain ⟨-, a, b⟩ := represents (pp i) (extended _)
  obtain ⟨w, k⟩ := a M ((served_model _).1 m)
  refine ⟨w, b w M k.1, fun g => ?_⟩
  obtain ⟨x, ⟨a, b, p⟩, d⟩ := ((Proved.systemProversExist z).2.1 judges (fun j => if h : j = i then some (h ▸ g) else none)
    (fun a u b v _ => by simp at u v; rw [u, v])).2.2.1 uniform (fun _ => 0) (fun j => if h : j = i then some (h ▸ w) else none) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun a u b v _ => by simp at u v; rw [u, v]
  have own := d i w (dif_pos rfl)
  refine ⟨x, Prod.ext own (b i g (dif_pos rfl)), a, p, fun j e => carries (extended _) ?_⟩
  have W := ((((Proved.systemProversExist z).2.2 _ _ p x rfl).1 j i).1 e).trans (congrArg _ own)
  exact Eq.mpr (congrArg (Serves _ · M) W) k

end Proofs.Further
