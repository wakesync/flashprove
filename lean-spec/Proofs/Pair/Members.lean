-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Goals.Headline
import Proofs.Pair.Keeps
import Proofs.Pair.Key
import Proofs.Pair.Parts

open scoped Proofs.Conditions

/-! Members, readers and served requests. -/

noncomputable section
open scoped Classical
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Front Proofs.Tie KL.Eval

section
variable [KL.Final.Intake] {s par files} (passes : checkVerifierDescription s par files)
include passes

theorem plainly : readsPlainly s := let k := spec_gives passes; (of_decide_eq_true k).1.2

theorem text_eq : s.resolvedText = textAt s s.proves := by
  obtain ⟨_, is⟩ := description_exists passes
  obtain ⟨_, -, t⟩ := tied passes is 0
  rw [← read_eq passes t, KL.Dsl.Inputs.read, ← contents_eq passes]; rfl

theorem plain : Key.Plain s.inner s.resolvedText := by
  obtain ⟨⟨a, b, c, d, -, e⟩, -⟩ := of_decide_eq_true (plainly passes)
  rw [text_eq passes]
  exact ⟨fun t m y u => by have := a t m y u; revert this; cases y.2 <;> simp, b, c, d, e⟩

theorem valid_in {M B X r} (members : List.Forall₂ (ConstraintSet.IsMember s.resolvedText) [B] s.resolvedText.blocks) :
    Statements.specRelation.IsValid s.served M ⟨B, X⟩ r ↔ AllValid s.resolvedText M [B] r.1 r.2 :=
  have i := members.imp fun _ _ => And.left
  (served_valid s i (reveal_apart passes)).trans (all_one passes i).symm

variable {V data A} (is : Is files V) (plans : checkProverDescription files data = some A)
include is plans

/-- Members are committed, in each length variant. -/
theorem committed : (∀ M, IsMember s.resolvedText M → ∃ w : V.iop.Weights, ∃ M' ∈ s.resolvedText.opened (weightsOf V w), (eval s.resolvedText M').Equivalent (eval s.resolvedText M)) ∧
    ∀ sets, List.Forall₂ (ConstraintSet.IsMember s.resolvedText) sets s.resolvedText.blocks →
      ∃ g : V.iop.Safeguard, List.Forall₂ (ConstraintSet.Alike s.resolvedText.vocab s.resolvedText.width) (s.resolvedText.blocksIn (safeguardOf V g)) sets := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  obtain ⟨ok, -⟩ := plans_give is plans
  rw [← e]
  have both : KL.Final.MembersAreCommitted (V.rooms.setup 0) x.read ∧ ∀ {sets}, List.Forall₂ (ConstraintSet.IsMember x.read) sets x.read.blocks →
      ∃ g : (V.rooms.setup 0).Safeguard, List.Forall₂ (ConstraintSet.Alike x.read.vocab x.read.width) (x.read.blocksIn g.alone) sets := by
    obtain ⟨-, ok⟩ | ok := ok
    · exact ⟨KL.Final.Proof.members _ read tie (KL.Final.Proof.formed ok), KL.Final.membersOfBlocksAreCommitted _ read tie ok⟩
    letI : Lifetime := ⟨2 ^ 22, le_rfl, by norm_num⟩
    obtain ⟨total, each⟩ := KL.Final.Rooms.Proof.sizes ok
    obtain ⟨_, -, -, -, -, g, -⟩ := KL.Final.Rooms.nothingIsEmpty _ _ ok (.inl (KL.Final.unfixed_ofRead read 0)) fun _ => []
    refine ⟨KL.Final.Proof.members _ read tie (KL.Final.Rooms.Proof.formedAt _ (each 0).2), KL.Final.Proof.blocksLaid _ read tie (g.at 0) fun Y m => ?_⟩
    have ok := (of_decide_eq_true (each 0).2).2; rw [show V.rooms.further 0 = _ from m] at ok
    exact ⟨_, _, (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).2⟩
  refine ⟨fun M m => ?_, fun sets m => ?_⟩
  · obtain ⟨w, M', a, -, b⟩ := both.1 M m
    refine ⟨V.weightsOf w, M', ?_, b⟩
    rw [← weights_eq V 0, show weightsIn V (V.weightsOf w) = w from Subtype.ext (V.arrayOf_weightsOf w)]; exact a
  · obtain ⟨g, k⟩ := both.2 m
    refine ⟨V.safeguardEquiv.symm g, ?_⟩
    rw [← safeguard_eq V 0, Equiv.apply_symm_apply]; exact k

theorem committedAsWritten (M) (m : IsMember s.resolvedText M) : ∃ w : V.iop.Weights, ∃ M' ∈ s.resolvedText.opened (weightsOf V w), (eval s.resolvedText M').Equivalent (eval s.resolvedText M) ∧
    ((KL.Final.writtenOf M).scheme ≠ .bf16 → KL.Final.writtenOf M' = KL.Final.writtenOf M) := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  obtain ⟨ok, -⟩ := plans_give is plans
  rw [← e] at m ⊢
  obtain ⟨w, M', a, b⟩ := Key.asWritten _ read tie (ok.elim (KL.Final.Proof.formed ·.2) fun ok => KL.Final.Rooms.Proof.formedAt (V.rooms.setup 0) ((KL.Final.Rooms.Proof.sizes ok).2 0).2) m
  refine ⟨V.weightsOf w, M', ?_, b⟩
  rw [← weights_eq V 0, show weightsIn V (V.weightsOf w) = w from Subtype.ext (V.arrayOf_weightsOf w)]; exact a

omit plans in
theorem opened_at (w : V.iop.Weights) : let M := tensorReaders.model s.resolvedText (weightsOf V w)
    M ∈ s.resolvedText.opened (weightsOf V w) ∧ IsMember s.resolvedText M ∧ (eval s.resolvedText M).vocab = s.resolvedText.vocab ∧ (eval s.resolvedText M).d_model ≤ s.resolvedText.width := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  obtain ⟨M, m, k⟩ := Key.opens _ read tie ((weightsIn V w).at 0)
  rw [weights_eq, e] at m; rw [e] at k
  simp only [tensorReaders, show _ = some M from m, Option.getD_some]
  exact ⟨rfl, k⟩

omit plans in
theorem sets_at (g : V.iop.Safeguard) : List.Forall₂ (ConstraintSet.IsMember s.resolvedText) (s.resolvedText.blocksIn (safeguardOf V g)) s.resolvedText.blocks := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  have := KL.Final.safeguardsHoldMembers _ read tie ((V.safeguardEquiv g).at 0)
  rwa [safeguard_eq, e] at this
end

/-- A length variant has a key that serves all that it takes. -/
theorem key_at (V : ParsedVerifierDescription) (i) : ∃ p : V.iop.BatchLayout, ∀ x y, (V.rooms.setup i).WellFormed (0 :: x) y → V.iop.WellFormed (0 :: x) y ∧ V.iop.Admitted p [⟨x, y, 0⟩] :=
  let ⟨p, k⟩ := Front.served V i; ⟨⟨i, p⟩, fun x y t => have t := (V.full_outputsAgree.wellFormed_room i _ _).2 t; ⟨(V.wellFormed_iff_some _ _).2 ⟨i, t⟩, k x y t⟩⟩

abbrev Checked [KL.Final.Intake] := Statements.PublicParameters flashProveChecker
theorem chosen_of [KL.Final.Intake] (pp : Checked) : ∃ V, Chosen pp.description V := chosen_some (c := Is pp.description) (description_exists pp.passes)

theorem served [KL.Final.Intake] (pp : Statements.ProverParameters flashProveChecker) : pp.parameters.lengths ≠ [] ∧ (flashProveChecker.coversKeys pp.spec pp.parameters pp.description →
    ∀ n ∈ pp.parameters.lengths, ∃ key, ∀ M blocks r, Statements.specRelation.Holds pp.spec.served M blocks r → r.text.length + blocks.set.addedTokens < n →
      (Statements.flashProveArgument flashProveTranslator pp.toPublicParameters).Serves key r) := by
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  refine ⟨let ⟨_, m, _⟩ := tied pp.passes c.is 0; List.ne_nil_of_mem (List.mem_map_of_mem m), fun covers n m => ?_⟩
  obtain ⟨key, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨i, -, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 covers key m')
  have t := tied_of c.is t
  have e := read_eq pp.passes t
  obtain ⟨_, _, _, read, tie⟩ := t
  obtain ⟨p, k⟩ := key_at V (.ofNat _ i)
  obtain ⟨models, sets⟩ := committed pp.passes c.is pp.proverPasses
  suffices ∀ I, I = bare pp.description V → ∃ p : I.iop.BatchLayout, ∀ M blocks r, Statements.specRelation.Holds pp.spec.served M blocks r → r.text.length + blocks.set.addedTokens < (key.field "length").number →
      let q := encode pp.spec.resolvedText r; I.iop.WellFormed (0 :: q.prompt) q.output ∧ I.iop.Admitted p [⟨q.prompt, q.output, 0⟩] from this _ c.bare
  rintro _ rfl
  refine ⟨p, fun M ⟨blocks, X⟩ r ⟨a, b, v⟩ short => k _ _ ((KL.Final.wellFormed_iff _ _ tie _ _).2 ?_)⟩
  replace b := (served_constraints _).1 b
  obtain ⟨b, rfl⟩ := b
  have := Key.serves _ read tie (e ▸ plain pp.passes) (M := M) (blocks := [blocks]) (r := r.1) (bits := r.2)
    (fun M m => let ⟨w, M', u, z⟩ := models M (e ▸ m); ⟨(weightsIn V w).at _, M', by rw [weights_eq, e]; exact u, by
      have k := opened_at pp.passes c.is w; cases k.1.symm.trans u; exact e ▸ k.2.1, e ▸ z⟩)
    (fun m => let ⟨g, z⟩ := sets _ (e ▸ m); ⟨(V.safeguardEquiv g).at _, by rw [safeguard_eq, e]; exact z⟩)
    (e ▸ (served_model _).1 a) (e ▸ b) (e ▸ (valid_in pp.passes b).1 v) (by simpa using short)
  rw [e] at this; exact this

theorem _root_.Proved.secretsAreMembers [KL.Final.Intake] : delta% Statements.Goal.secretsAreMembers := by
  rintro pp R s _ ⟨⟨H, join⟩, -, rfl⟩
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  let text := pp.spec.resolvedText
  let M W := tensorReaders.model text W
  suffices ∀ I, I = bare pp.description V →
      ((∀ w, R.IsModel s (M (I.weights w))) ∧ ∀ g, R.AreConstraints s ⟨tensorReaders.constraints text (I.safeguard g), []⟩) ∧
      (∀ N, R.IsModel s N → ∃ w, ((KL.Final.writtenOf N).scheme ≠ .bf16 → KL.Final.writtenOf (M (I.weights w)) = KL.Final.writtenOf N) ∧ ∀ blocks, R.AreConstraints s blocks → ∃ g, True ∧ s.Equivalent N blocks (M (I.weights w)) ⟨tensorReaders.constraints text (I.safeguard g), []⟩) ∧
      (∃ (_ : I.iop.Weights) (_ : I.iop.Safeguard), True) ∧ ∀ w g, True →
        let Serves (key : I.iop.BatchLayout) r := let q := encode text r; I.iop.WellFormed (0 :: q.prompt) q.output ∧ I.iop.Admitted key [⟨q.prompt, q.output, 0⟩]
        let IsValid := R.IsValid s (M (I.weights w)) ⟨tensorReaders.constraints text (I.safeguard g), []⟩
        (∃ key r, Serves key r ∧ IsValid r) ∧ ∀ r, IsValid r → r.1.score.sum_level = some 0 → ∃ (r' : Statements.Request) (reply : _), IsValid r' ∧ r'.1.score = r.1.score ∧ (∃ key bits, Serves key { r' with reply, bits }) ∧ ∀ bits, ¬IsValid { r' with reply, bits } from this _ c.bare
  rintro _ rfl
  obtain ⟨-, sets⟩ := committed pp.passes c.is pp.proverPasses
  refine ⟨⟨fun w => (served_model _).2 (opened_at pp.passes c.is w).2.1, fun g => (served_constraints _).2 ⟨one_set pp.passes _ ▸ sets_at pp.passes c.is g, rfl⟩⟩, fun N m => ?_, ?_, fun w g _ => ?_⟩
  · obtain ⟨w, M', u, z, kept⟩ := committedAsWritten pp.passes c.is pp.proverPasses N ((served_model _).1 m)
    have k := opened_at pp.passes c.is w; cases k.1.symm.trans u
    refine ⟨w, kept, fun ⟨blocks, X⟩ b => ?_⟩
    replace b := (served_constraints _).1 b
    obtain ⟨b, rfl⟩ := b
    obtain ⟨g, same⟩ := sets _ b
    exact ⟨g, trivial, by rw [show s.resolvedText = _ from served_text _]; exact z.symm, funext fun r => propext ((valid_in pp.passes b).trans ((Key.valid_iff z k.2.2 b same ..).trans (served_iff pp.passes).symm))⟩
  · obtain ⟨passes, unfixed, -⟩ := plans_give c.is pp.proverPasses
    obtain ⟨-, ⟨g⟩, k, -⟩ := Proved.witnessesExist V _ passes
    exact ⟨(k unfixed).some, g, trivial⟩
  obtain ⟨key, -, t⟩ := tied pp.passes c.is 0
  have e := read_eq pp.passes t
  obtain ⟨_, _, _, read, tie⟩ := t
  obtain ⟨p, k⟩ := key_at V 0
  obtain ⟨-, -, ⟨_, ⟨-, -, -, both⟩, -⟩, -⟩ := plans_give c.is pp.proverPasses
  obtain ⟨-, x, y, fit, -⟩ := both 0 w V.gives
  obtain ⟨c', words, rfl⟩ : ∃ c' words, x = c' :: words := by obtain _ | _ := x; exacts [absurd fit.2.2 (by simp [request, Statements.DecodedRequest.Fits]), ⟨_, _, rfl⟩]
  replace fit := (V.full_outputsAgree.wellFormed_room 0 _ _).1 fit
  have m : M (weightsOf V w) ∈ (inputs pp.spec pp.parameters pp.description key).read.opened ((weightsIn V w).at 0).tensors := by rw [weights_eq, e]; exact (opened_at pp.passes c.is w).1
  have one := Key.some_valid _ read tie (e ▸ plain pp.passes) _ ((V.safeguardEquiv g).at 0) fit m
  have two := @Key.some_false _ _ _ _ _ _ read _ tie (e ▸ plain pp.passes) _ ((V.safeguardEquiv g).at 0) _ _ _ fit _ m
  erw [safeguard_eq V 0 g, e] at one two
  exact ⟨let ⟨r, bits, a, b⟩ := one; ⟨p, ⟨r, bits⟩, k _ _ a, (served_iff pp.passes).2 b⟩, fun r v exact =>
    let ⟨r', b₀, reply, bits, u, b, a, z⟩ := two ((served_iff pp.passes).1 v) exact; ⟨⟨r', b₀⟩, reply, (served_iff pp.passes).2 u, b, ⟨p, bits, k _ _ a⟩, fun bits v => z bits ((served_iff pp.passes).1 v)⟩⟩

/-- The short variant and the long one. -/
theorem varies [KL.Final.Intake] {pp pp' : Checked} (same : pp.spec.part .model = pp'.spec.part .model) (a : pp.spec.proves = some 0) (b : pp'.spec.proves = some 1) (some' : ¬∀ x ∈ pp.spec.families, x.variants = [])
    (w) : let W := (translate pp.description).weights w; ∃ N context softmax, tensorReaders.model pp.spec.resolvedText W = .bf16 N ∧ tensorReaders.model pp'.spec.resolvedText W = .bf16 (Bf16.variant N context softmax) := by
  obtain ⟨V, c⟩ := chosen_of pp
  obtain ⟨V', c'⟩ := chosen_of pp'
  revert w; rw [c.bare]; intro w
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at pp.passes c.is 0
  obtain ⟨x', _, _, _, e', -, tie'⟩ := tie_at pp'.passes c'.is 0
  obtain ⟨-, -, k⟩ := (of_decide_eq_true (plainly pp.passes)).2.resolve_left some'
  obtain ⟨u, wa, k⟩ := (Option.any_eq_true ..).1 k
  obtain ⟨v, wb, k⟩ := (Option.any_eq_true ..).1 k
  have long : x'.read.walk = (textAt pp.spec (some 1)).walk := by
    rw [e', text_eq pp'.passes, b]; exact (congrArg KL.Dsl.Spec.walk (model_at same _) :).symm
  obtain ⟨N, p, q⟩ := Key.variants _ read tie ((weightsIn V w).at 0) tie' (a := u) (b := v) (by rw [e, text_eq pp.passes, a]; exact KL.Dsl.ok_of wa) (long.trans (KL.Dsl.ok_of wb)) (of_decide_eq_true k)
  rw [weights_eq, e] at p; rw [weights_eq, e'] at q
  exact ⟨N, _, _, congrArg (Option.getD · _) p, congrArg (Option.getD · _) q⟩

theorem _root_.Proved.readersReadParts [KL.Final.Intake] : delta% Statements.Goal.readersReadParts := by
  intro pp pp'
  have cases {g} (same : pp.spec.part g = pp'.spec.part g) : (∃ k, pp.spec.resolvedText = textAt pp.spec k ∧ pp'.spec.resolvedText = textAt pp'.spec k) ∨
      (¬∀ x ∈ pp.spec.families, x.variants = []) ∧ (pp.spec.proves = some 0 ∧ pp'.spec.proves = some 1 ∨ pp.spec.proves = some 1 ∧ pp'.spec.proves = some 0) := by
    by_cases none : ∀ x ∈ pp.spec.families, x.variants = []
    · exact .inl ⟨_, (text_eq pp.passes).trans (no_variants none ..), text_eq pp'.passes⟩
    have a := ((of_decide_eq_true (plainly pp.passes)).2.resolve_left none).1
    have b := ((of_decide_eq_true (plainly pp'.passes)).2.resolve_left ((part_text same).1 ▸ none)).1
    have e := text_eq pp.passes; have e' := text_eq pp'.passes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a b
    obtain a | a := a <;> obtain b | b := b
    exacts [.inl ⟨_, a ▸ e, b ▸ e'⟩, .inr ⟨none, .inl ⟨a, b⟩⟩, .inr ⟨none, .inr ⟨a, b⟩⟩, .inl ⟨_, a ▸ e, b ▸ e'⟩]
  refine ⟨fun same w w' e => ?_, fun same => ?_⟩
  · obtain ⟨k, a, b⟩ | ⟨some', ⟨a, b⟩ | ⟨a, b⟩⟩ := cases same
    · exact .inl (by simp only [tensorReaders, a, b, KL.Dsl.Spec.opened_congr (model_at same k)])
    · exact .inr ⟨by simp [a, b], .inl (varies same a b some' w)⟩
    · exact .inr ⟨by simp [a, b], .inr (e ▸ varies same.symm b a ((part_text same).1 ▸ some') w')⟩
  · have shelf (some' : ¬∀ x ∈ pp.spec.families, x.variants = []) : (textAt pp.spec (some 0)).blocksIn = (textAt pp.spec (some 1)).blocksIn := by
      obtain ⟨-, k, -⟩ := (of_decide_eq_true (plainly pp.passes)).2.resolve_left some'
      have v : (textAt pp.spec (some 0)).vocab = (textAt pp.spec (some 1)).vocab := congrArg (·.vocab) k
      funext G; unfold KL.Dsl.Spec.blocksIn; rw [show KL.Dsl.Spec.shelf _ = _ from k, v]; rfl
    suffices pp.spec.resolvedText.blocksIn = pp'.spec.resolvedText.blocksIn from funext fun G => congrArg (List.headD · _) (congrFun this G)
    obtain ⟨k, a, b⟩ | ⟨some', ⟨a, b⟩ | ⟨a, b⟩⟩ := cases same
    · rw [a, b, whole_at same]
    · rw [text_eq pp.passes, text_eq pp'.passes, a, b, ← whole_at same, shelf some']
    · rw [text_eq pp.passes, text_eq pp'.passes, a, b, ← whole_at same, shelf some']

end Proofs.Pair
