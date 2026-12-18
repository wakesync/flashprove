-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Tie.Base
import Proofs.Tie.Decoded
import Proofs.Tie.Scores
import Proofs.Tie.Served

/-! The claims on tensors and the relation of specs agree on requests in wire form. -/

noncomputable section
open scoped Classical
namespace Proofs.Tie
open Statements Proofs.Front KL.Eval

section
variable {text : KL.Dsl.Spec} {r : Statements.Request} (some : (encode text r).output ≠ [])
include some

theorem words_eq : let y := encode text r; y.score :: y.prompt = (toWire text r.1 r.2).1.1 := by
  replace some : (toWire text r.1 r.2).1.2 ≠ [] := some
  change (toWire text r.1 r.2).1.1.headD 0 :: (toWire text r.1 r.2).1.1.tail = _
  unfold toWire at *; split at some <;> (try split at some) <;> (try exact absurd rfl some)
  rename_i lt; rw [if_pos lt]; rfl

theorem decoded_encode : (encode text r).decoded = r.1 ∧ r.1.score.number = .some (encode text r).score := by
  obtain ⟨a, b, -⟩ := ofWire_toWire (spec := text) (r := r.1) (bits := r.2) some
  rw [decoded_eq, words_eq some]; exact ⟨a, b⟩

theorem small_words (hot : r.1.temperature < 2 ^ 32) (few : ∀ u ∈ r.1.prompt, u < 2 ^ 32) : ∀ u ∈ (encode text r).prompt, u < 2 ^ 32 := by
  replace some : (toWire text r.1 r.2).1.2 ≠ [] := some
  change ∀ u ∈ (toWire text r.1 r.2).1.1.tail, _
  unfold toWire at *; split at some <;> (try split at some) <;> (try exact absurd rfl some)
  rename_i lt; rw [if_pos lt]
  intro u m
  obtain m | m := List.mem_append.1 m
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by positivity)
  · obtain rfl | m := List.mem_cons.1 m; exacts [hot, few u m]

theorem encode_inj {r'} (e : encode text r' = encode text r) : r' = r := by
  have some' : (encode text r').output ≠ [] := e ▸ some
  have k := toWire_inj (spec := text) (r := r'.1) (bits := r'.2) (r' := r.1) (bits' := r.2) some' (Prod.ext (Prod.ext ((words_eq some').symm.trans (by rw [e]; exact words_eq some)) (congrArg (·.output) e)) (congrArg (·.bits) e))
  obtain ⟨_, _⟩ := r; obtain ⟨_, _⟩ := r'; obtain ⟨a, b⟩ := k; cases a; cases b; rfl
end

section
variable {E X ex tokens} {text : KL.Dsl.Spec} (h : sits E X ex tokens text)
include h
theorem instances (g) : List.Forall₂ (·.Instantiates ·) (text.blocksIn g) text.blocks :=
  List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun t o => instantiates ((of_decide_eq_true h).2.2.1 t o))
theorem nodes : ∀ t ∈ text.blocks, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f := fun t u y k => by
  have v := (of_decide_eq_true ((of_decide_eq_true ((of_decide_eq_true h).2.2.1 t u)).1 y k)).1
  generalize Constraint.written _ = c at v
  cases c <;> first | exact ⟨_, _, of_decide_eq_true v⟩ | cases v
end

section
variable [KL.Final.Intake] {s par files} (passes : checkVerifierDescription s par files)
include passes

theorem seat : (∃ E X ex tokens, sits E X ex tokens s.resolvedText) ∧ s.resolvedText.decoding.known ∧ s.resolvedText.decoding.hottest ≤ 320 := by
  obtain ⟨x, _, _, _, tie, -, e⟩ := tie_of passes
  obtain ⟨_, _, _, k⟩ := tie.sits
  rw [← e, tie.seated.1.1]; exact ⟨⟨_, _, _, _, k⟩, tie.scores.1.1.1, tie.scores.1.2⟩

theorem reveal_apart : (s.resolvedText.blocks.flatMap (·.reveal)).Nodup := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  have each t o := (of_decide_eq_true ((of_decide_eq_true h).2.2.1 t o)).2.2.1.1
  have one : s.resolvedText.blocks.length ≤ 1 := by
    have k := spec_gives passes
    have : s.blocks.length ≤ 1 := by
      obtain ⟨-, k⟩ | ⟨-, k⟩ := KL.Door.or_iff.1 (of_decide_eq_true k).1.1; · exact k
      obtain ⟨y, a, -⟩ := (Option.any_eq_true ..).1 k
      simp only [Statements.attachFiles, Option.bind_eq_bind, Option.bind_eq_some_iff] at a
      obtain ⟨_, a, -⟩ := a
      simp only [guard, Option.pure_def, Option.failure_eq_none, Option.ite_none_right_eq_some] at a
      exact a.1.2.1.1.1
    simpa [Statements.Spec.resolvedText, resolve, KL.Dsl.Spec.filled, KL.Dsl.Spec.inner] using this
  generalize s.resolvedText.blocks = l at each one
  obtain _ | ⟨t, _ | _⟩ := l; exacts [.nil, by simpa using each t (.head _), by simp at one]

theorem one_set (G) : s.resolvedText.blocksIn G = [tensorReaders.constraints s.resolvedText G] := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  obtain ⟨_, -, -, k⟩ := one_block h; obtain ⟨B, b, -⟩ := k G
  exact b.trans (congrArg ([·]) (congrArg (List.headD · _) b).symm)

theorem all_one {M B r bits} (i : List.Forall₂ (·.Instantiates ·) [B] s.resolvedText.blocks) : AllValid s.resolvedText M [B] r bits ↔ IsValid s.resolvedText M B r bits := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  obtain ⟨_, e, plain, -⟩ := one_block h
  exact allValid_one e (List.forall₂_cons.1 (e ▸ i)).1 plain

theorem served_iff {M G r} : Statements.specRelation.IsValid s.served M ⟨tensorReaders.constraints s.resolvedText G, []⟩ r ↔ AllValid s.resolvedText M (s.resolvedText.blocksIn G) r.1 r.2 := by
  obtain ⟨⟨_, _, _, _, h⟩, _⟩ := seat passes
  have i := instances h G
  rw [one_set passes] at i ⊢
  exact (served_valid s i (reveal_apart passes)).trans (all_one passes i).symm

theorem vocab_le : s.resolvedText.vocab ≤ 2 ^ 20 := by
  obtain ⟨V, is⟩ := description_exists passes
  obtain ⟨x, _, _, _, e, -, tie⟩ := tie_at passes is 0
  rw [← e, ← (sizes _ tie).1]; exact (KL.Final.Proof.facts (V.rooms.setup 0)).2.2.2.2.1.2.1
theorem vocab_small : s.resolvedText.vocab ≤ 2 ^ 32 := (vocab_le passes).trans (by norm_num)

theorem run_vocab {V} (is : Is files V) (w) : (eval s.resolvedText (tensorReaders.model s.resolvedText (weightsOf V w))).vocab = s.resolvedText.vocab := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  obtain ⟨_, _, _, _, reads, -⟩ := KL.Final.Proof.gives _ read tie ((weightsIn V w).at 0)
  obtain ⟨M, a, ⟨-, -, ends⟩, -⟩ := KL.Final.Proof.opensMember _ read tie reads
  rw [weights_eq, e] at a; rw [e] at ends
  have z : tensorReaders.model s.resolvedText (weightsOf V w) = M := congrArg (Option.getD · _) a
  exact z ▸ ends.1

/-- What the claims call valid is valid in the text. -/
theorem valid_decoded {W G y} (k : (s.record tensorReaders).IsValid W G y) : let text := s.resolvedText; let M := tensorReaders.model text W
    AllValid text M (text.blocksIn G) y.decoded ((text.blocksIn G).flatMap (·.revealed (eval text M) y.decoded)) := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  obtain ⟨⟨a, -, c⟩, -⟩ := k
  refine ⟨(blocks_zero (spec := s.resolvedText) (g := G)).1 ▸ c.2.1, fun B u n D v => have rule := (rule_iff h).2 ⟨B, u, n, v⟩; ⟨a.2.1 D rule, c.2.2.1 D rule⟩, rfl, fun e => ?_⟩
  obtain ⟨p, q⟩ := a.2.2 ((no_rule h).2 e)
  exact ⟨by simp only [ProofRequest.decoded, p]; rfl, q⟩

theorem valid_encode {W G r} (k : (s.record tensorReaders).IsValid W G (encode s.resolvedText r)) :
    AllValid s.resolvedText (tensorReaders.model s.resolvedText W) (s.resolvedText.blocksIn G) r.1 r.2 := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  have some : (encode s.resolvedText r).output ≠ [] := k.1.2.1.2.2.2.1
  have v := valid_decoded passes k
  have b := k.2.trans (bits_eq ..)
  rw [(decoded_encode some).1] at v b
  rw [revealed_of_wire (instances h G) (nodes h) some b]; exact v

/-- A valid request on the wire is the wire form of a request. -/
theorem encodes {W G y} (k : (s.record tensorReaders).IsValid W G y) : ∃ x, encode s.resolvedText x = y := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := seat passes
  have v := valid_decoded passes k
  have n : y.decoded.score.number = .some y.score := Score.number_wire k.1.1.1
  obtain ⟨a, b⟩ := toWire_valid (instances h G) (nodes h) v (n ▸ rfl)
  obtain ⟨⟨-, ⟨small, -, long, some, -⟩, -⟩, bits⟩ := k
  generalize (s.resolvedText.blocksIn G).flatMap (·.revealed (eval s.resolvedText (tensorReaders.model s.resolvedText W)) y.decoded) = l at a b
  refine ⟨⟨y.decoded, l⟩, ?_⟩
  replace b := b.trans (bits.trans (bits_eq ..)).symm
  have some' := a.trans_ne some
  obtain ⟨p, o, c, z⟩ := y
  have words : (toWire s.resolvedText (ProofRequest.decoded ⟨p, o, c, z⟩) l).1.1 = c :: p := by
    revert some'; unfold toWire; rw [n]; intro some'; split at some' <;> (try split at some') <;> (try exact absurd rfl some')
    rename_i e _ lt; cases e; rw [if_pos lt]
    obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, p⟩⟩⟩⟩⟩⟩⟩⟩⟩ := p <;> try exact absurd rfl long
    change ∀ u : ℕ, u ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: p → u < 4294967296 at small
    simp only [List.mem_cons, forall_eq_or_imp] at small
    simp only [ProofRequest.decoded, request, List.range_succ, List.range_zero, digits_eq]
    simp; omega
  exact congr (congr (congr (congrArg ProofRequest.mk (congrArg List.tail words)) a) (congrArg (List.headD · 0) words)) b

theorem valid_at {W G r} (vocab : (eval s.resolvedText (tensorReaders.model s.resolvedText W)).vocab = s.resolvedText.vocab)
    (v : AllValid s.resolvedText (tensorReaders.model s.resolvedText W) (s.resolvedText.blocksIn G) r.1 r.2) : (s.record tensorReaders).IsValid W G (encode s.resolvedText r) := by
  obtain ⟨⟨_, _, _, _, h⟩, known, hot⟩ := seat passes
  obtain ⟨c, n, -, cool⟩ := listed_of_valid h known v
  obtain ⟨a, b⟩ := toWire_valid (instances h G) (nodes h) v (Option.isSome_of_mem n)
  obtain ⟨fit, scored, -, bare⟩ := v
  have some : (encode s.resolvedText r).output ≠ [] := a.trans_ne fit.2.1
  obtain ⟨d, e⟩ := decoded_encode some
  have few := (Score.number_some e).1
  have twenty no : (encode s.resolvedText r).score = 20 ∧ r.1.temperature = 0 :=
    have k := bare ((no_rule h).1 no); ⟨Option.some.inj (e.symm.trans ((congrArg Score.number k.1).trans (by decide))), k.2⟩
  have rule D (k : IsRule s.resolvedText D) := let ⟨B, u, n, v⟩ := (rule_iff h (g := G)).1 k; scored B u n D v
  have big := vocab_small passes
  have len := congrArg (·.text.length) d
  refine ⟨⟨⟨few, ?_, ?_⟩, ⟨small_words some (by omega) fun u m => ((fit.2.2.1 u (List.mem_append_left _ m)).trans_eq vocab).trans_le big, ?_⟩, few, ?_, ?_, fun no => (twenty no).1⟩, b.trans ?_⟩ <;> try rw [d]
  · exact fun D k => (rule D k).1
  · exact twenty
  · exact ⟨by omega, fit.1, fit.2.1, vocab ▸ fit.2.2.1, fit.2.2.2.1, len.ge⟩
  · exact (blocks_zero (spec := s.resolvedText) (g := G)).1 ▸ fit
  · exact fun D k => (rule D k).2
  · exact ((bits_eq ..).trans (by rw [d])).symm

theorem weights_of (w) : ∃ V w', Is files V ∧ (Statements.translate files).weights w = weightsOf V w' := by
  obtain ⟨V, e⟩ := chosen_some (c := Is files) (description_exists passes)
  revert w; unfold Statements.translate; erw [e]
  exact fun w => ⟨V, w, chosen_spec e, rfl⟩
end

variable [KL.Final.Intake] (pp : Statements.PublicParameters flashProveChecker)

omit pp in
theorem record_model {s : Statements.Spec} {W} : (s.record tensorReaders).IsModel W ↔ (s.onTensors tensorReaders).IsModel W := (served_model _).symm
omit pp in
theorem record_constraints {s par files G} (passes : checkVerifierDescription s par files) (k : (s.record tensorReaders).AreConstraints G) : (s.onTensors tensorReaders).AreConstraints G := by
  simp only [Statements.Spec.record, not_judging passes, Option.map_none] at k
  exact (served_constraints _).2 ⟨one_set passes G ▸ k, rfl⟩
omit pp in
theorem record_valid {s par files W G r} (passes : checkVerifierDescription s par files) (vocab : (eval s.resolvedText (tensorReaders.model s.resolvedText W)).vocab = s.resolvedText.vocab) :
    (s.record tensorReaders).IsValid W G r ↔ (s.onTensors tensorReaders).IsValid W G r :=
  ⟨fun k => let ⟨x, e⟩ := encodes passes k; ⟨x, e, (served_iff passes).2 (valid_encode passes (e ▸ k))⟩, fun ⟨_, e, v⟩ => e ▸ valid_at passes vocab ((served_iff passes).1 v)⟩
omit pp in
theorem permits_cool {s par files r} (passes : checkVerifierDescription s par files) (k : (s.record tensorReaders).Permits r) : r.decoded.temperature ≤ 320 := by
  obtain ⟨⟨_, _, _, _, h⟩, -, hot⟩ := seat passes
  have := (permits_iff h (eval s.resolvedText (tensorReaders.model s.resolvedText 0)) (r := KL.Ends.request (r.score :: r.prompt) r.output)).1 (by rw [← decoded_eq]; exact k)
  exact this.2.trans hot
omit pp in
theorem reply_kept {s par files M G x} (passes : checkVerifierDescription s par files) (v : Statements.specRelation.IsValid s.served M ⟨tensorReaders.constraints s.resolvedText G, []⟩ x) : (encode s.resolvedText x).output ≠ [] := by
  obtain ⟨⟨_, _, _, _, h⟩, known, -⟩ := seat passes
  replace v := (served_iff passes).1 v
  obtain ⟨c, n, -⟩ := listed_of_valid h known v
  exact (toWire_valid (instances h G) (nodes h) v (Option.isSome_of_mem n)).1.trans_ne v.1.2.1

theorem model_of {W} (k : (pp.spec.onTensors tensorReaders).IsModel W) : Statements.specRelation.IsModel pp.spec.served (tensorReaders.model pp.spec.resolvedText W) := k
theorem constraints_of {G} (k : (pp.spec.onTensors tensorReaders).AreConstraints G) : Statements.specRelation.AreConstraints pp.spec.served ⟨tensorReaders.constraints pp.spec.resolvedText G, []⟩ := k
theorem holds_of (W G r) (k : (pp.spec.onTensors tensorReaders).Holds W G (encode pp.spec.resolvedText r)) :
    Statements.specRelation.Holds pp.spec.served (tensorReaders.model pp.spec.resolvedText W) ⟨tensorReaders.constraints pp.spec.resolvedText G, []⟩ r :=
  let ⟨a, b, _, e, v⟩ := k; ⟨a, b, encode_inj (reply_kept pp.passes v) e.symm ▸ v⟩
instance : Nonempty Statements.Request := ⟨⟨[], [], 0, 0, none, none, false⟩, []⟩
def unwire (y : ProofRequest) : Statements.Request := Classical.epsilon (encode pp.spec.resolvedText · = y)
theorem valid_of (w g r) : let I := flashProveTranslator.translate pp.description; let text := pp.spec.resolvedText
    Statements.specRelation.IsValid pp.spec.served (tensorReaders.model text (I.weights w)) ⟨tensorReaders.constraints text (I.safeguard g), []⟩ r →
    (pp.spec.onTensors tensorReaders).IsValid (I.weights w) (I.safeguard g) (encode text r) ∧ unwire pp (encode text r) = r := fun v =>
  ⟨⟨r, rfl, v⟩, encode_inj (reply_kept pp.passes v) (Classical.epsilon_spec (p := (encode _ · = encode _ r)) ⟨r, rfl⟩)⟩

end Proofs.Tie
