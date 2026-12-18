-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalTop.lean: models, eval, members and valid requests. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.EvalBoundsTransformer
import KL.EvalBoundsHybrid
import KL.EvalBoundsGeneral
import KL.EvalBoundsBf16
import KL.EvalConstraints
import KL.DslMember
import KL.EvalRequire

namespace KL.Eval
open Dsl (Spec Model Constraints)

/-! **Overview of the semantics.** Informally, a spec has _model blocks_ and a _constraint block_, written in a language in which values may be left private. A model and a _constraint set_ decide all these values and hold the weights. They are _members_ if the spec admits their written forms and their numbers are in bounds. The evaluation maps a model to its _run_: logits, activations and saturation bits on all texts. Of the model, constraints read the run alone. A _decoding rule_ bounds the sum of the clipped gaps, the number of gaps over the clip and the last gap, between the reply's tokens and those that logits and the seed's noise pick; a level may be `any`. Here gap $0$ means the sampled token and $2^{10}$ is one nat; this notion is from DiFR (Karvonen et al., arXiv:2511.20621). Bits come from the _safeguards_; a constraint set names the ones to show. Validity of a request doesn't include membership. Both notions are applied to parsed and resolved specs (`resolve`). Parsing gives each constructor all its fields, by name and in a fixed order, with defaults filled in. It writes a flag as the word `true` or `false`, and an integer in a field for decimals as a decimal. -/

/-! **Language models.** A _language model_, or _model_, is a network (`Network`) in one of four quantization schemes: `Transformer.scheme`, `Hybrid.scheme`, `General.scheme` and `Bf16.scheme`. -/
inductive LanguageModel
  | transformer (N : Network Transformer.scheme)
  | hybrid (N : Network Hybrid.scheme)
  | general (N : Network General.scheme)
  | bf16 (N : Network Bf16.scheme)

/-! **Evaluation.** The _evaluation_ of a model (`LanguageModel`) under a spec (`Dsl.Spec`) is its run (`Network.run`) at the greatest depth of the spec (`Dsl.Spec.depth`). -/
noncomputable def eval (spec : Spec) : LanguageModel → Run
  | .transformer N | .hybrid N | .general N | .bf16 N => N.run spec.depth

/-! **Members of a spec.** A model (`LanguageModel`) is a _member_ of a spec (`Dsl.Spec`) if the following holds for some model block of the spec.

- The model is an instance of the block (`Network.Instantiates`).
- Its written form (`Network.written`) meets the requirements of block and spec (`Require.Meets`).
- It is in bounds, by the rules of its scheme (`Transformer.InBounds`, `Hybrid.InBounds`, `General.InBounds`, `Bf16.InBounds`). Those of bf16 take two numbers from the block (`Dsl.Model.field`): the bound of `d_model` (`Dsl.Value.most`), and the largest bound of `experts` among the constructors `MoE` in its layers whose `latent` isn't `none`, or $0$ if there is none. -/
def Network.IsMemberWith {S : Scheme} (N : Network S) (spec : Spec)
    (InBounds : Model → Prop) : Prop :=
  ∃ model ∈ spec.families, N.Instantiates model ∧
    Require.Meets N.written spec model ∧ InBounds model
def IsMember (spec : Spec) : LanguageModel → Prop
  | .transformer N => N.IsMemberWith spec fun _ => Transformer.InBounds N
  | .hybrid N => N.IsMemberWith spec fun _ => Hybrid.InBounds N
  | .general N => N.IsMemberWith spec fun _ => General.InBounds N
  | .bf16 N => N.IsMemberWith spec fun model =>
    Bf16.InBounds N model.width.most
      (model.most "MoE" fun x => if (x.field "latent").isWord "none"
        then .int 0 else x.field "experts")

/-! **Members of a constraint block.** Take a spec. A constraint set (`ConstraintSet`) is a _member_ of a constraint block (`Dsl.Constraints`) if it is an instance of it (`ConstraintSet.Instantiates`) and is in bounds (`ConstraintSet.InBounds`). The bounds are taken at the spec's number of tokens (`Dsl.Spec.vocab`), its greatest depth (`Dsl.Spec.depth`), and the largest bound of `d_model` in its model blocks (`Dsl.Value.most`), or $0$ if there is none. -/
def ConstraintSet.IsMember (spec : Spec) (B : ConstraintSet)
    (block : Constraints) : Prop :=
  B.Instantiates block ∧ B.InBounds spec.vocab spec.depth
    ((spec.families.map (·.width.most)).foldl max 0)

/-! **Valid requests.** Take a spec, a model and a constraint set (`ConstraintSet`). A request (`Request`) with a list of named bits is _valid_ if the following holds for the evaluation of the model (`eval`).

- The request is well formed (`Request.WellFormed`) for the set's start token and added tokens (`ConstraintSet.addedTokens`).
- It is correctly scored (`ConstraintSet.CorrectlyScored`).
- The bits are the revealed bits (`ConstraintSet.revealed`).
- If the set has no decoding rule, both levels of the score are `any`, and end bit and temperature are $0$. -/
def IsValid (spec : Spec) (M : LanguageModel) (B : ConstraintSet)
    (r : Request) (bits : List (String × Bool)) : Prop :=
  let R := eval spec M
  r.WellFormed R B.start_token B.addedTokens ∧ B.CorrectlyScored R r ∧
    bits = B.revealed R r ∧
    ((∀ name D, (name, .scored D) ∉ B.items) →
      r.score = { sum_level := none, outlier_level := none
                  end_bit := false } ∧ r.temperature = 0)

/-! **Lists of sets, for proofs.** -/
def AllValid (spec : Spec) (M : LanguageModel) (sets : List ConstraintSet) (r : Request) (bits : List (String × Bool)) : Prop := let R := eval spec M
  r.WellFormed R spec.start (sets.map (·.addedTokens)).sum ∧ (∀ B ∈ sets, B.CorrectlyScored R r) ∧ bits = sets.flatMap (·.revealed R r) ∧ (spec.ofKind ["Scored"] = [] → r.score = ⟨none, none, false⟩ ∧ r.temperature = 0)
theorem scored_written {σ v} {c : Constraint} (h : Admits σ v c.written) (plain : ∃ n f, v = .node n f) : v.isNode "Scored" ↔ ∃ D, c = .scored D := by
  obtain ⟨_, _, rfl⟩ := plain; rw [Admits] at h; obtain ⟨_, e, -⟩ := h; cases c <;> cases e <;> simp [Dsl.Value.isNode]
/-- Items are constructors, as the reader makes them. -/
theorem allValid_one {spec : Spec} {M B text r bits} (one : spec.blocks = [text]) (h : B.Instantiates text) (plain : ∀ y ∈ text.items, ∃ n f, y.2 = .node n f) : AllValid spec M [B] r bits ↔ IsValid spec M B r bits := by
  have start : spec.start = B.start_token := by rw [Spec.start, one, List.head?_cons, Option.bind_some, h.2.2.2.2]; cases B.start_token <;> simp
  have none : spec.ofKind ["Scored"] = [] ↔ ∀ name D, (name, .scored D) ∉ B.items := by
    replace h := h.1; simp only [Spec.ofKind, one, List.flatMap_singleton, List.filter_eq_nil_iff, List.any_cons, List.any_nil, Bool.or_false]; generalize text.items = l, B.items = m at h plain
    induction l generalizing m with
    | nil => rw [FieldsAdmit, List.map_eq_nil_iff] at h; simp [h]
    | cons y l ih =>
      rw [FieldsAdmit] at h; obtain ⟨_, _, e, u, v⟩ := h; obtain ⟨⟨_, c⟩, m, rfl, ⟨⟩, rfl⟩ := List.map_eq_cons_iff.1 e
      refine List.forall_mem_cons.trans ((and_congr (scored_written u (plain y (.head _))).not (ih m v fun _ => (plain _ <| .tail _ ·))).trans ?_); simp [forall_and, eq_comm]; exact fun _ => ⟨fun k _ _ _ => k _, fun k _ => k _ _ rfl⟩
  simp [AllValid, IsValid, start, none]

/-! **Other names.** -/
abbrev Member := LanguageModel
abbrev Network.IsIn := @Network.IsMemberWith

end KL.Eval
