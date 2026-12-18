-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Scales
import Sets.Bf1616K128K.Scales
import Sets.Bf16Alone.Scales
import Sets.Bf16Classifier.Scales
import Sets.Fastest.Scales
import Sets.Hidden.Scales
import Sets.Hidden128K.Scales
import Sets.Hidden8K.Scales
import Sets.HiddenBf16.Scales
import Proofs.Family.Expand
import Proofs.Family.Published
import Proofs.Family.PublishedTwins
import Proofs.Pair.Requests
import Proofs.Stated.PublishedRequests

/-! The rule, the batch sizes and the requests of published protocols. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Pair Proofs.Core Proofs.Front KL.Final

/-- How many requests of full length the batches of each key take. -/
def sizes (s : Spec) (par : ProtocolParameters) : List ℕ := (par.value.field "keys").items.map fun key =>
  (key.field "slots").number / if s.toSpec.inner.guards.prompted.isSome then 2 else 1
def Follows {claim} (P : ExplicitProtocol claim) (sizes : List ℕ) : Prop := let s := claim.spec
  ∃ D shapes, IsStandard D ∧ P.FormsBatches shapes ∧ (∀ D' : KL.Eval.Scored, D' = D ↔ ∃ B ∈ s.blocks, ∃ label, (label, D'.written) ∈ B.items) ∧
      (∀ p (r : ProofRequest), P.iop.Allows p (r.score :: r.prompt) ↔
        ∃ x : KL.Eval.Request, x.score.number = some r.score ∧
          x.temperature = r.prompt.getD 8 0 ∧ D.Permits x) ∧
      (∀ w g, let (M, B) := (P.model w, P.constraints g)
        let R := KL.Eval.eval s M
        (∀ y, P.IsValid (w, g) (encode s y) ↔ classRelation.IsValid s M B y) ∧
        ∀ r, P.IsValid (w, g) r ↔ r.MeetsScore s M ∧ ∃ x, r.Carries x ∧
          x.WellFormed R s.start B.addedTokens ∧
          r.bits = (encode s { x with bits := B.revealed R x }).bits) ∧
    (let declared := claim.lengths.zip sizes
    let Has i n k := k * (shapes.shape i).track ≤ (shapes.shape i).usableSlots ∧ ∀ g, n - (P.constraints g).addedTokens ∈ [shapes.longest i, shapes.longest i + 1]
    (∀ i < shapes.variants, ∃ n k, (n, k) ∈ declared ∧ Has i n k) ∧ ∀ n k, (n, k) ∈ declared → ∃ i < shapes.variants, Has i n k) ∧
    ∀ i < shapes.variants, ∀ secrets (score : KL.Eval.Score), score.sum_level ∈ D.sum_levels → score.outlier_level ∈ D.outlier_levels →
      let Fits (r : ProofRequest) := r.WellFormed s (shapes.longest i) ∧ ∃ x, r.Carries x ∧ x.score = score ∧ D.Permits x
      (∃ r, Fits r ∧ P.IsValid secrets r) ∧ (score.sum_level = some 0 → ∃ r, Fits r ∧ ∀ bits, ¬ P.IsValid secrets { r with bits })

theorem numbered {D} (k : IsStandard D) {x : KL.Eval.Score} (a : x.sum_level ∈ D.sum_levels) (b : x.outlier_level ∈ D.outlier_levels) : ∃ c ∈ x.number, x.sum_level = some 0 → 7 ∣ c := by
  obtain ⟨u, v, e⟩ := x
  exact (by decide +kernel : ∀ u ∈ none :: [0, 4, 8, 16, 32, 64].map some, ∀ v ∈ [none, some 0, some 1], ∀ e, ∃ c ∈ KL.Eval.Score.number ⟨u, v, e⟩, u = some 0 → 7 ∣ c) u (k.2.1 a) v (k.2.2 b) e

section
variable {s : SpecOnTensors} {D} (rule : s.IsRule D) (one : ∀ D', s.IsRule D' → D' = D) {r : ProofRequest}
include rule one
theorem permits : s.Permits r ↔ ∃ x : KL.Eval.Request, x.score.number = .some r.score ∧ x.temperature = r.prompt.getD 8 0 ∧ D.Permits x :=
  ⟨fun ⟨_, e, p, _⟩ => ⟨_, e, rfl, p D rule⟩, fun ⟨x, e, t, p⟩ => ⟨x.score, e, fun D' m => one D' m ▸ ⟨p.1, p.2.1, t ▸ p.2.2⟩, fun z => (z ⟨D, rule⟩).elim⟩⟩
theorem scoreAndBits {W G} (added : (s.set G).addedTokens = (s.set 0).addedTokens) : s.MeetsScore W r ∧ r.bits = s.bits W G r ↔ r.MeetsScore s.text (s.model W) ∧ ∃ x, r.Carries x ∧
    x.WellFormed (s.run W) s.text.start (s.set G).addedTokens ∧ r.bits = (encode s.text { x with bits := (s.set G).revealed (s.run W) x }).bits := by
  rw [added]
  have bits := Tie.bits_at (s := s.spec) (read := s.read) (W := W) (G := G) (r := r)
  refine ⟨fun ⟨m, b⟩ => ⟨meets m, ?_⟩, fun ⟨⟨x, c, _, all⟩, y, c', well, b⟩ => ?_⟩
  · obtain ⟨-, x, c, well, -⟩ := m
    obtain ⟨-, rfl⟩ := Tie.carries_iff.1 c
    exact ⟨_, c, well, b.trans (bits c)⟩
  obtain ⟨f, rfl⟩ := Tie.carries_iff.1 c; obtain ⟨-, rfl⟩ := Tie.carries_iff.1 c'
  have all D' : s.IsRule D' → _ := fun ⟨B, m, n, i⟩ => all B m n D' i
  exact ⟨⟨(permits rule one).2 ⟨_, KL.Eval.Score.number_wire f.2.1, rfl, (all D rule).1⟩, _, c, well, fun D' m => (all D' m).2, fun z => (z ⟨D, rule⟩).elim⟩, b.trans (bits c).symm⟩
end

variable [Intake]
theorem has {s par files V i key} (passes : checkVerifierDescription s par files) (t : Tie.Tied V i (Tie.inputs s par files key)) (G) : let B := (parOf V).shape i
    ((key.field "slots").number / if s.toSpec.inner.guards.prompted.isSome then 2 else 1) * B.track ≤ B.usableSlots ∧
      (key.field "length").number - (tensorReaders.constraints s.resolvedText G).addedTokens ∈ [(parOf V).longest i, (parOf V).longest i + 1] := by
  have e := Tie.read_eq passes t
  obtain ⟨_, _, _, read, tie⟩ := t
  refine ⟨?_, ?_⟩
  · have b := Option.some.inj tie.batched.1.2
    have s : V.sharedSlots i = !(V.contents i).schedules.lists.isEmpty := read.kind
    rw [shape_eq, s]
    simp only [KL.Dsl.Inputs.batch, KL.Dsl.Inputs.guards, KL.Dsl.Inputs.own, show (V.rooms.setup i).schedules = (V.contents i).schedules from rfl] at b
    simp only [batchShapeOf, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    split_ifs at b ⊢ <;> simp_all <;> omega
  · have h := of_decide_eq_true tie.seated.2
    obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (h.1.2.1.ge.trans_lt' one_pos)
    have le := ((of_decide_eq_true (h.2.1 P m).1).2.1.2.2.1).trans_eq (tie.sized.1 P m).1.1
    have ge := (Pair.plain passes).added
    have r := congrArg (·.maximumLength) tie.batched.1.1
    rw [e] at le
    rw [← (KL.Eval.blocks_zero (spec := s.resolvedText) (g := G)).1, Tie.one_set passes, List.map_singleton, List.sum_singleton] at le ge
    have l : (parOf V).longest i = (KL.Says.rule (V.rooms.setup i).schedules.terms (KL.Says.rows (V.rooms.setup i).schedules (V.rooms.setup i).layout)).maximumLength := by
      rw [longest_eq, V.longest_eq]
      show BatchShape.longestIn _ (KL.Says.rows (V.rooms.setup i).schedules (V.rooms.setup i).layout) = _
      simp only [BatchShape.longestIn, batchShapeOf, KL.Says.rule, KL.Ends.promptRows, KL.Ends.Manner.added]
      cases (V.rooms.setup i).schedules.terms.prompted <;> split_ifs <;> simp_all <;> omega
    rw [l, r]
    simp only [KL.Dsl.Inputs.rule, KL.Dsl.decodingRule, KL.Dsl.Inputs.guards, KL.Dsl.Inputs.own, List.mem_cons, List.not_mem_nil, or_false] at le ⊢
    omega

theorem follows (pp : Given) (on b u) (some : pp.HasSecrets) (covers : flashProveChecker.coversKeys pp.spec pp.parameters pp.description) : Follows (bareOf pp on pp.parameters.lengths b u) (sizes pp.spec pp.parameters) := by
  obtain ⟨D, rule, one⟩ : ∃! D, pp.onTensors.IsRule D := one_rule pp.passes
  obtain ⟨-, -, ⟨-, -, -, allows, -⟩, -, coded, iff, std⟩ := Proved.iopMatchesSpec pp
  obtain ⟨V, h, k⟩ := Core.reads pp
  refine ⟨D, _, std D rule, formsAt pp .., fun D' => ⟨(· ▸ rule), one D'⟩, fun p r => (allows p r).trans (permits rule one), fun w g => ?_, ?_, fun i lt ⟨w, g⟩ x a c => ?_⟩
  · rw [Twins.isValid_eq]
    refine ⟨fun y => (coded _ _ y).trans (valid_iff pp.passes (Twins.sets pp g)), fun r => (iff w g r).trans ?_⟩
    have added : (pp.onTensors.set (pp.translated.safeguard g)).addedTokens = (pp.onTensors.set 0).addedTokens := by
      have z := (KL.Eval.blocks_zero (spec := pp.spec.resolvedText) (g := pp.translated.safeguard g)).1
      rw [Tie.one_set pp.passes, Tie.one_set pp.passes] at z; exact List.singleton_inj.1 z
    exact scoreAndBits rule one added
  · simp only [sizes, ProtocolParameters.lengths, List.zip_map', k.parameters]
    refine ⟨fun i lt => ?_, fun n _ m => ?_⟩
    · obtain ⟨key, m, t⟩ := Tie.tied pp.passes h.is ⟨i, lt⟩
      exact ⟨_, _, List.mem_map_of_mem m, (has pp.passes t 0).1, fun g => (has pp.passes t _).2⟩
    · obtain ⟨key, o, ⟨⟩⟩ := List.mem_map.1 m
      obtain ⟨i, -, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 covers key o)
      have t := Tie.tied_of h.is t
      exact ⟨_, (Fin.ofNat (V.last + 1) i).2, (has pp.passes t 0).1, fun g => (has pp.passes t _).2⟩
  obtain ⟨n, e, zero⟩ := numbered (std D rule) a c
  have lt' := KL.Eval.Score.number_some e
  obtain ⟨yes, no⟩ := some.both i lt w g n (List.mem_filter.2 ⟨List.mem_range.2 lt'.1, decide_eq_true ⟨x, e, fun D' m => one D' m ▸ ⟨a, c, Nat.zero_le _⟩, fun z => (z ⟨D, rule⟩).elim⟩⟩)
  have fits {r : ProofRequest} (s : r.score = n) (p : pp.onTensors.Permits r) (f : pp.onTensors.WellFormed r (pp.shapes.longest i)) : ∃ y, r.Carries y ∧ y.score = x ∧ D.Permits y := by
    obtain ⟨_, f, -⟩ := f
    obtain ⟨f, -⟩ := Tie.carries_iff.1 f
    have z : r.decoded.score = x := by rw [lt'.2, ← s]; rfl
    obtain ⟨_, -, p, -⟩ := p
    exact ⟨_, Tie.carries_iff.2 ⟨⟨f.1, s ▸ lt'.1, f.2.2⟩, rfl⟩, z, z ▸ a, z ▸ c, (p D rule).2.2⟩
  rw [Twins.isValid_eq]
  refine ⟨yes.imp fun r y => ⟨⟨y.1.2.2.1, fits y.1.1 y.1.2.1 y.1.2.2.1⟩, y.2⟩, fun z => (no (zero z)).imp fun r y => ⟨⟨y.1.2.2.1, fits y.1.1 y.1.2.1 y.1.2.2.1⟩, fun bits v => y.2 ((iff w g r).2 ⟨?_, y.1.2.2.2⟩)⟩⟩
  obtain ⟨⟨p, q, c, v⟩, -⟩ := (iff w g _).1 v
  exact ⟨p, q, Tie.carries_iff.2 (Tie.carries_iff.1 c :), v⟩
end Proofs.Family

open Proofs Statements
/-- What is read off the sets. -/
theorem Proofs.counted [Aux] (n : Published) : let c := realized.closed n; n.batchSizes = Family.sizes c.spec c.parameters ∧ Closed.scalesAgree c.spec := by
  show n.batchSizes = Family.sizes n.family.spec n.family.parameters ∧ Closed.scalesAgree n.family.spec
  exact match n with
  | .fastest => ⟨by kern, Sets.Fastest.scales⟩
  | .fastestPacked => ⟨by kern, Sets.Fastest.scales⟩
  | .fastestQuiet => ⟨by kern, Sets.Fastest.scales⟩
  | .fastestClassifier => ⟨by kern, Sets.Fastest.scales⟩
  | .fastest8K => ⟨by kern, Sets.Fastest.scales⟩
  | .fastest8KPacked => ⟨by kern, Sets.Fastest.scales⟩
  | .fastest8KClassifier => ⟨by kern, Sets.Fastest.scales⟩
  | .fastest256K => ⟨by kern, Sets.Fastest.scales⟩
  | .bf16 => ⟨by kern, Sets.Bf16.scales⟩
  | .bf16Packed => ⟨by kern, Sets.Bf16.scales⟩
  | .bf16Classifier => ⟨by kern, Sets.Bf16Classifier.scales⟩
  | .bf168K => ⟨by kern, Sets.Bf16.scales⟩
  | .bf168KPacked => ⟨by kern, Sets.Bf16.scales⟩
  | .bf164KClassifier => ⟨by kern, Sets.Bf16Classifier.scales⟩
  | .bf1616K128KTotals => ⟨by kern, Sets.Bf1616K128K.scales⟩
  | .bf1616K128K => ⟨by kern, Sets.Bf1616K128K.scales⟩
  | .bf16Alone => ⟨by kern, Sets.Bf16Alone.scales⟩
  | .bf168KAlone => ⟨by kern, Sets.Bf16Alone.scales⟩
  | .hiddenBf16 => ⟨by kern, Sets.HiddenBf16.scales⟩
  | .hiddenBf168K => ⟨by kern, Sets.HiddenBf16.scales⟩
  | .hidden => ⟨by kern, Sets.Hidden.scales⟩
  | .hidden8K => ⟨by kern, Sets.Hidden8K.scales⟩
  | .hidden128K => ⟨by kern, Sets.Hidden128K.scales⟩

theorem Bridged.publishedRequestsFollowClaims : delta% Stated.publishedRequestsFollowClaims := fun files n => by
  letI : Aux := ⟨files⟩
  obtain ⟨a, b⟩ := counted n
  refine ⟨(?_ : Family.Follows ((publishedProtocols Aux.files).protocol n) _), by rw [(realized.claim n).1]; exact Closed.scalesArePrivate b⟩
  rw [a, realized.protocol]
  have some : let c := realized.closed n; letI := Closed.intake fun _ => c; (Closed.before (fun _ => c) 0).HasSecrets := by
    intro c; letI := Closed.intake fun _ => c; by_cases m : n ∈ Published.restricted
    · obtain ⟨_, _, k⟩ := (realized.restricted n m).behind; exact (Proved.extendedProversExist (Family.extended _ _ k)).2.2.2
    · haveI := realized.whole n m; exact (Proved.requestsExistAtEachLength (Closed.behind (fun _ => c) 0)).1
  generalize n.claim.commitments = u, (realized.claim n).1 = e; generalize n.claim = x at e; subst e
  generalize realized.closed n = c at *
  rw [Closed.explicit_eq (fun _ => c) 0]
  exact @Family.follows (Closed.intake fun _ => c) (Closed.before (fun _ => c) 0) _ _ _ some (Closed.covers (fun _ => c) 0)
