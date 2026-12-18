-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.FewWeights
import Proofs.Extra.Names
import Proofs.Extra.Slots
import Proofs.Extra.SlotsLater
import Proofs.Family.ClosedFew
import Proofs.Family.MatrixEntries
import Proofs.Family.Published
import Proofs.Family.PublishedSlots
import Proofs.Stated.PublishedSlots

/-! The theorems on slots, digests and commit proofs of the published protocols, from those on closed descriptions. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Front Proofs.Core Proofs.Pair KL.Final

theorem words {text : KL.Dsl.Spec} {y : Statements.Request} (some : (encode text y).output ≠ []) : (encode text y).Carries y.toRequest := by
  refine ⟨some, ?_⟩
  suffices (KL.Eval.toWire text y.1 y.2).1 = (KL.Eval.toWire { families := [] } y.1 []).1 from
    congr (congr (congr (congrArg ProofRequest.mk (congrArg (·.1.tail) this)) (congrArg (·.2) this)) (congrArg (·.1.headD 0) this)) rfl
  replace some : (KL.Eval.toWire text y.1 y.2).1.2 ≠ [] := some
  revert some; unfold KL.Eval.toWire
  cases y.score.number; · exact (absurd rfl ·)
  cases KL.Eval.wireBits _ text.blocks y.2; · exact (absurd rfl ·)
  simp only [KL.Dsl.Spec.blocks, KL.Eval.wireBits, if_true]
  split <;> simp

theorem admits_congr (P : HolographicProtocol) {V V' : P.Secrets → ProofRequest → Prop} (k : ∀ x r, P.WellFormed (0 :: r.prompt) r.output → (V x r ↔ V' x r)) (H b s x earlier step requests) :
    (P.batchProver V H b s).Admits x earlier step requests ↔ (P.batchProver V' H b s).Admits x earlier step requests :=
  and_congr_right' (and_congr_right' (forall₃_congr fun p d _ => and_congr_right' (and_congr_left' (forall₂_congr fun r _ => by
    by_cases f : P.WellFormed (0 :: r.prompt) r.output
    · exact (iff_of_eq (if_pos f)).trans ((k x.1 r f).trans (iff_of_eq (if_pos f)).symm)
    · exact iff_of_eq ((if_neg f).trans (if_neg f).symm)))))

section
variable (P : HolographicProtocol) {V V' : P.Secrets → ProofRequest → Prop} (k : ∀ x r, P.WellFormed (0 :: r.prompt) r.output → (V x r ↔ V' x r)) (H b s t)
include k
theorem counting_admits : (P.boundEnforcingProver V H b s t).Admits = (P.boundEnforcingProver V' H b s t).Admits := by
  funext ⟨x, named⟩ earlier y _
  obtain y | ⟨n, p, slot, r⟩ := y
  · exact propext (and_congr_right' (admits_congr P k ..))
  · exact propext (exists_congr fun _ => and_congr_right' (admits_congr P k ..))
theorem opening_admits : (P.slotOpeningProver V H b s t).Admits = (P.slotOpeningProver V' H b s t).Admits := by
  funext ⟨x, named⟩ earlier y u
  have one l y := congrFun (congrFun (congrFun (congrFun (counting_admits P k H b s t) (x, named)) l) y) u
  obtain y | ⟨n, p, slot, r⟩ := y
  · exact one ..
  · exact propext (exists_congr fun _ => and_congr_right' (and_congr_left' (iff_of_eq (one ..))))
end

theorem runs_of {K Pub I Pf : Type} {Z : StatefulProver K Pub I Pf} {A} (e : Z.Admits = A) {h k x y} (m : y ∈ Z.possibleRuns h k x) : y ∈ StatefulProver.possibleRuns { Z with Admits := A } h k x := by subst e; exact m
theorem hides_of_admits {K Pub I Pf : Type} {Z : StatefulProver K Pub I Pf} {A} (e : Z.Admits = A) {index S N ζ} (m : Z.Hides index S N ζ) : StatefulProver.Hides { Z with Admits := A } index S N ζ := by subst e; exact m

def idle {K Pub I Pf : Type} (a : Pub) (b : Pf) : StatefulSimulator K Pub I Pf := ⟨Unit, fun _ => pure (a, ()), fun _ _ => none, fun _ _ => pure (b, ())⟩
def blank : ProofStrings := ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, fun _ => false, [], []⟩

section
variable [intake : Intake]

theorem scored_iff {s par files} (passes : checkVerifierDescription s par files) {W G r} (some : r.output ≠ []) : let t := s.resolvedText; let R := KL.Eval.eval t (tensorReaders.model t W); let B := tensorReaders.constraints t G
    (∃ y : Statements.Request, encode t y = r ∧ y.WellFormed R B.start_token B.addedTokens ∧ (∀ name D, (name, .scored D) ∈ B.items → D.IsMet R y.toRequest) ∧
      ((∀ name D, (name, .scored D) ∉ B.items) → y.score = { sum_level := none, outlier_level := none, end_bit := false }) ∧ y.bits = B.revealed R y.toRequest) ↔
    (s.onTensors tensorReaders).IsCorrectlyScored W G r := by
  intro t R B
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := Tie.seat passes
  have i := Tie.instances h G
  have rule {D} : (s.onTensors tensorReaders).IsRule D ↔ ∃ n, (n, .scored D) ∈ B.items := (Tie.rule_iff h (g := G)).trans (by rw [Tie.one_set passes]; simp only [List.mem_singleton, exists_eq_left]; rfl)
  have added : (tensorReaders.constraints t 0).addedTokens = B.addedTokens := by
    have := (KL.Eval.blocks_zero (spec := t) (g := G)).1
    rw [Tie.one_set passes, Tie.one_set passes] at this; exact (List.cons.inj this).1.symm
  rw [Tie.one_set passes] at i
  have start : t.start = B.start_token := by
    obtain ⟨_, e, -⟩ := KL.Eval.one_block h
    have := (List.forall₂_cons.1 (e ▸ i)).1
    rw [KL.Dsl.Spec.start, e, List.head?_cons, Option.bind_some, this.2.2.2.2]; cases B.start_token <;> simp
  have bits {x} (c : r.Carries x) : (s.onTensors tensorReaders).bits W G r = (encode t ⟨x, B.revealed R x⟩).bits := by
    unfold SpecOnTensors.bits
    refine (congrArg sInf (Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun _ m => ?_⟩)).trans (csInf_singleton _)
    · exact ⟨x, c, rfl⟩
    obtain ⟨y, c', e⟩ := m
    cases Further.Few.carried_eq c' c; exact e
  constructor
  · rintro ⟨⟨x, _⟩, rfl, a, b, c, e⟩
    obtain rfl : _ = B.revealed R x := e
    have k := words some
    exact ⟨⟨x, k, by rw [show SpecOnTensors.text _ = t from rfl, start]; exact added ▸ a, fun D m => let ⟨n, m⟩ := rule.1 m; b n D m, fun no => c fun n D m => no ⟨D, rule.2 ⟨n, m⟩⟩⟩, (bits k).symm⟩
  · rintro ⟨⟨x, k, a, b, c⟩, e⟩
    have a' : x.WellFormed R B.start_token B.addedTokens := by rw [← start, ← added]; exact a
    refine ⟨⟨x, B.revealed R x⟩, ?_, a', fun n D m => b D (rule.2 ⟨n, m⟩), fun no => c fun ⟨D, m⟩ => let ⟨n, m⟩ := rule.1 m; no n D m, rfl⟩
    have n : x.score.number = _ := (Tie.decoded_encode (text := { families := [] }) (r := ⟨x, []⟩) fun z => some ((congrArg (·.output) k.2).trans z)).2
    have full : (encode t ⟨x, B.revealed R x⟩).output ≠ [] := by
      show (KL.Eval.toWire t x (B.revealed R x)).1.2 ≠ []
      have w := KL.Eval.wireBits_revealed (R := R) (r := x) i (Tie.nodes h)
      rw [List.flatMap_singleton] at w
      unfold KL.Eval.toWire; rw [n, w]; dsimp only; rw [if_pos a.2.2.2.2.2]; exact a.2.1
    rw [(words full).2, k.2, ← bits k, ← e]

variable (pp : Proving) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)

theorem scored_same (x r) (f : pp.iop.WellFormed (0 :: r.prompt) r.output) : (plain pp l b u).IsCorrectlyScored x r ↔ pp.onTensors.IsCorrectlyScored (pp.translated.weights x.weights) (pp.translated.safeguard x.safeguard) r :=
  scored_iff pp.passes (let ⟨_, _, _, k, _⟩ := ((Proved.iopMatchesSpec pp.toSeparatedParameters).1.2 r).1 f; k.1)

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps HolographicProtocol.OpenedPass in
set_option smartUnfolding false in
theorem opensSlots (few : pp.bound.batches ≤ 2 ^ 15) : Slots.BatchProversOpenSlots (plain pp l pp.bound u) := fun chosen k => by
  obtain ⟨a, S, all⟩ := Proved.batchProversOpenSlots
  let z := batching pp _ few rfl chosen k
  refine ⟨S z, fun x m => ?_⟩
  obtain ⟨y, v⟩ := all Unit (fun _ => z) (fun _ => x.1) (fun _ => .univ) fun _ => ⟨x.2, m⟩
  rw [isValid_eq]
  exact ⟨a z x.1 .univ ⟨x.2, m⟩, fun t => hides_one (y t), fun e => hides_one (v fun _ => e)⟩

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps HolographicProtocol.OpenedPass in
set_option smartUnfolding false in
theorem jointOpens (z : SharedParameters flashProveChecker flashProveTranslator) (l : Fin (z.last + 1) → List ℕ) (b : Fin (z.last + 1) → ProofBound) (u : Fin (z.last + 1) → ForBoth ℕ) :
    Slots.Joint (fun i => plain (z.member i).toSeparatedProverParameters (l i) (b i) (u i)) z.provers (z.member · |>.chosen) := by
  obtain ⟨a, S, all⟩ := Proved.sharedBatchProversOpenSlots
  refine ⟨S z, fun secrets J m => ?_⟩
  rw [show (fun i => (plain (z.member i).toSeparatedProverParameters (l i) (b i) (u i)).IsValid) = _ from funext fun i => isValid_eq ..]
  exact ⟨a z secrets J m, fun t => hides_one (all Unit (fun _ => z) (fun _ => J) (fun _ => secrets) _ (fun _ => ⟨m, le_rfl⟩) t)⟩

theorem bits_few (pp : Given) (p w g messages slot) : pp.iop.bitsAt p w g messages slot < 2 ^ pp.onTensors.bitCount := by
  obtain ⟨V, chosen, tells⟩ := Core.reads pp
  revert p w g
  suffices ∀ I, I = interp pp.description V pp.separators → ∀ p w g, I.iop.bitsAt p w g messages slot < 2 ^ pp.onTensors.bitCount from this _ (chosen.interpret pp.separators)
  rintro _ rfl p w g; exact tells.few ..

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps StatefulProver.possibleRuns RandomizedAlgorithm.QueryBound decides in
set_option smartUnfolding false in
theorem countingOpens (few : pp.bound.batches ≤ 2 ^ 15) : Slots.BoundEnforcingProversOpenSlots (plain pp l pp.bound u) := fun chosen k => by
  obtain ⟨-, a, S, same, all⟩ := Proved.boundEnforcingProversOpenSlots
  let z := batching pp _ few rfl chosen k
  have e := scored_same pp l pp.bound u
  refine ⟨bits_few pp.toSeparatedParameters, fun x m t => ?_, S z, same z, fun x m => ?_⟩
  · obtain ⟨⟨q, q'⟩, r⟩ := a z x.1 .univ t ⟨x.2, m⟩
    refine ⟨⟨q, q'⟩, fun h keys made held named C first proofs run => ?_⟩
    obtain ⟨v, rest⟩ := r h keys made held named C first proofs (runs_of (opening_admits _ e x.1 chosen .univ t) run)
    exact ⟨runs_of (counting_admits _ e x.1 chosen .univ t).symm v, rest⟩
  obtain ⟨y, v⟩ := all Unit (fun _ => z) (fun _ => x.1) (fun _ => .univ) fun _ => ⟨x.2, m⟩
  exact ⟨fun t n => hides_of_admits (opening_admits _ e x.1 chosen .univ t).symm (hides_one (y t fun _ => n)), fun o n => hides_of_admits (opening_admits _ e x.1 chosen .univ _).symm (hides_one (v (fun _ => o) fun _ => n))⟩

set_option smartUnfolding false in
theorem formedAndBound (pp : PublicParameters flashProveChecker) (on) : Slots.RequestsAreWellFormedAndBound (bareOf (given pp) on l b u) := by
  obtain ⟨x, y⟩ := Proved.acceptedRequestsAreWellFormedAndBound (given pp)
  exact ⟨⟨(given pp).shapes, formsAt .., x⟩, y⟩
end

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled Statements.RarelyFooled PreprocessingArgument.RarelyFooled in
theorem on_digest {R} {P : HolographicProtocol} {s m c q ε A} {X : (P.compile (R := R) s m c q).Extractor} (side : (Commitment × Bytes) × Commitment × Bytes → Commitment) {check Wrong check' Wrong'}
    (z : Statements.RarelyFooled (Answer := fun _ => A) (fun _ : Unit => P.generateKeys) ε check Wrong) (same : ∀ k C C' a, check' k C C' a = check () k (side (C, C')) a)
    (le : ∀ C C' Q a, Wrong' (X.model C Q) (X.constraints C' Q) a → Wrong () (side (C, C')) Q a) : X.RarelyFooled ε check' Wrong' :=
  rarely_one (as_blocks.2 (blocks_via (fun _ => id) (fun _ => by simp only [Option.map_id_fun, id, bind_pure]) side (fun _ k C a h y => same k C.1 C.2 a ▸ y) (fun _ C => le C.1 C.2) z))
end Proofs.Family

namespace Proofs.Closed
open Statements Proofs.Family Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Pair KL.Final Proofs.Games Proofs.Extra.Sharp Proofs.Extra.Names
variable (c : Closed) (u : ForBoth ℕ) {w : Bool}

theorem narrow (g) : (c.code g).columns ≤ 2 ^ 35 := by
  let S : KL.Spun HashCore.F128.p128 := (c.V.rooms.setup 0).kernel
  have k := KL.Guarded.sides (KL.Final.Proof.checked (c.V.rooms.setup 0).accepted).1.passes
  have one {T : KL.System HashCore.F128.p128} (yes : T.accepts) : T.tail + (T.code.len - T.tail) ≤ 2 ^ 35 := by
    have t := (of_decide_eq_true yes).2.1
    simp only [KL.Programs.accepts, KL.Code.johnson, KL.Code.exact, decide_eq_true_eq] at yes
    have : T.code.len + T.code.e ≤ T.code.n ∧ T.code.n ≤ 2 ^ 35 := (yes.1 false).1.2
    omega
  cases g; exacts [one k.1, one k.2]

theorem same_tensors (g) {Secret} {S : Encoding Secret} {x ρ M M' string} (a : S.EncodesAs (c.code g) string x ρ M) (b : S.EncodesAs (c.code g) string x ρ M') : (c.code g).tensors M = (c.code g).tensors M' := by
  have e := same_entries S (size := ⟨(c.code g).rows, (c.code g).columns, (c.code g).skipped⟩) (c.narrow g) (a.1.symm.trans b.1)
  refine congrArg (fun m => (bif g then safeguardTensorsOf else tensorsOf) _ (arrayOf m)) (funext₂ fun r k => e _ ?_ _ ?_)
  exacts [Nat.lt_add_right _ r.2, Nat.add_lt_add_left k.2 _]

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled Statements.RarelyFooled in
set_option smartUnfolding false in
theorem rejects (laid : Multiples.Laid c) (plain : Multiples.Lines c) : Slots.CommitProofsRejectNonSecrets (c.explicit (c.claim u) w) c.model c.constraints := by
  obtain ⟨a, x, y⟩ := rejectsNonSecrets c
  replace plain := plain laid
  simp only [errors] at x y
  let size g : MatrixSize := ⟨(c.code g).rows, (c.code g).columns, (c.code g).skipped⟩
  have yes g v t := Extra.Commits.encodes (c.V.format g) (fun _ => 0) t v fun _ => 0
  refine ⟨size false, size true, fun s => ⟨fun w ρ => ((a s).1 w ρ).imp fun _ => And.right, fun g ρ => ((a s).2 g ρ).imp fun _ => And.right⟩,
    on_digest (·.1.1) x (fun _ ⟨_, _⟩ _ _ => rfl) fun ⟨_, _⟩ _ _ ⟨_, _, _⟩ => mt fun ⟨m, v, ρ, e, k⟩ => ⟨v, ρ, c.model_mem (e ▸ m), k⟩,
    on_digest (·.2.1) y (fun _ _ ⟨_, _⟩ _ => rfl) fun _ ⟨_, _⟩ _ ⟨_, _, _⟩ => mt fun ⟨m, v, ρ, e, k⟩ => ⟨v, ρ, Option.mem_map_of_mem _ (e ▸ m), k⟩, ?_, ?_⟩
  · obtain ⟨v, v', b, no⟩ := plain false
    refine ⟨_, _, b, ⟨v, _, yes false v⟩, ⟨v', _, yes false v'⟩, fun ⟨v, ρ, k⟩ => no v (funext₂ fun r j => ?_)⟩
    have e := same_entries _ (size := size false) (c.narrow false) ((k []).1.symm.trans (Extra.Commits.encodes (c.V.format false) (fun _ => 0) [] v ρ).1)
    exact (e _ (Nat.lt_add_right _ r.2) _ (Nat.add_lt_add_left j.2 _)).trans (congrFun₂ (Extra.Commits.inner_matrix _ v _) r j)
  · obtain ⟨v, v', b, no⟩ := plain true
    refine ⟨_, _, b, ⟨v, _, yes true v⟩, ⟨v', _, yes true v'⟩, fun ⟨v, ρ, k⟩ => no v (funext₂ fun r j => ?_)⟩
    have e := same_entries _ (size := size true) (c.narrow true) ((k []).1.symm.trans (Extra.Commits.encodes (c.V.format true) (fun _ => 0) [] v ρ).1)
    exact (e _ (Nat.lt_add_right _ r.2) _ (Nat.add_lt_add_left j.2 _)).trans (congrFun₂ (Extra.Commits.inner_matrix _ v _) r j)

attribute [local irreducible] decides closeReplies permissiveShare in
theorem oneOfFew : Slots.OutputsAreOneOfFew (c.explicit (c.claim u) w) c.model := by
  intro L s n n' k A
  let g (m : ProofRequest × c.separated.iop.Proof × Bytes) : Sent fun _ : Unit => c := ⟨(), m⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (oneOfFewKept (Kindred.one c) (E := fun C Q => (c.tensors false C Q).filter (· ∈ Set.range c.protocol.weights)) (fun _ _ _ w m => Option.filter_eq_some_iff.2 ⟨m, decide_eq_true ⟨w, rfl⟩⟩) _ L s n n' k (mapped (fun x => (x.1, c.spec, x.2.1, fun seed => sent g (x.2.2 seed))) A))
  rw [start_map]
  simp only [RandomizedAlgorithm.run_bind, sent, run_sending, bind_map_left]
  refine Proofs.Picked.bind_le _ fun ⟨⟨C, text, a⟩, Q⟩ => Proofs.Picked.bind_le _ fun seed => Proofs.Picked.bind_le _ fun run => ?_
  simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨r, rest, m, x, y, z, v, o, listed, no⟩ := won
  exact (if_pos ⟨g (r, rest), List.mem_map_of_mem m, ⟨trivial, fun w _ => ⟨w, rfl⟩⟩, x, y, z, v, o, listed, fun ⟨W, e, k, f⟩ => no ⟨_, Option.mem_map_of_mem _ e, (Tie.served_model _).1 k, f⟩⟩).ge

attribute [local irreducible] HolographicProtocol.batchDigest HolographicProtocol.verify HolographicProtocol.acceptedPrompts decides in
theorem joins : Slots.ChecksJoinByBatchDigest (c.explicit (c.claim u) w) c.model c.constraints := by
  unfold Slots.ChecksJoinByBatchDigest
  obtain ⟨fits, ⟨a, b, e, d, z⟩, -⟩ := tells c
  have mem : ∀ {C Q x}, c.separated.weights x ∈ c.tensors false C Q → tensorReaders.model c.spec.resolvedText (c.separated.weights x) ∈ c.model C Q := c.model_mem
  have holds := @holds c
  unfold explicit Family.explicit
  generalize c.separated = J at z mem ⊢
  subst z
  dsimp only
  let E := c.V.extractor; let E' := c.V.safeguardExtractor
  refine fun n n' k A => le_trans (MeasureTheory.lintegral_mono fun h => ?_)
    (Names.hard c.V n n' k _ A.1 (fun x => translate Extra.Names.asked (fun _ => Extra.Names.heard) x.1) A.2 fun x => bound_translate _ _ x.2)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.bind_map]
  refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => ?_
  dsimp only
  let reply (m) := ((c.V.gameByName E E').replyTo (C, C') m).evaluate h
  have left π name r : reply (Extra.Names.asked (π, name, .inl r)) = .inl (if (c.V.iop.batchDigest (C, π.2.2.safeguardCommitment) π).evaluate h = some name ∧
      (c.V.iop.verify C (r.score :: r.prompt) r.output π).evaluate h then [r.score :: r.prompt] else []) := by
    simp only [reply, Extra.Names.asked, ParsedVerifierDescription.gameByName, Sum.map_inl, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, one, ite_and]
  have right π name y : reply (Extra.Names.asked (π, name, .inr y)) = .inr (decide ((c.V.iop.batchDigest (C, C') π).evaluate h = some name) && (decides (c.V.iop.checkWithoutMessages C C' y π)).evaluate h) := by
    simp only [reply, Extra.Names.asked, ParsedVerifierDescription.gameByName, Sum.map_inr, id, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  erw [play_translate h (f := Extra.Names.asked) (g := fun _ => Extra.Names.heard) (reply' := reply) ?same, PMF.bind_map]
  refine outer_bind_le _ fun l => ?_
  case same =>
    rintro ⟨π, name, r | y⟩
    · rw [left]; simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Extra.Names.heard, Sum.elim_inl]; split <;> simp_all
    · rw [right]; simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Extra.Names.heard, Sum.elim_inr, id]
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  obtain ⟨name, π, r, π', y, listed, m, m', slot, no⟩ := won
  obtain ⟨_, m, e⟩ := List.mem_map.1 m
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain ⟨_, m', e'⟩ := List.mem_map.1 m'
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e'
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at e e'
  rw [if_pos]
  refine ⟨name, π, ⟨[r.score :: r.prompt], by simp, r.output⟩, [r.score :: r.prompt], π', y,
    List.mem_map.2 ⟨_, List.mem_map_of_mem m, Prod.ext rfl ((left ..).trans (by rw [if_pos (by simpa using e)]))⟩,
    List.mem_map.2 ⟨_, List.mem_map_of_mem m', Prod.ext rfl ((right ..).trans (congrArg _ e'))⟩, slot, _, List.mem_singleton_self _, fun ⟨f, w, p, g, q, k⟩ => no ?_⟩
  obtain ⟨x, s, -, -, t⟩ := holds (holds_spec fits π'.1 w g { r with bits := y.bits } ⟨(fits.lists _ r).2 ((fits.lists _ r).1 listed), k⟩).1
  exact ⟨w, g, mem (under_of (g := false) ((Steps.extractors_eq (c.V)).1 ▸ p)), Option.mem_map_of_mem _ (under_of (g := true) ((Steps.extractors_eq (c.V)).2 ▸ q)), x, s, t⟩

theorem checksAll {K : ℕ → KL.Klv.Kept} (kept : ∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = KL.Klv.keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart)
    {V : SlotVerifier} (e : ∀ log i bytes key C strings requests bySlot, V log i bytes key C strings requests bySlot =
      if i ≤ c.V.last then runKeyed (K i) log bytes key C strings requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false)) (log i bytes key C strings requests bySlot) :
    V log i bytes key C strings requests bySlot = KeyedIOP.answerWithSlots { c.separated with key _ := key, commitKey _ g := bif g then strings.safeguard.key else strings.weights.key } i bytes C strings requests bySlot := by
  refine (e ..).trans ?_
  split <;> rename_i le
  · exact anyKeys (i := ⟨i, Nat.lt_succ_of_le le⟩) (kept _).1 (kept _).2 ..
  simp only [KeyedIOP.answerWithSlots, KeyedIOP.answer, KeyedIOP.passes, show c.separated.batchLayout i bytes = none from if_neg fun y => le y.1]; rfl

theorem besideBits {ι : Type} {c : ι → Closed} (kin : Kindred c) (l) : RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Sent c) => do pure (← m.accepted x.1, ← m.bitsPass x.1))
    (fun x Q m y => let s := (c m.1).spec.resolvedText; let C' := m.2.2.1.strings.safeguardCommitment
      y.1 = true ∧ ¬ ∃ M ∈ (c m.1).model x.1 Q, KL.Eval.IsMember s M ∧ m.2.1.MeetsScore s M ∧
        (C' ∈ Set.range x.2 → ∃ B ∈ (c m.1).constraints C' Q, ∃ r, encode s r = m.2.1 ∧ classRelation.Holds s M B r)) (errorForManyCommitments l) :=
  repeatedly_of (soundBesideBitsCheck kin l) fun _ _ m _ => .imp_right (mt fun ⟨a, _, w, u, v⟩ => ⟨_, (c m.1).model_mem u, (Tie.served_model _).1 ((tells (c m.1)).2.2.1 w), meets v, fun named => by
    obtain ⟨-, w', g, u', o, k⟩ := a named
    rw [Option.some.inj (u'.symm.trans u)] at k
    exact ⟨_, Option.mem_map_of_mem _ o, (c m.1).holds k⟩⟩)
end Proofs.Closed

namespace Proofs
open Statements Proofs.Family Proofs.Pair

variable [Statements.Aux]
/-- What the theorems on slots ask beside. -/
structure RealizedSlots extends Realized where
  slotVerifier : ∀ (n : Published) [n.Expands], let c := closed n; ∃ K : ℕ → KL.Klv.Kept,
    (∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = KL.Klv.keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart) ∧
    ∀ log i bytes key C strings requests bySlot, explicitSlotVerifier Aux.files n log i bytes key C strings requests bySlot =
      if i ≤ c.V.last then Closed.runKeyed (K i) log bytes key C strings requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false)

def realizedSlots : RealizedSlots := { realized with slotVerifier := keptBy }

theorem Realized.always (r : Realized) {φ : ∀ {claim}, ExplicitProtocol claim → Prop} (n : Published) [n.Expands] (k : ∀ u w, φ ((r.closed n).explicit ((r.closed n).claim u) w)) : φ ((publishedProtocols Aux.files).protocol n) := by
  rw [r.protocol]; generalize n.claim.commitments = u, (r.claim n).1 = e; generalize n.claim = x at e; subst e; exact k ..

theorem RealizedSlots.checksSlots (r : RealizedSlots) [∀ n : Statements.Published, n.Expands] : atFiles% Statements.Stated.publishedVerifiersCheckSlots := fun n => by
  obtain ⟨_, kept, e⟩ := r.slotVerifier n
  obtain ⟨_, kept', e'⟩ := r.verifier n
  rw [r.protocol]
  refine ⟨⟨(r.closed n).separated.batchLayout, (r.closed n).layouts, fun log i bytes key C strings requests bySlot => ?_⟩, (r.closed n).slotQueries⟩
  exact ⟨(e' ..).trans (Closed.anyKeysAll kept' ..), (r.closed n).checksAll kept e ..⟩
end Proofs

open Proofs Proofs.Family Statements
theorem Bridged.publishedWeightsAreFew : delta% Stated.publishedWeightsAreFew := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realized.net (φ := Slots.WeightsAreFew) n Rejects.fewWeights <| realized.checked (φ := Slots.WeightsAreFew) n (fun pp _ _ => Proved.weightsAreFew pp.toSeparatedParameters) fun _ _ pp _ _ _ => Proved.weightsAreFew pp
theorem Bridged.publishedRequestsAreWellFormedAndBound : delta% Stated.publishedRequestsAreWellFormedAndBound := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realized.net (φ := Slots.RequestsAreWellFormedAndBound) n Rejects.bound <| realized.always (φ := Slots.RequestsAreWellFormedAndBound) n fun u _ => by
    generalize realized.closed n = c
    rw [Closed.explicit_eq (fun _ => c) 0]; exact @formedAndBound (Closed.intake fun _ => c) _ _ _ (Closed.checked (fun _ => c) 0) _
theorem Bridged.publishedVerifiersCheckSlots [∀ n : Statements.Published, n.Expands] : delta% Stated.publishedVerifiersCheckSlots := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realizedSlots.checksSlots n
theorem Bridged.publishedBatchProversOpenSlots : delta% Stated.publishedBatchProversOpenSlots := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realized.net (φ := Slots.BatchProversOpenSlots) n (fun _ _ => ⟨idle ((fun _ => false), blank) ((blank, []), []), nofun⟩) <| realized.checked (φ := Slots.BatchProversOpenSlots) n (fun pp u few => opensSlots pp _ u few) fun _ _ _ _ _ _ _ _ => ⟨idle ((fun _ => false), blank) ((blank, []), []), fun _ m => m.elim⟩
theorem Bridged.publishedJointProversOpenSlots : delta% Stated.publishedJointProversOpenSlots := fun files => letI : Statements.Aux := ⟨files⟩; fun n chosen ⟨_, m, k⟩ =>
  realized.nets (ψ := (Slots.Joint _ · chosen)) ⟨idle (fun _ => Rejects.nothing) ((blank, []), []), nofun⟩ <| realized.jointly (ψ := (Slots.Joint · · chosen)) n chosen m (fun i => (k i).symm) fun _ _ _ _ u _ => by intro z; exact jointOpens z _ _ u
theorem Bridged.publishedBoundEnforcingProversOpenSlots : delta% Stated.publishedBoundEnforcingProversOpenSlots := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realized.net (φ := Slots.BoundEnforcingProversOpenSlots) n (fun _ _ => ⟨nofun, nofun, idle Rejects.nothing none, fun _ _ _ _ => rfl, nofun⟩) <| realized.checked (φ := Slots.BoundEnforcingProversOpenSlots) n (fun pp u few => countingOpens pp _ u few) fun _ _ pp _ _ _ _ _ =>
    ⟨bits_few pp, fun _ m => m.elim, idle ((fun _ => false), blank) none, fun _ _ _ _ => rfl, fun _ m => m.elim⟩
