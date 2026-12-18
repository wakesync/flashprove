-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WorkSeeds.lean: the same service with all its draws hashed from secret roots (Face/DerivedSeeds); one root for its whole life is a case. -/
import KL.Zk
import Face.Final.DerivedSeedsLaw
set_option linter.unusedSectionVars false
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat

theorem few_of_bound {α : Type} : ∀ {x : DeterministicOracleAlgorithm α} {n}, x.asExperimentStep.QueryBound n → FewAlg x n Any
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ _, _ + 1, h => ⟨Nat.succ_pos _, fun d => few_of_bound (h d)⟩
theorem Runs.salted {α : Type} {s : Strategy ℕ α} {n} (h : Runs s n) (salts) : Runs (s.salted salts) n := fun t trees file =>
  few_of_bound ((SameQueries.run s salts t trees trees file file).bound (FewAlg.queryBound (h t trees file)))
theorem FewAlg.then {α β : Type} {x : DeterministicOracleAlgorithm α} {k : α → RandomizedOracleAlgorithm β} {n m} (h : FewAlg x n Any) (next : ∀ a, (k a).QueryBound m) :
    (x.asExperimentStep.bind k).QueryBound (n + m) := Nat.add_comm m n ▸ QueryBound.bind' next _ h.queryBound
theorem always_true {α : Type} : ∀ x : RandomizedOracleAlgorithm α, x.Always fun _ => True
  | .done _ => trivial
  | .query _ k | .sample _ k => fun d => always_true (k d)

/-- The service with its draws made by a derivation. Committer and verifier draw nothing; the fields that no statement on a service reads stay. -/
@[reducible] noncomputable def seeded (S : ProofService) (D : ∀ provider, Derivation (S.interface (S.announcement provider)).Call) : ProofService :=
  { S with service := fun provider weights => (S.service provider weights).derived (D provider) }

/-- The hash queries of the service for a batch: it makes the one-time files again, the seals, and both attempts. -/
def Programs.batchEffort (S : Programs) : ℕ := S.proverSizes.start + 36 * S.slots + effort (S.online false) + effort (S.online true) + 7

namespace System
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {W : Witness S} (first : S.Mode) {ε : ℝ≥0∞} (batches queries : ℕ) {round all : ℚ≥0}

theorem few_salted (yes : S.accepts) (w drawn salts) :
    Few ((S.scheme.dress S.schemeLayout).salted.release [] ((((S.provers H W unit id false).committers w drawn).model.dress S.schemeLayout).salted salts)) S.proverSizes.start
      fun r => ∀ c, Few (r.statement c) 2 Any := by
  have runs (root point second) : Runs (((((S.provers H W unit id false).committers w drawn).model.dress S.schemeLayout).salted salts).attempts [] root point second).2
      (1 + effort (S.offline second).moves) := ((S.once_follows H W yes w drawn second point).runs fun x => by rw [Nat.zero_add]; rfl).answer.salted _
  unfold Committed.release
  refine Counted.step (build_few (small_salted (S.sizes yes).1) rfl _) (fun _ _ => Counted.step (few_mapM (c := (S.codeAt true).n * 41) fun _ _ => build_few (small_salted (S.sizes yes true).1) rfl _)
    (fun copies long => Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := 1) _ _ (long'.trans long).le)
    (fun _ _ => Counted.step (few_point _ _) (fun _ _ => Counted.step (build_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (a := 3) (P := Any)
      (Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => few_digest _) (by omega)) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few_write (runs _ _ false) (runs _ _ true) _ _ _ _)
      (fun _ _ => done fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (show (S.codeAt false).n * 41 ≤ _ by simp only [Programs.proverSizes]; omega)
  all_goals simp only [*, Programs.proverSizes, Iop.Scheme.dress, System.scheme, Iop.Size.tree, Committed.sealShape, List.length_range, Nat.clog_one_right]; omega

noncomputable abbrev laidProvers (S : System p) (H : Plans) (W : Witness S) := (S.serviceProvers H W).laidOut S.family S.layout (S.draws H)

theorem few_both (yes : S.accepts) (mode w r) : Few (Protocol.release _ ((S.laidProvers H W).committers mode w r)) S.proverSizes.start
    fun r : Release ℕ × Release ℕ => (∀ c, Few (r.1.statement c) 2 Any) ∧ r.2 = {} := by
  refine Counted.step (a := 0) (P := (· = [])) (done rfl) ?_ (Nat.zero_le _)
  rintro _ rfl
  exact Counted.step (few_salted yes w r.1 _) (fun _ h => And.intro h rfl) le_rfl

theorem few_prove (yes : S.accepts) (mode w r tape texts names) : Few ((S.laidProvers H W).prove mode w r tape texts names) (S.batchEffort - 1) Any := by
  have runs (index second) : Runs (((S.laidProvers H W).strategy mode w r tape texts).attempts [] index ([], []) second).2 (effort (S.online second)) := by
    refine ((S.batch_follows H W yes mode w r.1 tape.1 texts index.1 second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  have high := Nat.mul_le_mul_left S.slots ((Nat.clog_le_iff_le_pow one_lt_two).2 (S.sizes yes).2.le)
  unfold Strategies.prove Protocol.prove Protocol.writeBatch Programs.batchEffort
  refine Counted.step (a := S.slots * 3) (P := (·.length = S.slots)) ?_ (fun seals long => Counted.step (P := Any) ?_ (fun _ _ => done trivial) le_rfl) (by omega)
  · have := few_mapM (c := 3) (l := List.range S.slots) (f := fun slot => ((Iop.laidOut (T := S.serviceTypes H) S.family S.layout (S.serviceProvers H W) (S.draws H)).protocol mode).seals
      (((S.laidProvers H W).strategy mode w r tape texts).seat slot) (names slot)) fun _ _ => ⟨three_pos, fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩⟩
    rwa [List.length_range] at this
  refine Counted.step (few_both yes mode w r) ?_ (by omega)
  rintro ⟨model, _⟩ ⟨few, rfl⟩
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := S.slots) _ _ (by simp [long', long])) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few _) (fun _ _ =>
      Counted.step (a := 0) (P := Any) (done trivial) (fun _ _ => Counted.step (a := 0) (P := (· = [])) (done rfl) (fun _ e => ?_) (Nat.zero_le _)) (Nat.zero_le _)) ?_) ?_) ?_) ?_
  subst e
  refine Counted.step (few_write (runs _ false) (runs _ true) _ _ _ _) (fun _ _ => done trivial) ?_
  all_goals simp only [*, List.length_map]; omega

include first in
theorem asksAtMost (yes : S.accepts) (w : S.Weights) : ((S.service H W batches queries).service () w).AsksAtMost S.proverSizes.start S.batchEffort 0 := by
  have none first : (withSalts (CodeToy.uniform (S.Drawn H)) S.trees (2 ^ 35) first).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  refine ⟨fun _ => True, ?_, always_true _, fun state _ => ⟨fun mode requests => ⟨?_, always_true _⟩, fun _ ask => ask.elim⟩⟩
  · refine QueryBound.bind' (fun r => FewAlg.then (m := 0) (Counted.step (m := DeterministicOracleAlgorithm) (few_both (W := W) yes first w r) (fun _ _ => ?_) le_rfl) fun _ => ?_) _ (none _)
    exacts [trivial, trivial]
  · refine QueryBound.bind' (fun tape => FewAlg.then (m := 1) (few_prove (W := W) yes mode w state.1 tape _ _) fun _ => ?_) _ (none _)
    exact fun _ => trivial

variable (yes : S.accepts) (small : S.small) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W)
  (count : S.within round all) (forcing : S.Forcing) (far : Certified S.toGround S.certs) (rare : S.Rare H W unit id first true ε) (light : S.light)
include yes small plans one total count forcing far rare light

/-- **Secure with proofs of work and hashed tapes**, at the price of the derivation. -/
theorem isSecureSeeded (D) {price} (costs : Derivation.Costs (I := (S.serviceTypes H).interface ()) D ⟨W.admits, batches, queries, 0⟩ S.proverSizes.start S.batchEffort 0 price) :
    (ruled (seeded (S.service H W batches queries) fun _ => D)).IsSecureWith (S.extractor (S.serviceTypes H) id) (fun _ => S.simulator H W first)
      (fun q => Errors.compiled ⟨up round, up all, 0⟩ (S.queries + 35) q + 1 / 2 ^ 250) (S.hidingError H ε batches (queries + (1 + batches)) + price + 1 / 2 ^ 250) := by
  refine secure_ruled (S := seeded _ _) (isSoundWith batches queries yes one count forcing far)
    (fun _ w => (derivedViewsAreViews _ D).2 _ (servesClientsWhereFound batches queries yes small plans one total light w)) fun _ w => ?_
  have z := zeroKnowledge first batches queries yes small plans one total rare w
  have plain {I : Interface} (s : Service I) {A B} {sim : ServiceSimulator I A B} {leak limits e} : ZeroKnowledgeBy sim (s.showing id) leak limits e ↔ ZeroKnowledgeBy sim s leak limits e := by
    rw [Final.Proof.showing_id]
  exact (plain _).2 ((derivedDrawsHide _ D (asksAtMost first batches queries yes w) costs).2 _ _ _ ((plain _).1 z))

/-- **From one root of 256 bits**, the service's only draw (aChainFromOneRoot, oneRootIsTheOnlyDraw). -/
theorem isSecureFromOneRoot : (ruled (seeded (S.service H W batches queries) fun _ => .chain (.plain 256) (.refl _) _)).IsSecureWith (S.extractor (S.serviceTypes H) id) (fun _ => S.simulator H W first)
      (fun q => Errors.compiled ⟨up round, up all, 0⟩ (S.queries + 35) q + 1 / 2 ^ 250)
      (S.hidingError H ε batches (queries + (1 + batches)) + ((queries + S.proverSizes.start + batches * S.batchEffort : ℕ) / 2 ^ 256 + 1 / 2 ^ 256) + 1 / 2 ^ 250) :=
  isSecureSeeded first batches queries yes small plans one total count forcing far rare light _
    ⟨0, _, .inl ⟨(aChainFromOneRoot ((S.serviceTypes H).interface ()) (.plain 256) (.refl _)).2.1 _, le_rfl⟩⟩
end System
end KL
