-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Queries
import Proofs.Core.Slot
import Proofs.Extra.LiftEqualSource

/-! A provider for one fixed request, in a protocol with one slot and no index. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Equal
open Statements Proofs.Prover Proofs.Wrapper Proofs.Core.At Proofs.Alone Proofs.Steps Proofs.Serves DeterministicAlgorithm
variable {D Spec : Type} (I : KeyedIOP D) {a b : Spec → Tensors → Prop} {c : Spec → Tensors → Tensors → ProofRequest → Prop} (spec : Spec) (test : DeterministicAlgorithm Bool) (r : ProofRequest)

variable (a b c) in
abbrev arg : PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest, a, b, c⟩ := { (I.oldCompiled spec test : PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest, a, b, c⟩) with Serves _ x := x = r }
variable (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) (own : Set I.iop.Secrets)
variable (a b c) in
abbrev prov : (arg I a b c spec test r).Provider := { (I.oldProvider spec test H join own : (I.oldCompiled spec test : PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest, a, b, c⟩).Provider) with }
abbrev textOf : List Token × List Token := (r.score :: r.prompt, r.output)
abbrev rq : ClientRequest := ⟨r.prompt, r.output, 0⟩
abbrev asked : VerifiableInference.ClientRequest := ⟨0, r.score :: r.prompt, r.output⟩

variable {I spec test r} in
theorem keys_at (plain : I.iop.indices = []) {h keys} (m : (arg I a b c spec test r).index.evaluate h = some keys) : keys = (I.iop.commitKeys (ruledHash h), fun p => ((p, {}), p, {})) := by
  replace m := (evaluate_bind ..).symm.trans m
  cases e : test.evaluate h <;> rw [e] at m
  · cases m
  replace m := (evaluate_bind ..).symm.trans m
  rw [← Option.some.inj m]
  simp only [HolographicProtocol.makeKeys, evaluate_workRuled, evaluate_bind, evaluate_pure, Plain.indexer_eq plain]; rfl

open Proofs.Keys Proofs.Front Proofs.Core.Honest in
variable {I spec test r} in
theorem arg_few (few : DB test (2 ^ 13) Any) (plain : I.iop.indices = []) (string : I.iop.randomString.length ≤ 2 ^ 48)
    (light : (∀ J ∈ I.iop.weights.index, Light J) ∧ ∀ J ∈ I.iop.safeguard.index, Light J) : (arg I a b c spec test r).index.toRandomized.QueryBound (2 ^ 54) := by
  have one {Secret} {S : Encoding Secret} (k : ∀ J ∈ S.index, Light J) : Costs S.indexer (2 ^ 39) := by
    unfold Encoding.indexer; cases e : S.index; exacts [.pure trivial, costs_index (k _ e) _]
  refine DB.bound (Q := Any) (few.bind (by norm_num) fun b _ => ?_)
  cases b; · trivial
  refine DB.bind (a := I.iop.makeKeys) (db_of (Costs.bound (n := 2 ^ 52 + 2 ^ 40) (Q := fun _ => True) ?_)) (by norm_num) fun _ _ => by exact trivial
  exact Costs.step ⟨few_indexer string (by rw [plain]; simp) (by rw [plain]; nofun)⟩ (by omega) fun _ _ _ _ => (one light.1).step (by omega) fun _ _ _ _ =>
    (one light.2).step (by omega) fun _ _ _ _ => .pure trivial

def shows (C : Commitment) (f : ProofStrings) : ((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes :=
  (I.iop.weights.split C f.weights.commitString, I.iop.safeguard.split f.safeguardCommitment f.safeguard.commitString)
def proofIn (f : ProofStrings) (opening : Bytes) : RequestProof := ⟨f.weights.copy, f.safeguard.copy, f.batch, f.slotString, opening⟩

@[reducible] def plan : Plan ((Alone.Plain.shown Unit).also KL.Stamps) (((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes) (I.iop.BatchLayout × ProofRequest) Unit RequestProof
    (List Bool × List ℕ) (SrcFiles × List Bytes × List ℕ) (List ℕ) where
  M := Setups
  begin c p := (shows I c (pageFiles p.1.2 (firstFiles p.1.1)), p.1.2)
  batch _ _ := ⟨(), [(asked r, true)]⟩
  mode _ := ()
  corrupted _ := [asked r]
  told _ := ([true], [0])
  slots _ := .univ
  bits _ _ := [0]
  input s := FlashProve.Compiler.bitsOf (Statements.tagged 9 s.2.1.1.batch)
  answer setup _ s d o := proofIn ((s.2.2.map (pagePackage setup s.2.1 d ·.2)).headD .empty) (((o 0).elim [] (·.2.1)).headD [])

variable {I} in
structure Single : Prop where
  plain : I.iop.indices = []
  one : ∀ p, I.iop.maxBatchSize p = 1
  valid : ∀ w x y, I.iop.ValidOutput w x y
  score : ∀ x, H.scoresToTry x = [r.score]
  joins : Joins H join

variable {I spec test r H join own} (k : Single r H join)
attribute [local irreducible] drawSalts
include k

theorem Single.classed (w) : classed H w [rq r] = [asked r] := by simp [Prover.classed, HonestProvers.score, k.score, k.valid]
theorem Single.scored (w) : H.scored w [rq r] = [textOf r] := by rw [← texts_classed, k.classed]; rfl

theorem Single.start (h x) {k₀} : ((prov I a b c spec test r H join own).stateful.start k₀ x).run h = (salted H.sampleTape 32 h).map fun t =>
    let s := startState H x.1 h t; (shows I s.releases.1.commitment s.published, x.1, s.ρ, later s.salts, s.releases) := by
  obtain ⟨⟨w, g⟩, held⟩ := x
  rw [← salted_bind (f := fun ρ salts => let s := startState H (w, g) h (ρ, salts); (shows I s.releases.1.commitment s.published, (w, g), s.ρ, later s.salts, s.releases))]
  simp only [PreprocessingArgument.Provider.stateful, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  refine (k.joins.commits (w := w) (g := g) h _ fun _ _ _ _ _ _ => rfl).trans ?_
  simp only [HonestProvers.oneDraw, HonestProvers.provider, RandomizedAlgorithm.run_bind,
    run_toRandomized, PMF.pure_bind, PMF.map_bind, PMF.bind_bind, PMF.pure_map, RandomizedAlgorithm.run_pure, withWorkFallback, id]
  simp only [evaluate_workRuled, startState, HonestProvers.commitOutputs, evaluate_bind, evaluate_pure]
  rfl

omit k in
theorem prove_law (h p x ρ salts made) : ((prov I a b c spec test r H join own).prove (p, {}) (x, ρ, salts, made) r).run h = (salted (H.sampleBatchTape p) 40 h).map fun τ =>
    let z := (I.iop.proveBatch p {} made [textOf r] (H.onlineProver p x ρ none τ.1 [textOf r]) τ.2).evaluate (ruledHash h)
    (proofIn { publishedStrings none made with batch := z.1, slotString := (z.2 0).1 } (z.2 0).2, x, ρ, salts, made) := by
  rw [← salted_bind (f := fun τ s => let z := (I.iop.proveBatch p {} made [textOf r] (H.onlineProver p x ρ none τ [textOf r]) s).evaluate (ruledHash h)
    (proofIn { publishedStrings none made with batch := z.1, slotString := (z.2 0).1 } (z.2 0).2, x, ρ, salts, made))]
  simp only [KeyedIOP.oldProvider, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_ruled, PMF.pure_bind]
  rfl

set_option maxHeartbeats 1000000 in
theorem Single.plays {z : (prov I a b c spec test r H join own).stateful.Secrets} {keys h n} (made : (arg I a b c spec test r).index.evaluate h = some keys)
    {make : VerifiableInference.DeterministicOracleAlgorithm KL.Stamps} {s : KL.Stamps → VerifiableInference.Service (Alone.Plain.shown Unit)} {y} (e : make.evaluate (ruledHash h) = y)
    (both : ∃ C, Couples (H.service z.1) ((Alone.Plain.plainWrapper (P := I.iop) fun _ => ()).service (((s y).underRule FlashProve.Compiler.endRule).grading (scoring H z.1.1)))
      ⟨fun _ l => l = [rq r], n, 0, 0⟩ h C) :
    Plan.Plays (Z := (prov I a b c spec test r H join own).stateful) (plan I r) () Extra.Plain.whole ((VerifiableInference.Service.after make.asExperimentStep s).underRule FlashProve.Compiler.endRule) z keys n h := by
  obtain ⟨C, both⟩ := both
  obtain rfl := keys_at k.plain made
  refine ⟨fun m l (σ : Σ y, (s y).State) τ => ∃ u v, σ = ⟨y, v⟩ ∧ C l.length u (v, m) ∧ u.ρ' = none ∧ u.published = publishedStrings none u.releases ∧ u.openings.length = l.length ∧
    τ = (z.1, u.ρ, later u.salts, u.releases), .of_coupling ?_, ?_⟩
  · have u := both.start
    rw [Wrapper.run_start, run_start] at u
    erw [run_endRuled] at u ⊢; erw [after_start, Src.run_step, e, PMF.pure_bind, k.start]
    refine u.unmap.symm.unmap.map ?_
    rintro x - t - ⟨p, q, v⟩
    exact ⟨(congrArg₂ (shows I) p q).symm, _, _, rfl, v, rfl, rfl, rfl, rfl⟩
  rintro m l ⟨p, _⟩ ⟨⟩ _ _ lt ok ⟨⟨ρ, salts, _, releases, _, opened⟩, σ, rfl, v, ⟨⟩, shown, long, rfl⟩
  obtain rfl : _ = publishedStrings none releases := shown
  obtain ⟨⟨w, g⟩, held⟩ := z
  obtain rfl : r = _ := ok.1.symm
  have u := both.batch _ _ _ p _ v lt rfl
  rw [Wrapper.run_batch, run_batch] at u
  erw [run_endRuled, tag_eq, k.classed] at u
  simp only [Alone.Plain.indexer_eq k.plain, k.scored] at u
  refine .of_coupling ?_
  simp only [Plan.turn, PMF.bind_map]
  erw [run_endRuled, run_bind', PMF.bind_bind, prove_law (a := a) (b := b) (c := c) (spec := spec) (test := test) (join := join) (own := own)]
  refine u.unmap.symm.unmap.bind ?_
  rintro x - t - ⟨-, q, v⟩
  have d := both.bitCheck _ _ _ l.length () v (Nat.lt_succ_self _)
  rw [Wrapper.run_bitCheck] at d
  erw [run_done, PMF.pure_bind]
  dsimp only [Function.comp]
  erw [run_endRuled, run_bind', PMF.map_bind]
  erw [run_endRuled] at d
  refine ((Coupled.refl (R := Eq) fun _ _ => rfl).bind (g := fun _ => PMF.pure _) ?_).cast rfl (PMF.bind_const ..)
  rintro o mo _ - rfl
  obtain ⟨_, g, f, v'⟩ := d.unmap.right mo
  obtain rfl := Serves.mem_pure.1 g
  erw [run_done, PMF.pure_map]
  refine .pure ⟨?_, _, _, rfl, (congrArg (C · _ _) List.length_append).mpr v', rfl, rfl, (List.length_append.trans (congrArg (· + 1) long)).trans List.length_append.symm, rfl⟩
  replace q := q 0 Nat.one_pos
  simp only [handedOut, ← long, List.getElem?_concat_length, k.one] at f q
  rw [if_pos ⟨_, rfl, k.valid ..⟩] at q
  obtain ⟨o, _⟩ := o; obtain _ | o := o; · cases f
  refine congrArg₂ proofIn q.symm ?_
  simp only [Core.At.only, Set.mem_univ, if_true]
  exact (congrArg (·.2.headD []) (Option.some.inj f)).symm

attribute [local irreducible] HolographicProtocol.verifyRequest Encoding.verify withWorkFallback in
theorem Single.complete (p₀ : I.iop.BatchLayout) (pass : ∀ x ∈ own, ∀ h p, ∀ t ∈ (salted H.sampleTape 32 h).support, ∀ τ ∈ (salted (H.sampleBatchTape p) 40 h).support,
      let made := (H.commitOutputs x t.1 none t.2 t.2).evaluate (ruledHash h); let z := (I.iop.proveBatch p {} made [textOf r] (H.onlineProver p x t.1 none τ.1 [textOf r]) τ.2).evaluate (ruledHash h)
      (decides (I.iop.checkAll made.1.commitment made.2.commitment r (p, {}, { publishedStrings none made with batch := z.1, slotString := (z.2 0).1 }) (z.2 0).2)).evaluate h = true) :
    (prov I a b c spec test r H join own).Complete := by
  intro h keys mk
  obtain rfl := keys_at k.plain mk
  let P := I.iop
  refine ⟨fun w g held C π s m C' π' s' m' => ?_, fun n j session view m => ?_⟩
  · let f (s : (P.compiled.Commitment × P.compiled.CommitProof) × H.oneDraw.ModelState) (s' : (P.compiled.Commitment × P.compiled.CommitProof) × H.oneDraw.State) :=
      PMF.pure (s.1, s.2.1, s', P.compiled.model.opens {} s.1.1 w (H.oneDraw.modelOpening s.2))
    have e := k.joins.commits (w := w) (g := g) h f fun x ρ ρ' a b made => by
      simp only [f, HonestProvers.oneDraw, HonestProvers.provider, k.joins.model, HolographicProtocol.compiled, Encoding.scheme, Encoding.commit, mixed, if_true, Nat.zero_lt_succ]
    obtain ⟨_, u, x⟩ := (PMF.mem_support_bind_iff ..).1 (e ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_bind_iff _ (f ((C, π), s)) _).2 ⟨_, m', (PMF.mem_support_pure_iff ..).2 rfl⟩⟩)
    obtain ⟨_, v, x⟩ := (PMF.mem_support_bind_iff ..).1 x
    obtain ⟨t, mt, rfl, rfl⟩ := mem_commit u v
    obtain ⟨τ, mτ⟩ := (salted (H.sampleBatchTape p₀) 40 h).support_nonempty
    obtain ⟨-, ⟨-, one, -⟩, ⟨-, two, -⟩, -⟩ := Core.checkAll_steps.1 (pass _ held h p₀ t mt τ mτ)
    have opens := release_commitments H (w, g) h t.1 none t.2 t.2
    simp only [HolographicProtocol.commit, HolographicProtocol.commitSafeguard, evaluate_workRuled, evaluate_bind] at opens
    simp only [publishedStrings, Option.map_none, Option.elim_none, release_keys] at one two
    obtain ⟨w', ρ, salts, first⟩ := s
    obtain ⟨x₁, x⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 x); obtain ⟨x₂, x⟩ := Prod.mk.inj x; obtain ⟨x₃, x₅⟩ := Prod.mk.inj x
    obtain ⟨x₄, rfl⟩ := Prod.mk.inj x₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj x₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj x₄
    obtain rfl : w = w' := x₂.symm
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(evaluate_bind ..).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, (congrArg (evaluate h) x₅).trans ?_⟩), (evaluate_bind ..).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, ?_⟩), one, two⟩
    all_goals
      refine (evaluate_decides ..).trans ?_
      simp only [Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some, Check.at_guard]
    exacts [Option.isSome_ite.2 opens.1.symm, Option.isSome_ite.2 opens.2.symm]
  obtain ⟨x, proofs, few, verifier, bounded, environment, fair⟩ := session
  obtain ⟨_, start, m⟩ := mem_bind.1 m
  erw [k.start] at start
  obtain ⟨t, mt, rfl⟩ := (PMF.mem_support_map_iff ..).1 start
  let s := startState H x.1 h t; let K := shows I s.releases.1.commitment s.published
  have := steps_keep (hash := h) (Inv := (· = (x.1, s.ρ, later s.salts, s.releases)))
    (Good := fun (y : P.BatchLayout × ProofRequest) π => (P.verifyRequest y.1 {} K.1.1 K.2.1 y.2 π).evaluate h = true) ?_ _ _ { key := K } _ rfl ⟨rfl, fun _ _ => (List.not_mem_nil · |>.elim)⟩ view m
  · obtain ⟨key, all⟩ := this
    rw [key]
    exact fun p r π mem => all (p, r) π mem
  rintro view ⟨p, _⟩ _ picked rfl out mo
  obtain ⟨⟨w, g⟩, held⟩ := x
  obtain rfl : r = _ := (fair view _ _ picked).1.symm
  erw [prove_law (a := a) (b := b) (c := c) (spec := spec) (test := test) (join := join) (own := own)] at mo
  obtain ⟨τ, mτ, rfl⟩ := (PMF.mem_support_map_iff ..).1 mo
  exact ⟨(Core.checkAll_steps.1 (pass _ held h p t mt τ mτ)).2.2.2, rfl⟩

end Proofs.Extra.Equal
