-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsAsks.lean: the hash queries of copies on kept releases. -/
import KL.KitsMid
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
theorem few_above : ∀ l : List Bytes, Few (levelAbove l) (l.length / 2) fun r => r.length = (l.length + 1) / 2
  | [] | [_] => done (by simp)
  | a :: b :: l => step (few_hash _) (fun _ _ => step (few_above l) (fun _ e => done (by simp [e]; omega)) (by simp; omega)) (by simp; omega)
theorem few_levels : ∀ (k : ℕ) (l : List Bytes), Few (levelsAbove k l) l.length Any
  | 0, _ => done trivial
  | k + 1, l => step (few_above l) (fun r e => step (few_levels k r) (fun _ _ => done trivial) (by omega)) (Nat.div_le_self ..)
theorem few_strings (l : List Bytes) : Few (drawString l) l.length Any := Counted.mono (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => trivial) (Nat.mul_one _).le
section
variable {N α : Type} [DecidableEq N]
theorem few_run {s : Strategy N α} {n} (b : ∀ t trees file, Few (s.run t trees file) n Any) (σ t trees file) : Few ((s.salted σ).run t trees file) n Any := by
  rw [Strategy.run_eq_walk]; exact step (few_salted b ..) (fun _ _ => done trivial) le_rfl
theorem few_tries {a : Attempts N α} {n} (b : ∀ second t trees file, Few ((a second).2.run t trees file) n Any) (retry label statement trees) : Few (a.write retry label statement trees) (2 * n + 2) Any := by
  have one second : Few (do pure ((a second).1, ← (a second).2.run (← chain zeros label (statement (a second).1)) trees [])) (n + 1) Any :=
    step (few_chain ..) (fun _ _ => step (b ..) (fun _ _ => done trivial) le_rfl) (by omega)
  refine step (one false) (fun _ _ => ?_) (by omega)
  split; exacts [few_le (one true) (by omega), done trivial]
theorem few_made {X : Type} {P : Committed N X} (plain : Plain P) {a n} (trees : ∀ shape ∈ [P.anchor.2, P.copy.2], ∀ leaves, Few (shape.build leaves) a Any) (s) {q : P.Prover}
    (b : ∀ u v second t trees file, Few ((q.attempts s u v second).2.run t trees file) n Any) : Few (P.release s q) (2 * a + 2 * n + 7) fun r => ∀ c, Few (r.statement c) 2 Any := by
  simp only [Committed.release, Committed.fileHashes, plain.2.2, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, levels_one]
  exact step (trees _ (.head _) _) (fun _ _ => step (trees _ (.tail _ (.head _)) _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_point ..) (fun _ _ => step (few_seal ..) (fun _ _ =>
    step (few_commitment _ plain.2.2.1 _) (fun _ _ => step (few_tries (b _ _) ..) (fun _ _ => done fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
variable {W G V : Type} {p : Protocol W G V} {q : p.Prover} {n} (b : ∀ s u v second t trees file, Few ((q.attempts s u v second).2.run t trees file) n Any)
theorem few_seals (names : ℕ → Bytes) : Few ((List.range p.slots).mapM fun slot => p.seals (q.seat slot) (names slot)) (p.slots * 4) (·.length = p.slots) := by
  have := few_mapM (c := 4) (l := List.range p.slots) (f := fun slot => p.seals (q.seat slot) (names slot)) fun _ _ => by
    unfold Protocol.seals; split; exacts [⟨four_pos, fun _ => ⟨three_pos, fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩⟩⟩, ⟨four_pos, fun _ => ⟨three_pos, fun _ => ⟨two_pos, fun _ => trivial⟩⟩⟩]
  rwa [List.length_range] at this
include b
theorem few_writeOn (l both s seals retry) : Few (writeOn p l both s q seals retry) (2 * seals.length + 2 * n + 6) Any :=
  step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ e => step (few_levels ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ =>
    step (few_tries (b _ _ _) ..) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
theorem few_proveOn (l both s) : Few (proveOn p l both s q) (6 * p.slots + 2 * n + 6) Any :=
  step (few_seals _) (fun _ e => step (few_writeOn b ..) (fun _ _ => done trivial) (by simp only [List.length_map]; omega)) (by omega)
theorem few_prove {c : p.Committers} {a} (made : Few (p.release c) a fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any) (files : p.model.publicFiles = []) (names) :
    Few (p.prove c q names) (a + p.randomString.length + 6 * p.slots + 2 * n + 8) Any := by
  unfold Protocol.prove Protocol.writeBatch
  refine step (few_seals _) (fun seals long => step (P := Any) ?_ (fun _ _ => done trivial) le_rfl) (by omega)
  refine step made ?_ (by omega)
  rintro ⟨model, guard⟩ ⟨few, few'⟩
  refine step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => step (few_levels ..) (fun _ _ => step (few_files _ (by simp [files])) (fun _ _ => step (few _) (fun _ _ =>
      step (few' _) (fun _ _ => step (few_strings _) (fun _ _ => step (few_tries (b _ _ _) ..) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals simp only [List.length_map] at *; omega
end
/-- A bound on the queries of a start or a turn. -/
def turn (sizes : ProverSizes) (once asks : ℕ) : ℕ := 16 * once + 2 * asks + 64 * sizes.slots + 64
namespace Life
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {A : Life Report Tail} {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks)
include good
theorem quiet : A.honest.sample.QueryBound 0 ∧ ∀ m, (A.honest.seededTape m).QueryBound 0 := ⟨withSalts_noQuery good.small.draws.1 .., fun m => withSalts_noQuery (good.small.draws.2 m) ..⟩
theorem few_attempts (c x t r s z second u trees file) : Few ((A.attempts c x t r s z second).2.run u trees file) once Any := few_run (((good.neat c x t r.1 s).choose_spec.2 _).2 second).2.2 ..
theorem few_one (c x t o s σ) : Few ((filled (A.part c)).salted.release s ((A.prover c x t o s).salted σ)) (4 * once + 7) fun r => ∀ c, Few (r.statement c) 2 Any :=
  have k := good.plain.2.2.2 c
  few_le (few_made (P := (filled (A.part c)).salted) k.1 (fun u m => (k.2.2.2 u m).2.2) s fun _ _ second => few_run (((good.neat c x t o s).choose_spec.2 _).2 second).2.2 _) (by omega)
theorem few_kept (x μ r) : Few (A.made x μ r) (9 * once + 14) Any :=
  have := good.plain.2.1
  step (few_strings _) (fun _ _ => step (few_one good ..) (fun _ _ => step (few_one good ..) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
theorem begin_asks (x μ) : (A.begin x μ).QueryBound (9 * once + 14) := Nat.zero_add (9 * once + 14) ▸ ManyProofsKit.qb_bind (quiet good).1 fun _ => qb_done (FewAlg.queryBound (few_kept good ..)) _
theorem few_copied (c x r s) : Few (A.copied c x r s) (once + 1) Any := step (((good.plain.2.2.2 c).2.2.2 _ (.tail _ (.head _))).2.2 _) (fun _ _ => step (few_hash _) (fun _ _ => done trivial) (by omega)) (by omega)
theorem few_thin (c x t r s z τ sealed) : Few (A.thin c x t r s z τ sealed) (2 * once + 2) Any :=
  step (few_copied good ..) (fun _ _ => step (few_commitment _ (good.plain.2.2.2 c).1.2.2.1 _) (fun _ _ =>
    step ((few_along τ _ _ _ 0 once ⟨[], 0, []⟩ [] [] (few_attempts good ..)).1 []) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
theorem few_online (m x r t texts s u v second a trees file) : Few (((A.honest.strategy m x r t texts).attempts s u v second).2.run a trees file) asks Any := few_run ((good.turn m x r.1 t.1 texts).2 s u v second).2 ..
theorem service_asks (x y σ) : (∀ m r, ((A.service x y).batch σ m r).QueryBound (turn sizes once asks)) ∧ ∀ t a, ((A.service x y).part σ t a).QueryBound 0 := by
  refine ⟨fun m _ => ?_, fun _ _ => qb_done (Node.part_quiet ..) _⟩
  obtain _ | m := m; · trivial
  simp only [service]; split; split; swap; · trivial
  have : (A.protocol m).slots ≤ _ := (good.small.slots m).2
  exact qb_mono _ (ManyProofsKit.qb_bind ((quiet good).2 m) fun _ => qb_done (FewAlg.queryBound (few_proveOn (few_online good m x _ _ _) ..)) _) (by unfold turn; dsimp only at this ⊢; omega)
theorem draft_asks (kept r m) : (A.draft kept r m).QueryBound (turn sizes once asks) :=
  have : (A.Q m).slots ≤ _ := (good.small.slots m).2
  qb_mono _ (ManyProofsKit.qb_bind ((quiet good).2 m) fun _ => ManyProofsKit.qb_bind (Twin2.drawList_quiet ..) fun _ => qb_done (FewAlg.queryBound (few_le (few_writeOn (few_online good m _ _ _ _) ..)
    (show _ ≤ turn sizes once asks by simp only [turn, List.length_map, List.length_range]; omega))) _) (by omega)
omit good in
theorem bitCheck_quiet {B : Node Report} (σ t told) : (B.bitCheck σ t told).QueryBound 0 := by
  unfold Node.bitCheck
  split; swap; · trivial
  split; iterate 2 trivial
  exact qb_done (Twin2.quiet_bind (fun _ => qb_done (Twin2.drawList_quiet ..) _) _ (Twin2.drawList_quiet ..)) _
theorem program_asks (y σ) : (∀ m r a, ((A.program y).batch σ m r a).QueryBound (turn sizes once asks)) ∧ ∀ t a b, ((A.program y).part σ t a b).QueryBound 0 := by
  refine ⟨fun m _ a => ?_, fun _ _ _ => qb_done (qb_done (bitCheck_quiet ..) _) _⟩
  obtain _ | m := m; · trivial
  obtain _ | a := a; · trivial
  simp only [program]; split; split; exacts [qb_done (draft_asks good ..) _, trivial]
end Life
end FlashProve.Compiler.Kits
