-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsToyRun.lean: kept releases serve and draft as the copy on an empty anchor does, but for the files of the proofs; that copy hides when its salts are shown. -/
import KL.KitsToy
import KL.KitsShared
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
local notation "RA" => RandomizedOracleAlgorithm
open Function
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail]
def reset (W : Bool → Bytes) (f : ProofFiles) : ProofFiles := { f with weights := W false, safeguardWeights := W true }
def resetFile (W : Bool → Bytes) (f : (Ride.Linked Unit Unit).BatchFile) : (Ride.Linked Unit Unit).BatchFile := f.map (Sum.map (Prod.map (reset W) id) id)
def Life.Kept.at (y : Life.Kept) (c : Bool) : Release ℕ := bif c then y.2.2 else y.2.1
/-- The salts of an anchor and a seal that hold nothing. -/
def pair : RA (Bytes × Bytes) := (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => .done (a, b)
def written (x y : Bytes × Bytes) (σ : Salts) : Salts := update (update (update (update σ (0, 0, 0) x.1) (0, 1, 0) x.2) (4, 0, 0) y.1) (4, 1, 0) y.2
theorem written_half (x : Bool → Bytes × Bytes) (σ c) : let τ := half c (written (x false) (x true) σ); τ (0, 0, 0) = (x c).1 ∧ τ (0, 1, 0) = (x c).2 ∧ ∀ n ∈ [1, 2], ∀ i, τ (n, i) = half c σ (n, i) := by
  cases c <;> simp [half, written, KL.upper, update_apply]
theorem written_law {trees leaves} (two : 2 ≤ trees ∧ 2 ≤ leaves) : saltLaw trees leaves 32 = (saltLaw trees leaves 32).bind fun σ => (lawOf pair).bind fun x => (lawOf pair).map (written x · σ) := by
  have k g (u : g < 8) t (v : t < 2) : saltLaw trees leaves 32 = (saltLaw trees leaves 32).bind fun σ => (lawOf (drawBytes 32)).map (update σ (g, t, 0)) :=
    (tableOver_fresh (mem_indices u (v.trans_le two.1) (by omega : 0 < leaves))).trans (by rw [ite_self]; rfl)
  conv_lhs => rw [k 4 (by omega) 1 (by omega), k 4 (by omega) 0 (by omega), k 0 (by omega) 1 (by omega), k 0 (by omega) 0 (by omega)]
  simp only [pair, lawOf, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, written]
theorem pair_quiet : pair.QueryBound 0 := fun _ _ => trivial
theorem pair_long {h x} (m : x ∈ (pair.run h).support) : x.1.length = 32 ∧ x.2.length = 32 := by
  have one {a} (m : a ∈ ((drawBytes 32).run h).support) : a.length = 32 := by
    obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 u; simp [littleEndian]
  obtain ⟨_, u, v⟩ := mem_bind m; obtain ⟨_, w, rfl⟩ := mem_map_run v; exact ⟨one u, one w⟩
theorem written_long {x y σ} (a : x.1.length = 32 ∧ x.2.length = 32) (b : y.1.length = 32 ∧ y.2.length = 32) (long : ∀ i, (σ i).length = 32) (c i) : (half c (written x y σ) i).length = 32 := by
  have all i : (written x y σ i).length = 32 := by simp only [written, update_apply]; split_ifs <;> simp [*]
  cases c <;> exact all _
namespace Fixed
variable {A : Life Report Tail} (F : Fixed A) (h : Hash) (b : Bool)
def made (r : A.T.Randomness × Salts) (c : Bool) : Release ℕ := ((toy (A.part c)).salted.release ((drawString A.pieces).evaluate h) ((F.prover b c r.1).salted (half c r.2))).evaluate h
def Tie (y : A.Begun) (r : A.T.Randomness × Salts) : Prop := r.1 = y.1.1 ∧ y.2.1 = (drawString A.pieces).evaluate h ∧ ∀ c, ∃ C tree head result p p', (head ++ result.1).length = 66 + (A.part c).indexLength ∧
  y.2.at c = released (A.part c) C tree head result p ∧ F.made h b r c = released (A.part c) C tree head result p'
theorem made_eq (m r) : ((F.protocol m).salted.release (F.honest.committers m b r)).evaluate h = (F.made h b r false, F.made h b r true) := by
  simp only [Protocol.release, evaluate_bind, evaluate_pure]; rfl
/-- The start, on given salts. -/
def begin (κ : Bool → Bytes × Bytes) : RA (Commitment × List ProofFiles × A.T.Randomness × Salts) := A.honest.sample.bind fun r => let r := (r.1, written (κ false) (κ true) r.2)
  (F.honest.release A.bare.first b r).asExperimentStep.bind fun y => .done (y.1, y.2, r)
def fileOf (p : List ProofFiles) (c : Bool) : Bytes := let f := p.headD CodeToy.Argument.noFiles; bif c then f.safeguardWeights else f.weights
def read (A : Life Report Tail) (p : List ProofFiles) (c : Bool) : Bytes × Bytes := let f := (fileOf p c).drop (66 + (A.part c).indexLength); (f.take 32, (f.drop 32).take 32)
variable {F h b} {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks)
include good
theorem shown_eq (r) : (F.honest.release A.bare.first b r).evaluate h = ((F.made h b r false).commitment, Life.Kept.files ([], F.made h b r false, F.made h b r true)) := by
  simp only [Strategies.release, evaluate_bind, evaluate_pure, (good.plain.2.2.2 false).1.2.2.2]; rw [made_eq]; rfl
theorem long {r} (m : r ∈ (A.honest.sample.run h).support) (i) : (r.2 i).length = 32 := (length_tableOver (mem_withSalts.1 (always_of_quiet h (Life.quiet good).1 m)).2).trans (ite_self _)
theorem begin_law {N X : Type} {draw : PMF N} (set : N → (Bool → Bytes × Bytes) → N) (get : N → Bool → Bytes × Bytes) (back : ∀ ν κ, get (set ν κ) = κ)
    (law : draw = (lawOf pair).bind fun x => (lawOf pair).bind fun y => draw.map (set · fun c => bif c then y else x)) (f : _ → N → X) : (draw.bind fun ν => ((F.begin b (get ν)).run h).map (f · ν)) =
    (A.honest.sample.run h).bind fun r => let y := (F.honest.release A.bare.first b r).evaluate h; draw.map fun ν => f (y.1, y.2, r) (set ν (read A y.2)) := by
  conv_lhs => rw [law]
  simp only [begin, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, show A.honest.sample.run h = _ from (run_quiet h (fun _ _ => false) _ (Life.quiet good).1).trans (drawn_withSalts ..)]
  conv_rhs => rw [written_law good.within.two]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, back, cond]
  simp only [PMF.bind_comm draw]
  simp only [PMF.bind_comm (lawOf pair) (lawOf A.bare.sample)]
  simp only [PMF.bind_comm (lawOf pair) (saltLaw ..)]
  refine congrArg _ (funext fun o => bind_on fun σ m => bind_on fun x u => bind_on fun y v => congrArg _ (funext fun ν => congrArg (fun κ => PMF.pure (f _ (set ν κ))) (funext fun c => ?_)))
  have k := written_half (fun c => bif c then y else x) σ c
  obtain ⟨head, rest, p, q⟩ := (F.release_eq good b c (o, written x y σ) ((drawString A.pieces).evaluate h) h _ (fun _ _ _ => rfl) (written_long (pair_long u) (pair_long v) (fun _ => (length_tableOver m).trans (ite_self _)) c)).1
  have e : fileOf ((F.honest.release A.bare.first b (o, written x y σ)).evaluate h).2 c = _ := (by rw [shown_eq good]; cases c <;> rfl : _ = (F.made h b (o, written x y σ) c).weightsFile).trans q
  have l : (bif c then y else x).1.length = 32 ∧ (bif c then y else x).2.length = 32 := by cases c; exacts [pair_long u, pair_long v]
  erw [k.1, k.2.1] at e
  simp only [read, e, List.drop_left' p, List.take_left' l.1, List.drop_left' l.1, List.take_left' l.2]; cases c <;> rfl
variable {y : A.Begun} {r} (tie : F.Tie h b y r)
include tie
theorem write_eq (m t texts seals retry) : (writeOn (A.protocol m) A.lengths y.2.2 y.2.1 (A.honest.strategy m (F.secret b) y.1 t texts) seals retry).evaluate h =
    Prod.map (reset (y.2.at · |>.weightsFile)) id (((F.protocol m).salted.writeBatch (F.honest.committers m b r) (F.honest.strategy m b r t texts) seals retry).evaluate h) := by
  obtain ⟨⟨o, σ⟩, s, u, v⟩ := y; obtain ⟨o', σ'⟩ := r; obtain ⟨p, q, k⟩ := tie; cases p; cases q
  obtain ⟨_, _, _, _, _, _, l, p, e⟩ := k false; obtain ⟨_, _, _, _, _, _, l', q, e'⟩ := k true; cases p; cases q
  rw [Protocol.writeBatch, evaluate_bind, made_eq, e, e']
  simp only [writeOn, evaluate_bind, evaluate_pure, Committed.fileHashes, (good.plain.2.2.2 false).1.2.2.1, List.mapM_nil, released, statementOf, Life.lengths, List.take_left' l, List.take_left' l',
    List.flatten_nil, List.append_nil]
  rfl
theorem prove_eq (m t texts) : (proveOn (A.protocol m) A.lengths y.2.2 y.2.1 (A.honest.strategy m (F.secret b) y.1 t texts)).evaluate h =
    Prod.map (reset (y.2.at · |>.weightsFile)) id ∘ (F.honest.prove m b r t texts fun _ => zeros).evaluate h := by
  have := write_eq good tie m t texts
  obtain ⟨⟨o, σ⟩, s, u, v⟩ := y; obtain ⟨o', σ'⟩ := r; cases tie.1
  simp only [proveOn, Strategies.prove, Protocol.prove, evaluate_bind, evaluate_pure, this]
  rfl
omit tie good
def Serves (F : Fixed A) (y : A.Begun) (r : A.T.Randomness × Salts) (σ : (A.service F.x A.any).State) (σ' : (F.node.service false).State) : Prop :=
  ∃ t a, σ = (y.2, t, none, y.1, List.map (Prod.map (reset (y.2.at · |>.weightsFile)) id) a) ∧ σ' = (t, none, r, a)
def Drafts (F : Fixed A) (y : A.Begun) (r : A.T.Randomness × Salts) (σ : (A.program A.any).State) (σ' : F.node.program.State) : Prop :=
  ∃ L t a, σ = (y.2, L, t, (none, y.1), List.map (Prod.map (fun d => { d with files := reset (y.2.at · |>.weightsFile) d.files }) id) a) ∧ σ' = (L, t, (none, r), a)
theorem serves_part (σ σ' t a) (k : F.Serves y r σ σ') : Lift (((A.service F.x A.any).part σ t a).run h) (((F.node.service false).part σ' t a).run h)
    (fun c u v => u.1 = v.1.map (Prod.map (reset (y.2.at · |>.weightsFile)) id) ∧ F.Serves y r u.2 v.2 ∧ c = 0) 0 := by
  obtain ⟨l, a, rfl, rfl⟩ := k
  simp only [Life.service, Node.part_eq]
  refine .pure ⟨?_, ⟨_, _, rfl, rfl⟩, rfl⟩
  simp only [Ride.look, List.getElem?_map]; cases batchAt l t <;> rfl
theorem drafts_part (σ σ' t a x) (k : F.Drafts y r σ σ') : Lift (((A.program A.any).part σ t a x).run h) ((F.node.program.part σ' t a x).run h)
    (fun c u v => u.1 = v.1.map (Prod.map (reset (y.2.at · |>.weightsFile)) id) ∧ F.Drafts y r u.2 v.2 ∧ c = 0) 0 := by
  obtain ⟨L, l, a, rfl, rfl⟩ := k
  simp only [Life.program, Node.program, Node.bitCheck]
  obtain _ | j := batchAt l t <;> obtain _ | x := x
  iterate 3 exact .pure ⟨rfl, ⟨_, _, _, rfl, rfl⟩, rfl⟩
  simp only [List.getElem?_map]
  rcases a[j]? with _ | ⟨d, _ | _⟩
  on_goal 2 =>
    simp only [Option.map, Prod.map, id, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, ⟨_, _, _, by rw [List.map_set]; rfl, rfl⟩, rfl⟩
  all_goals exact .pure ⟨rfl, ⟨_, _, _, rfl, rfl⟩, rfl⟩
include good
theorem serves_batch (tie : F.Tie h false y r) (σ σ' m l) (k : F.Serves y r σ σ') : Lift (((A.service F.x A.any).batch σ m l).run h) (((F.node.service false).batch σ' m l).run h)
    (fun c u v => u.1 = resetFile (y.2.at · |>.weightsFile) v.1 ∧ u.2.1 = v.2.1 ∧ F.Serves y r u.2.2 v.2.2 ∧ c = 0) 0 := by
  obtain ⟨t, a, rfl, rfl⟩ := k
  simp only [Life.service, Node.service, LinkingService.within]
  obtain _ | m := m
  · erw [if_neg (show ¬ LinkBudget.Allows ⟨0, _⟩ t none from Nat.not_lt_zero _)]; exact .pure ⟨rfl, rfl, ⟨_, _, rfl, rfl⟩, rfl⟩
  dsimp only; split; swap; · exact .pure ⟨rfl, rfl, ⟨_, _, rfl, rfl⟩, rfl⟩
  simp only [Honest.linkingService, Service.linking, Honest.service, Option.elim, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine .both fun tape _ => ?_
  erw [prove_eq good tie]
  exact .pure ⟨rfl, rfl, ⟨_, _, by rw [List.map_append]; rfl, rfl⟩, rfl⟩
theorem drafts_batch {x y' z w} (fine : F.node.Good x y' z w) (tie : F.Tie h true y r) (σ σ' m l l') (k : F.Drafts y r σ σ') : let told := (A.node.tells F.x ⟨m, l'⟩).1
    Lift (((A.program A.any).batch σ m l told).run h) ((F.node.program.batch σ' m l told).run h) (fun c u v => u.1 = resetFile (y.2.at · |>.weightsFile) v.1 ∧ u.2.1 = v.2.1 ∧ F.Drafts y r u.2.2 v.2.2 ∧ c = 0) 0 := by
  obtain ⟨L, t, a, rfl, rfl⟩ := k
  simp only [Life.program, Node.program, Node.turn]
  obtain _ | m := m
  · erw [if_neg (show ¬ LinkBudget.Allows ⟨0, _⟩ t none from Nat.not_lt_zero _)]; exact .pure ⟨rfl, rfl, ⟨_, _, _, rfl, rfl⟩, rfl⟩
  simp only [Node.tells, Prod.map]; split; swap; · exact .pure ⟨rfl, rfl, ⟨_, _, _, rfl, rfl⟩, rfl⟩
  have e : (A.draft y.2 y.1 m).run h = ((F.node.core.draft (none, r) m).run h).map fun d => { d with files := reset (y.2.at · |>.weightsFile) d.files } := by
    erw [run_unasked ((Avoids.quiet (fine.form.draws.2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step
      ((Node.before fine (Node.unsealed (A := F.node)).1 (Node.unsealed (h := h)).2 ..).2 _ _ _ _)).map _)]
    simp only [Life.draft, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
    erw [write_eq good tie]
    obtain ⟨⟨o, σ⟩, s, u, v⟩ := y; obtain ⟨o', σ'⟩ := r; cases tie.1
    simp only [Option.map, Option.isNone, Bool.false_eq_true, and_false, if_false]; rfl
  simp only [Ride.run_map, e, PMF.map_comp]
  exact .maps fun _ _ => ⟨rfl, rfl, ⟨_, _, _, by rw [List.map_append]; rfl, rfl⟩, rfl⟩
end Fixed
end FlashProve.Compiler.Kits
