-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.ParametersEq
import Proofs.Checks.PlacementEq
open Statements
noncomputable section
namespace Check
open KL.Ends (Lineup Player)
/-- One set of checked files. -/
structure One where
  contents : KL.Final.PublicFiles
  accepted : contents.Accepted
  listed : contents.Listed
  model : LanguageModel
/-- The page's parameters with the implementation's placements. PlacementEq proves that each replaced field is the page's, at the corresponding placement. -/
def atSourcePlaces (F : KL.Final.PublicFiles) (model : LanguageModel) : Parameters :=
  { Statements.Before.parametersOf F model with
    BatchLayout := F.Places, Admitted := fun p l => F.Admitted p (l.map fun r => ⟨0, 0 :: r.prompt, r.output⟩), describe := (F.kernel.describe ·, []), index := none
    arrays := fun p string i => if i ∈ F.kernel.batch.book.base then F.kernel.feed string (F.kernel.batchData p) i else 0
    clientArrays := F.kernel.input, bitsArrays := F.kernel.reading }
def One.parameters (files : One) : Parameters := atSourcePlaces files.contents files.model
def One.weightsOf (files : One) (w : files.parameters.weights.Secret) : files.contents.Weights := ⟨arrayOf w.1, KL.clip_clip _ _, w.2⟩
variable (files : One)
/-- The files have one function, and it is the named model on texts of its tokens. -/
structure Names (P : Player) : Prop where
  one : files.contents.functions = [P]
  tokens : files.model.tokens = P.ends.vocabulary
  first : files.model.firstToken = P.ends.start
  plain : ∀ W, P.sampler W = .plain P.ends.vocabulary (P.logits W)
variable {files} {P : Player}
/-- Sized and question are the implementation's theorems KL.Final.Proof.facts and KL.Final.Proof.question. -/
theorem wellFormed_eq (N : Names files P) (sized : KL.Single.Sized files.contents.schedules files.contents.layout) (question : files.contents.schedules.terms.question ≠ 0) (x y) :
    files.parameters.WellFormed x y ↔ files.contents.WellFormed x y := by
  have t := sized.2.2 P (by rw [show KL.Bridge.pair _ _ = [P] from N.one]; exact .head _)
  have v : files.parameters.tokens = files.contents.schedules.terms.vocabulary := N.tokens.trans (congrArg (·.vocabulary) t)
  have s : files.parameters.firstToken = files.contents.schedules.terms.start := N.first.trans (congrArg (·.start) t)
  exact PlacementEq.wellFormed_eq ⟨files.contents, files.accepted, files.listed⟩ files.model v s x y
theorem valid_eq (b : SameBlake) (N : Names files P) (sized : KL.Single.Sized files.contents.schedules files.contents.layout) (question : files.contents.schedules.terms.question ≠ 0)
    (w : files.parameters.weights.Secret)
    (same : ∀ text : List ℕ, (∀ u ∈ text, u < files.model.tokens) → files.model.logits (files.weightsOf w).tensors text = P.logits (files.weightsOf w).tensors text) (x y) :
    files.parameters.ValidOutput w x y ↔ files.contents.ValidOutput (files.weightsOf w) x y := by
  have format : ∀ (F : KL.Final.PublicFiles) (w : F.Weights), (KL.Bridge.pairMeaning F.schedules F.layout).Format w.1 := by
    rintro ⟨_, _ | _, _⟩ w; exacts [w.2.2, w.2.2.1]
  have zero : files.contents.layout.branch (files.weightsOf w).1 = 0 := by
    obtain ⟨_, m, -⟩ := (format _ (files.weightsOf w)).1.1
    rw [show KL.Bridge.pair _ _ = [P] from N.one] at m
    exact Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 m).1
  have fn : (files.weightsOf w).function = some P := by rw [KL.Final.PublicFiles.Weights.function, zero, N.one]; rfl
  have lg : files.parameters.logits w = files.model.logits (files.weightsOf w).tensors := by
    refine congrArg files.model.logits ((tensors_eq ..).trans ?_)
    rw [KL.Final.PublicFiles.Weights.tensors, KL.Bridge.Layout.at, zero]
    cases files.contents.layout.laid <;> rfl
  unfold Parameters.ValidOutput KL.Final.PublicFiles.ValidOutput
  rw [← wellFormed_eq N sized question]
  refine and_congr_right fun well => ?_
  simp only [fn, Option.mem_def, Option.some.injEq, exists_eq_left', meets_eq, gap_eq b, N.plain, lg]
  refine iff_of_eq (congrArg _ (funext fun t => ?_))
  simp only [KL.Ends.Request.gaps, KL.Ends.Sampler.plain]
  rw [same ((KL.Ends.request x y).text.take (t + 1)) fun u m => well.2.2.2.2.2.2.1 u (List.mem_of_mem_take m), show files.parameters.tokens = _ from N.tokens]

/-! The verifiers. -/
theorem leaf_eq (s b) : entriesOf 16 s b = KL.readLeaf s b := within_clip fun l _ => by rw [flat_eq, number_eq_old]; rfl
theorem points_eq (b : Bytes) : entriesOf 16 [1] (b.take 32) = KL.readLeaf [1] b := within_clip fun l h => by
  obtain _ | ⟨le, _⟩ := h
  rename_i a _ _
  rw [number_eq_old]; refine congrArg (fun x => ((number_old x : ℕ) : Scalar)) ?_
  interval_cases a <;> simp [flat_eq, KL.flat, KL.volume, List.take_take, List.drop_take]
theorem batch_eq (p : files.parameters.BatchLayout) (second string index index') (spare : files.contents.kernel.index.spare ≤ files.contents.kernel.guard.rows)
    (runs : (KL.run files.contents.kernel.config (files.contents.kernel.online second) files.contents.kernel.begin).isSome) :
    erase (fun h : Held => (second, h.1, h.2)) (files.parameters.verifier p second string index index' []) = (files.contents.kernel.at string).proofBatch p second index index' := by
  refine (run_eq files.contents.kernel.config files.contents.kernel.toGround _ (fun σ ρ => (second, σ, ρ)) _ _ (files.parameters.start p string index index' []).1 0 runs).trans ?_
  refine congrArg (KL.verifier files.contents.kernel.config files.contents.kernel.toGround _ _ _ · 0) (funext fun i => ?_)
  have r : files.parameters.safeguard.rows + files.parameters.safeguard.spareRows = files.contents.kernel.guard.rows := Nat.sub_add_cancel spare
  simp only [Parameters.start, withDomain, knownArrays, Function.update_apply, points_eq, r, KL.Guarded.seenBoth, KL.System.seenBatch, KL.System.seen]
  simp only [leaf_eq]
  by_cases h0 : i = 0
  · subst h0; exact within_clip fun l _ => domain_eq _
  by_cases h2 : i = 2; · subst h2; rfl
  by_cases h3 : i = 3; · subst h3; rfl
  by_cases h9 : i = 9; · subst h9; rfl
  by_cases h10 : i = 10; · subst h10; rfl
  simp only [if_neg h0, if_neg h2, if_neg h3, if_neg h9, if_neg h10]; rfl
theorem once_start (S : KL.System HashCore.F128.p128) (pt : S.pt = KL.Word.point) (spare) (le : spare ≤ S.rows) (condition arrays frame string point answer sample bound)
    (new : (S.near false).isSome → KL.indexZ ∉ S.once.book.base ∧ KL.readLeaf [1] (List.drop (List.length bound - 32) bound) = entriesOf 16 [1] sample) :
    ((Statements.Before.formatOf S spare condition arrays frame).start string point answer sample).1 =
      KL.System.seen { S with onceData := arrays string, bound } false (arrays string) (KL.samplePoints _ point) (KL.readLeaf [1, S.rows - 1] answer) := by
  have r : (Statements.Before.formatOf S spare condition arrays frame).rows + (Statements.Before.formatOf S spare condition arrays frame).spareRows = S.rows := Nat.sub_add_cancel le
  funext i
  simp only [CommitmentFormat.start, withDomain, knownArrays, Function.update_apply, r, leaf_eq, KL.System.seen]
  refine if_congr .rfl (within_clip fun l _ => (domain_eq _).trans (congrFun pt.symm _)) (if_congr .rfl rfl (if_congr .rfl ?_ ?_))
  · funext l; unfold KL.readLeaf KL.samplePoints KL.clip
    refine if_ctx_congr .rfl (fun h => ?_) fun _ => rfl
    obtain _ | ⟨_, _⟩ := h
    simp [KL.flat, KL.volume]; rfl
  · rw [KL.System.beyond_eq, CommitmentFormat.arraysAt]
    show (ite (((S.near false).map fun _ => frame).isSome = true) _ _ : Arrays Scalar) i = if i ∈ S.once.book.base then _ else if i = KL.indexZ ∧ (S.near false).isSome then _ else _
    rw [Option.isSome_map]
    by_cases has : (S.near false).isSome; swap
    · simp only [has, Bool.false_eq_true, if_false, and_false]; rfl
    obtain ⟨a, b⟩ := new has
    rw [if_pos has]
    by_cases z : i = KL.indexZ
    · subst z; rw [if_neg a, if_pos ⟨rfl, has⟩]; exact b.symm
    · rw [Function.update_of_ne (show i ≠ 2 ^ 24 from z), if_neg (fun k : _ ∧ _ => z k.1)]; rfl
theorem once_sample (S : KL.System HashCore.F128.p128) (spare) (le : spare ≤ S.rows) (condition arrays frame linking second) :
    (Statements.Before.formatOf S spare condition arrays frame).sample linking second = fun h : Held => S.index (S.tie linking second) h.1 := by
  have r : (Statements.Before.formatOf S spare condition arrays frame).rows + (Statements.Before.formatOf S spare condition arrays frame).spareRows = S.rows := Nat.sub_add_cancel le
  have bx : ∀ s, indicesWithin s = KL.box s := fun s => by induction s <;> simp [indicesWithin, KL.box, *]
  funext h; simp only [CommitmentFormat.sample, r, bytesOf, bx]; rfl
/-- All steps of a one-time proof, at the point of an index if there is one. -/
theorem once_run (S : KL.System HashCore.F128.p128) (pt : S.pt = KL.Word.point) (spare) (le : spare ≤ S.rows) (condition arrays frame linking second string point answer sample bound)
    (runs : (KL.run (S.cfg false) (S.tie linking second).moves (S.start false)).isSome)
    (new : (S.near false).isSome → KL.indexZ ∉ S.once.book.base ∧ KL.readLeaf [1] (List.drop (List.length bound - 32) bound) = entriesOf 16 [1] sample) :
    let F := Statements.Before.formatOf S spare condition arrays frame; let R := (F.proof linking second).schedule
    erase (F.sample linking second) (R.run R.steps 0 (F.start string point answer sample)) =
      KL.System.proofOnce { S with onceData := arrays string, bound } (S.tie linking second) point answer := by
  intro F R
  rw [once_sample S spare le]
  refine (run_eq (S.cfg false) S.toGround _ (fun σ _ => S.index (S.tie linking second) σ) _ _ (F.start string point answer sample).1 0 runs).trans ?_
  exact congrArg (KL.verifier (S.cfg false) S.toGround _ _ _ · 0) (once_start S pt spare le condition arrays frame string point answer sample bound new)
theorem once_eq (S : KL.System HashCore.F128.p128) (pt : S.pt = KL.Word.point) (spare) (le : spare ≤ S.rows) (condition arrays frame linking second string point answer sample)
    (runs : (KL.run (S.cfg false) (S.tie linking second).moves (S.start false)).isSome) (plain : S.near false = none) :
    erase ((Statements.Before.formatOf S spare condition arrays frame).sample linking second) ((Statements.Before.formatOf S spare condition arrays frame).verifier linking second string point answer sample) =
      KL.System.proofOnce { S with onceData := arrays string } (S.tie linking second) point answer := by
  rw [CommitmentFormat.verifier, if_neg (by simp [Statements.Before.formatOf, plain])]
  exact once_run S pt spare le condition arrays frame linking second string point answer sample S.bound runs (by simp [plain])
end Check
