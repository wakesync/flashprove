-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.TopRules
open Statements
noncomputable section
namespace Top
open Check HashCore.F128
/-- A tape of the implementation, as a tape of the page. -/
def tapeOf {n m : ℕ} (t : KL.Tape p128 n m) : RandomTape := fun i j =>
  if h : i < n ∧ j < m then ((t ⟨i, h.1⟩ ⟨j, h.2⟩).1, (t ⟨i, h.1⟩ ⟨j, h.2⟩).2.toNat) else 0
theorem array_eq {n m : ℕ} (t : KL.Tape p128 n m) (i shape) (v : KL.volume shape ≤ m) : (tapeOf t).array i shape = KL.tapeLeaf t i shape := by
  refine within_clip (F := Scalar) fun l h => ?_
  have k := (KL.flat_lt h).trans_le v
  rw [flat_eq]; unfold tapeOf
  by_cases a : i < n
  · simp only [a, k, and_self, dite_true]
  · simp only [a, false_and, dite_false]; rfl
theorem bytes_eq (s) (a : List ℕ → Scalar) : bytesOf 16 s a = KL.writeLeaf (p := p128) s a := by unfold bytesOf; rw [box_eq]; rfl
theorem entries_eq (s b) : entriesOf 16 s b = KL.readLeaf (p := p128) s b := within_clip (F := Scalar) fun l _ => by rw [flat_eq, number_eq_old]; rfl

section
variable (S : KL.System p128) (spare : ℕ) (cond) (arrays : List Bytes → Arrays Scalar) (H : KL.Plans) (t : S.Drawn H)
  (pt : ∀ i, codePoint i = S.pt i) (hs : spare ≤ S.rows) (ht : S.tail ≤ S.code.len) (room : KL.volume [S.tail - 1, S.rows - 1] ≤ H.size)
include pt in
theorem dom_eq (σ) : withDomain σ 0 = KL.domLeaf S.toGround := (Function.update_self ..).trans (within_clip (F := Scalar) fun l _ => pt _)
include pt hs ht room
theorem encode_eq (line) (batch : Bool) (w : List ℕ → Scalar) : (Statements.Before.formatOf S spare cond arrays).encode (tapeOf t) line (S.codeAt batch).n w =
    (S.tailOf H t line, S.rowsOf (S.tailOf H t line) w, S.wordOf (S.tailOf H t line) w batch) := by
  have r : (Statements.Before.formatOf S spare cond arrays).rows + (Statements.Before.formatOf S spare cond arrays).spareRows = S.rows := Nat.sub_add_cancel hs
  have c : (Statements.Before.formatOf S spare cond arrays).tails + (Statements.Before.formatOf S spare cond arrays).columns = S.code.len := Nat.add_sub_cancel' ht
  have j (τ) : withTails S.tail S.code.len S.rows τ w = S.rowsOf τ w := within_clip (F := Scalar) fun _ _ => rfl
  simp only [CommitmentFormat.encode, r, c]
  rw [show (Statements.Before.formatOf S spare cond arrays).tails = S.tail from rfl, array_eq t line _ room, j, dom_eq S pt]
  exact congrArg (fun x => (_, _, x)) (within_clip (F := Scalar) fun _ _ => rfl)
theorem copy_eq (linking plan M tables string) : ((Statements.Before.formatOf S spare cond arrays).committer linking plan M tables (tapeOf t)).copy string =
    KL.column S.rows (S.wordOf (S.tailOf H t 1) (M string)) := by
  funext i
  show bytesOf 16 [S.rows - spare + spare - 1] (fun l => ((Statements.Before.formatOf S spare cond arrays).encode (tapeOf t) 1 (S.codeAt true).n (M string)).2.2 (i :: l)) = _
  rw [encode_eq S spare cond arrays H t pt hs ht room, Nat.sub_add_cancel hs, bytes_eq]; rfl
omit pt room in
theorem answer_eq (rows : 0 < S.rows) (W : List ℕ → Scalar) (point : Bytes) (hp : point.length ≤ 32) : (Statements.Before.formatOf S spare cond arrays).answer (fun r k => W [k, r]) point =
    KL.writeLeaf (p := p128) [1, S.rows - 1] (KL.answersF S.code S.rows (KL.samplePoints p128 point) W) := by
  have r : (Statements.Before.formatOf S spare cond arrays).rows + (Statements.Before.formatOf S spare cond arrays).spareRows = S.rows := Nat.sub_add_cancel hs
  have c : (Statements.Before.formatOf S spare cond arrays).tails + (Statements.Before.formatOf S spare cond arrays).columns = S.code.len := Nat.add_sub_cancel' ht
  have b : KL.box [1, S.rows - 1] = (List.range S.rows).map ([0, ·]) ++ (List.range S.rows).map ([1, ·]) := by
    simp [KL.box, Nat.sub_add_cancel rows, show List.range 2 = [0, 1] from rfl, ← List.map_eq_flatMap, Function.comp_def]
  have e (j r) (a : j ≤ 1) (m : r ∈ List.range S.rows) : KL.answersF (p := p128) S.code S.rows (KL.samplePoints p128 point) W [j, r] =
      ∑ k ∈ Finset.Ico S.code.skip S.code.len, W [k, r] * ((number ((point.drop (16 * j)).take 16) : ℕ) : Scalar) ^ k := by
    have := List.mem_range.1 m
    refine (if_pos (KL.In.pair a (by omega))).trans ?_
    rw [show KL.samplePoints p128 point [[j, r].headD 0] = _ from if_pos (KL.In.single a), number_eq_old, Finset.sum_Ico_eq_sum_range]; rfl
  simp only [CommitmentFormat.answer, CommitmentFormat.values, r, c, KL.writeLeaf, b, List.flatMap_append, List.flatMap_map]
  refine congrArg₂ _ (List.flatMap_congr fun r m => ?_) (List.flatMap_congr fun r m => ?_)
  · rw [e 0 r (by omega) m]; rfl
  · rw [e 1 r le_rfl m, List.take_of_length_le (by simp; omega)]; rfl
end

section
/-- The page's parameters with the implementation's placements. PlacementEq proves that each replaced field is the page's, at the corresponding placement. -/
def atSourcePlaces (F : KL.Final.PublicFiles) (model : LanguageModel) : Parameters :=
  { Statements.Before.parametersOf F model with
    BatchLayout := F.Places, Admitted := fun p l => F.Admitted p (l.map fun r => ⟨0, 0 :: r.prompt, r.output⟩), describe := (F.kernel.describe ·, []), index := none
    arrays := fun p string i => if i ∈ F.kernel.batch.book.base then F.kernel.feed string (F.kernel.batchData p) i else 0
    clientArrays := F.kernel.input, bitsArrays := F.kernel.reading }
variable (F : KL.Final.PublicFiles) (model : LanguageModel) (X : KL.Klv.Scrolls)
local notation "H" => X.plans F.schedules.pair
local notation "S" => F.kernel
local notation "Φ" => atSourcePlaces F model
theorem take_eq (b : Bytes) : entriesOf 16 [1] (b.take 32) = KL.readLeaf (p := p128) [1] b := within_clip (F := Scalar) fun l h => by
  obtain _ | ⟨le, _ | _⟩ := h; rename_i j
  rw [flat_eq, show KL.flat [1] [j] = j by simp [KL.flat, KL.volume], List.drop_take, List.take_take, min_eq_left (by omega), number_eq_old]; rfl
/-- Masks. The hypothesis is what the test of plans asks at a seal, with the numbers of made arrays being new. -/
theorem mask_eq (W : ((S).at []).Witnesses) (p x) (zero : W.model.branch x.1 = 0) (t : ((S).at []).Reel H) (own own' : Arrays Scalar)
    (ids : let plan := (H).plan true false 0; ∀ i ∈ KL.ids plan.maskBody, (i ∈ (S).config.own → own i = own' i) ∧
      (plan.randoms.lookup i).elim (i ∈ (S).batch.book.base ∨ i ∈ (S).config.own) fun q => i ∉ (S).config.own ∧ KL.volume q.2 ≤ (H).size) :
    bytesOf 16 (Φ).maskShape ((batchProgramOf F X).mask (tapeOf t) ((Φ).withOwn ((Φ).arrays p []) own)) = ((S).at []).sealed H W p x t own' := by
  rw [bytes_eq, KL.Guarded.sealed, zero]; refine congrArg _ ?_
  have same : (batchProgramOf F X).mask = let plan := (H).plan true false 0
      fun τ σ => definedArray (fun i => (plan.randoms.lookup i).elim (σ i) fun a => τ.array a.1 a.2) 0 plan.maskParams plan.maskBody := by
    exact mask_of _ _ (KL.PairPlans.begin F.schedules.pair false) _ _ _ _ _ rfl
  rw [same]; dsimp only
  set plan := (H).plan true false 0
  refine (defined_id (F := Scalar) (fun i => (plan.randoms.lookup i).elim ((Φ).withOwn ((Φ).arrays p []) own i) fun a => (tapeOf t).array a.1 a.2) 0 plan.maskParams plan.maskBody).trans ?_
  refine congrArg _ (funext fun l => KL.sumT_congr _ (fun i m => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl)
  obtain ⟨o, k⟩ := ids i m
  show (plan.randoms.lookup i).elim (if i ∈ (S).config.own then own i else if i ∈ (S).batch.book.base then _ else 0) _ = if i ∈ (S).config.own then own' i else (plan.randoms.lookup i).elim _ _
  generalize plan.randoms.lookup i = q at k
  cases q with
  | none => exact if_ctx_congr .rfl o fun n => if_pos (Or.resolve_right k n)
  | some q => exact (array_eq t _ _ k.2).trans (if_neg k.1).symm
end
end Top
