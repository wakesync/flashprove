-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the formats of the commit proofs state of the committed matrix. -/
import Prover.CommitProof
import Direct.FormatModel
import Direct.FormatGuard
import Direct.LaidFlat
import Direct.Relation
noncomputable section
namespace Readable.Direct
open Model
theorem exists_left {α β} {R : α → β → Prop} {l m a} (h : List.Forall₂ R l m) (k : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases k
  | cons p _ ih => rcases List.mem_cons.1 k with rfl | k; exacts [⟨_, .head _, p⟩, (ih k).imp fun _ => .imp_left (.tail _)]
theorem makes_each {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun b m => h b (.tail _ m)).bind fun _ q => .pure (.cons p q)
theorem makes_flat {α β γ} {l : List α} {f : α → V (List β)} {g : α → List γ} {R} (h : ∀ a ∈ l, Makes (f a) (List.Forall₂ R (g a))) : Makes (l.flatMapM f) (List.Forall₂ R (l.flatMap g)) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.flatMapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun b m => h b (.tail _ m)).bind fun _ q => .pure (List.rel_append p q)
variable [Setting]
abbrev plainly (oracles : List (List Shape × Kept)) : List (List Shape × Kept.V) := oracles.map fun q => (q.1, q.2.plain)
section
variable [M : Outline] (f : Frame) (oracles : List (List Shape × Kept))
/-- The tensors are those that the matrix w holds. -/
def Holding (numbers : List ℕ) (w : Values) (θ : Tabs F) : Prop := ∀ q ∈ oracles.zip numbers,
  θ q.2 = held q.1.1.length (limbsIn q.1.2 q.1.1 f.cards (f.length / f.cards) w)
/-- With some advice, the format holds just if the matrix meets C. -/
structure Stated (C : Values → Prop) (numbers : List ℕ) (x : Format.V) : Prop where
  (length : numbers.length = oracles.length) (apart : (x.advice :: numbers).Nodup) (kept : ∀ q ∈ oracles, q.1 ≠ [] ∧ q.2.stack = 0)
  fine : ∃ given, x.Fine given
  means : ∀ w θ, Holding f oracles numbers w θ → (x.Holds θ → C w) ∧ (C w → ∃ θ', (∀ i ≠ x.advice, θ' i = θ i) ∧ x.Holds θ')
def States (format : (String → Atom.V) → StateT Format.V V Unit) (C : Values → Prop) : Prop :=
  Makes (stateFormat.V (plainly oracles) format) fun y => Stated f oracles C y.1 y.2.2
variable {f oracles}
theorem holding_tensors {numbers w} (h : numbers.Nodup) : Holding f oracles numbers w (NumberedKept.tensors ((plainly oracles).zip numbers) f w) := fun q m => funext fun _ => by
  suffices ((plainly oracles).zip numbers).find? (·.2 = q.2) = some ((q.1.1, q.1.2.plain), q.2) by rw [NumberedKept.tensors, this]; rfl
  induction oracles generalizing numbers with
  | nil => cases m
  | cons o l ih =>
    obtain _ | ⟨i, numbers⟩ := numbers; · cases m
    rcases List.mem_cons.1 m with rfl | m; · simp
    rw [plainly, List.map_cons, List.zip_cons_cons, List.find?_cons_of_neg (by simpa using ne_of_mem_of_not_mem (List.of_mem_zip m).2 (List.nodup_cons.1 h).1 |>.symm)]
    exact ih h.of_cons m
/-- The tensor of an oracle with this shape and number. -/
def IsTensor (oracle : ℕ) (x : Shape × ℕ) (y : String × Atom.V) : Prop := y.1 = x.1.name ∧ y.2.Weight oracle ∧ y.2.axes = x.1.rows ++ x.1.columns ∧ y.2.part = x.2
theorem makes_weightsOf {shapes oracle} (bare : ∀ x ∈ shapes, ∀ a ∈ x.rows ++ x.columns, a.masks = []) : Makes (weightsOf.V shapes oracle) (List.Forall₂ (IsTensor oracle) shapes.zipIdx) :=
  makes_each fun x m => Makes.require.bind fun _ h => Makes.bind (Q := fun _ => True) (fun _ => Gives.fresh.mono fun _ _ _ _ => trivial) fun _ _ => .pure <| by
    have h := of_decide_eq_true h
    exact ⟨rfl, ⟨proper_of h.1 (bare _ (List.fst_mem_of_mem_zipIdx m)), rfl, rfl, by simp, _, _, rfl, by simpa using h.2⟩, rfl, rfl⟩
/-- What a format may use of its tensors. -/
structure WeightsNamed (oracles : List (List Shape × Kept)) (numbers : List ℕ) (advice : ℕ) (weight : String → Atom.V) (given : Atom.V → Prop) : Prop where
  length : numbers.length = oracles.length
  each : ∀ q ∈ oracles.zip numbers, ∀ x ∈ q.1.1.zipIdx, given (weight x.1.name) ∧ IsTensor q.2 x (x.1.name, weight x.1.name)
  (apart : ∀ w, given w → ∃ o ≠ advice, w.Weight o) (other : ∀ name, (weight name).reads.headD 0 ≠ advice)
theorem WeightsNamed.entry {numbers advice weight given w θ} (h : WeightsNamed oracles numbers advice weight given) (g : Holding f oracles numbers w θ) {q x} (m : q ∈ oracles) (k : x ∈ q.1.zipIdx) :
    (weight x.1.name).entry θ = fun n => w (q.2.entry f.cards (f.length / f.cards) x.2 (volume x.1.columns) n) := by
  obtain ⟨⟨_, o⟩, u, rfl⟩ := List.mem_map.1 (List.map_fst_zip h.length.ge ▸ m :)
  obtain ⟨-, -, a, -, b⟩ := h.each _ u x k
  funext n; have k := List.mem_zipIdx_iff_getElem?.1 k
  rw [Atom.V.entry, a.reads, b, List.headD, g _ u, held_first (List.getElem?_eq_some_iff.1 k).1, limbsIn_zero]; simp [k]
theorem states_named {format C} (nodup : ((oracles.flatMap (·.1)).map (·.name)).Nodup) (bare : ∀ q ∈ oracles, ∀ x ∈ q.1, ∀ a ∈ x.rows ++ x.columns, a.masks = [])
    (h : ∀ numbers advice weight given, WeightsNamed oracles numbers advice weight given → Makes (format weight ⟨advice, 0, #[], #[]⟩) fun y => y.2.Fine given ∧ y.2.advice = advice ∧
      ∀ w θ, Holding f oracles numbers w θ → (y.2.Holds θ → C w) ∧ (C w → ∃ θ', (∀ i ≠ advice, θ' i = θ i) ∧ y.2.Holds θ')) :
    Makes (stateFormat.V (plainly oracles) format) fun y => Stated f oracles C y.1 y.2.2 ∧ ∃ given, WeightsNamed oracles y.1 y.2.2.advice y.2.1 given := by
  have fresh : Makes V.fresh fun _ => True := fun _ => Gives.fresh.mono fun _ _ _ _ => trivial
  refine (makes_each fun _ _ => fresh).bind fun numbers len => fresh.bind fun advice _ => Makes.require.bind fun _ c => ?_
  obtain ⟨pos, apart, kept⟩ := of_decide_eq_true c; replace len : numbers.length = oracles.length := by simpa using len.length_eq.symm
  rw [plainly, List.zip_map_left]
  refine (makes_flat (R := fun (y : ℕ × _) => IsTensor y.1 y.2) (g := fun q : (List Shape × Kept.V) × ℕ => q.1.1.zipIdx.map (q.2, ·)) (List.forall_mem_map.2 fun q m =>
    (makes_weightsOf (oracle := q.2) (bare _ (List.of_mem_zip m).1)).mono fun _ k => by rwa [List.forall₂_map_left_iff])).bind fun ws all => ?_
  rw [List.flatMap_map] at all
  have names : ws.map (·.1) = (oracles.flatMap (·.1)).map (·.name) := by
    have same {l : List (ℕ × Shape × ℕ)} {ws} (a : List.Forall₂ (fun y => IsTensor y.1 y.2) l ws) : ws.map (·.1) = l.map (·.2.1.name) := by
      induction a with
      | nil => rfl
      | cons p _ ih => exact congrArg₂ _ p.1 ih
    rw [same all]; nth_rw 2 [← List.map_fst_zip len.ge]; rw [List.flatMap_map]
    simp only [List.map_flatMap, List.map_map]; congr; funext q; exact (List.map_map (f := Prod.fst) ..).symm.trans (by simp)
  have own (y) (m : y ∈ ws) : ∃ o ≠ advice, y.2.Weight o := by
    obtain ⟨_, u, k⟩ := exists_left all.flip m; obtain ⟨q, z, v⟩ := List.mem_flatMap.1 u; obtain ⟨_, -, rfl⟩ := List.mem_map.1 v
    exact ⟨_, ne_of_mem_of_not_mem (List.of_mem_zip z).2 (List.nodup_cons.1 apart).1, k.2.1⟩
  suffices N : WeightsNamed oracles numbers advice (ws.lookup · |>.get!) (· ∈ ws.map Prod.snd) from (h numbers advice _ _ N).bind fun y ⟨a, b, d⟩ =>
    .pure ⟨⟨len, b ▸ apart, by simpa [Kept.plain] using kept, ⟨_, a⟩, b ▸ d⟩, _, b ▸ N⟩
  refine ⟨len, fun q m x k => ?_, (List.forall_mem_map (f := Prod.snd)).2 own, fun name => ?_⟩
  · obtain ⟨y, u, v⟩ := exists_left all (List.mem_flatMap.2 ⟨q, m, List.mem_map_of_mem k⟩)
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨y, u, beq_self_eq_true _⟩)
    obtain rfl : y.2 = z := congrArg Prod.snd (List.inj_on_of_nodup_map (names ▸ nodup) u (mem_lookup e) rfl)
    rw [show ws.lookup x.1.name = _ from v.1 ▸ e]; exact ⟨List.mem_map_of_mem u, rfl, v.2⟩
  · cases e : ws.lookup name; · exact pos.ne
    obtain ⟨o, ne, k⟩ := own _ (mem_lookup e); exact (congrArg (·.headD 0) k.reads).trans_ne ne
theorem states_of {format C} (nodup : ((oracles.flatMap (·.1)).map (·.name)).Nodup) (bare : ∀ q ∈ oracles, ∀ x ∈ q.1, ∀ a ∈ x.rows ++ x.columns, a.masks = [])
    (h : ∀ numbers advice weight given, WeightsNamed oracles numbers advice weight given → Makes (format weight ⟨advice, 0, #[], #[]⟩) fun y => y.2.Fine given ∧ y.2.advice = advice ∧
      ∀ w θ, Holding f oracles numbers w θ → (y.2.Holds θ → C w) ∧ (C w → ∃ θ', (∀ i ≠ advice, θ' i = θ i) ∧ y.2.Holds θ')) : States f oracles format C :=
  (states_named nodup bare h).mono fun _ => And.left
theorem states_guard (fit : guardFits) (v : 0 < M.terms.vocabulary) :
    States guardFrame [guardRows] guardFormat.V fun s => RowsFit (rawAt s 0) (rawAt s 1) := by
  refine states_of (by simp [guardRows]) (by simp [guardRows, card, cardAxis, axis, or_imp, forall_and]) fun numbers advice weight given h => ?_
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 h.length
  have a := h.each _ (.head _) _ (.head _); have b := h.each _ (.head _) _ (.tail _ (.head _))
  refine ((Format.Adds.safeguards fit v ⟨a.1, b.1⟩ b.2.2.1 (congrArg₂ ([·, ·]) a.2.2.2.1 b.2.2.2.1)).whole h.apart fun _ _ e =>
    Prod.ext (funext fun _ => congrFun (e _ (h.other _)) _) (funext fun _ => congrFun (e _ (h.other _)) _)).mono fun y ⟨_, p, q, k⟩ => ⟨p, q, fun w θ g => ?_⟩
  have c : guardFrame.cards = 8 := (of_decide_eq_true fit).2.1.1
  have r {i} (l : i < 2) (m : (guardRows.1[i]!, i) ∈ guardRows.1.zipIdx) : (weight guardRows.1[i]!.name).entry θ = rawAt w i := by
    rw [h.entry g (.head _) m, c, raw_columns fit l, show guardFrame.length / 8 = 2 ^ 20 by norm_num [guardFrame, frameOf]]; rfl
  rw [← r two_pos (.head _), ← r one_lt_two (.tail _ (.head _))]; exact k θ
end
variable [M : Model]
omit [Setting] in
theorem rows_perm : modelRows.Perm ((modelOracles.map (·.2)).zip modelLayout) := by
  unfold modelRows List.rotateLeft; dsimp only; split; exacts [.refl _, List.perm_append_comm.trans (.of_eq (List.take_append_drop ..))]
theorem den_modelRows {ω} : den ω modelRows (plainly modelRows) := List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun q m => ⟨by show den _ _ _; twin, Kept.den_plain <| by
  have := (List.of_mem_zip (rows_perm.mem_iff.1 m)).2
  simp only [modelLayout, layOracles, List.mem_map] at this; obtain ⟨_, ⟨_, -, rfl⟩, e⟩ := this; exact e ▸ rfl⟩
theorem states_model (fit : modelFits) : States modelFrame modelRows Format.model.V
    fun w => (KL.Ends.Model.ofTen M.settings).Format (weightsIn w) := by
  obtain ⟨-, ⟨-, -, bare⟩, nodup, all⟩ := of_decide_eq_true fit
  have fst : ((modelOracles.map (·.2)).zip modelLayout).map (·.1) = modelOracles.map (·.2) := List.map_fst_zip (by simp [modelLayout, layOracles])
  refine states_of (((rows_perm.flatMap_right _).map _).nodup_iff.2 ?_) (fun q m => ?_) fun numbers advice weight given h => (Format.model_format (List.forall_mem_map.2 fun x m => ?_) h.apart h.other).mono
    fun y ⟨p, q, k⟩ => ⟨p, q, fun w θ g => k θ _ (once_laid (u := fun name => (weight name).entry θ) fit fun i j o x k a b c n _ => congrFun
      (h.entry g (q := (o.2, k)) (x := (x, j)) (rows_perm.mem_iff.2 (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, a, c]))) (List.mem_zipIdx_iff_getElem?.2 b)) n)⟩
  · rw [List.flatMap_def, fst]; simpa [outline, Function.comp_def] using all.nodup_iff.1 nodup
  · obtain ⟨o, u, e⟩ := List.mem_map.1 (List.of_mem_zip (rows_perm.mem_iff.1 m)).1; exact e ▸ bare o (List.mem_append_left _ u)
  · obtain ⟨o, u, m⟩ := List.mem_flatMap.1 m; obtain ⟨j, m⟩ := List.getElem?_of_mem m
    obtain ⟨q, v, e⟩ := List.mem_map.1 ((congrArg (o.2 ∈ ·) fst).mpr (List.mem_map_of_mem u))
    obtain ⟨q, z, rfl⟩ := List.mem_map.1 ((congrArg (q ∈ ·) (List.map_fst_zip h.length.ge)).mpr (rows_perm.mem_iff.2 v))
    exact (h.each q z (x, j) (List.mem_zipIdx_iff_getElem?.2 (e ▸ m))).imp_right (·.2.2.1)
end Readable.Direct
