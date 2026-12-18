-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The frame of a batch on Lean's side: layouts, what is known at the start, and the rounds under File.batch. -/
import FV.Lower.Batch
import FV.Sound.Public
namespace FV.Low.Batch
open KL KL.Klv KL.File FlashProve FlashProve.Compiler
open Quick.Run (L L_length)

/-! ## Layouts -/

def Good (e least : ℕ → ℕ) (spans j : ℕ) : Prop := least (j % spans) ≤ e j ∧ (e j = j % spans ∨ 0 < j % spans ∧ e j = e (j - 1))
/-- What layout.rs checks. -/
def Fit (b : ByteArray) (slots spans : ℕ) (least : List ℕ) : Prop := b.size = (if spans = 0 then 0 else 4 * slots) ∧
  ∀ j < (Papers.entries b).toList.length, Good ((Papers.entries b).toList.getD · 0) (least.getD · 0) spans j
/-- The tables that it makes. -/
def Tabled (e : List ℕ) (spans : ℕ) (depth : Bool) (f : ℕ → Z) : Prop :=
  ∀ j < e.length, ∀ s < spans, f (j * spans + s) = if s = (if depth then j % spans - e.getD j 0 else e.getD j 0) then 1 else 0

variable {T : Papers} {b : ByteArray} {ν : Values}

theorem Fit.size {slots spans least} (h : Fit b slots spans least) (pos : spans ≠ 0) : (Papers.entries b).size = slots := by
  simp [Papers.entries, h.1, pos]

theorem Fit.fits (h : Fit b T.slots T.spans (least T)) : T.Fits b := by
  refine ⟨h.1, or_iff_not_imp_left.2 fun pos j hj => ?_⟩
  obtain ⟨low, place⟩ := h.2 j (by simpa [h.size pos])
  have get (j : ℕ) : (Papers.entries b)[j]! = (Papers.entries b).toList.getD j 0 := by simp [Array.getElem!_eq_getD]
  simp only [get]
  refine ⟨place, fun q hq => le_trans ?_ low⟩
  simp only [least, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt j (Nat.pos_of_ne_zero pos))]
  exact List.le_max_of_le (List.mem_map_of_mem hq) le_rfl

/-! ## The start -/

/-- The leaves before the first round, from the two indices. -/
noncomputable def firstLeaves (S : Papers) (M : Meaning) (d d' : Bytes) : Leaves Z := let G := S.reading M (S.terms.packedInputs S.spans S.room S.own)
  Guarded.seenBoth { G with batchData := fun _ => fed G.toGround S.index (S.data.leaves S.part) } () d d'

theorem heads_holds (S : Papers) (M) {d d' : Bytes} (h4 : (ν 4).bytes = d) (h5 : (ν 5).bytes = d.drop 32) (h7 : (ν 7).bytes = d') (h8 : (ν 8).bytes = d'.drop 32) :
    (heads S).Holds ν (firstLeaves S M d d') 0 := by
  refine ((((Known.Holds.empty.add ?_).add ?_).add ?_).add ?_).add ?_ <;> simp only [Leaf.Is, h4, h5, h7, h8] <;> rfl

theorem firstLeaves_data {S : Papers} (M d d') {i} (base : i ∈ S.part.book.base) (unmade : S.index.made.lookup i = none)
    (other : i ∉ [KL.dom, KL.givenZ, KL.givenAns, KL.guardZ, KL.guardAns]) : firstLeaves S M d d' i = S.data.leaves S.part i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  simp only [firstLeaves, Guarded.seenBoth, System.seenBatch, System.seen, other, if_false]
  refine (if_pos base).trans ?_
  simp only [fed, make, unmade]; rfl

theorem firstLeaves_lasting (M layout d d') (i) (h : Public.Lasts T i) : firstLeaves (seated T layout) M d d' i = T.data.leaves T.part i := by
  obtain ⟨unlisted, base, unmade, other⟩ := h
  cases layout with
  | none => exact firstLeaves_data (S := seated T none) M d d' base unmade other
  | some b =>
    have : (T.under b).data.lookup i = T.data.lookup i := by
      simp only [Papers.under, List.lookup_append]
      rw [List.lookup_eq_none_iff.2, Option.none_or]
      intro _ mem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 mem
      exact List.lookup_eq_none_iff.1 unlisted q hq
    rw [seated, firstLeaves_data (S := T.under b) M d d' base unmade other]
    simp only [Data.leaves, Data.rep, this]; rfl

theorem laid_is (M d d') {i depth r} (h : Laid T i depth) (size : (Papers.entries b).size = T.slots) (table : Tabled (Papers.entries b).toList T.spans depth (ν r).f) :
    (Leaf.table [T.slots - 1, T.spans - 1] r).Is ν (firstLeaves (T.under b) M d d' i) := by
  obtain ⟨listed, slots, spans, shape, base, unmade, other⟩ := h
  have datum : (T.under b).data.lookup i = some (.pick (if depth then (Papers.entries b).mapIdx fun j x => j % T.spans - x else Papers.entries b)) := by
    simp only [Papers.under]
    generalize T.lists = l at listed
    induction l with
    | nil => cases listed
    | cons q l ih =>
      obtain ⟨j, q⟩ := q
      simp only [List.map_cons, List.cons_append, List.lookup_cons] at listed ⊢
      cases e : i == j <;> simp only [e] at listed ⊢
      exacts [ih listed, by cases listed; rfl]
  rw [show firstLeaves (T.under b) M d d' i = (T.under b).data.leaves T.part i from firstLeaves_data (S := T.under b) M d d' base unmade other]
  funext l
  simp only [Data.leaves, Data.rep, datum, shape, Act.seen, Run.Rep.val, Option.getD_some, Run.inB_iff, clip]
  by_cases hl : In l [T.slots - 1, T.spans - 1]; swap
  · simp only [if_neg hl, Act.toZ0]
  simp only [if_pos hl]
  rcases hl with _ | ⟨hj, _ | ⟨hs, _ | _⟩⟩
  rename_i j s
  have lt : j < (Papers.entries b).size := by omega
  rw [show flat [T.slots - 1, T.spans - 1] [j, s] = j * T.spans + s by simp [flat, volume, Nat.sub_add_cancel spans], table j (by simpa) s (by omega)]
  cases depth <;> simp [flat, volume, lt, apply_ite Word.toZ, Act.toZ0, Act.toZ1]

theorem laid_marks (M d d') {i depth r} (h : Laid T i depth) (size : (Papers.entries b).size = T.slots) (table : Tabled (Papers.entries b).toList T.spans depth (ν r).f) :
    (Leaf.marks [T.slots - 1, T.spans - 1] r).Is ν (firstLeaves (T.under b) M d d' i) := by
  have laid : _ = _ := laid_is M d d' h size table
  obtain ⟨-, slots, spans, -⟩ := h
  refine ⟨laid, fun l => ?_⟩
  rw [laid, clip]; split_ifs with hl; swap; exact .inl rfl
  rcases hl with _ | ⟨hj, _ | ⟨hs, _ | _⟩⟩
  rename_i j s
  rw [show flat [T.slots - 1, T.spans - 1] [j, s] = j * T.spans + s by simp [flat, volume, Nat.sub_add_cancel spans], table j (by simp; omega) s (by omega)]
  exact (ite_eq_or_eq ..).symm

theorem start_holds (M) (layout : Option ByteArray) (kind : T.lists.isEmpty = layout.isNone) {d d' : Bytes}
    (h4 : (ν 4).bytes = d) (h5 : (ν 5).bytes = d.drop 32) (h7 : (ν 7).bytes = d') (h8 : (ν 8).bytes = d'.drop 32)
    (fit : Fit (layout.getD .empty) T.slots (spans T) (least T))
    (tables : ∀ depth : Bool, Tabled (Papers.entries (layout.getD .empty)).toList (spans T) depth (ν (9 + depth.toNat)).f) :
    (start T).Holds ν (firstLeaves (seated T layout) M d d') 0 := by
  have first := Public.added_holds (heads_holds (seated T layout) M h4 h5 h7 h8) (firstLeaves_lasting M layout d d')
  unfold start
  cases layout with
  | none => rw [List.isEmpty_iff.1 kind]; exact first
  | some b =>
    rw [show spans T = T.spans from if_neg (by simp [kind])] at fit tables
    generalize T.lists = l
    induction l with
    | nil => exact first
    | cons q l ih =>
      rw [List.foldr_cons]; split_ifs with h
      exacts [ih.add (laid_marks M d d' h (fit.size h.2.2.1.ne') (tables _)), ih]

/-! ## The rounds -/

/-- klv's rounds are those of the plain meaning of the steps. -/
theorem online_rounds (S : Papers) (M : Meaning) (A : Ahead × Ahead) (o d d' : Bytes) (first : Iop.isSecond o = false) (sane : A.1.ops.sane) :
    (online S true false A o d d').rounds = (A.1.ops.verifier (S.guarded M).toGround
      (fun σ ρ => meant (S.reading M (S.terms.packedInputs S.spans S.room S.own)) () (fun _ => A.1.checks) (false, σ, ρ)) (firstLeaves S M d d') 0).dress
        (Act.layout A.1.works.toArray fun i => treeOf (S.cards.getD i 0)) 0 0 0 := by
  simp only [online, first, pick, if_true, Bool.false_eq_true, if_false]
  exact Act.rounds_ops (G := (S.guarded M).toGround) (makes S.kinds rfl) false _ _
    (fun _ _ _ => tests_eq (T := S) (M := M) rfl (cs := fun _ => A.1.checks) (b := false) false) sane 0 0 0
    (both_fed (T := S) (M := M) (inp := S.terms.packedInputs S.spans S.room S.own) rfl d d' _)

theorem batch_accepts {V H C configuration} {a b : Link ℕ} {rounds : _ → _ → _ → Q ℕ (Tests V)} {f : ByteArray} {q} (long : 66 ≤ f.size)
    (run : (rounds ((L f).take 2) a.data.1 b.data.1).start H C f "batch" (configuration ++ a.statement ++ (L f).take 66 ++ b.statement) (a.roots ++ b.roots) 66 = some (q, f.size)) :
    File.batch H C configuration a b rounds f = some (((L f).drop 2).take 32, q) := by
  have step {α : Type} (n o) (g : Bytes → File.Cur α) (h : o + n ≤ f.size) : (takeL f n >>= g) o = g (((L f).drop o).take n) (o + n) := by
    simp [takeL, bind, StateT.bind, File.take, pure, StateT.pure, L_cut, show n ≤ f.size - o by omega]
  rw [show (66 : ℕ) = 2 + 32 + 32 from rfl, List.take_add, List.take_add] at run
  rw [File.batch, whole, step _ _ _ (by omega), step _ _ _ (by omega), step _ _ _ (by omega)]
  simp only [List.append_assoc, List.nil_append, List.drop_zero, Nat.zero_add] at run ⊢
  simp [bind, StateT.bind, run, pure, StateT.pure]
end FV.Low.Batch
