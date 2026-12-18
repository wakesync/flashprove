-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 of a stage, for the honest prover. -/
import Direct.HonestFoldParts
import Direct.HonestOpening
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [local irreducible] prime wpg wp
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
theorem think_congr {L : Ledger} {f f'} (e : f L.mind = f' L.mind) : L.think f = L.think f' := by rw [Ledger.think, e, Ledger.think]
/-- Blank room is filled, and its sheet is committed. -/
theorem hp_fillCommit {w : All} {L : Ledger} {u : SecretV} {v n sheet β} {f : Mind → Mind} {k : Unit → HSV β} {Q} (sure : w.2.o.Sure w.2.s L)
    (spare : BlankRoom sheet.number u.key n w.2.o w.2.s L) (area : u.Area 0 n) (fills : f L.mind = L.mind.fill u v) (settled : L.Settled v)
    (next : ∀ o s L', Went w.2.o w.2.s L o s L' 0 0 → s.Fixed u.key → L'.Has u v → hp A (k ()) (w.withO o s) L' Q) :
    hp A (liftO (.lift (V.ghost f)) >>= fun _ => liftO (Sheet.commit.V sheet) >>= k) w L Q := by
  let _ := A.judge
  obtain ⟨⟨y, m, key, le⟩, -, blank⟩ := spare
  obtain ⟨sure', after, has, others⟩ := sure_fill sure m key.symm area le blank fun l _ => (settled.map (· l)).but
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromO ?_))))
  rw [think_congr (f' := (·.fill u v)) fills]
  refine serves_commit.use sure' fun _ o s L' e done => ?_
  have fixed : s.Fixed u.key := key ▸ sheet_at m ▸ done.fixed
  exact next o s L' ⟨e.sure, after_trans after e.after, fun i z n z' n' => (e.frame i z n z' n').imp_left fun p no lo hi le b =>
    p no lo hi le (others _ _ _ (.inl fun e => no (e ▸ fixed)) b), e.holds⟩ fixed (has.after e.after)
section
variable {y zs qs two} {m : Mind}
theorem forms_at (h v) : (m.forms x y zs qs two).form 2 x.layout.rows h v = x.layout.Q (Mind.terms x y zs qs two) (m.laid x h) v v ∧
    (m.forms x y zs qs two).form 3 x.layout.rows h v = x.layout.l (Mind.terms x y zs qs two) (m.laid x h) v :=
  ⟨Mind.form_eq (f := fun h v => x.layout.Q _ (m.laid x h) v v) (by simp [Mind.forms, Mind.setForm, Mind.get_set]) h v fun _ e => by
    simp only [Layout.Q, Layout.onRows_congr e], Mind.form_eq (f := fun h => x.layout.l _ (m.laid x h)) (by simp [Mind.forms, Mind.setForm, Mind.get_set])
      h v fun _ e => by simp only [Layout.l, Layout.onRows_congr e]⟩
theorem forms_held : (m.forms x y zs qs two).get "stage" 1 = fun h l =>
    (x.A.heldAt x.A.committed l[3]!).elim 0 (m.syndromeSums x.layout x.A h l[0]! l[1]! l[2]!) := by simp [Mind.forms, Mind.setForm, Mind.get_set]
theorem lanes_at {one} (h) : (m.oneRow x y zs qs two one).form 4 (5 + x.layout.w) h =
    x.layout.atLanes (Mind.terms x y zs qs two) (m.laid x h) one.ofQ one.ofL (one.lambda [·]) := funext fun v =>
  Mind.form_eq (f := fun h => x.layout.atLanes _ (m.laid x h) _ _ _) (by simp [Mind.oneRow, Mind.setForm, Mind.get_set]) h v fun _ e => by
    simp only [Layout.atLanes_eq, eqF_congr e]
end
theorem Spot'.Stands.staged (st : a.Stands g r) {f} (keeps : ∀ name ≠ "stage", (f a.L.mind).get name = a.L.mind.get name)
    (five : (f a.L.mind).get "stage" 5 = a.L.mind.get "stage" 5) : a.Till g ⟨a.w, a.L.think f, a.ν⟩ g r ∧
      ∀ i k n, BlankRoom i k n a.o a.s a.L → BlankRoom i k n a.o a.s (a.L.think f) :=
  ⟨st.think (fun n m => keeps n (by rintro rfl; simp at m)) (.inl five), fun _ _ _ => .imp_right (.imp_right fun b card i u v w =>
    b card i u v (by simpa only [Mind.written, Ledger.think, keeps "written" (by decide)] using w))⟩

set_option maxHeartbeats 400000 in
theorem hp_foldHurried {y hurried} (st : a.Stands g r) (h : a.Rooted g x y) (rows : a.w.1.Open (x.opens g)) : Treads A (Stage.fold.V x y hurried) a g
    (fun f h => r h + hurriedOn x.layout x.tables f.2 hurried (f.1.of x.layout (a.X x h))) fun f a' g' => a'.Rolled g' x f.1 ∧
      (∀ id, id ≺ g.base → ∀ z, a'.w.1.Has id z → a.w.1.Has id z ∧ ¬x.Closes id) ∧
      ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  let _ := A.judge
  obtain ⟨-, ok, all, -⟩ := h.laid
  obtain ⟨signs, listed, fits, room⟩ := h.matrix
  let L := x.layout; obtain ⟨X, hX⟩ : ∃ X, a.X x = X := ⟨_, rfl⟩
  have half : c / x.sides = L.half := by rw [← all]; exact Nat.mul_div_cancel_left _ (by have := ok.sides; omega : 0 < x.layout.sides)
  refine hp_bind (hp_fromP (hp_pure (hp_bind (hp_fromO (serves_newSheet.use st.1.sure ?_)))))
  rintro sheet o₁ s₁ _ w₁ ⟨rfl, -, number, y₁, e₁, empty, -, grain, masked, pending, -⟩
  have m₁ : y₁ ∈ o₁.sheets[sheet.number]? := by simp [e₁, number]
  refine hp_bind (hp_fromO (serves_add.use w₁.sure ?_))
  rintro u o₂ s₂ _ w₂ ⟨rfl, e, picks, even, -, -, shape, y₂, m₂, first, -, zero, is, e₂, area, blank, -⟩
  obtain rfl : y₁ = y₂ := Option.mem_unique m₁ m₂
  obtain rfl : s₁ = s₂ := e.symm
  obtain rfl := zero empty
  have key : y₁.all.key = u.key := by rw [is]; rfl
  have start z card side b i : u.entry z [card, side, b, i] = L.start z [card, side, b, i] := by
    obtain ⟨_, _, f⟩ := w₁.sure.shape
    have := (f.sheets.1 y₁ (Array.mem_of_getElem? m₁)).all
    rw [is]; simp [Secret.part.V, Secret.view.V, this, digits.V, Layout.start, L, all]; rfl
  generalize 0 + _ = n at e₂ area blank
  have k₂ : BlankRoom sheet.number u.key n o₂ s₁ a.L := ⟨⟨{ y₁ with size := n }, e₂ ▸ at_modify m₂, key, le_rfl⟩, key ▸ pending, blank⟩
  refine hp_bind (hp_fromO (serves_addFolds.use w₂.sure fun _ o₃ s₃ L₃ w₃ p₃ => ?_))
  have k₃ := k₂.went w₃.after w₃.frame (p₃.2 ▸ fun _ => id)
  have t₁ : a.Till g (a.below o₁ s₁ a.L) g r := st.went w₁ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  have t₃ : Spot'.Till _ g (a.below o₃ s₃ L₃) g r := t₁.2.went (w₂.trans w₃) (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  have lodged := h.lodged.1
  have read i z m := (t₃.2.1.rows i z m).imp_right And.left
  refine hp_bind (hp_of (wp_takeRows read fun t m => (ok.each _ (List.mem_map_of_mem m)).2.2.2.2.2.1) fun zs _ took =>
    hp_bind (hp_of (wp_takeMembers (fun i z m => read i z (took.2.2 i z m).1) lodged) fun zss _ took' => ?_))
  have left := took.left lodged h.grams.length_eq took'
  obtain ⟨⟨_, rfl⟩, taken, -⟩ := took; obtain ⟨⟨v, rfl⟩, taken', -⟩ := took'
  let b (o s L) : Spot' := ⟨All.withO ({ a.w.1 with rowValues := v }, a.w.2) o s, L, a.ν⟩
  have t₄ : Spot'.Till _ g (b o₃ s₃ L₃) g r := t₃.trans (t₃.2.books t₃.2.1.plain (fun i z m => (left i z m).1) ⟨rfl, rfl⟩)
  have same {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) := (h.toWithin.on (t₁.1.trans t.1) rfl).imp_right (·.trans hX)
  refine hp_bind (hp_fromP (hp_mono (hp_takeClaims t₄.2 (same t₄).1 taken') ?_))
  rintro bs s₄ L₃ ⟨rfl, p₄, made, t⟩
  let qs : List Lodger := (x.paged y).zip bs.unzip.1; change Produced x y qs _ at made
  replace k₃ : BlankRoom _ _ _ o₃ s₄ L₃ := k₃.imp_right (.imp_left (p₄ ▸ ·))
  replace taken := taken.imp (S := fun t l => ∀ z ∈ l, Over z t.slab ∧ ∀ k, z.Fine (a.ν k) (L₃.tables k) s₄) fun _ _ u z m => (u z m).imp_right fun f k =>
    { f k with z := (f k).z.imp_right (.imp_right (.imp_left (t.1.fixed _))) }
  replace t₄ : Spot'.Till _ g (b o₃ s₄ (L₃.think (Mind.grams x y zs qs))) g _ :=
    (t₄.trans t).trans (t.2.think (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..) (.inl rfl))
  refine hp_bind (hp_fromP (hp_ghost (hp_then (hp_twoRows t₄.2 (h.on (t₁.1.trans t₄.1) rfl h.closed) made taken rfl) ?_)))
  rintro two _ L₅ ⟨o₅, s₅, rfl, -, gentle, beside, w₅, t₅⟩
  have fit := (Lodging.owed (zs := zs) lodged ok all made beside).2
  have moved f r := Lodging.moved (zs := zs) (f := f) (r := r) lodged ok all made beside
  obtain ⟨sa, long, -⟩ := beside
  clear t; dsimp only at t₅
  rw [(same t₄).2] at t₅
  replace t₅ : Spot'.Till _ g (b o₅ s₅ L₅) g _ := t₄.trans t₅
  have X₅ : L₅.mind.laid x = X := (same t₅).2
  obtain ⟨t, k⟩ := t₅.2.staged (f := Mind.forms x y zs qs two) (fun n m => by simp [Mind.forms, Mind.setForm, Mind.get_set_ne m])
    (by simp [Mind.forms, Mind.setForm, Mind.get_set])
  have k₅ := k _ _ _ (BlankRoom.went (L := L₃.think _) k₃ w₅.1 w₅.2 gentle.pending)
  replace t₅ : Spot'.Till _ g (b o₅ s₅ (L₅.think (Mind.forms x y zs qs two))) g _ := t₅.trans t
  have held : (L₅.mind.forms x y zs qs two).get "stage" 1 = fun h l => (x.A.heldAt x.A.committed l[3]!).elim 0
      ((x.A.checks Setting.string c (Mind.signs h) x.sides).of L (X h l[0]! l[1]! l[2]!) 1) := X₅ ▸ forms_held
  have settled {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) : L.Settled X := (same t).2 ▸ t.2.1.laid
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromO ((serves_oneRow (Y := L) (all := Mind.terms x y zs qs two) (settled t₅) sa
    (held ▸ fun p p' e => by dsimp only; rw [settled t₅ p p' e, signs_settled p p' e]) (X₅ ▸ forms_at)).use t₅.2.1.sure
    fun one o₆ s₆ L₆ w₆ ⟨p₆, sampled⟩ => ?_)))))
  have t₆ : Spot'.Till _ g (b o₆ s₆ L₆) g _ := t₅.trans (t₅.2.went w₆ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => add_right_comm ..)
  have X₆ : L₆.mind.laid x = X := (same t₆).2
  obtain ⟨t, k⟩ := t₆.2.staged (f := Mind.oneRow x y zs qs two one) (fun n m => Mind.get_set_ne m) (by simp [Mind.oneRow, Mind.setForm, Mind.get_set])
  have k₆ := k _ _ _ (k₅.went w₆.after w₆.frame p₆)
  replace t₆ : Spot'.Till _ g (b o₆ s₆ (L₆.think (Mind.oneRow x y zs qs two one))) g _ := t₆.trans t
  replace held : (L₆.think (Mind.oneRow x y zs qs two one)).mind.get "stage" 1 = _ := Eq.trans (by
    rw [← show L₆.mind.get "stage" = (L₅.mind.forms x y zs qs two).get "stage" from w₆.after.registers _ (by decide)]; simp [Ledger.think, Mind.oneRow, Mind.setForm, Mind.get_set]) held
  replace sampled : SampledBy o₆ s₆ (L₆.think (Mind.oneRow x y zs qs two one)) L x.A one := by
    rw [think_congr (f' := (·.setForm 4 _)) (Mind.oneRow.eq_1 ..)]; exact sampled.form _
  rw [half]
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromO ((serves_bindLanes (all := Mind.terms x y zs qs two) (settled t₆) sampled
    (X₆ ▸ lanes_at)).use t₆.2.1.sure fun out o₇ s₇ L₇ w₇ ⟨p₇, ⟨onCard, onLane, high, low, rest, points, lanes⟩, claimed⟩ => ?_)))))
  have t₇ : Spot'.Till _ g (b o₇ s₇ L₇) g _ := t₆.trans (t₆.2.went w₇ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => add_right_comm ..)
  have X₇ : L₇.mind.laid x = X := (same t₇).2
  refine hp_fillCommit t₇.2.1.sure (k₆.went w₇.after w₇.frame p₇) area (by rw [Mind.folded, X₇]) (fun p p' e => by simp only [settled t₇ p p' e]) fun o₈ s₈ L₈ w₈ fixed has => ?_
  have t₈ : Spot'.Till _ g (b o₈ s₈ L₈) g _ := t₇.trans (t₇.2.went w₈ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)
  clear t k t₃ t₄ t₅ t₆ t₇ k₂ k₃ k₅ k₆ w₁ w₂ w₃ w₆ w₇ X₅ X₆ X₇
  rw [points]
  refine hp_bind (hp_fromP (hp_wp (wp_eqArray_if fun lw lshape lis => ?_)))
  replace lis i (m : i < 32) : lw [i] = onLanes (pointOf out.point) i := (lis i m).trans (lanes i m)
  let f : Folded.V := ⟨x.tables, x.sides, x.numbers, u, ⟨one.lambda.shape, one.lambda.entry⟩, out.left.head!.weights[2]!, lw⟩
  have total : ∑ i ∈ range L.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1 := ⟨(sum_congr rfl fun i m => onCard.2 i (mem_range.1 m)).trans
    (sum_eqF ..), (sum_congr rfl fun i m => lis i (mem_range.1 m)).trans (Samples.sum_onLanes _)⟩
  have lies : Lies L f := ⟨ok, rfl, rfl, by rw [shape, all]; rfl, picks, onCard.1⟩
  have lies' : f.Lies L := ⟨rfl, rfl, rfl, all, ok, fun t m => ⟨(h.tables t m).1.paged, fun n => ((h.tables t m).1.coded n).imp_right And.left⟩⟩
  have long : f.tables.length ≤ (zs.zip two.onValues).length := by simp [f, long, taken.length_eq.le]
  have tables := lies.parted_tables (v := Mind.chained x y) long
  have row p D μ (m : L₈.Allows p D μ) : ∀ side < L.sides, ∀ n < L.numbers, L.row (f.u.at μ) side n = f.of L (X p) side n := fun side hs n hn => by
    obtain ⟨box, e⟩ := Layout.row_box (L := L) ok hs hn
    refine (has p D μ m _ (lies.shape ▸ box)).trans ?_
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, ← show L.cards = Setting.parameters.cards from all, e]
    rw [Layout.fold_weights (t' := (lw [·])) (fun _ _ => rfl) fun i m => by rw [onLane _ (by omega) _ (by omega), Nat.div_add_mod, ← lis i m]]; rfl
  have absent p D μ (m : L₈.Allows p D μ) : L.Absent (L.row (f.u.at μ)) := fun side hs n hn no => by
    rw [row p D μ m side hs n hn]; simp [Folded.V.of, Layout.fold, Layout.onRows, ← hX, Mind.laid, Layout.laid_off (L := x.layout) no]
  refine hp_then (hp_checkSyndromes (f := f) t₈.2 (same t₈).1 rfl sampled.shapes.1 onCard.1 total ⟨sampled.masked.1, sampled.masked.2.1⟩
    fun p D μ m j lt => ?_) ?_
  · rw [sampled.shapes.2.1] at lt
    rw [claimed p D μ (w₈.after.allows p D μ m).1 j lt, (same t₈).2]
    refine sum_congr rfl fun n _ => congrArg _ ?_
    rw [held, Nat.add_sub_cancel_left]
    refine Eq.trans ?_ (Layout.fold_weights (L := L) onCard.2 lis _)
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    cases x.A.heldAt x.A.committed n
    · exact ((Layout.fold_const total 0).trans (mul_zero _)).symm
    · exact Layout.checks_fold total ..
  rintro q _ L₈ ⟨rfl, qA, v', o₉, s₉, ν, rfl, t₉, kept⟩
  rw [(same t₈).2] at t₉
  replace kept i z m := (kept i z m).imp_right (left i z)
  let L₉ := L₈.think (Mind.onU x y zs two one out.left.head! f q)
  let d (s) : Spot' := ⟨All.withO ({ a.w.1 with rowValues := v' }, a.w.2) o₉ s, L₉, ν⟩
  let H := L.chainWeights (Reduced.coef.V out.left.head! 0) one.ofL (f.onCard [·]) (f.onLane [·]) (Mind.chained x y) (partedAll (Mind.chained x y) two f.tables zs)
  have five : L₉.mind.get "stage" 5 = fun h l => H l[0]! l[1]! + q.onU h l[0]! l[1]! := (congrFun Mind.get_set 5).trans (Function.update_self ..)
  have t := t₉.2.think (f := Mind.onU x y zs two one out.left.head! f q) (fun n m => Mind.get_set_ne (by rintro rfl; simp at m))
    (.inr ⟨h.closed, five ▸ fun p p' e => by simp only [Owed.V.onU, signs_settled p p' e]⟩)
  have back {p D μ} : L₉.Allows p D μ → L₈.Allows p D μ := t.1.grown.allows
  replace fixed : s₉.Fixed u.key := t₉.1.fixed _ fixed
  replace t₉ : Spot'.Till _ g (d s₉) g _ := (t₈.trans t₉).trans t
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromP (hp_of (wp_absent lies t₉.2.1.stateFine 0 0) fun _ u₁ ⟨_, g₁, idle, _⟩ =>
    hp_bind (hp_fromP (hp_of (wp_weighHurried lies (fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm) g₁.fine) fun chunks u₂ ⟨early, hc, g₂⟩ => ?_)))))))
  rw [parted_chunks (v := Mind.chained x y)] at hc
  refine hp_bind (hp_fromP (hp_of (wp_weighPlain lies start (fun _ m => (List.of_mem_zip (List.mem_of_mem_filter m)).1)
    (fun k => _ * (_ * two.onSquares k)) (fun k => _ * (_ * two.onTotals k)) g₂.fine) fun _ u₃ g₃ => ?_))
  let W (u : Row F) := (((x.seated qs two).map fun q => q.1.onPages q.2 out.left.head! two one.ofQ one.ofL).map (·.worth L f u (u * u))).sum
  let onU p := L.dot H (f.of L (X p)) + q.worth L (x.A.checks Setting.string c (Mind.signs p) x.sides) (f.of L (X p)) + W (f.of L (X p))
  have dot K p D μ m : L.dot K (L.row (f.u.at μ)) = L.dot K (f.of L (X p)) :=
    sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ (row p D μ m _ (mem_range.1 u) _ (mem_range.1 v))
  have pages p D μ (m : L₈.Allows p D μ) : W (L.row (f.u.at μ)) = W (f.of L (X p)) := congrArg List.sum (List.map_congr_left fun z _ => congrArg₂ (z.values + · + ·) (dot _ p D μ m)
    (sum_congr rfl fun _ u => sum_congr rfl fun _ v => by simp only [Pi.mul_apply, row p D μ m _ (mem_range.1 u) _ (mem_range.1 v)]))
  have gains := g₁.trans (g₂.trans g₃)
  replace t₉ : Spot'.Till _ g (d u₃) g fun p => r p + hurriedOn L f.tables chunks hurried (f.of L (X p)) + onU p := t₉.trans (t₉.2.gains gains (fun _ _ _ => rfl) fun p D μ _ m _ => by
    have m := back m.1
    have := moved f _ lies rfl long (forall₂_flat h.grams).2 (absent p D μ m) out.left.head! one.ofQ one.ofL total
    dsimp only at this
    rw [dot _ p D μ m, folded_congr ok (Lodging.among lodged made) (row p D μ m)] at this
    have e : L.atLanes (Mind.terms x y zs qs two) (X p) one.ofQ one.ofL (one.lambda [·]) (pointOf out.point) =
        L.folded (Mind.terms x y zs qs two) one.ofQ one.ofL (f.onCard [·]) (f.onLane [·]) (f.of L (X p)) := by
      rw [Layout.atLanes, ← Layout.fold_weights onCard.2 lis, Layout.folded, ← Layout.lanes_congr onCard.2 lis fun w i j => w * L.linear _ i j _]; rfl
    simp only [e, Pi.add_apply, idle μ (absent p D μ m), hurried_congr (L := L) ok (ts := f.tables) (fun _ => List.mem_map_of_mem) (row p D μ m)]
    simp only [onU, ← pages p D μ m]
    linear_combination -this)
  refine hp_bind (hp_lift (hp_lift (hp_get (hp_bind (hp_modifyGet (hp_pure ⟨ν, { g with onU p := onU p + a.w.1.owed }, ?_⟩))))))
  refine and_assoc.1 ((and_iff_left_of_imp fun t => ⟨{ (h.toWithin.on t.1 rfl).1 with
    fold := ⟨rfl, rfl, lies', lies, sampled.shapes.1, lshape, _, rfl, rfl⟩, rows := fun i z m => ?_, u := fun p D μ m => ((h.toWithin.on t.1 rfl).2.trans hX).symm ▸ row p D μ (back m) },
    fun i lt z m => (kept i z m).resolve_left fun e => h.Y.2.2.1 (e.1 ▸ lt), early⟩).2 ((t₁.trans t₉).trans ?_))
  swap; · exact (kept i z m).elim .inr fun e => .inl ((rows i z e.1).resolve_right e.2)
  refine t₉.2.above (by exact t₉.2.1.plain) (by exact t₉.2.1.rows) ⟨t₉.2.1.i.1, rfl, rfl⟩ ?_ fun p _ _ _ _ => by
    rw [show g.onU = fun _ => a.w.1.owed by have := st.1.onU; rwa [h.closed] at this, hX]
    exact (by intros; ring : ∀ A u o R : F, A + (u + o) + R = A + o + (R + u)) _ _ _ _
  refine ⟨L, H, lies, lies', List.forall_mem_map.2 (fit f _ _ _ fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm), ⟨even, gains.keeps _ fixed, start⟩, ?_,
      ⟨le_rfl, Nat.le_succ _, fun _ m => absurd (Array.getElem?_eq_some_iff.1 m).1 (lt_irrefl _)⟩, ⟨signs, qA ▸ ⟨listed, fits, room⟩⟩, fun p => by rw [show Mind.get _ "stage" 5 = _ from five]; rfl,
      fun p D μ m => ?_, fun k p s fs shape low => ?_⟩
  · obtain ⟨p, m⟩ := t₉.2.1.sure.some
    obtain ⟨z, n, e₁, e₂, e₃⟩ := (t₉.1.later p _ _ (Ledger.allows _ m)).sheets _ y₁ m₁
    exact ⟨z, Array.mem_of_getElem? n, e₁ ▸ key, (e₂.trans masked).symm ▸ (by split <;> omega), e₃.trans grain⟩
  · refine (add_assoc ..).trans (congrArg₂ _ (Eq.trans ?_ (congrArg (· - _) (dot _ p D μ (back m)).symm)) (congrArg (· + _) (pages p D μ (back m)).symm))
    refine (congrArg (_ + ·) ((by rw [qA]; rfl : _ = _).trans (owed_worth (q := q) (L := L) (Mind.signs p) _))).trans ?_
    simp only [Layout.dot, Pi.add_apply, add_mul, sum_add_distrib, add_sub_assoc]; rfl
  · obtain ⟨V', e, sums⟩ := byBlock_eq x.chain y.onSums lw (k.points[2]!.take (log2 (block / c))) shape (all ▸ ok.cards)
    refine wp_bind (e ▸ wp_pure (wp_then (wp_forGains _ fs fun _ _ _ f => wp_then (wp_addKnown f) fun _ _ g => wp_pure ⟨rfl, g⟩)
      fun _ _ g => wp_pure (g.congr fun _ => lies.chainAt tables hc (by rw [all]; exact low) fun t m b lt => ?_)))
    have : t.A ≤ 2048 * x.chain.periods := (h.chain.fits.each t m).2
    rw [all]; exact sums b (by rw [Slab.blocks, ceilDiv] at lt; omega)
theorem hp_fold (st : a.Stands g r) {y} (h : a.Rooted g x y) (rows : a.w.1.Open (x.opens g)) : Treads A (Stage.fold.V x y []) a g (fun _ => r) fun f a' g' =>
    a'.Rolled g' x f.1 ∧ ∀ id, id ≺ g.base → ∀ z, a'.w.1.Has id z → a.w.1.Has id z ∧ ¬x.Closes id := by
  let _ := A.judge
  have step : hp A _ _ _ _ := hp_foldHurried (hurried := []) st h rows
  refine hp_mono step ?_
  rintro _ _ _ ⟨ν, g, u, v, k⟩; exact ⟨ν, g, u, by simpa [hurriedOn] using v, k.1, k.2.1⟩
end Readable.Direct
