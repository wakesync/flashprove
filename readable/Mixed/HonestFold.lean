-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 of a stage with houses, for the honest prover. -/
import Mixed.HonestRowsIn
import Mixed.FoldEnd
import Mixed.HonestReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [local irreducible] prime wpg wp
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
section
variable {y zs two} {z : Mind.Lodgers.V} {m : Mind}
theorem formsWith_at {X} (e : m.wide x z true = X) (h v) : (m.formsWith x y zs z two).form 2 x.layout.rows h v = x.layout.Q (Mind.termsWith x y zs z two) (X h) v v ∧
    (m.formsWith x y zs z two).form 3 x.layout.rows h v = x.layout.l (Mind.termsWith x y zs z two) (X h) v := e ▸
  ⟨Mind.form_eq (f := fun h v => x.layout.Q _ (m.wide x z true h) v v) (by simp [Mind.formsWith, Mind.setForm, Mind.get_set]) h v fun _ e => by
    simp only [Layout.Q, Layout.onRows_congr e], Mind.form_eq (f := fun h => x.layout.l _ (m.wide x z true h)) (by simp [Mind.formsWith, Mind.setForm, Mind.get_set])
      h v fun _ e => by simp only [Layout.l, Layout.onRows_congr e]⟩
theorem formsWith_held : (m.formsWith x y zs z two).get "stage" 1 = fun h l =>
    (x.A.heldAt x.A.committed l[3]!).elim 0 (m.syndromeSums x.layout x.A h l[0]! l[1]! l[2]!) := by simp [Mind.formsWith, Mind.forms, Mind.setForm, Mind.get_set]
theorem lanesWith_at {one X} (e : m.wide x z false = X) (h) : (m.oneRowWith x y zs z two one).form 4 (5 + x.layout.w) h =
    x.layout.atLanes (Mind.termsWith x y zs z two) (X h) one.ofQ one.ofL (one.lambda [·]) := e ▸ funext fun v =>
  Mind.form_eq (f := fun h => x.layout.atLanes _ (m.wide x z false h) _ _ _) (by simp [Mind.oneRowWith, Mind.setForm, Mind.get_set]) h v fun _ e => by
    simp only [Layout.atLanes_eq, eqF_congr e]
end
theorem weights_parts {L : Layout} {ts zs two ps k ofL p q v} (e : List.zip ts (List.zip zs (TwoRows.V.onValues two)) =
    (List.zip ps two.onValues).map fun q : Line × _ => (q.1.t, q.1.zs, q.2)) :
    L.chainWeights k ofL p q v (partsOf v two ps) = L.chainWeights k ofL p q v (partedAll v two ts zs) := by
  simp only [Layout.chainWeights, partsOf, partedAll, e, List.map_map]; rfl
theorem veil_congr {σ : Sides} {n two ps f ofQ ofL lanes U U'} (h : Lodges l x n) (ok : x.layout.Ok) (G : ∀ g ∈ guests l two ps, g.Ok x l)
    (e : ∀ s < x.layout.sides, ∀ i < x.layout.numbers, U s i = U' s i) :
    ((guests l two ps).map fun g => σ.val g.y.toTenancy.bit g.y.toTenancy.side * g.veil ofQ ofL lanes x.layout f two (U * U) U).sum =
    ((guests l two ps).map fun g => σ.val g.y.toTenancy.bit g.y.toTenancy.side * g.veil ofQ ofL lanes x.layout f two (U' * U') U').sum := by
  refine congrArg _ (List.map_congr_left fun g m => ?_)
  unfold Guest.veil Guest.form
  refine congrArg _ (congrArg _ (sum_congr rfl fun s u₀ => sum_congr rfl fun j1 u₁ => sum_congr rfl fun j2 u₂ => sum_congr rfl fun i u₃ => ?_))
  obtain ⟨⟨t, X, its⟩, -⟩ := G g m; obtain ⟨B, same⟩ := h.table ok t X
  rw [mem_range] at *
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Guest.number, e s u₀ _ (ok.has_lt ⟨List.mem_map_of_mem t, (B.page_lt its u₁ u₂).trans_eq (congrArg (·.J1) same.symm),
    one_pos.trans_eq (B.sizes.1.symm.trans (congrArg (·.J2) same.symm)), (B.place_lt its u₃).trans_eq (congrArg (·.A) same.symm)⟩)]
theorem wp_newVeil [Judge] {s : State} (fine : s.Fine) (even : ∀ k ∈ s.pending, Even k) :
    wp ((l.houses.take 1).mapM fun _ => newSecret.V [] >>= fun z => V.claim z (· []) 1 >>= fun _ => pure z) s fun vs s' => ∃ δ, Gains s s' δ ∧
      vs.head?.elim (l.houses = [] ∧ δ = 0) fun z => l.houses ≠ [] ∧ z.Own s' [] ∧ ¬s.Fixed z.key ∧ ∀ μ, δ μ = μ z.key [] := by
  cases l.houses; · exact wp_pure ⟨0, .refl fine, rfl, rfl⟩
  refine wp_bind (wp_then (wp_newSecret fine) fun z s₁ ⟨g, shape, whole, odd, new, fixed⟩ => wp_then (wp_claim g.fine (whole ▸ ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    fun _ s₂ ⟨k, f⟩ => wp_pure (wp_bind (wp_pure (wp_pure ⟨_, g.trans k, nofun, ⟨Nat.odd_iff.2 odd, k.keeps _ ⟨fixed, fun m => ?_⟩, whole, shape⟩,
      fun m => m.1.not_ge new, fun μ => by simp [SecretV.at, whole]⟩))))
  exact Nat.not_even_iff.2 odd (even _ (g.pending ▸ m))
theorem Spot'.Housing.anew {onU veiled} (h : a.Housing g σ l x) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs)
    (keyed : a'.Keyed σ { l with onU, veiled }) : a'.Housing g' σ { l with onU, veiled } x :=
  ⟨{ h.toLodges with apart := h.apart.imp_right fun u y m => (u y m).imp_left (·.trans_le k.count) }, (h.toWithin.on k signs).1, keyed, fun X m =>
    (h.housed X m).on (let ⟨t, b, e⟩ := List.mem_map.1 (h.houses X m).2.1; (congrArg Table.V.id e).symm.trans_lt (h.tables t b).2.1) k⟩
set_option maxHeartbeats 400000 in
theorem hp_foldIn {y hurried} (st : a.Stands g r) (h : a.RootedIn g σ l x y) (bits : l.bits.isSome) (rows : a.w.1.Open (x.OpensIn l g.base)) :
    Treads A (Housed.foldIn.V l x y hurried) a g (fun f h => r h + hurriedOn x.layout x.tables f.1.2 hurried (f.1.1.of x.layout (a.X x h))) fun f b g' =>
      b.RolledIn g' σ { l with onU := f.2.1, veiled := f.2.2 } x f.1.1 ∧
      (∀ id, id ≺ g.base ∨ l.Has id → ∀ z, b.w.1.Has id z → a.w.1.Has id z ∧ ¬l.Has id ∧ ∀ t ∈ x.tables, t.toTable.id ≠ id) ∧
      ∀ q ∈ x.tables.zip f.1.2, q.2.early.shape = [q.1.slab.A] := by
  let _ := A.judge
  obtain ⟨-, ok, all, -⟩ := h.laid
  obtain ⟨signs, listed, fits, room⟩ := h.matrix
  let L := x.layout; obtain ⟨X, hX⟩ : ∃ X, a.X x = X := ⟨_, rfl⟩
  have two' : x.sides = 2 := ok.sides.resolve_left fun e => by simpa [h.plain] using h.laid.2.2.2.1 e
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
  have h₃ := h.on (t₁.1.trans t₃.1) rfl rfl h.closed.1
  obtain ⟨D₃, μ₃, f₃⟩ := t₃.2.1.sure.shape
  have : Nonempty {k // L₃.path k} := let ⟨k, p⟩ := t₃.2.1.sure.some; ⟨k, p⟩
  refine hp_bind (hp_of (wp_takeAllIn (H := {k // L₃.path k}) (σ := (σ ·)) (D := (L₃.mind.laid x ·)) (θ := (L₃.tables ·)) (μ := (a.ν ·)) h₃.toLodges ok all
    ⟨fun k t m => congrFun (ok.switch_laid (List.forall_mem_map.2 fun t n => all ▸ ((h₃.tables t n).2.2 _ k.2).1)).symm _, fun k X m => ((h₃.housed X m).2 _ k.2).1,
      fun i z m => let ⟨a, b, _⟩ := t₃.2.1.rows i z m; ⟨a, (b default).z.1, (b default).z.2.2.2⟩,
      fun i z m => let ⟨_, b, _⟩ := t₃.2.1.rows i z m; ⟨Nat.odd_iff.2 (b default).z.2.1, (b default).z.2.2.1, fun k => (b k).means⟩⟩
    f₃.state.1 fun k m => (f₃.pending k m).1) ?_)
  rintro taken _ ⟨v, s₄, δ, μ', rfl, given, took, left⟩
  let ν₄ k := if p : L₃.path k then μ' ⟨k, p⟩ else a.ν k
  let zs := taken.unzip.1; let ps := linesOf x y taken; let y' : Mind.Lodgers.V := (l, taken.unzip.2)
  let b (o s L) : Spot' := ⟨All.withO ({ a.w.1 with rowValues := v }, a.w.2) o s, L, ν₄⟩
  have t₄ := t₃.2.books (S := { a.w.1 with rowValues := v }) t₃.2.1.plain (fun i z m => (left i z m).1) ⟨rfl, rfl⟩
  replace t₄ : Spot'.Till _ g (b o₃ s₄ L₃) g r := t₃.trans (t₄.trans (t₄.2.gains given.gains (fun k i m => by
    unfold ν₄; split; exacts [given.keeps _ _ (.inl m), rfl])
    fun k _ μ m _ _ => by rw [given.zero ⟨k, m.1.path⟩ μ fun i u v => (m.2 i u v).trans (congrFun (dif_pos m.1.path) i), add_zero]))
  replace k₃ : BlankRoom sheet.number u.key n o₃ s₄ L₃ := k₃.imp_right (.imp_left (given.gains.pending ▸ ·))
  have same {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) := (h.toWithin.on (t₁.1.trans t.1) rfl).imp_right (·.trans hX)
  replace t₄ : Spot'.Till _ g (b o₃ s₄ (L₃.think (Mind.gramsWith x y zs y'))) g r :=
    t₄.trans (t₄.2.think (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..) (.inl rfl))
  have rooted {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) := h.on (t₁.1.trans t.1) rfl rfl h.closed.1
  have wide {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) (i) : L.mind.wide x y' i = fun k => x.wide l (σ k) (X k) i := by
    unfold Mind.wide; rw [show L.mind.laid x = X from (same t).2, show L.mind.sides l.bits = σ from (rooted t).keyed.sides bits]
  refine hp_bind (hp_fromP (hp_ghost (hp_then (hp_twoRowsIn (P := L₃.path) t₄.2 (rooted t₄) bits (fun _ => id)
    (took.imp fun _ _ u => u.pull id fun k _ _ _ => congrFun (dif_pos k.2) _) rfl) ?_)))
  rintro two _ L₅ ⟨o₅, s₅, rfl, gentle, ⟨sa, long, guested, lined, zip₁, zip₂⟩, w₅, t₅⟩
  let T := termsIn x l (Mind.chained x y) two ps; let W i k := x.wide l (σ k) (X k) i
  rw [(same t₄).2] at t₅
  replace t₅ : Spot'.Till _ g (b o₅ s₅ L₅) g _ := t₄.trans t₅
  have X₅ : L₅.mind.laid x = X := (same t₅).2
  have W₅ : L₅.mind.wide x y' true = W true := wide t₅ _
  obtain ⟨t, k⟩ := t₅.2.staged (f := Mind.formsWith x y zs y' two) (fun n m => by simp [Mind.formsWith, Mind.forms, Mind.setForm, Mind.get_set_ne m])
    (by simp [Mind.formsWith, Mind.forms, Mind.setForm, Mind.get_set])
  have k₅ := k _ _ _ (BlankRoom.went (L := L₃.think _) k₃ w₅.1 w₅.2 gentle.pending)
  replace t₅ : Spot'.Till _ g (b o₅ s₅ (L₅.think (Mind.formsWith x y zs y' two))) g _ := t₅.trans t
  have held : (L₅.mind.formsWith x y zs y' two).get "stage" 1 = fun h l => (x.A.heldAt x.A.committed l[3]!).elim 0
      ((x.A.checks Setting.string c (Mind.signs h) x.sides).of L (X h l[0]! l[1]! l[2]!) 1) := X₅ ▸ formsWith_held
  have settled {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) : L.Settled X := (same t).2 ▸ t.2.1.laid
  have far {o s L r} (t : (a.below o₁ s₁ a.L).Till g (b o s L) g r) (i) : L.Settled (W i) := fun p p' e => by
    simp only [W, settled t p p' e, (rooted t).keyed.settled bits t.2.1.toBase p p' e]
  rw [show c / 2 = c / x.sides by rw [two']]
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromO ((serves_oneRow (Y := L) (all := T) (X := W true) (far t₅ true) sa
    (held ▸ fun p p' e => by dsimp only; rw [settled t₅ p p' e, signs_settled p p' e]) (formsWith_at W₅)).use t₅.2.1.sure
    fun one o₆ s₆ L₆ w₆ ⟨p₆, sampled⟩ => ?_)))))
  let I k := ((guests l two ps).map fun g => (σ k).val g.y.toTenancy.bit g.y.toTenancy.other *
    g.idle L { (default : Folded.V) with lambda := ⟨one.lambda.shape, one.lambda.entry⟩ } one.ofL (one.ofQ * two.onSquares g.k) (one.ofL * two.onTotals g.k)).sum
  have t₆ : Spot'.Till _ g (b o₆ s₆ L₆) g fun k => r k + I k + (one.ofQ * L.Q T (W false k) (one.lambda [·]) (one.lambda [·]) + one.ofL * L.l T (W false k) (one.lambda [·])) :=
    t₅.trans (t₅.2.went w₆ (fun _ _ _ => rfl) fun k _ _ _ _ _ => by
      have := idle_in (σ := σ k) (D := X k) (v := Mind.chained x y) (f := { (default : Folded.V) with lambda := ⟨one.lambda.shape, one.lambda.entry⟩ })
        (ofQ := one.ofQ) (ofL := one.ofL) h.toLodges ok all lined guested
      dsimp only at this ⊢; linear_combination this)
  have X₆ : L₆.mind.wide x y' false = W false := wide t₆ _
  obtain ⟨t, k⟩ := t₆.2.staged (f := Mind.oneRowWith x y zs y' two one) (fun n m => Mind.get_set_ne m) (by simp [Mind.oneRowWith, Mind.setForm, Mind.get_set])
  have k₆ := k _ _ _ (k₅.went w₆.after w₆.frame p₆)
  replace t₆ : Spot'.Till _ g (b o₆ s₆ (L₆.think (Mind.oneRowWith x y zs y' two one))) g _ := t₆.trans t
  replace held : (L₆.think (Mind.oneRowWith x y zs y' two one)).mind.get "stage" 1 = _ := Eq.trans (by
    rw [← show L₆.mind.get "stage" = (L₅.mind.formsWith x y zs y' two).get "stage" from w₆.after.registers _ (by decide)]; simp [Ledger.think, Mind.oneRowWith, Mind.setForm, Mind.get_set]) held
  replace sampled : SampledBy o₆ s₆ (L₆.think (Mind.oneRowWith x y zs y' two one)) L x.A one := by
    rw [think_congr (f' := (·.setForm 4 _)) (Mind.oneRowWith.eq_1 ..)]; exact sampled.form _
  rw [half]
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromO ((serves_bindLanes (all := T) (X := W false) (far t₆ false) sampled
    (lanesWith_at X₆)).use t₆.2.1.sure fun out o₇ s₇ L₇ w₇ ⟨p₇, ⟨onCard, onLane, high, low, rest, points, lanes⟩, claimed⟩ => ?_)))))
  have t₇ : Spot'.Till _ g (b o₇ s₇ L₇) g _ := t₆.trans (t₆.2.went w₇ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => add_right_comm ..)
  have X₇ : L₇.mind.laid x = X := (same t₇).2
  refine hp_fillCommit t₇.2.1.sure (k₆.went w₇.after w₇.frame p₇) area (by rw [Mind.folded, X₇]) (fun p p' e => by simp only [settled t₇ p p' e]) fun o₈ s₈ L₈ w₈ fixed has => ?_
  have t₈ : Spot'.Till _ g (b o₈ s₈ L₈) g _ := t₇.trans (t₇.2.went w₈ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)
  clear t k t₃ t₄ t₅ t₆ t₇ k₂ k₃ k₅ k₆ w₁ w₂ w₃ w₆ w₇ X₅ X₆ X₇ W₅ h₃ f₃
  rw [points]
  refine hp_bind (hp_fromP (hp_wp (wp_eqArray_if fun lw lshape lis => ?_)))
  replace lis i (m : i < 32) : lw [i] = onLanes (pointOf out.point) i := (lis i m).trans (lanes i m)
  let f : Folded.V := ⟨x.tables, x.sides, x.numbers, u, ⟨one.lambda.shape, one.lambda.entry⟩, out.left.head!.weights[2]!, lw⟩
  have total : ∑ i ∈ range L.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1 := ⟨(sum_congr rfl fun i m => onCard.2 i (mem_range.1 m)).trans
    (sum_eqF ..), (sum_congr rfl fun i m => lis i (mem_range.1 m)).trans (Samples.sum_onLanes _)⟩
  have lies : Lies L f := ⟨ok, rfl, rfl, by rw [shape, all, ← two']; rfl, picks, onCard.1⟩
  have lies' : f.Lies L := ⟨rfl, rfl, rfl, all, ok, fun t m => ⟨(h.tables t m).1.paged, fun n => ((h.tables t m).1.coded n).imp_right And.left⟩⟩
  have long' : two.onValues.length = ps.length := by rw [long, ← lined, List.length_map]
  replace long : f.tables.length ≤ (zs.zip two.onValues).length := by simp [f, zs, long, took.length_eq]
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
    (.inr ⟨h.closed.1, five ▸ fun p p' e => by simp only [Owed.V.onU, signs_settled p p' e]⟩)
  have back {p D μ} : L₉.Allows p D μ → L₈.Allows p D μ := t.1.grown.allows
  replace fixed : s₉.Fixed u.key := t₉.1.fixed _ fixed
  replace t₉ : Spot'.Till _ g (d s₉) g _ := (t₈.trans t₉).trans t
  refine hp_bind (hp_fromP (hp_ghost (hp_bind (hp_fromP (hp_of (wp_absent lies t₉.2.1.stateFine 0 0) fun _ u₁ ⟨_, g₁, idle, _⟩ =>
    hp_bind (hp_fromP (hp_of (wp_weighHurried lies (fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm) g₁.fine) fun chunks u₂ ⟨early, hc, g₂⟩ => ?_)))))))
  rw [parted_chunks (v := Mind.chained x y)] at hc
  have keyed := h.keyed.on (t₁.1.trans t₉.1) rfl
  have owed : l.houses ≠ [] → l.owed ≠ [] := fun ne e => by
    obtain ⟨Y, m⟩ := List.exists_mem_of_ne_nil _ ne; obtain ⟨z, u⟩ := List.exists_mem_of_ne_nil _ (h.houses Y m).1.some
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_flatMap.2 ⟨Y, m, u⟩)) (h.owed ▸ e)
  erw [zip₂]; erw [zip₁] at g₂
  refine hp_bind (hp_fromP (hp_of (wp_weighIn one.ofQ one.ofL out.left.head! h.toLodges ok all lies rfl start sampled.shapes.1
    (fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm) (fun ne => let ⟨_, _, k⟩ := keyed.some t₉.2.1.sure; (k.sides (owed ne)).1.2.2.1) g₂.fine _
    fun q m => ⟨lined ▸ List.mem_map_of_mem (List.of_mem_zip m).1, fun z u => guested z (List.mem_flatMap.2 ⟨q, m, u⟩)⟩) fun veils u₃ ⟨V, g₃⟩ => ?_))
  have early' := g₁.trans (g₂.trans g₃)
  obtain ⟨_, _, f₉⟩ := t₉.2.1.sure.shape
  refine hp_bind (hp_fromP (hp_of (wp_newVeil g₃.fine fun k m => (f₉.pending k (early'.pending ▸ m)).1) fun vs u₄ ⟨δ₄, g₄, veil⟩ => ?_))
  let U p := f.of L (X p)
  let E p := ((guests l two ps).map fun g => (σ p).val g.y.toTenancy.bit g.y.toTenancy.side * g.veil one.ofQ one.ofL out.left.head! L f two (U p * U p) (U p)).sum
  let ν' p := vs.head?.elim (ν p) fun z => Function.update (ν p) z.key fun i => if InBox i [] then E p else 0
  have old p k (m : s₉.Fixed k) : ν' p k = ν p k := by
    revert veil; unfold ν'; cases vs.head?; · exact fun _ => rfl
    exact fun veil => Function.update_of_ne (by rintro rfl; exact veil.2.2.1 (early'.keeps _ m)) ..
  have lone (e : l.houses = []) : guests l two ps = [] := by simp [guests, Line.guests, Lodging.V.house, e]
  let onU p := L.dot H (f.of L (X p)) + q.worth L (x.A.checks Setting.string c (Mind.signs p) x.sides) (f.of L (X p))
  have dot K p D μ m : L.dot K (L.row (f.u.at μ)) = L.dot K (f.of L (X p)) :=
    sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ (row p D μ m _ (mem_range.1 u) _ (mem_range.1 v))
  have veiled p D μ (m : L₈.Allows p D μ) := veil_congr (σ := σ p) (ofQ := one.ofQ) (ofL := one.ofL) (lanes := out.left.head!) (f := f) h.toLodges ok guested (row p D μ m)
  have gains := early'.trans g₄
  have told p D μ (m : L₈.Allows p D μ) (odd : ∀ k, Odd k → u₄.Fixed k → μ k = ν' p k) : vs.head?.elim (veils.reverse = []) fun z => l.owed ≠ [] ∧ z.Own u₄ [] ∧
      (Even u.key ∧ u₄.Fixed u.key) ∧ Boxed μ z fun _ => Lodging.V.veil { l with onU := veils.reverse } (σ p) u μ := by
    revert veil; unfold ν' at odd; revert odd; cases vs.head?
    · exact fun _ veil => by have := V.length_eq; rw [show List.flatMap _ _ = _ from lone veil.1] at this; simpa using this.symm
    refine fun odd veil => ⟨owed veil.1, veil.2.1, ⟨even, gains.keeps _ fixed⟩, fun i => ?_⟩
    rw [odd _ veil.2.1.1 veil.2.1.2.1, veil.2.1.2.2.2, veil_sum V lies]; dsimp only; rw [veiled p D μ m, Option.elim, Function.update_self]
  let e (s) : Spot' := ⟨All.withO ({ a.w.1 with rowValues := v' }, a.w.2) o₉ s, L₉, ν'⟩
  replace t₉ : Spot'.Till _ g (e u₄) g fun p => r p + hurriedOn L f.tables chunks hurried (f.of L (X p)) + onU p := t₉.trans (t₉.2.gains gains old fun p D μ m' m _ => by
    have sides := (keyed.keys p D μ m).sides
    have m := back m.1
    have := moved_in (σ := σ p) (D := X p) (v := Mind.chained x y) (f := f) (ofQ := one.ofQ) (ofL := one.ofL) (lanes := out.left.head!) h.toLodges ok all lined guested
      (absent p D μ m) total (row p D μ m)
    dsimp only at this
    rw [dot _ p D μ m, veiled p D μ m, weights_parts zip₁] at this
    have e : L.atLanes T (W false p) one.ofQ one.ofL (one.lambda [·]) (pointOf out.point) =
        L.folded T one.ofQ one.ofL (f.onCard [·]) (f.onLane [·]) (f.of L (W false p)) := by
      rw [Layout.atLanes, ← Layout.fold_weights onCard.2 lis, Layout.folded, ← Layout.lanes_congr onCard.2 lis fun w i j => w * L.linear _ i j _]; rfl
    have e₄ : δ₄ μ = E p := by
      revert veil; unfold ν' at m'; revert m'; cases vs.head?
      · exact fun _ veil => by simp [veil.2, E, lone veil.1]
      exact fun m' veil => (veil.2.2.2 μ).trans ((congrFun ((m'.2 _ veil.2.1.1 veil.2.1.2.1).trans (Function.update_self ..)) _).trans (if_pos .nil))
    have eI : ((guests l two ps).map fun g => μ l.s.key [g.y.toTenancy.bit, g.y.toTenancy.other] *
        g.idle L f one.ofL (one.ofQ * two.onSquares g.k) (one.ofL * two.onTotals g.k)).sum = I p := congrArg _ (List.map_congr_left fun z u => by
      obtain ⟨-, k, its⟩ := (guested z u).guest
      have mem : z.y.toTenancy.bit ∈ l.owed := h.owed ▸ List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, (house_mem k).1, its⟩)
      obtain ⟨own, box⟩ := sides (List.ne_nil_of_mem mem)
      rw [box, own.2.2.2, if_pos (.cons (Nat.lt_succ_of_le (le_foldl_max mem 0)) (.cons (by unfold Tenancy.other; omega) .nil))]
      exact congrArg (· * _) (if_pos (min_le mem)))
    rw [e, show _ * L.folded T _ _ _ _ _ = _ from this]
    simp only [Pi.add_apply, idle μ (absent p D μ m), hurried_congr (L := L) ok (ts := f.tables) (fun _ => List.mem_map_of_mem) (row p D μ m), e₄]
    erw [eI]
    simp only [onU, E, U, L, f, H]; ring)
  refine hp_bind (hp_lift (hp_lift (hp_get (hp_bind (hp_modifyGet (hp_pure ⟨ν', { g with onU }, ?_⟩))))))
  refine and_assoc.1 ((and_iff_left_of_imp fun t => ⟨⟨h.toHousing.anew t.1 rfl ?_, { (h.toWithin.on t.1 rfl).1 with
    fold := ⟨rfl, rfl, lies', lies, sampled.shapes.1, lshape, _, rfl, rfl⟩, rows := fun i z m => ?_, u := fun p D μ m => ((h.toWithin.on t.1 rfl).2.trans hX).symm ▸ row p D μ (back m) }, h.owed⟩,
    fun i lt z m => (kept i z m).elim (fun e => (lt.elim (h.Y.2.2.1 <| e.1 ▸ ·) fun ⟨y, u, k⟩ => (h.apart.2 y u).2.1 (k.trans e.1)).elim)
      fun e => ⟨e.1, e.2.2, e.2.1⟩, early⟩).2 ((t₁.trans t₉).trans ?_))
  rotate_left
  · have k := h.keyed.on (t₁.1.trans t₉.1) rfl
    refine ⟨k.read, k.spelled, k.low, fun p D μ m => { k.keys p D μ m with
      unhoused := fun e => by simp [show l.bits = none from e] at bits
      onU := h.owed ▸ veils_read h.toLodges ok all guested V lies two' start, veiled := told p D μ (back m.1) m.2 }, fun some => ?_⟩
    obtain ⟨p, m⟩ := t₉.2.1.sure.some
    obtain ⟨z, n, e₁, e₂, -⟩ := (t₉.1.later p _ _ (Ledger.allows _ m)).sheets _ y₁ m₁
    refine ⟨z, Array.mem_of_getElem? n, e₁ ▸ key, (e₂.trans masked).trans (if_neg ?_)⟩
    revert veil some; cases vs.head?; exacts [nofun, fun veil _ => by simpa using veil.1]
  · exact (kept i z m).elim .inr fun e => .inl ((rows i z e.1).resolve_right fun k => k.elim (fun ⟨t, m, k⟩ => e.2.1 t m k) e.2.2)
  refine t₉.2.above (by exact t₉.2.1.plain) (by exact t₉.2.1.rows) ⟨t₉.2.1.i.1, rfl, rfl⟩ ?_ fun p _ _ _ _ => by
    rw [show g.onU = 0 by have := st.1.onU; rwa [h.closed.1, owed_bare st.1.plain.1] at this, Pi.zero_apply, add_zero, add_assoc, add_comm (r p + _) (onU p), hX]; rfl
  refine ⟨L, H, lies, lies', nofun, ⟨even, gains.keeps _ fixed, start⟩, ?_,
      ⟨le_rfl, Nat.le_succ _, by simp [e, b, All.withO]⟩, ⟨signs, qA ▸ ⟨listed, fits, room⟩⟩, fun p => by rw [show Mind.get _ "stage" 5 = _ from five]; rfl,
      fun p D μ m => ?_, fun k p s fs shape low => ?_⟩
  · obtain ⟨p, m⟩ := t₉.2.1.sure.some
    obtain ⟨z, n, e₁, e₂, e₃⟩ := (t₉.1.later p _ _ (Ledger.allows _ m)).sheets _ y₁ m₁
    exact ⟨z, Array.mem_of_getElem? n, e₁ ▸ key, (e₂.trans masked).symm ▸ by split <;> decide, e₃.trans grain⟩
  · refine Eq.trans ?_ ((congrArg _ ((zero_add _).trans (owed_bare t₉.2.1.plain.1))).trans (add_zero _)).symm
    refine Eq.trans ?_ (congrArg (· - _) (dot _ p D μ (back m)).symm)
    refine (congrArg (_ + ·) ((by rw [qA]; rfl : _ = _).trans (owed_worth (q := q) (L := L) (Mind.signs p) _))).trans ?_
    simp only [Layout.dot, Pi.add_apply, add_mul, sum_add_distrib, add_sub_assoc]; rfl
  · obtain ⟨V', e, sums⟩ := byBlock_eq x.chain y.onSums lw (k.points[2]!.take (log2 (block / c))) shape (all ▸ ok.cards)
    simp only [show range 2 = range x.sides by rw [two']]
    refine wp_bind (e ▸ wp_pure (wp_then (wp_forGains _ fs fun _ _ _ f => wp_then (wp_addKnown f) fun _ _ g => wp_pure ⟨rfl, g⟩)
      fun _ _ g => wp_pure (g.congr fun _ => lies.chainAt tables hc (by rw [all]; exact low) fun t m b lt => ?_)))
    have : t.A ≤ 2048 * x.chain.periods := (h.chain.fits.each t m).2
    rw [all]; exact sums b (by rw [Slab.blocks, ceilDiv] at lt; omega)
theorem hp_housedFold {y hurried} (st : a.Stands g r) (h : a.RootedIn g σ l x y) (bits : l.bits.isSome) (rows : a.w.1.Open (x.OpensIn l g.base)) :
    TreadsIn A (Housed.fold.V x y hurried) l d a g (fun f h => r h + hurriedOn x.layout x.tables f.2 hurried (f.1.of x.layout (a.X x h))) fun f l' b g' =>
      (∃ onU veiled, l' = { l with onU, veiled }) ∧ b.RolledIn g' σ l' x f.1 ∧
      (∀ id, id ≺ g.base ∨ l.Has id → ∀ z, b.w.1.Has id z → a.w.1.Has id z ∧ ¬l.Has id ∧ ∀ t ∈ x.tables, t.toTable.id ≠ id) ∧
      ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  let _ := A.judge
  have step : hp A _ _ _ _ := hp_foldIn (hurried := hurried) st h bits rows
  exact hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_mono step fun _ _ _ ⟨ν, g', u, v, k⟩ =>
    hp_bind (hp_modifyGet (hp_pure ⟨ν, g', rfl, u, v, ⟨_, _, rfl⟩, k⟩)))))))
end Readable.Direct
