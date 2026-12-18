-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 of a stage, in S. -/
import Direct.StageSyndromes
import Direct.StageBelow
import Direct.RegionFold
import Direct.Opening
import Direct.Move
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {γ : Ghost} {w : All} {r : F} {x : Stage.V} {L : Layout} {β β' : Type}
local notation "c" => cardCount
def SheetKey (sheet : Sheet) (k : ℕ) (o : Oracles.V) : Prop := ∃ y ∈ o.sheets[sheet.number]?, y.all.key = k
theorem Spec.key {β} {m : StateT Oracles.V V β} {μ o s taken left facts gained sheet k} (a : Spec m μ o s taken left facts gained)
    (h : SheetKey sheet k o) : Spec m μ o s taken left (fun b μ' o' s' => SheetKey sheet k o' ∧ facts b μ' o' s') gained := fun r f =>
  a.use r f fun _ μ' _ _ l f d e => let ⟨y, u, v⟩ := h; let ⟨y', u, t, _⟩ := l.sheets _ y u; ⟨μ', l, f, ⟨⟨y', u, t ▸ v⟩, d⟩, e⟩
theorem hurried_congr (ok : L.Ok) {ts : List Placed.V} (each : ∀ t ∈ ts, t.slab ∈ L.tables) {f g : Row F} (h : ∀ s < L.sides, ∀ i < L.numbers, f s i = g s i)
    (left ids) : hurriedOn L ts left ids f = hurriedOn L ts left ids g := congrArg List.sum <| List.map_congr_left fun _ m => ite_congr rfl (fun _ =>
  sum_congr rfl fun _ u => sum_congr rfl fun _ v => sum_congr rfl fun _ t => sum_congr rfl fun _ n => congrArg _ (h _ (mem_range.1 u) _
    (ok.has_lt ⟨each _ (List.of_mem_zip m).1, mem_range.1 v, mem_range.1 t, mem_range.1 n⟩))) fun _ => rfl
theorem owed_worth {q : Owed.V} (σ u) : let K (side n : ℕ) := q.A.dot q.W (q.A.signed Setting.string c σ side n)
    q.worth L (q.A.checks Setting.string c σ L.sides) u = L.dot K u - 2⁻¹ * q.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range q.A.places, K side n := by
  have lin : Lin fun y : ℕ → F => q.A.dot q.W y := by unfold Matrix.dot; linear
  obtain ⟨D, hD⟩ : ∃ D : (ℕ → F) →ₗ[F] F, ∀ y, q.A.dot q.W y = D y := ⟨IsLinearMap.mk' _ lin, fun _ => rfl⟩
  have mul (t : F) y : t * D y = D (t • y) := (D.map_smul t y).symm
  simp only [Owed.V.worth, Layout.dot, mul_comm _ (u _ _), hD, ← map_sum, mul, ← map_sub]
  exact congrArg D (funext fun o => by simp [Checks.of, Matrix.checks]; ring)
/-- Row values with P leave the tables. -/
def TookOff {α β} (w : All) (R : α → β → Prop) (ids : α → List ℕ) (l : List α) (zs : List β) (w' : All) : Prop :=
  (∃ v, w' = ({ w.1 with rowValues := v }, w.2)) ∧ List.Forall₂ R l zs ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∧ ∀ a ∈ l, id ∉ ids a
variable {P : RowValues.V → Prop} (rows : ∀ id z, w.1.Has id z → z.table.id = id ∧ P z)
include rows
theorem wp_takeRows [Judge] {α : Type} {g : α → Table.V} {ts : List α} (pos : ∀ t ∈ ts, 0 < (g t).J2) : wp (ts.mapM fun t => takeRowValues.V (g t)) w
    (TookOff w (fun t l => ∀ z ∈ l, Over z (g t).slab ∧ P z) ([g · |>.id]) ts) := by
  refine wp_mapM (TookOff w _ _) ⟨⟨_, rfl⟩, .nil, fun _ _ m => ⟨m, nofun⟩⟩ ?_
  rintro done t _ zs _ rfl ⟨⟨v, rfl⟩, a, b⟩
  refine wp_bind (wp_get (wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift (wp_require fun sized => wp_modifyGet ⟨⟨_, rfl⟩, List.rel_append a (.cons (fun z m => ?_) .nil),
    fun id z ⟨l, u, m⟩ => ?_⟩))))
  · replace m := List.mem_sortBy.1 m
    have := List.all_eq_true.1 sized z m
    simp only [decide_eq_true_eq, List.cons.injEq, and_true, List.mem_cons, List.not_mem_nil, or_false] at this
    obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := this
    refine (rows _ z (b (g t).id z ?_).1).imp_left fun e => ⟨e, e₁, e₂, e₄.symm.imp (fun e : z.table.J2 = (g t).J2 =>
      ⟨e, Nat.eq_of_mul_eq_mul_left (pos t (by simp)) (by rwa [e] at e₃)⟩) fun e : z.table.J2 = 1 => ⟨e, by rwa [e, one_mul] at e₃⟩⟩
    unfold Assoc.getD at m
    cases k : v[(g t).id]? with
    | none => simp [k] at m
    | some l => exact ⟨l, k, by simpa [k] using m⟩
  · have : id ≠ (g t).id ∧ v[id]? = some l := by simpa [eq_comm] using u
    exact (b id z ⟨l, this.2, m⟩).imp_right fun k => List.forall_mem_append.2 ⟨k, by simpa using this.1⟩
theorem wp_takeMembers [Judge] {y n} (h : x.Lodged n) : wp ((x.paged y).mapM (·.2.members.mapM takeRowValues.V)) w
    (TookOff w (fun q => List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ P z) q.2.members) (·.2.ids) (x.paged y)) := by
  refine wp_mapM (TookOff w _ _) ⟨⟨_, rfl⟩, .nil, fun _ _ m => ⟨m, nofun⟩⟩ ?_
  rintro done q _ zs _ e ⟨⟨v, rfl⟩, a, b⟩
  refine wp_mono (wp_takeRows (g := id) (fun i z m => rows i z (b i z m).1) fun t m => ?_) ?_
  · obtain ⟨u, p⟩ := (Lodging.paged h (by simp [e] : q ∈ x.paged y)).2.2.1.fine.each m; exact Nat.pos_of_mul_pos_left (u.live p).2.1
  rintro l _ ⟨⟨_, rfl⟩, d, k⟩
  exact ⟨⟨_, rfl⟩, List.rel_append a (.cons d .nil), fun i z m => (b i z (k i z m).1).imp_right fun u =>
    List.forall_mem_append.2 ⟨u, by simpa [eq_comm] using (k i z m).2⟩⟩
omit rows
theorem TookOff.left {y n R R' zs zss w' w''} (h : x.Lodged n) (len : x.tables.length = y.grams.length) (a : TookOff (β := β) w R ([·.toTable.id]) x.tables zs w')
    (b : TookOff (β := β') w' R' (·.2.ids) (x.paged y) zss w'') (i z) (m : w''.1.Has i z) : w.1.Has i z ∧ ¬x.Closes i :=
  have p := b.2.2 i z m; (a.2.2 i z p.1).imp_right fun k => not_or.2 ⟨fun ⟨t, u, e⟩ => k t u (by simp [e]), fun ⟨_, u, e⟩ =>
    let ⟨q, u, v⟩ := List.mem_map.1 (Lodging.all h len ▸ u); p.2 q u (v ▸ e :)⟩
theorem wp_weighPlain [Judge] {f s} (lies : Lies L f) (start : ∀ y card side b i, f.u.entry y [card, side, b, i] = L.start y [card, side, b, i])
    {l : List (Placed.V × ℕ)} (sub : ∀ q ∈ l, q.1 ∈ f.tables) (a b : ℕ → F) (fine : s.Fine) :
    wp (l.forM fun q => Folded.weighGram.V f q.1 (a q.2) (b q.2)) s fun _ s' => Gains s s' fun μ => let u := L.row (f.u.at μ)
      (l.map fun q => a q.2 * L.wide q.1.slab (u * u) + b q.2 * L.wide q.1.slab u).sum :=
  wp_forM (fun l s' => Gains s s' fun μ => let u := L.row (f.u.at μ); (l.map fun q => a q.2 * L.wide q.1.slab (u * u) + b q.2 * L.wide q.1.slab u).sum)
    (.refl fine) fun _ q _ _ e g => wp_mono (wp_weighGram lies start (sub q (by simp [e])) _ _ g.fine) fun _ _ g' => (g.trans g').congr fun _ => by simp

set_option maxHeartbeats 400000 in
theorem wp_foldHurried {y hurried} (fine : γ.Fine w) (far : Distant) (h : Rooted x y γ w) (rows : w.1.Open (x.Opens γ)) : wp (Stage.fold.V x y hurried) w fun f w' =>
    ∃ γ', γ.Turn w r γ' w' (r + hurriedOn x.layout x.tables f.2 hurried (x.layout.row (f.1.u.at γ'.μ))) ∧ RolledUp x f.1 γ' w' ∧
      (∀ id, x.Closes id → ∀ z, ¬w'.1.Has id z) ∧ ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  obtain ⟨-, ok, all, -⟩ := h.laid
  obtain ⟨signs, listed, fits, room⟩ := h.matrix
  let L := x.layout; let C := x.checks γ w; let X := x.decoded γ w; let γ₀ : Ghost := { γ with debt := True }
  have f₀ : γ₀.Fine w := { fine with onU := by have := fine.onU; rw [h.closed] at this ⊢; exact this }
  have h₀ : Rooted x y γ₀ w := { h with pays := fun _ _ => trivial }
  have half : c / x.sides = L.half := by rw [← all]; exact Nat.mul_div_cancel_left _ (by have := ok.sides; omega : 0 < x.layout.sides)
  have few : Matrix.errorsOf x.A.g < 4974 := by unfold Matrix.errorsOf; split_ifs <;> omega
  refine wp_bind (wp_fromP (wp_pure (wp_then (f₀.spec spec_newSheet r) ?_)))
  rintro sheet _ ⟨_, o₁, s₁, rfl, ⟨rfl, -, st, m, empty, -⟩, a₁⟩
  refine wp_then (a₁.fine.spec (spec_add.key ⟨st, m, rfl⟩) r) ?_
  rintro u _ ⟨_, o₂, s₂, rfl, ⟨k₂, rfl, -, picks, even, -, key, shape, first, is, zero⟩, a₂⟩
  have st' : o₁.sheets[sheet.number]! = st := key_eq m
  have start z card side b i : u.entry z [card, side, b, i] = L.start z [card, side, b, i] := by
    have := (a₁.fine.low.o.sheets.1 st (Array.mem_of_getElem? m)).all
    rw [is, zero (st' ▸ empty)]
    simp [All.withO, st', Secret.part.V, Secret.view.V, this, digits.V, Layout.start, L, all]; rfl
  refine wp_then (a₂.fine.spec (spec_addFolds.key k₂) r) ?_
  rintro _ _ ⟨_, o₃, s₃, rfl, ⟨k₃, rfl, -⟩, a₃⟩
  have lodged := h.lodged.1
  have read i z (m : w.1.Has i z) : z.table.id = i ∧ ∀ _ : Unit, z.Fine γ.μ γ.θ w.2.s := ⟨(fine.rows i z m).1, fun _ => (fine.rows i z m).2.1⟩
  refine wp_then (wp_takeRows (w := w.withO o₃ s₃) read fun t m => (ok.each _ (List.mem_map_of_mem m)).2.2.2.2.2.1) fun zs _ took =>
    wp_then (wp_takeMembers (fun i z m => read i z (took.2.2 i z m).1) lodged) fun zss _ took' => ?_
  have left := took.left lodged h.grams.length_eq took'
  obtain ⟨⟨_, rfl⟩, taken, -⟩ := took; obtain ⟨⟨v, rfl⟩, taken', -⟩ := took'
  have a₄ : γ₀.Step (w.withO o₃ s₃) (r + 0) γ₀ ({ w.1 with rowValues := v }, (w.withO o₃ s₃).2) (r + 0) := ⟨{ Ghost.Later.refl (γ := γ₀) (w := w.withO o₃ s₃) with },
    { a₃.fine with rows := fun i z m => (a₃.fine.rows i z (left i z m).1).imp_right (.imp_right fun k i z m => k i z (left i z m).1) }, (⟨·, trivial⟩)⟩
  have own t (m : t ∈ x.tables) : γ.θ t.toTable.id = L.switch X γ.ref t.toTable.id := h.switched ▸ Lodging.apart lodged m _
  refine wp_bind (wp_fromP (wp_mono (Lodging.takes (X := fun _ => X) lodged ok all a₄.fine.low.o.state.1
    (fun _ _ m => h.switched ▸ Lodging.viewed lodged m _) (fun _ => own) taken') fun bs s₄ ⟨made, δ, g₄, e₄⟩ => ?_))
  let qs : List Lodger := (x.paged y).zip bs.unzip.1; change Produced x y qs _ at made
  replace a₄ := a₄.trans ((a₄.fine.gains g₄ (r + valueAll bs.unzip.2 (lodgedOperands qs L X))).recast (by rw [e₄ ()]; ring) rfl id)
  obtain ⟨grams, lens⟩ := forall₂_flat h.grams
  have means : RowsMean (fun _ : Unit => X) (Mind.chained x y) (fun _ => γ.μ) L x.tables (x.tables.flatMap x.groups) y.grams.flatten y.chained zs :=
    ⟨⟨ok, rfl, all⟩, grams.imp fun _ _ ⟨_, m, k⟩ => ⟨_, (ok.each _ (List.mem_map_of_mem m)).2.2.1, k.2.1, fun _ => k.2.2⟩,
      h.chained.imp fun _ _ k => ⟨k.2.1, fun _ => k.2.2⟩, List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 taken).imp_right fun k t _ m z n =>
        let ⟨a, b⟩ := k m z n; ⟨a, (b ()).z.2.2.2, fun _ => ⟨γ.ref, (b ()).means.trans (by
          simp only [RowValues.V.read, Slab.read, Slab.entry, show z.table.slab.id = t.toTable.id from a.1, own t (List.of_mem_zip m).1])⟩⟩)⟩
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₄.fine.spec ((spec_twoRows means _ (lodgedOperands qs L X)).key k₃) r) ?_)))
  rintro two _ ⟨μ₅, o₅, s₅, rfl, ⟨k₅, beside⟩, a₅⟩
  obtain ⟨owes, fit⟩ := Lodging.owed (zs := zs) lodged ok all made beside
  have among := Lodging.among (zs := zs) (two := two) lodged made
  have moved f r := Lodging.moved (zs := zs) (f := f) (r := r) lodged ok all made beside
  obtain ⟨sa, long, -⟩ := beside
  dsimp only at a₅; rw [owes, ← add_assoc] at a₅
  generalize (List.sum (List.map _ (x.seated qs two)) : F) = z at a₅ moved
  generalize Mind.terms x y zs qs two = parts at a₅ moved among
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₅.fine.spec ((spec_oneRow (L := L) (C := C) (R := L.laid γ.ref) (Y := x.sums γ) (X := X)
    (all := parts) fits ⟨rfl, rfl⟩ ok.rows sa few).key k₅) (r + z)) ?_)))
  rintro one _ ⟨μ₆, o₆, s₆, rfl, ⟨k₆, masked, cornered⟩, a₆⟩
  rw [half]
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₆.fine.spec ((spec_bindLanes (X := X) (all := parts) ok.rows few masked
    cornered).key k₆) (r + z)) ?_)))
  rintro out _ ⟨μ₇, o₇, s₇, rfl, ⟨⟨st₇, m₇, k₇⟩, ⟨onCard, onLane, high, low, rest, points, lanes⟩, bound⟩, a₇⟩
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₇.fine.spec spec_commit (r + z + Reduced.coef.V out.left.head! 0 *
    L.atLanes parts X one.ofQ one.ofL (one.lambda [·]) (pointOf out.point))) ?_)))
  rintro _ _ ⟨μ₈, o₈, s₈, rfl, ⟨-, fixed⟩, a₈⟩
  replace fixed : s₈.Fixed u.key := by
    rw [key.trans (congrArg (·.all.key) st'), ← k₇, ← key_eq m₇]; exact fixed
  rw [points]
  refine wp_bind (wp_fromP (wp_eqArray_if fun lw lshape lis => ?_))
  replace lis i (m : i < 32) : lw [i] = onLanes (pointOf out.point) i := (lis i m).trans (lanes i m)
  replace bound := bound _ lis
  have before : γ₀.Step w r { γ₀ with μ := μ₈ } (All.withO ({ w.1 with rowValues := v }, w.2) o₈ s₈) _ _ :=
    (((((((a₁.trans a₂).trans a₃).trans a₄).trans a₅).trans a₆).trans a₇).recast (add_zero r).symm (add_zero _) id).trans a₈
  obtain ⟨masked₇, -, -⟩ := a₇.later.low.keeps.masked masked
  obtain ⟨masked₈, -, claimed⟩ := a₈.later.low.keeps.masked masked₇
  obtain ⟨_, _, told, -⟩ := cornered
  clear a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  have same := before.later.same
  have signs₈ := before.later.low.signs_eq f₀.low signs
  have sums : x.sums { γ₀ with μ := μ₈ } = x.sums γ := by
    funext card row lane; have k := h.Y.2.2.2.2.2; unfold Stage.V.sums; revert k; cases x.plain; · exact fun _ => rfl
    exact fun k => by have := (before.later.low.keeps _ k.2.2.2).2; simp only [Option.elim, γ₀] at this ⊢; rw [this]
  let f : Folded.V := ⟨x.tables, x.sides, x.numbers, u, ⟨one.lambda.shape, one.lambda.entry⟩, out.left.head!.weights[2]!, lw⟩
  have lies : Lies L f := ⟨ok, rfl, rfl, by rw [shape, all]; rfl, picks, onCard.1⟩
  have lies' : f.Lies L := ⟨rfl, rfl, rfl, all, ok, fun t m => ⟨(h.tables t m).1.paged, fun n => ((h.tables t m).1.coded n).imp_right And.left⟩⟩
  have long : f.tables.length ≤ (zs.zip two.onValues).length := by simp [f, long, taken.length_eq.le]
  have tables := lies.parted_tables (v := Mind.chained x y) long
  let U := L.row (u.at μ₈)
  replace moved a := moved f U lies rfl long lens a out.left.head! one.ofQ one.ofL bound.total
  dsimp only at moved
  generalize hd : (List.sum _ : F) + List.sum _ = d at moved
  generalize hH : Layout.chainWeights (F := F) _ _ _ _ _ _ _ = H at moved
  generalize hW : (List.sum (List.map _ (List.map (β := OnPages.V) _ _)) : F) = W at moved
  refine wp_then (wp_checkSyndromes (f := f) (r := r + (d + (L.dot H U + W))) before.fine (h₀.toWithin.later f₀ before.later.low
    ⟨same.1, same.2.1, same.2.2.1⟩).1 h.closed rfl told.shapes.1 onCard.1 bound.total masked₈ U) fun q w₉ ⟨γ₉, b₁, qA, closed, has⟩ => ?_
  simp only [Stage.V.checks, signs₈, sums, claimed] at b₁
  obtain ⟨fixed₉, -⟩ := b₁.later.low.keeps _ fixed
  have U₉ : L.row (f.u.at γ₉.μ) = U := congrArg _ (b₁.later.low.keeps.at fixed 1)
  generalize ho : q.worth _ _ _ = owed at b₁
  refine wp_bind (wp_fromP (wp_ghost (wp_bind (wp_fromP (wp_mono (wp_absent lies b₁.fine.low.o.state.1 γ₉.μ
    (w₉.2.s.worth γ₉.μ + (w₉.2.o.worth γ₉.μ + γ₉.rider w₉ (r + (d + (L.dot H U + W)) + owed) + 0))) fun _ t₁ ⟨_, g₁, _, absent⟩ => ?_)))))
  have b₂ := b₁.fine.stepP (a := 0) (b := 0) g₁ (g₁.toKeeps _) (fun _ _ => rfl) fun e => absent sure (by linear_combination e - g₁.worth γ₉.μ)
  refine wp_bind (wp_fromP (wp_mono (wp_weighHurried lies (fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm) g₁.fine)
    fun chunks t₂ ⟨early, hc, g₂⟩ => ?_))
  rw [parted_chunks (v := Mind.chained x y)] at hc
  refine wp_bind (wp_fromP (wp_mono (wp_weighPlain lies start (fun _ m => (List.of_mem_zip (List.mem_of_mem_filter m)).1)
    (fun k => _ * (_ * two.onSquares k)) (fun k => _ * (_ * two.onTotals k)) g₂.fine) fun _ t₃ g₃ => ?_))
  have after := (b₁.trans (b₂.recast (add_zero _).symm rfl id)).trans ((b₂.fine.gains (g₂.trans g₃) (r + hurriedOn L x.tables chunks hurried (L.row (f.u.at γ₉.μ)) + (L.dot H U + owed + W))).recast (by
    simp only [Pi.add_apply, U₉, ← hd, f]; ring) rfl id)
  have later := before.later.trans after.later
  have none : γ₉.onU = w₉.1.owed := by have := b₁.fine.onU; rwa [closed] at this
  have signs₉ : w₉.2.signs γ₉.μ = w.2.signs γ.μ := later.low.signs_eq f₀.low signs
  have kept i z (m : w₉.1.Has i z) := (has i z m).imp_right (left i z)
  refine wp_bind (wp_fromD (wp_get (wp_bind (wp_modifyGet (wp_pure ⟨{ γ₉ with
    onU := L.dot H U + owed + (W + w₉.1.owed), debt := L.Absent U → L.But (Matrix.errorsOf x.A.g) fun side n => U side n = f.of L (L.laid γ.ref) side n },
    ⟨later.low, ⟨later.same.1, later.same.2.1, later.same.2.2.1⟩, { after.fine with
      onU := ⟨L, H, lies, lies', List.forall_mem_map.2 (fit f _ _ _ fun a u b v => (lis _ (by omega)).trans (onLane a u b v).symm), ⟨even, ((g₁.trans (g₂.trans g₃)).keeps _ fixed₉), start⟩, ⟨le_rfl, by simp [All.withO]⟩,
        ⟨later.low.signs signs ▸ signs, qA ▸ ⟨listed, fits, room⟩⟩, ?_, fun k p s fs shape low => ?_⟩ }, fun ⟨k, close⟩ => ?_, later.regions.1, fun i lt z m => ?_⟩,
    { (h₀.toWithin.later f₀ later.low ⟨later.same.1, later.same.2.1, later.same.2.2.1⟩).1 with
      fold := ⟨rfl, rfl, lies', lies, told.shapes.1, lshape, _, rfl, rfl⟩, rows := fun i z m => ?_, pays := ?_ }, fun t m z k => ?_, early⟩)))))
  · have e : owed = _ := ho.symm.trans ((by rw [qA, signs₉]; rfl : _ = _).trans (owed_worth (q := q) (L := L) (w₉.2.signs γ₉.μ) U))
    dsimp only; rw [U₉]
    refine congrArg₂ _ ((congrArg (L.dot H U + ·) e).trans ?_) (congrArg (· + _) hW.symm)
    simp only [Layout.dot, Pi.add_apply, add_mul, sum_add_distrib, add_sub_assoc]; rfl
  · obtain ⟨V', e, sums⟩ := byBlock_eq x.chain y.onSums lw (k.points[2]!.take (log2 (block / c))) shape (all ▸ ok.cards)
    refine wp_bind (e ▸ wp_pure (wp_then (wp_forGains _ fs fun _ _ _ f => wp_then (wp_addKnown f) fun _ _ g => wp_pure ⟨rfl, g⟩)
      fun _ _ g => wp_pure (g.congr fun _ => Eq.trans (b := L.dot _ _) (h₂ := by rw [hH]) <| lies.chainAt tables hc (by rw [all]; exact low) fun t m b lt => ?_)))
    have : t.A ≤ 2048 * x.chain.periods := (h.chain.fits.each t m).2
    rw [all]; exact sums b (by rw [Slab.blocks, ceilDiv] at lt; omega)
  · have k : γ₉.Holds (w₉.withO w₉.2.o t₃) (r + hurriedOn L x.tables chunks hurried (L.row (f.u.at γ₉.μ)) + (L.dot H U + owed + W)) :=
      ⟨by rw [none, add_assoc, add_assoc _ W]; exact k, later.same.2.2.2.2 trivial⟩
    obtain ⟨k, ⟨⟨syn, samples⟩, absent⟩, -⟩ := after.holds k
    rw [U₉] at absent
    have dist := (far _ listed).checks ok room (all ▸ signs₈ ▸ k.squares (before.later.low.signs signs ▸ signs))
    rw [all] at dist
    obtain ⟨near, eq⟩ := bound.decodes dist.1 dist.2 U syn samples (close absent)
    rw [moved absent, folded_congr ok among (eq : ∀ s < _, ∀ i < _, _ =
      L.fold _ _ _ X s i)] at k
    obtain ⟨k, ⟨⟨⟨-, diagonal⟩, -⟩, -⟩, -⟩ := before.holds (by rw [bound.left, Pi.zero_apply, Pi.zero_apply, add_zero, add_assoc]; exact k)
    exact ⟨k.1, h.pays near fun t m i lt => Lodging.diagonal lodged diagonal t m i (lt.trans_le (ok.each t m).2.2.1)⟩
  · exact (kept i z m).elim (fun e => (h.Y.2.2.2.1 (e.1 ▸ lt)).elim) fun e => ⟨z, e.1⟩
  · exact (kept i z m).elim .inr fun e => .inl (later.same.2.2.1 ▸ (rows i z e.1).resolve_right e.2)
  · exact U₉ ▸ later.same.2.1 ▸ id
  · exact (kept _ z k).elim (fun e => (List.nodup_cons.1 lodged.apart).1 (e.1 ▸ List.mem_append.2 (m.imp List.mem_map.2 List.mem_flatMap.2))) (·.2 m)
theorem wp_fold {y} (fine : γ.Fine w) (far : Distant) (h : Rooted x y γ w) (rows : w.1.Open (x.Opens γ)) : wp (Stage.fold.V x y []) w fun f w' =>
    ∃ γ', γ.Turn w r γ' w' ∧ RolledUp x f.1 γ' w' ∧ ∀ id, x.Closes id → ∀ z, ¬w'.1.Has id z :=
  wp_mono (wp_foldHurried fine far h rows) fun _ _ => .imp fun _ k => ⟨by simpa [hurriedOn] using k.1, k.2.imp_right And.left⟩
end Readable.Direct
