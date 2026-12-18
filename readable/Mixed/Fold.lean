-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 of a stage with houses. -/
import Mixed.Later
import Mixed.FoldEnd
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand Sumcheck
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem spec_twoRowsIn {D v y taken n μ o s s₀} (m : MeansIn x l s₀ (fun _ : Unit => σ) (fun _ => D) (fun _ => μ) v y taken) (h : Lodges l x n) (ok : x.layout.Ok)
    (cards : x.layout.cards = c) : let ps := linesOf x y taken
    Spec (twoRows.V y.grams.flatten (x.tables.zip (y.chained.zipWith (· :: ·.map (·.z)) taken.unzip.1)) x.rows []) μ o s 0
      (fun two _ => let all := termsIn x l v two ps; let X := x.wide l σ D true; x.layout.Q all X (two.a [·]) (two.b [·]) + x.layout.l all X (two.a [·]))
      (fun two _ _ _ => two.a.shape = [x.rows] ∧ two.b.shape = [x.rows] ∧ two.onValues.length = ps.length ∧ ∀ g ∈ guests l two ps, g.Ok x l)
      fun _ _ => DiagonalIn x l σ D := fun r fine => by
  rw [twoRows_eq]
  refine wp_bind (wp_lift (wp_mono (m.wp h ok cards fine.state.1 fun _ => s.worth μ + o.worth μ + r) ?_))
  rintro z s₁ ⟨⟨d, ⟨δ, gains, e⟩, -, luck⟩, left⟩
  rw [List.append_nil]
  refine wp_bind ((spec_move (rowOperands (fun k => (gramIn x l σ D k).1) (fun k => (gramIn x l σ D k).2)
    ((linesOf x y taken).map (Line.valued x l v (fun _ : Unit => σ) fun _ => D)) ())).use r (fine_gains fine gains).1
    fun out μ' o' s' later fine' ⟨_, _, moved⟩ back => wp_listCases (fun _ => wp_lift wp_fail) fun g _ u => wp_listCases (fun _ => wp_lift wp_fail) fun t zs u' => wp_pure ?_)
  rw [u, u'] at moved back
  obtain ⟨a, b⟩ := left _ _ _ _ _ (moved.left.imp fun _ _ => And.left) ()
  refine ⟨μ', later_trans (fine_gains fine gains).2 later, fine', a, fun h => ?_⟩
  obtain ⟨h, owes⟩ := (holds_gains fine gains).1 (back (by rw [owedAll, b]; exact h)).1
  have := luck sure (fun _ => by rw [e (), valueAll] at h; linear_combination h) ()
  exact ⟨⟨by rw [add_zero]; exact this.1, owes⟩, this.2⟩
set_option maxHeartbeats 400000 in
theorem wp_foldIn {y hurried} (fine : γ.Fine w) (far : Distant) (h : RootedIn σ l x γ w y) (bits : l.bits.isSome) (rows : w.1.Open (x.OpensIn l γ.base)) :
    wp (Housed.foldIn.V l x y hurried) w fun p w' => ∃ γ', let f := p.1
      γ.Turn w r γ' w' (r + hurriedOn x.layout x.tables f.2 hurried (x.layout.row (f.1.u.at γ'.μ))) ∧ RolledIn σ { l with onU := p.2.1, veiled := p.2.2 } x γ' w' f.1 ∧
      (∀ z id, (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id → ¬w'.1.Has id z) ∧ ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  obtain ⟨-, ok, all, one⟩ := h.within.laid
  obtain ⟨signs, listed, fits, room⟩ := h.within.matrix
  have two : x.sides = 2 := by have := ok.sides; have : x.sides ≠ 1 := fun e => by simpa [h.plain] using one.1 e
                               change x.sides = 1 ∨ x.sides = 2 at *; omega
  let L := x.layout; let C := x.checks γ w; let γ₀ : Ghost := { γ.inner l with debt := True }; let X := x.decoded γ₀ w
  obtain ⟨eX, eN⟩ : X = x.decoded γ w ∧ _ := h.toLodges.inner (γ := γ) (w := w)
  have f₀ : γ₀.Fine w := { fine with onU := by have := fine.onU; rw [h.closed.1] at this ⊢; exact this }
  have h₀ : Within x γ₀ w := { h.within with }
  have half : c / 2 = L.half := by rw [← all, ← two]; exact Nat.mul_div_cancel_left _ (by have := ok.sides; omega : 0 < x.layout.sides)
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
  have keeps₃ := ((a₁.trans a₂).trans a₃).later.low.keeps
  refine wp_then (wp_takeAllIn (σ := fun _ : Unit => σ) (D := fun _ => X) (θ := fun _ => γ.θ) (μ := fun _ => γ.μ) h.toLodges ok all
    ⟨fun _ t m => (congrFun h₀.switch _).trans ((ok.switch_mem m).trans (ok.switch_mem m).symm), fun _ => h.lodges, fun i z m =>
      let ⟨a, b, _⟩ := fine.rows i z m; ⟨a, b.z.1, b.z.2.2.2⟩, fun i z m => let ⟨_, b, _⟩ := a₃.fine.rows i z m; ⟨Nat.odd_iff.2 b.z.2.1, b.z.2.2.1, fun _ => b.means⟩⟩
    a₃.fine.low.o.state.1 fun k m => (a₃.fine.low.o.pending k m).1) ?_
  rintro taken _ ⟨v, s₄, δ, ν, rfl, given, took, left⟩
  have a₄ : γ₀.Step (w.withO o₃ s₃) (r + 0) γ₀ ({ w.1 with rowValues := v }, (w.withO o₃ s₃).2) (r + 0) := ⟨⟨.refl, ⟨rfl, rfl, rfl, .rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
    { a₃.fine with rows := fun i z m => (a₃.fine.rows i z (left i z m).1).imp_right (.imp_right fun k i z m => k i z (left i z m).1) }, (⟨·, trivial⟩)⟩
  have keeps₄ : Keeps γ.μ s₃ (ν ()) s₄ := fun k a => ⟨given.gains.keeps k a, given.keeps () k (.inl a)⟩
  have a₄' := a₄.fine.stepP (r := r) (a := 0) (b := 0) (P := True) given.gains keeps₄ (fun k a => given.keeps () k (.inr a)) fun e => ⟨by
    have := given.gains.worth (ν ()); rw [given.zero () _ fun _ _ _ => rfl, a₃.fine.low.o.state.1.worth keeps₄] at this
    exact (congrArg (· + _) ((add_zero _).symm.trans this.symm)).trans e, trivial⟩
  have old k (a : w.2.s.Fixed k) : ν () k = γ.μ k := given.keeps () k (.inl (keeps₃ k a).1)
  have means : MeansIn x l s₄ (fun _ : Unit => σ) (fun _ => X) (fun _ => ν ()) ((x.chain.sifting c).v y.onSums) y taken :=
    ⟨took, fun _ => eX ▸ h.grams.imp fun t Gs ⟨G, more, e, a, b⟩ => ⟨G, more, e, ⟨a.2.1, fun i => (congrFun (old _ a.1) i).trans (a.2.2 i)⟩, by
      revert b; cases l.houses.find? _; exacts [id, .imp fun _ _ a => ⟨a.2.1, fun i => (congrFun (old _ a.1) i).trans (a.2.2 i)⟩]⟩,
      eX ▸ h.chained.imp fun _ _ k => ⟨k.2.1, fun _ i => (congrFun (old _ k.1) i).trans (k.2.2 i)⟩⟩
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₄'.fine.spec ((spec_twoRowsIn means h.toLodges ok all).key k₃) r) ?_)))
  rintro tw _ ⟨μ₅, o₅, s₅, rfl, ⟨k₅, sa, -, long, G⟩, a₅⟩
  generalize hps : linesOf x y taken = ps at long G a₅
  have lined : ps.map (·.t) = x.tables := hps ▸ means.tables
  generalize hall : termsIn x l _ tw ps = terms at a₅
  rw [show log2 (Setting.parameters.cards / 2) = L.w by rw [← two]; rfl]
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₅.fine.spec ((spec_oneRow (L := L) (C := C) (R := L.laid γ₀.ref) (Y := x.sums γ) (X := x.wide l σ X true)
    (all := terms) fits ⟨rfl, rfl⟩ ok.rows sa few).key k₅) r) ?_)))
  rintro one _ ⟨μ₆, o₆, s₆, rfl, ⟨k₆, masked, cornered⟩, a₆⟩
  have idle := idle_in (σ := σ) (D := X) (v := (x.chain.sifting c).v y.onSums) (ofQ := one.ofQ) (ofL := one.ofL)
    (f := ⟨[], 0, 0, u, ⟨one.lambda.shape, one.lambda.entry⟩, default, default⟩) h.toLodges ok all lined G
  simp only [hall] at idle
  generalize hI : List.sum (α := F) _ = I at idle
  rw [half]
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₆.fine.spec ((spec_bindLanes (X := x.wide l σ X false) (all := terms) ok.rows few masked
    cornered).key k₆) (r + I)) ?_)))
  rintro out _ ⟨μ₇, o₇, s₇, rfl, ⟨⟨st₇, m₇, k₇⟩, ⟨onCard, onLane, high, low, rest, points, lanes⟩, bound⟩, a₇⟩
  refine wp_bind (wp_fromP (wp_ghost (wp_then (a₇.fine.spec spec_commit (r + I + Reduced.coef.V out.left.head! 0 *
    L.atLanes terms (x.wide l σ X false) one.ofQ one.ofL (one.lambda [·]) (pointOf out.point))) ?_)))
  rintro _ _ ⟨μ₈, o₈, s₈, rfl, ⟨-, fixed⟩, a₈⟩
  replace fixed : s₈.Fixed u.key := by
    rw [key.trans (congrArg (·.all.key) st'), ← k₇, ← key_eq m₇]; exact fixed
  rw [points]
  refine wp_bind (wp_fromP (wp_eqArray_if fun lw lshape lis => ?_))
  replace lis i (m : i < 32) : lw [i] = onLanes (pointOf out.point) i := (lis i m).trans (lanes i m)
  replace bound := bound _ lis
  have before : γ₀.Step w r { γ₀ with μ := μ₈ } (All.withO ({ w.1 with rowValues := v }, w.2) o₈ s₈) _ _ :=
    ((((((((a₁.trans a₂).trans a₃).trans a₄).trans a₄').trans a₅).trans (a₆.recast rfl (by rw [add_assoc, add_comm I]; exact congrArg _ idle.symm) id)).trans
      a₇).recast (add_zero r).symm (add_zero _) id).trans a₈
  obtain ⟨masked₇, -, -⟩ := a₇.later.low.keeps.masked masked
  obtain ⟨masked₈, -, claimed⟩ := a₈.later.low.keeps.masked masked₇
  obtain ⟨_, _, told, -⟩ := cornered
  clear a₁ a₂ a₃ a₄ a₄' a₅ a₆ a₇ a₈ idle
  have same := before.later.same
  have signs₈ := before.later.low.signs_eq f₀.low signs
  have sums : x.sums { γ₀ with μ := μ₈ } = x.sums γ := by funext card row lane; unfold Stage.V.sums; rw [h.plain]; rfl
  let f : Folded.V := ⟨x.tables, x.sides, x.numbers, u, ⟨one.lambda.shape, one.lambda.entry⟩, out.left.head!.weights[2]!, lw⟩
  have lies : Lies L f := ⟨ok, rfl, rfl, by rw [shape, all, ← two]; rfl, picks, onCard.1⟩
  have lies' : f.Lies L := ⟨rfl, rfl, rfl, all, ok, fun t m => ⟨(h₀.tables t m).1.paged, fun n => ((h₀.tables t m).1.coded n).imp_right And.left⟩⟩
  have tables := parts_tables (v := (x.chain.sifting c).v y.onSums) lined long
  let U := L.row (u.at μ₈)
  have moved a := moved_in (σ := σ) (D := X) (v := (x.chain.sifting c).v y.onSums) (f := f) (ofQ := one.ofQ) (ofL := one.ofL) (lanes := out.left.head!) (U := U)
    h.toLodges ok all lined G a bound.total
  simp only [hall] at moved
  generalize hd : List.sum (α := F) _ + List.sum _ = d at moved
  generalize hH : x.layout.chainWeights (_ : F) _ _ _ _ _ = H at moved
  generalize hV : List.sum (α := F) _ = E at moved
  refine wp_then (wp_checkSyndromes (f := f) (r := r + I + (d + L.dot H U + E)) before.fine (h₀.later f₀ before.later.low
    ⟨same.1, same.2.1, same.2.2.1⟩).1 h.closed.1 rfl told.shapes.1 onCard.1 bound.total masked₈ U) fun q w₉ ⟨γ₉, b₁, qA, closed, has⟩ => ?_
  simp only [Stage.V.checks, signs₈, sums, claimed] at b₁
  obtain ⟨fixed₉, -⟩ := b₁.later.low.keeps _ fixed
  have U₉ : L.row (f.u.at γ₉.μ) = U := congrArg _ (b₁.later.low.keeps.at fixed 1)
  generalize ho : q.worth _ _ _ = owed at b₁
  refine wp_bind (wp_fromP (wp_ghost (wp_bind (wp_fromP (wp_mono (wp_absent lies b₁.fine.low.o.state.1 γ₉.μ
    (w₉.2.s.worth γ₉.μ + (w₉.2.o.worth γ₉.μ + γ₉.rider w₉ (r + I + (d + L.dot H U + E) + owed) + 0))) fun _ t₁ ⟨_, g₁, _, absent⟩ => ?_)))))
  have b₂ := b₁.fine.stepP (a := 0) (b := 0) g₁ (g₁.toKeeps _) (fun _ _ => rfl) fun e => absent sure (by linear_combination e - g₁.worth γ₉.μ)
  have onLane' a u b v := (lis _ (by omega : 8 * a + b < 32)).trans (onLane a u b v).symm
  refine wp_bind (wp_fromP (wp_mono (wp_weighHurried lies onLane' g₁.fine) fun chunks t₂ ⟨early, hc, g₂⟩ => ?_))
  have zips := hps ▸ means.zips tw.onValues
  simp only [show f.tables = x.tables from rfl, zips.1] at hc g₂
  rw [parts_chunks (v := (x.chain.sifting c).v y.onSums)] at hc
  have keys₉ := h.keys.keeps (before.later.trans b₁.later).low.keeps
  have owing (ne : l.houses ≠ []) : l.owed ≠ [] := by
    obtain ⟨Y, a⟩ := List.exists_mem_of_ne_nil _ ne; obtain ⟨z, b⟩ := List.exists_mem_of_ne_nil _ (h.houses Y a).1.some
    exact h.owed ▸ List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_flatMap.2 ⟨Y, a, b⟩))
  rw [zips.2]
  refine wp_bind (wp_fromP (wp_mono (wp_weighIn (two := tw) (hurried := hurried) (f := f) one.ofQ one.ofL out.left.head! h.toLodges ok all lies rfl start told.shapes.1 onLane'
    (fun ne => (keys₉.sides (owing ne)).1.2.2.1) g₂.fine (ps.zip tw.onValues) fun p m => ⟨lined ▸ List.mem_map_of_mem (List.of_mem_zip m).1,
      fun g a => G g (List.mem_flatMap.2 ⟨p, m, a⟩)⟩) fun onU t₃ ⟨veils, g₃⟩ => ?_))
  have gains := g₁.trans (g₂.trans g₃)
  refine wp_bind (wp_fromP (wp_mono (wp_veil g₃.fine fun k m => (b₁.fine.low.o.pending k (gains.pending ▸ m)).1) fun vs t₄ ⟨ε, g₄, veil⟩ => ?_))
  obtain ⟨μ', keeps, evens, worth, box⟩ : ∃ μ', Keeps γ₉.μ t₃ μ' t₄ ∧ (∀ k, Even k → μ' k = γ₉.μ k) ∧ ε μ' = E ∧ ∀ e ∈ vs.head?, Boxed μ' e fun _ => E := by
    cases e : vs.head? <;> rw [e] at veil
    · refine ⟨_, g₄.toKeeps _, fun _ _ => rfl, ?_, nofun⟩
      rw [veil.2, ← hV, List.eq_nil_iff_forall_not_mem.2 fun g m => List.ne_nil_of_mem (house_mem (G g m).guest.2.1).1 veil.1]; rfl
    · obtain ⟨-, own, new, is⟩ := veil
      exact ⟨_, (g₄.toKeeps _).update new fun i => if InBox i [] then E else 0, fun k a => Function.update_of_ne (by rintro rfl; exact Nat.not_odd_iff_even.2 a own.1) ..,
        by rw [is, Function.update_self, if_pos .nil], by rintro _ ⟨⟩ i; rw [Function.update_self, own.2.2.2]⟩
  have U' : L.row (f.u.at μ') = U := (congrArg _ (keeps.at (gains.keeps _ fixed₉) 1)).trans U₉
  have b₃ := b₂.fine.gains (g₂.trans g₃) (r + hurriedOn L x.tables chunks hurried U + (L.dot H U + owed) + E)
  have b₄ := b₃.fine.stepP (r := r + hurriedOn L x.tables chunks hurried U + (L.dot H U + owed)) (a := E) (b := 0) (P := True) g₄ keeps evens fun e => ⟨by
    have : t₄.worth μ' = t₃.worth μ' + ε μ' := g₄.worth μ'
    rw [worth, g₃.fine.worth keeps] at this; change t₃.worth γ₉.μ + _ = 0; linear_combination e - this, trivial⟩
  have after := ((b₁.trans (b₂.recast (add_zero _).symm rfl id)).trans (b₃.recast (by
    have : (((ps.zip tw.onValues).flatMap (Line.guests l)).map fun g => γ₉.μ l.s.key [g.y.toTenancy.bit, g.y.toTenancy.other] *
        g.idle x.layout f one.ofL (one.ofQ * tw.onSquares g.k) (one.ofL * tw.onTotals g.k)).sum = I :=
      hI ▸ congrArg _ (List.map_congr_left fun g m => congrArg (· * _) (keys₉.other h.owed (G g m)))
    simp only [Pi.add_apply, this, show x.layout.row (f.u.at γ₉.μ) = U from U₉, U₉, ← hd]; ring) rfl id)).trans b₄
  have later := before.later.trans after.later
  have none : γ₉.onU = 0 := by have := b₁.fine.onU; rwa [closed, owed_bare b₁.fine.plain] at this
  have signs₉ : w₉.2.signs μ' = w.2.signs γ.μ := later.low.signs_eq f₀.low signs
  have kept i z (m : w₉.1.Has i z) := (has i z m).imp_right (left i z)
  have keys := h.keys.keeps later.low.keeps
  obtain ⟨μ₉, Ω₉, θ₉, ref₉, base₉, onU₉, debt₉⟩ := γ₉
  obtain ⟨rfl, rfl, rfl, paid⟩ := later.same
  refine wp_bind (wp_fromD (wp_get (wp_bind (wp_modifyGet (wp_pure ⟨⟨μ', Ω₉, γ.θ, γ.ref, γ.base, L.dot H U + owed,
    L.Absent U → L.But (Matrix.errorsOf x.A.g) fun side n => U side n = f.of L (L.laid γ₀.ref) side n⟩,
    ⟨later.low, ⟨rfl, rfl, rfl⟩, { after.fine with
      onU := ⟨L, H, lies, lies', nofun, ⟨even, (g₄.keeps _ (gains.keeps _ fixed₉)), start⟩, ⟨le_rfl, by simp [All.withO]⟩,
        ⟨later.low.signs signs ▸ signs, qA ▸ ⟨listed, fits, room⟩⟩, ?_, fun k p s fs shape low => ?_⟩ }, fun ⟨k, close⟩ => ?_, later.regions.1, fun i lt z m => ?_⟩,
    ⟨⟨⟨h.houses, h.apart.imp_right fun k z m => (k z m).imp_left (·.trans_le later.low.count), h.plain, h.once⟩,
      ⟨fun e => by simp [show l.bits = .none from e] at bits, keys.b, keys.sides, h.owed ▸ veils_read h.toLodges ok all G veils lies two start, ?_⟩, h.lodges,
      fun Y m e => (h.refers Y m e).imp_right fun k z a => ?_⟩, { (h₀.later f₀ later.low ⟨rfl, rfl, rfl⟩).1 with
      fold := ⟨rfl, rfl, lies', lies, told.shapes.1, lshape, _, rfl, rfl⟩, rows := fun i z m => ?_, pays := ?_ }, h.owed⟩, fun z i m k => ?_, early⟩)))))
  · have e : owed = _ := ho.symm.trans ((by rw [qA, signs₉]; rfl : _ = _).trans (owed_worth (q := q) (L := L) (w₉.2.signs μ') U))
    refine Eq.trans ?_ ((congrArg _ ((zero_add _).trans (owed_bare after.fine.plain))).trans (add_zero _)).symm
    refine (congrArg (L.dot H U + ·) e).trans (Eq.trans ?_ (congrArg (L.dot (H + _) · - _) U'.symm))
    simp only [Layout.dot, Pi.add_apply, add_mul, sum_add_distrib, add_sub_assoc]; rfl
  · obtain ⟨V', e, sums⟩ := byBlock_eq x.chain y.onSums lw (k.points[2]!.take (log2 (block / c))) shape (all ▸ ok.cards)
    refine wp_bind (e ▸ wp_pure (wp_then (wp_forGains _ fs fun _ _ _ f => wp_then (wp_addKnown f) fun _ _ g => wp_pure ⟨rfl, g⟩)
      fun _ _ g => wp_pure (g.congr fun _ => Eq.trans (b := L.dot _ _) (h₂ := by rw [hH]) <| Eq.trans (by rw [show L.sides = 2 from two])
        (lies.chainAt tables hc (by rw [all]; exact low) fun t m b lt => ?_))))
    have : t.A ≤ 2048 * x.chain.periods := (h.chain.fits.each t m).2
    rw [all]; exact sums b (by rw [Slab.blocks, ceilDiv] at lt; omega)
  · obtain ⟨k, ⟨⟨⟨syn, samples⟩, absent⟩, -⟩, -⟩ := after.holds ⟨by
      rw [show x.layout.row (SecretV.at _ μ') = U from U'] at k; simpa only [show onU₉ = 0 from none, add_zero] using! k, paid.2 trivial⟩
    rw [U₉] at absent
    have dist := (far _ listed).checks ok room (all ▸ signs₈ ▸ k.squares (before.later.low.signs signs ▸ signs))
    rw [all] at dist
    obtain ⟨near, eq⟩ := bound.decodes dist.1 dist.2 U syn samples (close absent)
    rw [← moved absent eq] at k
    obtain ⟨k, ⟨⟨⟨-, diagonal⟩, -⟩, -⟩, -⟩ := before.holds (by rw [bound.left, Pi.zero_apply, Pi.zero_apply, add_zero]; exact k)
    rw [eX] at diagonal
    refine ⟨k.1, h.pays (eN.1 near) (List.forall_mem_map.2 fun t m i lt => diagonal t m _ (.head _) i (lt.trans_le (ok.each _ (List.mem_map_of_mem m)).2.2.1))
      fun t m Y a e z b i lt => diagonal t m (Y.gram σ L _ t.slab z, Y.totals σ L _ t.slab z) (.tail _ ?_) i ?_⟩
    all_goals obtain ⟨t', m', k⟩ := h.toLodges.housed ok a
    all_goals obtain rfl := List.inj_on_of_nodup_map (h.toLodges.ids ok) m m' (e.symm.trans (house_mem k).2)
    · rw [k]; exact List.mem_map.2 ⟨z, b, rfl⟩
    · exact (lt.trans_eq (congrArg Table.rows.V (h.toLodges.table ok m k).2.symm)).trans_le (ok.each _ (List.mem_map_of_mem m)).2.2.1
  · exact (kept i z m).elim (fun e => (h₀.Y.2.2.2.1 (e.1 ▸ lt)).elim) fun e => ⟨z, e.1⟩
  · change vs.head?.elim _ _
    cases e : vs.head? <;> rw [e] at veil
    · replace veils := veils.length_eq.symm.trans (congrArg _ (List.eq_nil_iff_forall_not_mem.2 fun g m => List.ne_nil_of_mem (house_mem (G g m).guest.2.1).1 veil.1))
      exact List.reverse_eq_nil_iff.2 (List.length_eq_zero_iff.1 veils)
    · refine ⟨owing veil.1, veil.2.1, ⟨even, g₄.keeps _ (gains.keeps _ fixed₉)⟩, fun i => (box _ e i).trans (if_congr .rfl ?_ rfl)⟩
      exact hV.symm.trans (U' ▸ (veil_sum veils lies μ').symm)
  · obtain ⟨b, refers, held⟩ := k z a
    refine ⟨b, later.low.refers refers fun e => ?_, ?_⟩ <;> split at held
    exacts [held.2.2, absurd (held ▸ e) nofun, (if_pos ‹_›).mpr ⟨held.1, held.2.1, (later.low.hashed _ held.2.2).1⟩, (if_neg ‹_›).mpr held]
  · exact (kept i z m).elim .inr fun e => .inl ((rows i z e.1).resolve_right (·.elim (fun ⟨t, m, k⟩ => e.2.1 t m k) e.2.2))
  · exact U' ▸ id
  · refine (kept _ z k).elim (fun e => m.elim (fun ⟨t, m, u⟩ => (h₀.tables t m).2.2.1 (u.trans e.1)) fun ⟨y, m, u⟩ => (h.apart.2 y m).2.1 (u.trans e.1))
      fun e => m.elim (fun ⟨t, m, u⟩ => e.2.1 t m u) e.2.2
theorem wp_housedFold {y hurried} (fine : γ.Fine w) (far : Distant) (h : RootedIn σ l x γ w y) (bits : l.bits.isSome) (rows : w.1.Open (x.OpensIn l γ.base)) :
    wp (Housed.fold.V x y hurried) (l, d, w) fun f p => ∃ γ' onU veiled, let w' := p.2.2
      p.1 = { l with onU, veiled } ∧ p.2.1 = d ∧
      γ.Turn w r γ' w' (r + hurriedOn x.layout x.tables f.2 hurried (x.layout.row (f.1.u.at γ'.μ))) ∧ RolledIn σ p.1 x γ' w' f.1 ∧
      (∀ z id, (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id → ¬w'.1.Has id z) ∧ ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] :=
  wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_mono (wp_foldIn fine far h bits rows) fun _ _ ⟨γ', k⟩ => wp_bind (wp_modifyGet (wp_pure ⟨γ', _, _, rfl, rfl, k⟩)))))))
end Readable.Direct
