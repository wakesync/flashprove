-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 5 of a stage with houses, for the honest prover. -/
import Mixed.HonestLater
import Mixed.RowsIn
import Mixed.RootGrams
import Direct.HonestFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {r : Hid → F} {x : Stage.V} {y : AfterRootC.V}
local notation "c" => cardCount
theorem operands_congr {H H' : Type} {σ : H → Sides} {D σ' D' h} {h' : H'} (e : σ h = σ' h') (e' : D h = D' h') (v ps G T n i j) :
    rowOperands G T (List.map (Line.valued x l v σ D) ps) h n i = rowOperands G T (List.map (Line.valued x l v σ' D') ps) h' n j := by
  obtain _ | _ | n := n; · rfl
  · rfl
  simp only [rowOperands, List.getElem?_map]; cases ps[n]?; · rfl
  funext k; simp only [Option.map, Option.elim, Valued.operand, Line.valued, List.getElem?_mapIdx]
  cases (_ :: _ : List _)[k.getD 1 0]? <;> simp only [e, e']
theorem TookIn.pull {H H' : Type} {σ : H → Sides} {D μ μ' s t y} (h : TookIn x l s σ D μ t y) (φ : H' → H)
    (e : ∀ q k, Odd k → s.Fixed k → μ' q k = μ (φ q) k) : TookIn x l s (σ <| φ ·) (D <| φ ·) μ' t y := fun z j =>
  (h z j).imp_right (.imp (fun u _ a m => let ⟨b, J, R, d, k, f⟩ := u _ a m
    ⟨b, J, R, d, k, fun q p => (congrFun (e q _ b.1 b.2) p).trans (f _ p)⟩) fun u _ => u _)
namespace Spot'
theorem Housing.on (h : a.Housing g σ l x) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) (keyed : a'.Keyed σ l) : a'.Housing g' σ l x :=
  ⟨{ h.toLodges with apart := h.apart.imp_right fun u y m => (u y m).imp_left (·.trans_le k.count) }, (h.toWithin.on k signs).1, keyed, fun X m =>
    (h.housed X m).on (let ⟨t, b, e⟩ := List.mem_map.1 (h.houses X m).2.1; (congrArg Table.V.id e).symm.trans_lt (h.tables t b).2.1) k⟩
theorem RootedIn.on (h : a.RootedIn g σ l x y) (k : a.On g a' g') (signs : a'.w.2.i.signs = a.w.2.i.signs) (before : a'.w.1.before = a.w.1.before)
    (closed : a'.w.1.onU = none) : a'.RootedIn g' σ l x y := by
  have X := (h.toWithin.on k signs).2
  have box {G : SecretV} {z v} (m : a.s.Fixed G.key) (b : Boxed (a.ν z) G v) : Boxed (a'.ν z) G v := by simpa only [Boxed, k.odd z _ m] using b
  refine ⟨h.toHousing.on k signs (h.keyed.on k before), ⟨closed, h.closed.2⟩, h.owed, fun z => ?_, ?_⟩ <;> rw [X]
  · exact (h.grams z).imp fun _ _ u => Grams.mono u fun _ _ _ ⟨o, m, s, b⟩ => ⟨o, k.fixed _ m, s, box m b⟩
  · exact h.chained.imp fun _ _ ⟨o, m, s, b⟩ => ⟨o, k.fixed _ m, s, fun z => box m (b z)⟩
theorem Housing.diagonal (h : a.Housing g σ l x) {k} (p : a.L.path k) : DiagonalIn x l (σ k) (a.X x k) := fun t m => by
  have bits := h.toWithin.bitColumns m p
  refine List.forall_mem_cons.2 ⟨fun i _ => totals_of_bits fun _ a _ b _ d _ e _ f => (bits _ a _ b _ d _ e _ f).1 i, ?_⟩
  cases e : l.house t; · nofun
  obtain ⟨B, same⟩ := h.toLodges.table h.laid.2.1 m e
  refine List.forall_mem_map.2 fun z u i _ => ?_
  dsimp only [House.V.totals, House.V.gram]
  refine sum_congr rfl fun _ u₀ => sum_congr rfl fun _ u₁ => sum_congr rfl fun _ u₂ => sum_congr rfl fun _ u₃ =>
    sum_congr rfl fun _ u₄ => Eq.symm (Bit.sq ?_)
  unfold House.V.virtual; split; swap; · exact B.idle_bit u _
  rw [mem_range] at *
  exact (bits _ ((B.page_lt u u₁ u₃).trans_eq (congrArg (·.J1) same.symm)) _ (one_pos.trans_eq (B.sizes.1.symm.trans (congrArg (·.J2) same.symm))) _
    ((B.place_lt u u₂).trans_eq (congrArg (·.A) same.symm)) _ (h.laid.2.2.1 ▸ u₀) _ u₄).1 i
theorem Keyed.sides (h : a.Keyed σ l) (bits : l.bits.isSome) : a.L.mind.sides l.bits = σ := funext fun k => (h.read bits k).symm
theorem Keyed.settled (h : a.Keyed σ l) (bits : l.bits.isSome) (b : a.Base) : a.L.Settled σ := h.sides bits ▸ b.tables.map (Sides.read l.bits)
end Spot'
/-- Behind the hint grams with tenants. -/
theorem hp_twoRowsIn {taken} {P : Hid → Prop} (st : a.Stands g r) (h : a.RootedIn g σ l x y) (bits : l.bits.isSome) (path : ∀ k, a.L.path k → P k)
    (took : List.Forall₂ (TookIn x l a.s (fun k : {k // P k} => σ k) (a.X x ·) (a.ν ·)) x.tables taken)
    (ops : a.L.mind.operand = (a.L.mind.gramsWith x y taken.unzip.1 (l, taken.unzip.2)).operand) : let ps := linesOf x y taken
    hp A (liftO (twoRows.V y.grams.flatten (x.tables.zip (y.chained.zipWith (· :: ·.map (·.z)) taken.unzip.1)) x.rows [])) a.w a.L fun two w L =>
      let all := termsIn x l (Mind.chained x y) two ps; let X k := x.wide l (σ k) (a.X x k) true
      ∃ o s, w = (a.below o s L).w ∧ Gentle a.o a.s a.L o s L ∧
        (two.a.shape = [x.rows] ∧ two.onValues.length = x.tables.length ∧ (∀ g ∈ guests l two ps, g.Ok x l) ∧ ps.map (·.t) = x.tables ∧
          x.tables.zip (taken.unzip.1.zip two.onValues) = (ps.zip two.onValues).map (fun q => (q.1.t, q.1.zs, q.2)) ∧
          x.tables.zip (taken.unzip.2.zip (two.onValues.zip (starts (y.grams.map (·.length))))) =
            (ps.zip two.onValues).map fun q => (q.1.t, q.1.cs, q.2, q.1.gram)) ∧
        (a.o.After a.s a.L o s L ∧ a.o.Frame a.L o s L) ∧ a.Till g ⟨w, L, a.ν⟩ g fun k =>
          r k + (x.layout.Q all (X k) (two.a [·]) (two.b [·]) + x.layout.l all (X k) (two.a [·])) := by
  intro ps; let _ := A.judge
  have sure := st.1.sure
  obtain ⟨_, _, f⟩ := sure.shape
  obtain ⟨k₀, p₀⟩ := sure.some
  let μ (q : {k // a.L.path k} × Meanings) : Meanings := fun key => if Odd key ∧ a.s.Fixed key then a.ν q.1 key else q.2 key
  have : Nonempty ({k // a.L.path k} × Meanings) := ⟨⟨k₀, p₀⟩, 0⟩
  have m : MeansIn x l a.s (σ ·.1) (a.X x ·.1) μ (Mind.chained x y) y taken :=
    ⟨took.imp fun _ _ u => u.pull (fun q : {k // a.L.path k} × Meanings => ⟨q.1, path _ q.1.2⟩) fun _ _ b d => if_pos ⟨b, d⟩,
      fun q => (h.grams q.1).imp fun _ _ u => Grams.mono u fun _ _ _ ⟨b, d, e, u⟩ => ⟨e, fun l => (congrFun (if_pos ⟨b, d⟩) l).trans (u l)⟩,
      h.chained.imp fun _ _ ⟨b, d, e, u⟩ => ⟨e, fun q l => (congrFun (if_pos ⟨b, d⟩) l).trans (u _ l)⟩⟩
  have op n i k : a.L.mind.operand n i k = rowOperands (fun j => (gramIn x l (σ k) (a.X x k) j).1) (fun j => (gramIn x l (σ k) (a.X x k) j).2)
      (ps.map (Line.valued x l (Mind.chained x y) σ (a.X x))) k n 0 := by
    rw [ops, Mind.gramsWith, h.keyed.sides bits]; simp only [Mind.operand, Mind.operands, Function.update_self, Nat.unpaired, Nat.unpair_pair]; rfl
  have same (q : {k // a.L.path k} × Meanings) n : (a.L.mind.operand n · q.1.1) = _ := funext fun i => (op n i q.1).trans
    (operands_congr (σ' := fun q : {k // a.L.path k} × Meanings => σ q.1) (D' := (a.X x ·.1)) (h' := q) rfl rfl _ _ _ _ n 0 i)
  rw [twoRows_eq]
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_bind (hp_lift (hp_of (m.wp h.toLodges h.laid.2.1 h.laid.2.2.1 f.state.1 0) ?_))))))
  rintro ws s₁ ⟨⟨d, ⟨δ, gains, e⟩, zero, -⟩, left⟩
  rw [List.append_nil]
  have first := went_gains sure gains
  refine hp_bind ((serves_move fun k k' u n _ i _ l _ => ?_).use first.sure fun out o s L went ⟨still, gentle, _, moved⟩ => hp_listCases
    (fun _ => hp_lift (hp_wp wp_fail)) fun G _ u => hp_listCases (fun _ => hp_lift (hp_wp wp_fail)) fun T rest u' => hp_pure ?_)
  · have b := h.keyed.settled bits st.1.toBase k k' u; have d := st.1.toBase.laid (x := x) k k' u
    rw [op, op, operands_congr b d, b, d]
  rw [u, u'] at moved went
  replace left := left _ _ _ _ _ (moved.left.imp fun _ _ => And.left)
  obtain ⟨sa, -, long, ok⟩ := (left (⟨k₀, p₀⟩, 0)).1
  refine ⟨o, s, rfl, .trans ⟨(sure_gains sure gains).2.2.2, gains.pending ▸ fun _ => id, rfl⟩ gentle,
    ⟨sa, long.trans (by rw [← m.tables, List.length_map]), ok, m.tables, m.zips _⟩,
    ⟨after_trans first.after went.after, frame_trans first.after went.after first.frame went.frame⟩,
    st.went ((first.ride _).trans (by simpa only [Pi.zero_apply, add_zero] using went)) (fun _ _ _ => rfl) fun k D ν _ means _ => ?_⟩
  let q : {k // a.L.path k} × Meanings := (⟨k, means.1.path⟩, ν)
  have e := e q; dsimp only at e
  rw [show μ q = ν from funext fun key => ite_eq_right_iff.2 fun b => (means.2 key b.1 b.2).symm, zero q (h.toHousing.diagonal means.1.path)] at e
  rw [e, valueAll, owedAll, sum_congr rfl fun n m => congrArg _ (same q n), (left q).2, sum_congr rfl fun n m => congrArg _ (same q n)]
  simp [q, ps]
end Readable.Direct
