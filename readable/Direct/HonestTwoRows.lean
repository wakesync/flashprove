-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Rows with the honest prover. -/
import Direct.HonestStageKit
import Direct.HonestMove
import Direct.RegionFold
import Direct.StageRows
import Direct.StageRootC
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F} {x : Stage.V} {y : AfterRootC.V} {zs : List (List RowValues.V)} {t : Placed.V}
local notation "c" => cardCount
theorem Spot'.Within.bitColumns (h : a.Within g x) (m : t ∈ x.tables) {k} (p : a.L.path k) : let u := t.toTable
    x.layout.Columns (a.X x k) t.slab fun v => (∀ row, Bit (v row)) ∧ Obeys u.rules u.slots u.width u.zeros (Table.rows.V u) v := by
  intro u j1 a1 j2 a2 n a3 card a4 lane a5
  obtain ⟨plain, -, right⟩ := h.tables t m
  obtain ⟨bits, obeys⟩ := (right k p).2 j1 a1 j2 a2 n a3 card (h.laid.2.2.1 ▸ a4) lane a5
  have e row := h.laid.2.1.part_laid (θ := a.θ k) (card := card) (row := row) (lane := lane) ⟨List.mem_map_of_mem m, a1, a2, a3⟩
  have same row (lt : row < Table.rows.V u) := (e row).trans (if_pos lt)
  have fit : u.slots * u.width ≤ Table.rows.V u := le_roundUp plain.align
  refine ⟨fun row => ?_, fun i b d => (same i b).trans (obeys.unused i b d), fun s b i d => (same _ (row_lt fit b ?_)).trans (obeys.planes s b i d),
    fun s b q d => (ruleAt_congr q fun i e => same _ (row_lt fit b (by omega))).trans (obeys.rules s b q d)⟩
  · exact if lt : _ then (congrArg Bit (same row lt)).mpr (bits row lt) else .inl ((e row).trans (if_neg lt))
  · have : u.zeros ≤ u.width := plain.zeros.1
    omega
theorem onGram_of {p} [Big p] {L : Layout} {X : Wide (ZMod p)} {t : Slab} {rules slots width zeros}
    (h : L.Columns X t fun v => (∀ row, Bit (v row)) ∧ Obeys rules slots width zeros t.rows v) :
    OnGram rules slots width zeros t.rows ((32 * L.cards * t.A * (t.J1 * t.J2) : ℕ) : ZMod p) (L.gram X t) := by
  rw [columns_iff] at h
  refine ⟨fun i a b => ?_, fun i a => sum_eq_zero fun s b => ?_, fun r m => ?_⟩
  · rw [gram_eq]; exact sum_eq_zero fun q m => by rw [(h q m).2.unused i a b, mul_zero]
  · rw [gram_eq]; exact sum_eq_zero fun q m => by rw [(h q m).2.planes s (mem_range.1 b) i a, mul_zero]
  · rw [← card_spots, funext₂ gram_eq, ruleOnGram_eq _ fun q m _ _ _ _ => (h q m).1 _,
      sum_eq_zero fun y a => (h _ (mem_product.1 a).1).2.rules _ (mem_range.1 (mem_product.1 a).2) r m, mul_zero]
variable (st : a.Stands g r)
include st
theorem hp_entryConstraints (h : a.Within g x) (m : t ∈ x.tables) :
    hp A (liftO (.lift (entryConstraints.V t.toTable (Table.rows.V t.toTable) (Table.chunks.V t.toTable : ℤ)))) a.w a.L fun G w L =>
      L = a.L ∧ ∃ s ν, w = (a.below a.o s a.L).w ∧ s.pending = a.s.pending ∧ a.Till g ⟨w, a.L, ν⟩ g r ∧ Odd G.key ∧ s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
        ∀ k, Boxed (ν k) G fun l => x.layout.gram (a.X x k) t.slab (l.getD 0 0) (l.getD 1 0) := by
  let _ := A.judge
  obtain ⟨_, _, f⟩ := st.1.sure.shape
  have plain := (h.tables t m).1
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_of (entryConstraints_gains _ _ _ f.state.1 (fun k m => Nat.even_iff.1 (f.pending k m).1)
    plain.zeros.1 grants_true fun _ => grants_true) ?_)))))
  rintro G s ⟨⟨shape, -, odd, new, fixed, -⟩, k, k', -, -, gains⟩
  let v h l := if InBox l [t.slab.rows, t.slab.rows] then x.layout.gram (a.X x h) t.slab (l.getD 0 0) (l.getD 1 0) else 0
  refine ⟨rfl, s, fun h => Function.update (a.ν h) G.key (v h), rfl, gains.pending, st.gains gains (fun _ _ m => Function.update_of_ne (by rintro rfl; exact new m) ..)
    fun p D μ means _ good => ?_, Nat.odd_iff.2 odd, fixed, shape, fun _ l => by simp only [Function.update_self, shape]; rfl⟩
  have e : μ G.key = v p := (means.2 _ (Nat.odd_iff.2 odd) fixed).trans (Function.update_self ..)
  obtain ⟨u, w⟩ := weighed_iff.1 ((onGram_of (h.bitColumns m good.1)).congr (G' := (μ G.key [·, ·])) (le_roundUp plain.align) plain.zeros.1
    fun i m j n => by rw [e]; exact if_pos (.cons m (.cons n .nil)))
  rw [sum_eq_zero fun i m => by rw [u i (mem_range.1 m), mul_zero], sum_eq_zero fun i m => ?_, add_zero, add_zero]
  convert mul_eq_zero_of_right _ (w i (mem_range.1 m)) using 3
  rw [h.laid.2.2.1]; simp [Placed.V.slab, Table.V.slab, Table.chunks.V]
omit st
/-- States on the path, with any meaning of other keys than the fixed odd ones. -/
abbrev Spot'.Seen (a : Spot') := {k // a.L.path k} × Meanings
def Spot'.seen (q : a.Seen) : Meanings := fun key => if Odd key ∧ a.s.Fixed key then a.ν q.1 key else q.2 key
theorem seen_means {k D ν} (m : a.Means k D ν) : a.seen (⟨k, m.1.path⟩, ν) = ν := funext fun key => ite_eq_right_iff.2 fun b => (m.2 key b.1 b.2).symm
theorem seen_fine {z : RowValues.V} (h : ∀ k, z.Fine (a.ν k) (a.θ k) a.s) (q : a.Seen) : z.Fine (a.seen q) (a.θ q.1) a.s :=
  { h q.1 with means := (if_pos ⟨Nat.odd_iff.2 (h q.1).z.2.1, (h q.1).z.2.2.1⟩).trans (h q.1).means }
theorem Spot'.Within.switch (h : a.Within g x) (q : a.Seen) : a.θ q.1 = x.layout.switch (a.X x q.1) (a.θ q.1) :=
  (h.laid.2.1.switch_laid (List.forall_mem_map.2 fun t n => h.laid.2.2.1 ▸ ((h.tables t n).2.2 _ q.1.2).1)).symm
theorem twoOperands_comp {H H'} (φ : H' → H) (X : H → Wide F) (v L ts gs chained Z q) :
    twoOperands (X <| φ ·) v L ts gs chained zs (Z <| φ ·) q = twoOperands X v L ts gs chained zs Z (φ q) := by
  funext n i l; unfold twoOperands; split; swap; · rfl
  obtain _ | _ | n := n; · rfl
  · rfl
  simp only [rowOperands, valuedOf, List.getElem?_zipWith]
  cases ts[n]? <;> cases (chained.zip zs)[n]? <;> try rfl
  simp only [Option.elim, Valued.operand]
  cases l.getD 1 0; · rfl
  simp only [List.getElem?_cons_succ, List.getElem?_map]; cases (Prod.snd ‹SecretV × _›)[‹ℕ›]? <;> rfl
theorem hp_takeClaims (st : a.Stands g r) (h : a.Within g x) {zss}
    (reads : List.Forall₂ (fun q => List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ ∀ k, z.Fine (a.ν k) (a.θ k) a.s) q.2.members) (x.paged y) zss) :
    hp A (((x.paged y).zip zss).mapM fun q => Region.takeClaims.V q.1.2 q.2 x.rows) a.s a.L fun bs s L => let qs := (x.paged y).zip bs.unzip.1
      L = a.L ∧ s.pending = a.s.pending ∧ Produced x y qs bs.unzip.2 ∧
        a.Till g (a.below a.o s a.L) g fun k => r k + valueAll bs.unzip.2 (lodgedOperands qs x.layout (a.X x k)) := by
  let _ := A.judge
  obtain ⟨_, _, f⟩ := st.1.sure.shape
  have : Nonempty a.Seen := let ⟨k, p⟩ := st.1.sure.some; ⟨⟨k, p⟩, 0⟩
  exact hp_of (Lodging.takes h.lodged.1 h.laid.2.1 h.laid.2.2.1 f.state.1 (fun q R m => (h.lodged.2 R m _ q.1.2).2) (fun q _ _ => congrFun (h.switch q) _)
    (reads.imp fun _ _ => .imp fun _ _ u z m => (u z m).imp_right seen_fine)) fun _ _ ⟨made, _, gains, e⟩ =>
      ⟨rfl, gains.pending, made, st.gains gains (fun _ _ _ => rfl) fun _ _ _ _ m _ => by rw [← seen_means m, e, add_neg_cancel_right]⟩
/-- Behind the hint grams. -/
theorem hp_twoRows {qs ps} (st : a.Stands g fun k => r k + valueAll ps (lodgedOperands qs x.layout (a.X x k))) (h : a.Rooted g x y) (made : Produced x y qs ps)
    (reads : List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ ∀ k, z.Fine (a.ν k) (a.θ k) a.s) x.tables zs)
    (ops : a.L.mind.operand = (a.L.mind.grams x y zs qs).operand) :
    hp A (liftO (twoRows.V y.grams.flatten (x.tables.zip (y.chained.zipWith (· :: ·.map (·.z)) zs)) x.rows ps)) a.w a.L fun two w L =>
      ∃ o s, w = (a.below o s L).w ∧ Still a.o o ∧ Gentle a.o a.s a.L o s L ∧ LeftBeside x.layout x.tables ps two ∧
        (a.o.After a.s a.L o s L ∧ a.o.Frame a.L o s L) ∧ a.Till g ⟨w, L, a.ν⟩ g fun k => let all := Mind.terms x y zs qs two
          r k + ((x.seated qs two).map fun q => (q.1.onPages q.2 q.2 two 0 0).values).sum +
            (x.layout.Q all (a.X x k) (two.a [·]) (two.b [·]) + x.layout.l all (a.X x k) (two.a [·])) := by
  let _ := A.judge
  have sure := st.1.sure
  obtain ⟨_, _, f⟩ := sure.shape
  obtain ⟨k₀, p₀⟩ := sure.some
  have m : RowsMean (a.X x ·.1) (Mind.chained x y) a.seen x.layout x.tables (x.tables.flatMap x.groups) y.grams.flatten y.chained zs :=
    ⟨⟨h.laid.2.1, rfl, h.laid.2.2.1⟩, (forall₂_flat h.grams).1.imp fun _ _ ⟨_, n, b, d, e, u⟩ => ⟨_, (h.laid.2.1.each _ (List.mem_map_of_mem n)).2.2.1, e,
      fun q l => (congrFun (if_pos ⟨b, d⟩) l).trans (u _ l)⟩, h.chained.imp fun _ _ ⟨b, d, e, u⟩ => ⟨e, fun q l => (congrFun (if_pos ⟨b, d⟩) l).trans (u _ l)⟩,
      reads.imp fun _ _ u z n => ⟨(u z n).1, ((u z n).2 k₀).z.2.2.2, fun q => ⟨a.θ q.1, h.switch q ▸ (seen_fine (u z n).2 q).means⟩⟩⟩
  have same k : (a.L.mind.operand · · k) = twoOperands id (Mind.chained x y) x.layout x.tables (x.tables.flatMap x.groups) y.chained zs
      (lodgedOperands qs x.layout) (a.X x k) := by
    rw [ops, ← twoOperands_comp]; simp only [Mind.grams, Mind.operand, Mind.operands, Function.update_self, Nat.unpaired, Nat.unpair_pair]; rfl
  rw [twoRows_eq]
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_bind (hp_lift (hp_of (m.wp f.state.1 0 ps (lodgedOperands qs x.layout <| a.X x ·.1)) ?_))))))
  rintro ws s₁ ⟨⟨d, ⟨δ, gains, e⟩, zero, -⟩, left⟩
  have first := went_gains sure gains
  refine hp_bind ((serves_move fun k k' u n _ i _ l _ => ?_).use first.sure fun out o s L went ⟨still, gentle, _, moved⟩ => hp_listCases
    (fun _ => hp_lift (hp_wp wp_fail)) fun G _ u => hp_listCases (fun _ => hp_lift (hp_wp wp_fail)) fun T rest u' => hp_pure ?_)
  · rw [congrFun₂ (same k), congrFun₂ (same k'), show a.X x k = a.X x k' from congrArg x.layout.laid (st.1.tables k k' u)]
  rw [u, u'] at moved went
  replace left := left _ _ _ _ (moved.left.imp fun _ _ => And.left)
  refine ⟨o, s, rfl, still, .trans ⟨(sure_gains sure gains).2.2.2, gains.pending ▸ fun _ => id, rfl⟩ gentle, (left (⟨k₀, p₀⟩, 0)).1,
    ⟨after_trans first.after went.after, frame_trans first.after went.after first.frame went.frame⟩, st.went ((first.ride _).trans (by simpa only [Pi.zero_apply, add_zero] using went)) (fun _ _ _ => rfl) fun k D ν _ means _ => ?_⟩
  let q : a.Seen := (⟨k, means.1.path⟩, ν)
  have e := e q; have owed := (left q).2.trans ((Lodging.owed h.lodged.1 h.laid.2.1 h.laid.2.2.1 made (left q).1).1 _); dsimp only at e
  rw [seen_means means, zero q (List.forall_mem_flatMap.2 fun t n p u i _ => congrArg _ (List.map_congr_left fun s v => totals_of_bits fun _ a _ b _ d _ e _ f => ?_))] at e
  · rw [e, same, ← twoOperands_comp (fun q : a.Seen => a.X x q.1) id (q := q)]; dsimp only [id]
    linear_combination owed
  · obtain ⟨A, j⟩ := Lodging.groups h.lodged.1 n p u s v; obtain ⟨_, a, _, b, j⟩ := j _ a _ b
    simpa only [Layout.part, j] using (h.bitColumns n means.1.path _ a _ b _ (A ▸ d) _ e _ f).1 i
end Readable.Direct
