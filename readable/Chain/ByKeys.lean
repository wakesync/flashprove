-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 1 of the run. -/
import Chain.KeysMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Readable.Chain Finset Model
variable [Setting] [M : Far]
local notation "c" => Setting.parameters.cards
def foldGap (P : Tabs Direct.F → Pairs) (layer : ℕ) (z : Dy.Tensor.V × Fold.V) : Rider := fun θ =>
  z.2.summed (P (onlyBits θ)) layer (z.1.toM.val θ) - z.2.number (kept θ)
omit M in
theorem goes_coins [Walk] {α I' d} : ∀ {gaps : List Rider} {l : List α} {I w r}, Passes I I' gaps → l.length = gaps.length → StandsOn I d w r →
    Goes (l.mapM fun _ => StateT.lift (fromP (V.coins 1 (degreeRisk 1)))) d w fun ks d' w' => d' = d ∧ ks.length = l.length ∧
      StandsOn I' d w' fun θ => r θ + ((gaps.zip ks).map fun q => q.2.val 0 * q.1 θ).sum
  | [], [], _, _, _, h, _, s => .pure ⟨rfl, rfl, h.2.resolve_right (by simp) ▸ s.congr (by simp)⟩
  | δ :: gaps, _ :: l, I, w, r, ⟨all, why⟩, len, s => by
    rw [List.forall_mem_cons] at all
    obtain ⟨I₁, join, pass⟩ : ∃ I₁, Joins I I₁ δ ∧ Passes I₁ I' gaps := by
      rw [List.exists_mem_cons_iff, or_left_comm] at why
      exact why.elim (⟨I', ·, fun x m => ⟨(all.2 x m).2, (all.2 x m).2⟩, .inl rfl⟩) (⟨I, all.1.1, all.2, ·⟩)
    rw [List.mapM_cons]
    exact .bind (.lift (Walk.mono (join _ _ s.2.2) fun k _ q => (goes_coins pass (Nat.succ.inj len) ⟨s.1, trivial,
      same_rider q fun _ => add_right_comm ..⟩).then fun _ _ _ ⟨e, n, s⟩ => .pure ⟨e, by simp [n], s.congr (by simp [CoinV.entry, add_assoc])⟩))
omit M in
theorem Leaves'.same {D n s s' r r' i x} (h : Leaves' D n s r) (h' : Leaves' D n s' r') (e : (Summand.placed.V s n).dims[i]? = some x)
    (e' : (Summand.placed.V s' n).dims[i]? = some x) (l : s.lanes = s'.lanes) : ∀ j < x.size, Reduced.eq.V r i j = Reduced.eq.V r' i j := by
  obtain ⟨u, a, b⟩ := h.drawn i x e; obtain ⟨_, a', b'⟩ := h'.drawn i x e'
  cases Option.mem_unique (l ▸ a) a'; exact fun j m => (b j m).trans (b' j m).symm
omit M in
theorem adds_knowns [Walk] {α I lucky} {l : List α} (Φ : Floor I lucky) (x : α → F) :
    Adds I (forIn l ⟨⟩ fun t _ => StateT.lift (fromP (V.addKnown (x t))) >>= fun _ => pure (.yield ⟨⟩)) fun _ => (l.map x).sum :=
  Adds.forIn (fun t _ => x t) fun _ _ d w r u => (Adds.lift (I := I) (fun _ _ _ => Φ.known) d w r u).then fun _ _ _ q => .pure ⟨rfl, q⟩
omit M in
theorem makes_highs {hi : List ℕ} : Makes (exactEntries.V [hi.length] (hi.map (↑))) fun e => ∀ j < hi.length, e [j] = hi[j]! :=
  makes_exactEntries.mono fun _ u j lt => by simpa [KL.flat, tops, lt] using u.2 [j] (.cons (Nat.le_sub_one_of_lt lt) .nil)
def onBoth (axes : List ℕ) : Summand.V := ⟨stacked [c, seats, layers, volume tokens], [], [(.range 4, 1), (axes, 1)], false, none, true⟩
abbrev bothOf : List Summand.V := ([.range 4, [2]].take curves.length).map onBoth
section
variable {y : Folds.V} {onBand onM θ}
theorem totals_both : totals bothOf (byKeysOf y onBand onM) θ = ∑ k ∈ range curves.length, ∑ card ∈ range c, ∑ seat ∈ range seats,
    ∑ n ∈ range layers, ∑ key ∈ range (volume tokens), foldByKey y θ onBand onM k card seat n key * weighed y θ k card seat n key := by
  rw [totals, bothOf, curves_length]
  split <;> simp [onBoth, Summand.V.total, stacked, overAll, List.range_succ, byKeysOf, sum_range_succ, weighed]
theorem rests_both {D n s second} (len : y.all.length = layers) (h : List.Forall₂ (Leaves' D n) bothOf (s :: second)) :
    let on := if isTotal then ((s :: second).map (Reduced.coef.V · 0), 1) else ([1], Reduced.coef.V s 0)
    (s.points[3]!.length = log2 (volume tokens) ∧ ∀ j < volume tokens, Reduced.eq.V s 3 j = eqAtV s.points[3]! j) ∧
    ∀ θ, rests bothOf (s :: second) (byKeysOf y onBand onM) θ = Reduced.coef.V s 1 * atKeys s (weighed y θ 0) +
      ∑ k ∈ range curves.length, on.2 * on.1[k]! * atKeys s (foldByKey y θ onBand onM k) + (second.map fun t =>
        ((y.all.map (·.2)).mapIdx fun i x => Reduced.coef.V t 1 * Reduced.eq.V t 2 i * LeafV.of x.c0 [1]).sum).sum := by
  have dims axes : (Summand.placed.V (onBoth axes) n).dims = [⟨c, n - log2 c⟩, ⟨seats, log2 layers + log2 (volume tokens)⟩,
    ⟨layers, log2 (volume tokens)⟩, ⟨volume tokens, 0⟩] := by simp [Summand.placed.V, onBoth, stacked]
  rw [bothOf, curves_length] at h ⊢
  split at h <;> rename_i total <;> simp only [total, if_true] <;> obtain _ | ⟨a, h⟩ := h <;>
    refine ⟨a.eqs 3 ⟨_, 0⟩ (by rw [dims]; rfl), fun θ => ?_⟩
  swap; · cases h; simp [rests, onBoth, Summand.V.rest, stacked, overAll, List.range_succ, byKeysOf, atKeys, Reduced.coef.V, mul_assoc, add_comm]
  obtain _ | ⟨b, ⟨⟩⟩ := h; rename_i t
  have same i x := a.same b (i := i) (x := x); rw [dims, dims] at same
  have : atKeys s (foldByKey y θ onBand onM 1) = atKeys t (foldByKey y θ onBand onM 1) :=
    sum_congr rfl fun _ i => sum_congr rfl fun _ j => sum_congr rfl fun _ k => sum_congr rfl fun _ l => by
      rw [same 0 _ rfl rfl rfl _ (mem_range.1 i), same 1 _ rfl rfl rfl _ (mem_range.1 j),
        same 2 _ rfl rfl rfl _ (mem_range.1 k), same 3 _ rfl rfl rfl _ (mem_range.1 l)]
  rw [sum_range_succ, this, List.map_singleton, sum_byPlace, List.length_map, len, sum_congr (s₁ := range layers) rfl
    (g := fun i => Reduced.coef.V t 1 * (Reduced.eq.V t 2 i * weighed y θ 1 0 0 i 0)) fun i m => by
      simp [weighed, len, mem_range.1 m, mul_assoc], ← mul_sum]
  simp [rests, onBoth, Summand.V.rest, stacked, overAll, List.range_succ, byKeysOf, atKeys, Reduced.coef.V, mul_assoc]
  ring
end
variable [Walk] {y P R I J lucky first} {d : Descent.V} {w}
theorem goes_byKeys (h : Chain.Folded y P R) (A : Aging R J lucky) (pass : Passes I (J []) (y.all.mapIdx (foldGap P))) (old : d.Aged R [])
    (none : d.matrices = []) (s : StandsOn I d w first) : Goes (Chain.byKeys.V y) d w fun (back, s, limbs, onUnit) d' w' =>
      (d'.sources = d.sources ∧ d'.vectors = d.vectors) ∧ back.length = layers ∧ s.points[3]!.length = 17 ∧ (∀ l, (limbs.raw l).val < 2 ^ 42) ∧
      onUnit.shape = [c, units, bands] ∧ ∃ G, Ahead R J first G [(0, fun θ => -((y.all.zip back).map fun q => q.2.val 0 * q.1.2.number (kept θ)).sum)] d' w'
        fun θ => (y.all.zipIdx.map fun q => onKeys q.1 q.2 s θ).sum + ∑ card ∈ range c, ∑ unit ∈ range units, ∑ band ∈ range bands,
          onUnit [card, unit, band] * ∑ key ∈ range (bands * g),
            eqAtV s.points[3]! key * byPieces (lowOf (y.lows (onlyBits θ))) limbs.raw card unit band key := by
  have len := h.length
  unfold Chain.byKeys.V; refine .bind (.liftPure ?_); extract_lets folds both
  refine (goes_coins pass (by simp [folds]) s).then ?_
  rintro back _ w ⟨rfl, lb, s⟩; replace lb : back.length = layers := by simpa [folds, len] using lb
  generalize hs : List.zipWith _ folds _ = ss
  have form i (lt : i < layers) : ss[i]? = some ⟨stacked [g], [([0], (back[i].val 0 * LeafV.of y.all[i].2.onM ·))], [([0], 1)], false, .none, false⟩ := by
    simp [← hs, folds, len, lb, lt]
  have ls : ss.length = layers := by simp [← hs, folds, len, lb]
  let E : List (ℕ × Rider) := [(0, fun θ => -((y.all.zip back).map fun q => q.2.val 0 * q.1.2.number (kept θ)).sum)]
  refine .bind ((Ahead.move (first := first) (E := E) (ss := ss) A (fun x m => ?_) (fun _ _ _ _ e => by
    unfold onRowsOf; rw [(reads_only h e).1, (reads_only h e).2]) ⟨by simp [E], old, s.congr fun θ => ?_⟩).mono fun _ _ _ q => q.then ?_)
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; rw [(List.getElem?_eq_some_iff.1 (form i (ls ▸ lt))).2]
  · simp only [E, aged, Descent.V.aged, none, totals, List.map, List.sum_cons, List.sum_nil, List.getElem?_nil, Option.getD_none, one_mul,
      add_zero, add_assoc, sum_byPlace, sum_byPlace', List.length_zip, List.length_mapIdx, len, lb, ls, min_self, ← sum_neg_distrib, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i m => ?_); rw [mem_range] at m
    simp [form i m, len, lb, m, foldGap, ← rows_eq h (List.getElem?_eq_getElem (len ▸ m)), Summand.V.total, stacked, overAll, mul_assoc, ← mul_sum]
    ring
  rintro left d₁ w ⟨k₁, ⟨D, n, lv⟩, c₁, a₁⟩
  have ll : left.length = layers := lv.length_eq ▸ ls
  have leaves i (lt : i < layers) := (List.getElem?_eq_some_iff.1 (form i lt)).2 ▸ show Leaves' D n ss[i] left[i] from lv.get _ _
  have onM i (lt : i < layers) : ∀ j < g, Reduced.eq.V left[i] 0 j = Reduced.eq.V left.head! 0 j := by
    cases left; · exact absurd (ll ▸ lt) nofun
    exact (leaves i lt).same (leaves 0 (by omega)) (x := ⟨g, 0⟩) (i := 0) rfl rfl rfl
  refine .bind (.liftPure ?_); generalize hb : ArrV.residue _ = onBand; dsimp only
  refine .bind ((Ahead.move (ss := bothOf) A (List.forall_mem_map.2 fun _ _ => rfl) (fun _ _ _ _ e => by
    unfold byKeysOf foldByKey; rw [(reads_only h e).1, (reads_only h e).2]) (a₁.congr fun θ => ?_)).mono fun _ _ _ q => q.then ?_)
  · refine .trans ?_ ((keys_of_rows (θ := θ) (onM := Reduced.eq.V left.head! 0) (onBand := onBand) (coef := (Reduced.coef.V left[·]! 0))
      fun card a seat b i lt band e => ?_).trans totals_both.symm)
    · rw [rests, sum_byPlace, List.length_zip, ls, ll, min_self]; refine sum_congr rfl fun i m => ?_; rw [mem_range] at m
      rw [List.getElem?_zip_eq_some.2 (show _ ∧ _ = some (Prod.snd (_, _)) from ⟨form i m, List.getElem?_eq_getElem (ll ▸ m)⟩)]
      simp [Summand.V.rest, stacked, overAll, ll, m, Reduced.coef.V]
      exact congrArg _ (sum_congr rfl fun j u => by rw [onM i m j (mem_range.1 u)])
    · rw [← hb, residue_at (.cons a (.cons b (.cons lt (.cons e .nil))))]
      simp only [onFirst, onNone, sum_byPlace, List.length_zip, folds, List.length_map, len, ll, min_self]
      rw [sum_eq_single_of_mem i (mem_range.2 lt) fun j u ne => by cases (List.zip ..)[j]? <;> simp [ne.symm]]
      simp [len, ll, lt, digits.V]
  rintro (_ | ⟨s, second⟩) d₂ w ⟨k₂, ⟨D, n, lv⟩, c₂, a₂⟩; · exact .fail
  obtain ⟨⟨lp, eq⟩, rest⟩ := rests_both (onBand := onBand) (onM := Reduced.eq.V left.head! 0) len lv
  dsimp only; generalize (if isTotal then _ else _ : List F × F) = on at rest ⊢
  obtain ⟨v, -, -, -, -, v'⟩ := framed_volumes h.framed
  refine (Ahead.adds (adds_knowns (A.floor _) _) (a₂.congr rest)).then ?_
  rintro _ d₃ w ⟨k₃, a₃⟩
  refine (Goes.mapM_each (fun d' w => d' = d₃ ∧ Ahead R J first _ E d₃ w _) (fun (hi : List ℕ) (e : Values) => ∀ j < hi.length, e [j] = hi[j]!)
    ⟨rfl, a₃⟩ ?_).then ?_
  · rintro hi - _ w ⟨rfl, a⟩; exact a.make A makes_highs fun e _ u a => ⟨u, rfl, a⟩
  rintro highs _ w ⟨high, rfl, a⟩
  refine .bind (.liftPure ?_); generalize hp : ArrV.residue _ = products
  obtain ⟨small, limbs⟩ := limbs_of (hp ▸ residue_define _ : products.Residue)
  refine .bind (.liftPure (.bind (.liftPure (.pure ⟨⟨k₃.1.trans (k₂.1.trans k₁.1), k₃.2.trans (k₂.2.trans k₁.2)⟩, lb,
    by rw [lp, v]; exact Nat.clog_pow _ _ one_lt_two, small, rfl, _, a.congr fun θ => congrArg₂ _ ?_ ?_⟩))))
  · simp only [sum_byPlace', List.length_zipIdx, len, atKeys, mul_sum]
    outermost layers i lt
    simp only [List.getElem?_zipIdx, weighed, List.getElem?_eq_getElem (len ▸ lt), Option.map, Option.elim, onKeys, zero_add, if_true]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ m => by rw [eq _ (mem_range.1 m)]; ring
  rw [v', ← v]
  refine (bands_eq (fun _ _ _ lt _ _ => pieces_eq h.cards (fun m a j b => ?_) lt) fun card a seat b i lt band e => ?_).trans
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (sum_congr rfl fun _ m => by rw [eq _ (mem_range.1 m)]))
  · refine (limbs [m, j] (hp ▸ .cons a (.cons b .nil))).trans ?_
    rw [← hp, residue_at (.cons a (.cons b .nil))]; simp only [onFirst, onNone, Sumcheck.sum_mapIdx]
    refine sum_congr rfl fun k u => sum_congr rfl fun i z => ?_
    rw [mem_range] at u z; have u' := high.length_eq ▸ u
    rw [getElem!_pos curves k u] at z ⊢; rw [getElem!_pos highs k u', show highs[k] [i] = _ from high.get u u' i z]; rfl
  have lt' : layers * seat + i < seats * layers := by nlinarith
  rw [residue_at (.cons a (.cons lt' (.cons e .nil)))]
  simp only [onFirst, onNone, mul_assoc, sum_split lt', Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.mul_add_mod, Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt, add_zero]
end Readable.Direct.Mod
