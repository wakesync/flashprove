-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The marks of clamps on keys that lie by heads. -/
import Direct.Halved
import Direct.LongShape
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Long List Function
open Ten (hA)
open Llama (pA)
abbrev lowerBit : Var := ⟨1, 129⟩
theorem laidOrder_two (w) : laidOrder [pA, lowerBit] w 320 = [lowerBit, pA] := by
  by_cases a : 4 * w ≤ 320 <;> by_cases b : 2 * w ≤ 320 <;> by_cases c : w ≤ 320 <;>
    first | omega | simp [laidOrder, range_succ, KL.volume, KL.tops, a, b, c]
def unitPairs (a b c : Axis) : Pairs := [(⟨0, 130⟩, a), (⟨0, 131⟩, b), (⟨0, 132⟩, c)]
theorem order_units {a b c d e} (w) : let Z := unitPairs a b c ++ [(pA, d), (lowerBit, e)]; Z.order w 320 = Z := by
  by_cases a : 4 * w ≤ 320 <;> by_cases b : 2 * w ≤ 320 <;> by_cases c : w ≤ 320 <;>
    first | omega | simp [unitPairs, Pairs.order, slotRun, range_succ, KL.volume, KL.tops, a, b, c]
set_option maxHeartbeats 1600000 in
theorem sums_by_heads {B : Batch} {a₀ a₁ a₂ d c₀ c₁ : Axis} (F : Spec.World → List ℕ → ℤ) (b n : ℕ) (z₀ : a₀.size = 1) (z₁ :
    a₁.size = 1)
    (z₂ : a₂.size = 1) (z₃ : d.size = 2) (z₄ : c₀.size = 2) : let O := unitPairs a₀ a₁ a₂ ++ [(pA, d), (lowerBit, c₀)]
    let G : Pairs := O.foldr (fun p l => if b ^ (Readable.volume (l.map (·.2)) * p.2.size) < n then l ++ [p] else l) []
    let K := [lowerBit, pA].foldl (fun l v => if b ^ KL.volume (KL.tops (l ++ [v])) < n then l ++ [v] else l) []
    let f (K hs : List Var) W e := summed K (fun e => b ^ (radix K).val e * F W (vals e (B.token ++ [.on hs, .on [pA],
      .on [lowerBit, Ten.lane]]))) e ^ 2
    ∃ more, (G ++ (more ++ [(Ten.lane, c₁)])).Perm (O ++ [(Ten.lane, c₁)]) ∧ ∀ W e, Ok e → ∑ j ∈ Finset.range 8,
      summed ((more ++ [(Ten.lane, c₁)]).map (·.1)) (f (G.map (·.1)) [⟨7, 12⟩, ⟨0, 130⟩, ⟨0, 131⟩, ⟨0, 132⟩] W) (update e ⟨7,
        12⟩ j) =
      summed ([⟨1, 126⟩, ⟨1, 127⟩, ⟨1, 128⟩, pA, lowerBit, Ten.lane].filter (· ∉ K)) (f K [⟨1, 126⟩, ⟨1, 127⟩, ⟨1,
        128⟩] W) e := by
  have eight (f : ℕ → ℤ) := sum_digits 2 4 f |>.trans (Finset.sum_congr rfl fun _ _ => sum_digits 2 2 _)
  by_cases h₂ : b ^ 2 < n
  on_goal 1 => by_cases h₄ : b ^ 4 < n <;> [exists []; exists [(pA, d)]]
  on_goal 3 => by_cases h₁ : b < n <;> [exists [(pA, d), (lowerBit, c₀)]; exists unitPairs a₀ a₁ a₂ ++ [(pA, d), (lowerBit, c₀)]]
  all_goals
    simp only [unitPairs, cons_append, nil_append, foldr, foldl, List.map, volume_cons, volume_nil, KL.volume, KL.tops, prod_cons,
      prod_nil,
      Llama.pA_top, Nat.reduceMul, Nat.reduceAdd, pow_one, if_true, if_false, *]
    refine ⟨perm_iff_count.2 fun _ => by simp only [count_cons]; try omega, fun W e _ => ?_⟩
    simp [summed, Batch.token, Batch.card, Batch.slot, Batch.span, Spec.pos, pA, Ten.lane, Ix.val_on, val_radix_cons, KL.volume,
      KL.tops]
variable [Setting] [Booked] [M : Model] (P : Every.Plan) [T : ByTokens P] [Timed]
theorem halves_keys {i t planes} (o : Timed.order (i, 1) = [lowerBit, pA]) (one : counts (i, 1)) :
    @Clamped _ byHeads t (ownHeads ++ pair :: coordinate) (Ten.site M.settings i 1).base (siteCount i 1) [(t.table.id, planes)] →
    @Halves _ _ _ _ wholeBatch T.seats (longGroups piece ++ [card :: ownHeads, [pair], coordinate]) i 1 t planes := by
  rintro ⟨G, ⟨fields, w, tc, j1, along, cut, lanes⟩, marks⟩
  replace one := of_decide_eq_true one; have S := T.eight
  rw [if_neg one] at marks; obtain ⟨_, e, base, axes, is⟩ := marks; cases e
  obtain ⟨a₀, a₁, a₂, u, z₀, z₁, z₂⟩ : ∃ a b c : Axis, ownHeads = [a, b, c] ∧ a.size = 1 ∧ b.size = 1 ∧ c.size = 1 := by
    rw [ownHeads, S.heads, S.cards]; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨c₀, c₁, v, z₃, z₄⟩ : ∃ a b : Axis, coordinate = [a, b] ∧ a.size = 2 ∧ b.size = 32 := ⟨_, _, rfl, rfl, rfl⟩
  have N : Names (ownHeads ++ pair :: coordinate) _ := inferInstance
  rw [u, v] at N cut lanes ⊢
  let O := unitPairs a₀ a₁ a₂ ++ [(pA, pair), (lowerBit, c₀)]; let A := (O ++ [(Ten.lane, c₁)]).map (·.2)
  replace N : Names A _ := N
  have sized : Pairs.Sized (O ++ [(Ten.lane, c₁)]) := by simp [Pairs.Sized, O, unitPairs, Ten.lane, *]; rfl
  have laid := @Pairs.order_axes O byHeads (fun _ m => Names.disjoint A [Model.query] (by
    decide +kernel) _ (((sublist_append_left ..).map _).subset m) mem_cons_self)
    (fun q m => sized q (mem_append_left _ m)) ((Names.nodup A).sublist ((sublist_append_left ..).map _)) fields
  rw [show @Model.rows byHeads = 320 from T.rows, order_units,
    show @slotsAmong byHeads (O.map (·.2)) fields 1 = _ from cut.symm] at laid
  have tok : tokens = card :: slot :: (cardSpans ++ [Model.pos]) := by rw [← T.spanAxes]; rfl
  replace along : t.along = slot :: piece :: (cardSpans ++ [Model.pos]) := by rw [← T.spanAxes]; exact along
  replace tc : t.card = card := tc
  have size {s} : Stands hA [cardAxis s] 12 := ⟨rfl, by rw [Ten.hA_size, S.heads]; exact (mul_one _).trans S.cards⟩
  have : Stands hA [card] 12 := size
  have : Listed (Pairs.dict (O ++ [(Ten.lane, c₁)])) [130, 131, 132, 13, 129, 125] _ :=
    ⟨.refl _, by rw [Pairs.axes_dict]; exact N, forall_mem_map.2 fun q m => (mul_one _).trans (sized q m)⟩
  let c : Spec.Cell := ⟨⟨.cell, i, siteKey 1⟩, wholeBatch.token ++ [.on [hA, ⟨0, 130⟩, ⟨0, 131⟩, ⟨0, 132⟩], .on [pA],
    .on [lowerBit, Ten.lane]]⟩
  have sp : Spells (Pairs.dict (O ++ [(Ten.lane, c₁)]) ++ (hA, [card]) :: longDict piece) c.ixs (longGroups piece ++ [[card, a₀,
    a₁, a₂], [pair], [c₀, c₁]]) := by
    refine (spells_long.mono fun _ m => mem_append_right _ (.tail _ m)).append (.pairs ((hA,
      card) :: unitPairs a₀ a₁ a₂) ?_ (.pairs [(pA, pair)] ?_
      (.pairs [(lowerBit, c₀), (Ten.lane, c₁)] ?_ .nil))) <;> simp [Pairs.dict, O, unitPairs]
  obtain ⟨F, hF⟩ : ∃ F : Spec.World → List ℕ → ℤ, ∀ W ixs e, (siteCount i 1 ⟨⟨.cell, i, siteKey 1⟩,
    ixs⟩).val W e = F W (vals e ixs) :=
    ⟨fun W l => (siteCount i 1 ⟨⟨.cell, i, siteKey 1⟩, l.map .num⟩).val W 0, fun W ixs e => by
      simp [siteCount, Ints.counted, Cell.bits, vals, comp_def]⟩
  obtain ⟨_, _, s₀⟩ := sits_zero G
  have key rest split := Does.squares O rest (Ten.lane, c₁) (D := (hA, [card]) :: longDict piece) G ⟨j1, laid, lanes⟩ (by
    simp +contextual [tc, along, tok, subset_def])
    (tok ▸ Names.disjoint A _) (Dict.valid _) split (is _ _ _ s₀).1 axes
  have same {C : Axes} (h : ∀ a ∈ C, a ∉ [card, piece]) : C.map (newName [card, piece] [cardAxis "from", card]) = C :=
    (map_congr_left fun a m => (newName_cases ..).resolve_right fun k => h a m (of_mem_zip k).1).trans (map_id _)
  have ne : piece ≠ card := fun e => Names.disjoint [piece] [card] (by decide +kernel) _ mem_cons_self (e ▸ mem_cons_self)
  have n₁ : newName [card, piece] [cardAxis "from", card] card = cardAxis "from" := by simp [newName]
  have n₂ : newName [card, piece] [cardAxis "from", card] piece = card := by simp [newName, lookup_cons, beq_false_of_ne ne]
  have n₃ := same (Names.disjoint (slot :: Model.pos :: cardSpans) _); simp only [map_cons, cons.injEq] at n₃
  suffices ∃ more : Pairs, let rest := more ++ [(Ten.lane, c₁)]; (O.digits (planes.length + 1) ++ rest).Perm (O ++ [(Ten.lane,
    c₁)]) ∧ let K := (O.digits (planes.length + 1)).map (·.1)
      ∀ W e, Ok e → ∑ j ∈ Finset.range (hA.top + 1), summed (rest.map (·.1)) (fun e => summed K
        (fun e => (planes.length + 1 : ℕ) ^ (radix K).val e * (siteCount i 1 c).val W e) e ^ 2) (update e hA j) =
          (markOf wholeBatch (i, 1)).val W e by
    obtain ⟨rest, split, val⟩ := this
    refine (key _ split).mono fun y l ⟨e, a, ax, u, ha⟩ => ?_
    rw [u, if_pos (by simp [along])]
    refine ⟨⟨e, fun v m => ?_⟩, fun x s => (((ha x _ (is x _ _ (s.sits G sp))).rename (E :=
      (hA, [cardAxis "from"]) :: longDict card) Names.bare Names.bare
      (by simp; exact ⟨rfl, rfl⟩) (by simp [n₁, n₂, n₃])).sum hA (Dict.valid _)).congr fun _ e m => val _ e m.ok⟩
    obtain ⟨⟨b, m', rfl⟩, k⟩ := (mem_summed Names.bare).1 m |>.imp_left (mem_rename Names.bare Names.bare).1
    have := mem_map_of_mem (f := newName [card, piece] [cardAxis "from", card]) (ax m')
    simp only [tc, along, map_cons, map_append, n₁, n₂, n₃, map_nil] at this; simp [tok] at this k ⊢; tauto
  have en : Ten.entries = [⟨1, 126⟩, ⟨1, 127⟩, ⟨1, 128⟩, pA, lowerBit] := by rw [Ten.entries, S.heads]; rfl
  have hh : hA = ⟨7, 12⟩ := by rw [hA, S.heads]
  have mark W e (k : Ok e) := (congrArg (Spec.Ex.val W · e) ((markOf_eq (B := wholeBatch) (i := i) (k :=
    1)).trans (if_neg one))).trans (val_full k)
  simp only [Tally.others, Tally.digits, Tally.ixs, o, ← base, hF, show (Ten.site M.settings i 1).groups = [Ten.entries.take 3,
    [pA], [lowerBit, Ten.lane]] from rfl, en] at mark
  simp +contextual only [mark, c, hF, hh]
  exact sums_by_heads F _ _ z₀ z₁ z₂ rfl z₃
end Readable.Direct
