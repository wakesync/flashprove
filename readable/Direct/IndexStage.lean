-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stage asks of the index's page. -/
import Direct.Twins.Index
import Direct.Batching
import Direct.IndexSums
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Matrix} {c sides room : ℕ} (fits : A.Fits c) {s : State} {ζ : Zeta.V}
theorem clip_below {l shape} {x : Values} (h : List.Forall₂ (· < ·) l shape) : clip (Readable.tops shape) x l = x l :=
  if_pos (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))
theorem on_define {α γ} {a : ArrV} {f : LeafV → V α} {g : γ → V α} {P : γ → Prop}
    (h : ∀ y : LeafV, (∀ l, List.Forall₂ (· < ·) l a.shape → y l = a l) → ∃ w, f y = g w ∧ P w) : ∃ w, V.define a >>= f = g w ∧
      P w :=
  h _ fun _ => clip_below
theorem wp_eqCoins_all [Judge] {n least Q} (h : ∀ z u o, Q z (s.at u o)) : wp (eqCoins.V n least) s Q := by
  refine wp_ite (fun _ => wp_bind (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure (wp_pure (h ..))))) fun _ => wp_bind ?_
  refine wp_mono (wp_mapM (fun _ _ s' => ∃ u o, s' = s.at u o) ⟨_, _, rfl⟩ ?_) ?_
  · rintro _ _ _ _ _ - ⟨u, o, rfl⟩; exact wp_coins_all fun _ _ _ _ _ => ⟨_, _, rfl⟩
  · rintro _ _ ⟨u, o, rfl⟩; exact wp_bind (wp_eqArray_if fun _ _ _ => wp_pure (h ..))
/-- ζ lists its factors by number. With two sides they don't read the half. -/
def _root_.Readable.Zeta.V.Formed (ζ : Zeta.V) (A : Matrix) (sides room : ℕ) : Prop :=
  (sides = 2 → ζ.factors 1 = ζ.factors 0) ∧ ∀ q < room, ζ.zeta [q] = ∑ j ∈ range 3, ∑ h ∈ range (2 / sides),
    ∑ b ∈ range (A.inHalf j),
    ∑ l ∈ range A.committed, (if q = A.numberOf A.committed sides j h b l then 1 else 0) * ζ.factors h j b l
include fits
theorem drawZeta_eq : ∃ out : (ℕ → F) → CoinV → ArrV → CoinV → Zeta.V, drawZeta.V A sides room = (do
      let x ← (if sides = 1 then (·.entry) <$> V.coins 2 (degreeRisk 1) else pure 1 :)
      let y ← V.coins 3 (degreeRisk 1); let z ← eqCoins.V A.blocks 64; let w ← V.coins A.committed (degreeRisk 1); pure
        (out x y z.1 w)) ∧
    ∀ x y z w, (out x y z w).factors = (fun h j b l => x h * y j * z [b] * w l) ∧ (out x y z w).zeta.shape = [room] ∧
      ((sides = 2 → x = 1) → (out x y z w).Formed A sides room) := by
  refine ⟨fun x y z w => let f h j b l := x h * y j * z [b] * w l; ⟨f,
    { toArrV := ⟨[room], clip (tops [room]) (onFirst fun q => onNone (A.halfBlocks.map fun x =>
    ∑ h ∈ range (2 / sides), ∑ b ∈ range x.2.2, ∑ l ∈ range A.committed,
      (if q = A.committed * (x.2.1 / sides + x.2.2 * h + b) + l then 1 else 0) * f h x.1 b l).sum)⟩ }⟩,
    by unfold drawZeta.V; split <;> simp only [V.define, pure_bind], fun x y z w =>
      ⟨rfl, rfl, fun one => ⟨fun e => ?_, fun q h => ?_⟩⟩⟩
  · rw [one e]; rfl
  · exact (clip_below (by simpa)).trans (A.halves_sum fits _)
theorem wp_drawZeta_all [Judge] {Q} (h : ∀ (ζ : Zeta.V) u o, ζ.Formed A sides room → ζ.zeta.shape = [room] → Q ζ (s.at u o)) :
    wp (drawZeta.V A sides room) s Q := by
  obtain ⟨out, e, is⟩ := drawZeta_eq (sides := sides) (room := room) fits
  have rest x u o (one : sides = 2 → x = 1) := wp_bind (s := s.at u o) (wp_coins_all (n := 3) (risk := degreeRisk 1) fun y _ _ _
    _ =>
    wp_bind (wp_eqCoins_all (n := A.blocks) (least := 64) fun z _ _ =>
      wp_bind (wp_coins_all (n := A.committed) (risk := degreeRisk 1)
      fun w u o _ _ => wp_pure (h _ u o ((is x y z.1 w).2.2 one) (is ..).2.1))))
  rw [e]
  exact wp_bind (wp_ite (fun one => wp_map (wp_coins_all fun _ _ _ _ _ => rest _ _ _ (by omega))) fun _ =>
    wp_pure (rest _ _ _ fun _ => rfl))
variable (two : sides = 1 ∨ sides = 2) (le : A.count A.committed sides ≤ room)
include two le
theorem _root_.Readable.Zeta.V.Formed.beyond (h : ζ.Formed A sides room) (E : ℕ → F) :
    ∑ q ∈ range room, ζ.zeta [q] * E q = ∑ q ∈ range (A.count A.committed sides), ζ.zeta [q] * E q :=
  (A.zeta_dot fits two le le_rfl h.2 E).trans (A.zeta_dot fits two le_rfl le h.2 E).symm
/-- **Vectors on the committed syndromes that were fixed before vanish if they do so under ζ.** -/
theorem wp_drawZeta {J : Type} {Q} (E : J → ℕ → F) (h : ∀ (ζ : Zeta.V) u o, ζ.Formed A sides room → ζ.zeta.shape = [room] →
    ((∀ i, ∑ q ∈ range room, ζ.zeta [q] * E i q = 0) → ∀ i, ∀ q < A.count A.committed sides, E i q = 0) → Q ζ (s.at u o)) :
    wp (drawZeta.V A sides room) s Q := by
  obtain ⟨out, e, is⟩ := drawZeta_eq (sides := sides) (room := room) fits
  let G i h j b l := if j < 3 ∧ b < A.inHalf j ∧ l < A.committed then E i (A.numberOf A.committed sides j h b l) else 0
  rw [e]
  refine wp_bind (wp_mono (Q := fun x s' => (∃ u o, s' = s.at u o) ∧ (sides = 2 → x = 1) ∧
    ((∀ i j b l, ∑ h ∈ range (2 / sides), x h * G i h j b l = 0) → ∀ i j b l, ∀ h < 2 / sides, G i h j b l = 0)) ?_ ?_)
  · rcases two with rfl | rfl
    · exact wp_bind (wp_batch 0 (fun q : J × ℕ × ℕ × ℕ => (G q.1 · q.2.1 q.2.2.1 q.2.2.2)) fun k u o _ luck => wp_pure
        ⟨⟨u, o, rfl⟩, nofun, fun g i j b l => (luck (fun q => (zero_add _).trans (g ..)) (i, j, b, l)).2⟩)
    · exact wp_pure ⟨⟨_, _, rfl⟩, fun _ => rfl, fun g i j b l => by simpa using g i j b l⟩
  rintro x _ ⟨⟨u, o, rfl⟩, one, l1⟩
  let G1 i j b l := ∑ h ∈ range (2 / sides), x h * G i h j b l
  refine wp_bind (wp_batch 0 (fun q : J × ℕ × ℕ => (G1 q.1 · q.2.1 q.2.2)) fun y u o _ l2 => ?_)
  let G2 i b l := ∑ j ∈ range 3, y j * G1 i j b l
  refine wp_bind (wp_eqCoins 0 (fun q : J × ℕ => (G2 q.1 · q.2)) fun z _ u o _ l3 => ?_)
  let G3 i l := ∑ b ∈ range A.blocks, z [b] * G2 i b l
  refine wp_bind (wp_batch 0 G3 fun w u o _ l4 => wp_pure (h _ u o ((is ..).2.2 one) (is ..).2.1 fun g i q lt => ?_))
  simp only [Pi.zero_apply, zero_add, true_and, Prod.forall] at l2 l3 l4
  obtain ⟨j, hj, k, hk, b, hb, l, hl, rfl⟩ := A.exists_number fits two lt
  refine (if_pos ⟨hj, hb, hl⟩).symm.trans (l1 (fun i j b l => ?_) i j b l k hk)
  by_cases hj : j < 3; swap; · simp [G, hj]
  refine l2 (fun i b l => ?_) i b l j hj
  have off {j b} (hj : j ∈ range 3) (hb : ¬b < A.blocks) : ¬b < A.inHalf j := by have := A.blocks_ok fits (mem_range.1 hj); omega
  by_cases hb : b < A.blocks; swap; · exact sum_eq_zero fun j m => by simp [G1, G, off m hb]
  refine l3 (fun i l => ?_) i l b hb
  by_cases hl : l < A.committed; swap; · simp [G2, G1, G, hl]
  refine l4 (fun i => (g i).symm ▸ ?_) i l hl
  rw [A.zeta_dot fits two le le_rfl ((is ..).2.2 one).2, (is ..).1]
  simp only [G3, G2, G1, mul_sum]
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun j m => ?_
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ((sum_subset (range_mono (A.blocks_ok fits (mem_range.1 m)).2.2.2.1) fun b _ no =>
    ?_).symm.trans
    (sum_congr rfl fun b u => sum_congr rfl fun l v => ?_))
  · simp [G, show ¬b < _ by simpa using no]
  · simp only [G, mem_range.1 m, mem_range.1 u, mem_range.1 v, and_self, if_true]; ring
/-- **The weights W on all syndromes**, and the known part of the offsets. -/
theorem batchInSums_eq (v16 : A.committed ≤ 16) (formed : ζ.Formed A sides room) {onSide : CoinV} (size : onSide.size =
    sides) (onSample z weight) :
    ∃ W : LeafV, batchInSums.V A sides ζ onSide onSample z weight =
      (V.addKnown (2 ^ (A.width - 1) * weight [] * A.dot W 1) >>= fun _ => pure ⟨A, W, weight⟩) ∧ W.shape = [2, 3, A.blocks, 16] ∧
    ∀ y, A.dot W y = ∑ s ∈ range sides, ∑ q ∈ range room, onSide s * ζ.zeta [q] * y (A.committedAt A.committed sides s q) +
      ∑ j ∈ range 3, ∑ h ∈ range 2, ∑ b ∈ range (A.inHalf j), ∑ l ∈ range (16 - A.committed), (∑ n ∈ range onSample.size,
        onSample n * z [n, 2 ^ log2 (16 - A.committed) * (j + 4 * (2 * b + h)) + l]) * y (A.syndrome j h b (A.committed + l)) :=
          by
  have one : sides = 1 → onSide 1 = onSide 0 := fun e => by simp [CoinV.entry, size, e]
  simp only [batchInSums.V, A.halves_sum fits]
  refine on_define fun x hx => on_define fun y hy => ?_
  simp only [V.define, pure_bind]
  refine ⟨_, congrArg₂ bind (congrArg _ ?_) rfl, rfl, by
    exact A.dot_eq fits two v16 le le_rfl formed.2 one formed.1 fun h a j b k d e f =>
      clip_below (.cons a (.cons b (.cons d (.cons f .nil))))⟩
  rw [← mul_sum, A.dot_eq fits two v16 le_rfl le formed.2 one formed.1 fun h a j b k d e f =>
    clip_below (.cons a (.cons b (.cons d (.cons f .nil)))), Int.cast_pow, Int.cast_ofNat]
  simp only [Pi.one_apply, mul_one]
  exact congrArg _ (A.total_eq fits two v16 (some := (x [·])) (fun o h => hx _ (.cons h .nil)) fun o h => hy _ (.cons h .nil))
omit fits two le
local notation "cards" => Setting.parameters.cards
/-- **A term is deferred.** -/
theorem deferOnIndex_eq {x : Owed.V} {p : PointOfU.V} (fits : x.A.Fits cards) (le : p.high.shape[1]! * block ≤ x.A.places) :
    ∃ a : LeafV, deferOnIndex.V x p = (fun z => pure ((), { z with deferred := z.deferred.push ⟨x.A, a, x.W⟩ })) ∧
      a.shape = [p.high.shape[0]!, cards, x.A.places / cards] ∧ ∀ string σ, x.A.term string cards σ p.high.shape[0]! a x.W =
      ∑ s ∈ range p.high.shape[0]!, ∑ b ∈ range p.high.shape[1]!, ∑ card ∈ range cards, ∑ l ∈ range (block / cards),
        p.high [s, b] *
        p.low [block / cards * card + l] * x.A.dot x.W (x.A.signed string cards σ s (block * b + block / cards * card + l)) +
      (prime / 2 : ℕ) * x.weight [] * ∑ s ∈ range p.high.shape[0]!, ∑ i ∈ range x.A.places,
        x.A.dot x.W (x.A.signed string cards σ s i) :=
  ⟨_, rfl, rfl, fun _ _ => x.A.term_eq fits _ _ le fun _ a _ b _ c => (clip_below (.cons a (.cons b (.cons c .nil)))).trans (by
    simp only [onFirst, onNone, Int.cast_natCast])⟩
end Readable.Direct
