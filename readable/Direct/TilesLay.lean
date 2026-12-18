-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the laying of a class gives. -/
import Direct.TilesCut
import Direct.Twins.Tiles
import Direct.TilesWords
import Direct.StageLayout
noncomputable section
namespace Readable
open Direct List Model
theorem volume_full {l : Axes} (h : l.all (·.full)) : volume l = 2 ^ bitsOfAxes l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [all_cons, Axis.full, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [volume, map_cons, prod_cons, bitsOfAxes, map_cons, sum_cons, pow_add, ← h.1.2]; exact congrArg _ (ih h.2)
theorem cut_columns (columns : Axes) : let low := (columns.tails.find? fun l => l.all (·.full) ∧ volume l ≤ 512).get!; let fit := 512 / volume low
    let others := columns.take (columns.length - low.length); let cut := others.getLast?.filter fun _ => fit > 1
    let rest := others.take (others.length - cut.toList.length); let high := (cut.filter (·.size > fit)).toList
    columns = rest ++ (cut.toList ++ low) ∧ (high = [] ∧ bitsOfAxes (cut.toList ++ low) ≤ 9 ∨
      ∃ a, cut = some a ∧ low.all (·.full) ∧ volume low ≤ 512 ∧ fit < a.size ∧ high = [a]) := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨[], (mem_tails ..).2 nil_suffix, by decide⟩ :
    (columns.tails.find? fun l => l.all (·.full) ∧ volume l ≤ 512).isSome)
  obtain ⟨others, rfl⟩ := (mem_tails ..).1 (mem_of_find?_eq_some e); obtain ⟨full, small⟩ := of_decide_eq_true (find?_some e :)
  simp only [e, Option.get!_some, length_append, Nat.add_sub_cancel, take_left']
  have v := volume_full full; have le : bitsOfAxes l ≤ 9 := (Nat.pow_le_pow_iff_right (by decide)).1 (v ▸ small : 2 ^ _ ≤ 2 ^ 9)
  cases c : others.getLast?.filter _; · simpa using le
  rename_i a; obtain ⟨rest, rfl⟩ := getLast?_eq_some_iff.1 (Option.filter_eq_some_iff.1 c).1
  refine ⟨by simp, ?_⟩
  by_cases k : 512 / volume l < a.size; · exact .inr ⟨a, rfl, full, small, k, by simp [k]⟩
  refine .inl ⟨by simpa using k, ?_⟩
  rw [v, show 512 = 2 ^ 9 from rfl, Nat.pow_div le two_pos, not_lt, ← Nat.clog_le_iff_le_pow one_lt_two] at k
  exact (Nat.add_le_add_right k _).trans_eq (Nat.sub_add_cancel le)
variable {p : Parameters} {w part s}
theorem tiled_fine (m : s ∈ tiled p w part) : s.Fine p.cards ∧ s.part = part ∧ s.name = w.name ∧ s.axes = w.rows ++ w.columns ∧
    ∀ t ∈ tiled p w part, s = { t with scale := s.scale } := by
  unfold tiled at *; extract_lets key picks tile order axes line c byCard rows columns low fit others cut above shared places at *
  simp only [partition_eq_filter_filter] at *
  split at m; · cases m
  rename_i perm; rw [if_neg perm]
  generalize e : ite (tile > 0 ∧ w.bits = 24) _ _ = l at m
  have : ∀ t ∈ l, ∃ n, t = Tiled.mk w.name part axes line (cut.toList ++ low) above shared _ tile n := fun t k => by
    split at e <;> subst e <;> simp only [mem_cons, not_mem_nil, or_false] at k; exacts [k.elim (⟨_, ·⟩) (⟨_, ·⟩), ⟨_, k⟩]
  obtain ⟨n, rfl⟩ := this _ m
  refine ⟨⟨?_, fun q k => ?_, ?_⟩, rfl, rfl, rfl, fun t k => by obtain ⟨_, rfl⟩ := this t k; rfl⟩
  · obtain ⟨a, b⟩ := cut_columns columns
    refine ⟨_, a, b.imp (fun ⟨h, k⟩ => ⟨(congrArg (_ ++ map _ ·) h).trans (append_nil _), k⟩) fun ⟨x, e, u, v, k, h⟩ => ?_⟩
    have e : cut.toList ++ low = x :: low := by rw [show cut = _ from e]; rfl
    exact ⟨x, low, e, u, v, by simp only [Tiled.fit, e]; exact ⟨k, congrArg (_ ++ map _ ·) h⟩⟩
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨u, v, d⟩ := of_decide_eq_true (find?_some e :)
    exact ⟨show byCard = false by simpa using u, (mem_append.1 (mem_of_find?_eq_some e)).elim mem_of_mem_filter id, v, d, rfl⟩
  · refine .trans (.trans (.append_left _ (((isPerm_iff.1 (by simpa using perm)).map _).trans (.of_eq ?_))) (filter_append_perm ..)) ((reverse_perm _).filter _)
    exact ext_getElem (by simp [Function.comp_def]) fun i _ _ => by rw [getElem_map, getElem_range, getElem!_pos]; rfl
theorem areasOf_each {name places tensors first budget} : ∀ x ∈ areasOf name places tensors first budget, x.places = places ∧
    x.tensors = (tensors.filter (·.1.tile = x.tile)).map (.map (·.bits) id) ∧ (x.tile = 0 → x.rows = ceilDiv x.starts.2 places) ∧
    x.first + x.rows ≤ first + ((areasOf name places tensors first budget).map (·.rows)).sum := by
  induction budget generalizing first with
  | nil => nofun
  | cons q budget ih =>
    unfold areasOf; extract_lets x y; split; · exact ih
    rw [map_cons, sum_cons, ← add_assoc]
    refine forall_mem_cons.2 ⟨?_, ih⟩
    unfold y; split <;> exact ⟨rfl, rfl, by simp [*, x, Area.starts], Nat.le_add_right ..⟩
variable [Setting]
theorem layTree_fine {name ws first} (cards : 512 * cardCount ∣ 2 ^ 28) : let T := { layTree Setting.parameters name ws with first }; T.fits → T.Fine := by
  intro T h; obtain ⟨nodup, tile, each⟩ := of_decide_eq_true h
  have size : cardCount * (512 * (2 ^ 28 / cardCount / 512)) = 2 ^ 28 := by
    rw [Nat.div_div_eq_div_mul, ← mul_assoc, Nat.mul_div_cancel' (mul_comm 512 _ ▸ cards)]
  obtain ⟨k, -, pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ ((mul_assoc ..).trans size))
  have on : ∀ x ∈ T.areas, x.tensors = (T.on x).map (.map (·.bits) id) := fun x m => (areasOf_each x m).2.1
  have of q (m : q ∈ T.tensors) := mem_flatMap.1 (fst_mem_of_mem_zipIdx m)
  refine ⟨⟨fun x m => ?_, nodup_flatMap.2 ⟨fun x m => ?_, (pairwise_map.1 nodup).imp_of_mem ?_⟩⟩, fun q m => ⟨?_, ?_⟩, fun q m r n e => ?_, on⟩
  · obtain ⟨a, b, d, e⟩ := areasOf_each x m
    refine ⟨⟨e.trans ?_, by rw [a, pow, log2, Nat.clog_pow _ _ one_lt_two], (tile x m).1, ?_, fun z => ?_⟩, a ▸ size⟩
    · rw [zero_add, mul_comm]; exact le_ceilDiv_mul (Nat.pos_of_mul_pos_right (size ▸ Nat.two_pow_pos 28))
    · rw [b]; exact forall_mem_map.2 fun q u => by have := (each q (mem_filter.1 u).1).2; have := of_decide_eq_true (mem_filter.1 u).2; simp; omega
    · rw [d z, a]; exact le_ceilDiv_mul (pow ▸ Nat.two_pow_pos k)
  · rw [on x m, map_map]; exact (nodup_zipIdx_map_snd _).sublist (filter_sublist.map _)
  · intro x y a b ne n u v; refine ne ?_; dsimp only at u v
    rw [on _ a, map_map] at u; rw [on _ b, map_map] at v
    obtain ⟨q, i, rfl⟩ := mem_map.1 u; obtain ⟨r, j, e⟩ := mem_map.1 v; rw [Tree.on, mem_filter, decide_eq_true_eq] at i j
    rw [← i.2, ← j.2, inj_on_of_nodup_map (nodup_zipIdx_map_snd _) j.1 i.1 e]
  · obtain ⟨_, -, u⟩ := of q m; exact (tiled_fine u).1
  · obtain ⟨x, u, e⟩ := mem_map.1 (each q m).1
    exact ⟨x, u, on x u ▸ mem_map_of_mem (f := Prod.map (·.bits) id) (mem_filter.2 ⟨m, decide_eq_true e.symm⟩)⟩
  · obtain ⟨a, u, x⟩ := of q m; obtain ⟨b, v, y⟩ := of r n
    obtain rfl := inj_on_of_nodup_map (nodup_zipIdx_map_snd _) u v ((tiled_fine x).2.1.symm.trans (e.trans (tiled_fine y).2.1))
    exact (tiled_fine x).2.2.2.2 _ y
variable [M : Outline]
/-- The trees can take claims, and the words have room. -/
def Direct.Lays (oracles : List (String × List Shape)) : Prop := let p := Setting.parameters; let x := laidClass p oracles
  (∀ T ∈ x.2.1, T.Fine ∧ T.fits) ∧ p.cards * (2 ^ 28 / p.cards) = 2 ^ 28 ∧ x.2.2.Holds p.cards (2 ^ 28 / p.cards) p.share (p.cards * x.1.rows.sum)
theorem Direct.makes_layClass {oracles} : Makes (layClass.V oracles) fun x => x = laidClass.V Setting.parameters oracles ∧ Lays oracles := by
  refine Makes.require.bind fun _ h => .pure ⟨rfl, ?_⟩
  obtain ⟨cards, fits, room, size⟩ := of_decide_eq_true h
  refine ⟨fun T m => ⟨?_, all_eq_true.1 fits T m⟩, Nat.mul_div_cancel' (dvd_of_mul_left_dvd cards), room, ?_, ?_, ?_⟩
  · have := all_eq_true.1 fits T m
    obtain ⟨_, u, rfl⟩ := mem_map.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact layTree_fine cards this
  · exact fun e => by cases size.symm.trans (congrArg (map _) e)
  · obtain ⟨t, e, u⟩ := map_eq_singleton_iff.1 size; rwa [show Kept.tensors _ = _ from e]
  · rw [show Frame.rows _ = map _ (sortBy _ _) from rfl, ((sortBy_perm ..).map _).sum_eq, map_cons, sum_cons, mul_add, add_comm, map_map, map_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((filter_sublist.map _).sum_le_sum (by simp))) _
end Readable
