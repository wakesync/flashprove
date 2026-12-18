-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the sum-check over the places of tensors in tiles leaves. -/
import Direct.TilesNext
import Direct.TilesLabels
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Sumcheck
attribute [local irreducible] prime
section
variable {α β : Type} {l : List α} {a : α}
theorem filter_one {key : α → List ℕ} {n} (one : (l.flatMap key).Nodup) (m : a ∈ l) (k : n ∈ key a) : l.filter (n ∈ key ·) = [a] := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    obtain ⟨-, rest, apart⟩ := List.nodup_append.1 one
    obtain rfl | m := List.mem_cons.1 m
    · rw [List.filter_cons_of_pos (by simpa), List.filter_eq_nil_iff.2 fun d u v => apart n k n (List.mem_flatMap.2 ⟨d, u, by simpa using v⟩) rfl]
    · rw [List.filter_cons_of_neg (by simpa using fun v => apart n v n (List.mem_flatMap.2 ⟨a, m, k⟩) rfl), ih rest m]
theorem sum_filtered (p : α → Bool) (f : α → F) : ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]
/-- Each item lies in one group. -/
theorem by_area {m : List β} {P : α → β → Bool} {f : α → β → F} {g : β → F} (h : ∀ b ∈ m, ∃ a, l.filter (P · b) = [a] ∧ f a b = g b) :
    (l.map fun a => ((m.filter (P a)).map (f a)).sum).sum = (m.map g).sum := by
  induction m with
  | nil => simp
  | cons b m ih =>
    obtain ⟨a, e, u⟩ := h b (.head _)
    rw [List.map_cons, List.sum_cons, ← ih fun b m => h b (.tail _ m), ← u, show f a b = ((l.filter (P · b)).map (f · b)).sum by simp [e],
      sum_filtered, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun a _ => by cases k : P a b <;> simp [k])
end
theorem scanl_room {l : List (ℕ × ℕ)} {bits n a} (one : (l.map (·.2)).Nodup) (m : (bits, n) ∈ l) :
    (((l.map (·.2)).zip (l.scanl (· + 2 ^ ·.1) a)).lookup n).get! + 2 ^ bits ≤ l.foldl (· + 2 ^ ·.1) a := by
  have up (l : List (ℕ × ℕ)) (a) : a ≤ l.foldl (· + 2 ^ ·.1) a := by 
    induction l generalizing a with | nil => rfl | cons _ _ ih => exact le_trans le_self_add (ih _)
  induction l generalizing a with
  | nil => cases m
  | cons q l ih =>
    obtain ⟨new, one⟩ := List.nodup_cons.1 one
    rw [List.scanl_cons, List.map_cons, List.zip_cons_cons, List.lookup_cons, List.foldl_cons]
    obtain rfl | m := List.mem_cons.1 m; · simpa using up ..
    rw [show (n == q.2) = false by simpa using fun e : n = q.2 => new (List.mem_map.2 ⟨_, m, e⟩)]; exact ih one m
theorem start_room {x : Area} {bits n} (one : (x.tensors.map (·.2)).Nodup) (m : (bits, n) ∈ x.tensors) : (x.starts.1.lookup n).get! + 2 ^ bits ≤ x.starts.2 :=
  (scanl_room (((List.sortBy_perm ..).map _).nodup_iff.2 one) (List.mem_sortBy.2 m)).trans_eq (by simp [Area.starts, List.getLast?_scanl])
variable [Setting] {r : List CoinV} {x : Area} {rows low : ℕ}
local notation "c" => cardCount
theorem value_area (known M) : let S := Area.summand.V x c rows low known; (S.value fun _ => S.byPlace M) = ∑ card ∈ range c, ∑ row ∈ range rows,
    ∑ h ∈ range (x.places / low), ∑ l ∈ range low, (known.map fun q => q.2 (q.1.map ([card, row, h, l][·]!))).prod * M card row (low * h + l) := by
  simp [-List.getElem!_eq_getElem?_getD, Summand.V.value, Area.summand.V, stacked, Summand.V.byPlace, Summand.V.number, digits.V]
theorem rowed_area (h : 2 ^ low ∣ x.places) (known) : (Area.summand.V x c rows (2 ^ low) known).Rowed rows x.places :=
  .inr ⟨_, low, (Nat.div_mul_cancel h).symm, rfl, rfl, rfl, _, stacked_cons ..⟩
/-- A tensor of an area, at the point r. -/
def tensorAt (r : List CoinV) (M : ℕ → ℕ → F) (bits : ℕ) : F :=
  ∑ card ∈ range c, eqAtV (r.drop (r.length - log2 c)) card * ∑ p ∈ range (2 ^ bits), eqAtV (r.take bits) p * M card p
theorem once_onRows {coefs} (fits : x.Fits rows) (one : (x.tensors.map (·.2)).Nodup) (mem : ∀ q ∈ coefs, q.1 ∈ x.tensors.map (·.2))
    (long : x.bits ≤ r.length) : AtOnce (Area.onRows.V x coefs r) fun S => S.Rowed x.rows x.places ∧ (x.Padded → ∀ (M : ℕ → ℕ → ℕ → F) (g : ℕ → F),
      (∀ q ∈ coefs, ∀ bits, (bits, q.1) ∈ x.tensors → tensorAt r (fun card => x.entry (M card) bits q.1) bits = g q.1) →
      (S.value fun _ => S.byPlace fun card row => M card (x.first + row)) = (coefs.map fun q => q.2 * g q.1).sum) := by
  have power {b} : 2 ^ b = 1 → r.take b = [] := by simp +contextual
  refine AtOnce.bind (.pure (p := (· = _)) rfl) ?_; rintro _ rfl
  refine (AtOnce.eqArray fun e => by simp [e, log2]).bind fun W ⟨_, hW⟩ => ?_
  split <;> rename_i pos
  · refine (once_onTiles mem).bind fun on ⟨_, h⟩ => (AtOnce.eqArray power).bind fun w ⟨_, hw⟩ => .pure ⟨rowed_area fits.tile _, fun pad M g e => ?_⟩
    have tiles : x.tiles = x.rows * (x.places / 2 ^ x.tile) := Nat.mul_div_assoc _ fits.tile
    generalize hh : x.places / 2 ^ x.tile = high at tiles
    rw [value_area, hh, sum_congr rfl fun card a => sum_congr rfl fun row b => sum_congr rfl fun i d => sum_congr rfl fun l f => by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.getElem!_cons_zero, List.getElem!_cons_succ,
        h _ (tiles ▸ below (mem_range.1 b) (mem_range.1 d)), hw _ (mem_range.1 f), hW _ (mem_range.1 a), ← List.sum_map_mul_right]; rfl]
    simp only [sum_listed]
    refine congrArg _ (List.map_congr_left fun q m => ?_)
    obtain ⟨⟨bits, _⟩, k, ⟨⟩⟩ := List.mem_map.1 (mem q m)
    obtain ⟨d, rfl⟩ : ∃ d, bits = d + x.tile := ⟨_, (Nat.sub_add_cancel (fits.bits _ k)).symm⟩
    rw [← e q m _ k, tensorAt, mul_sum, pow_add]
    refine sum_congr rfl fun card _ => ?_
    rw [sum_congr rfl fun row b => sum_congr rfl fun i f => by
      rw [hot_label pad pos one k (tiles ▸ below (mem_range.1 b) (mem_range.1 f)) (by simp; omega)]]
    simp only [KL.sum_range_mul, Area.entry, if_neg pos.ne', hh, tiles, mul_sum, sum_mul, Nat.add_sub_cancel]
    rw [sum_four, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun l u => sum_comm.trans (sum_congr rfl fun row _ => sum_congr rfl fun i v => ?_)
    rw [eqAtV_cut _ _ (mem_range.1 u)]
    simp only [cut_up (mem_range.1 u), cut_up (mem_range.1 v), List.take_take, List.drop_take, Nat.add_sub_cancel, min_eq_left (Nat.le_add_left ..)]
    ring
  replace pos : x.tile = 0 := by omega
  have room := fits.starts pos
  extract_lets low
  obtain ⟨⟨b, power', dvd⟩, room, cut⟩ : (∃ b, low = 2 ^ b ∧ 2 ^ b ∣ x.places) ∧ x.starts.2 ≤ x.rows * low ∧
      ∀ i < x.rows * low, i / low = i / x.places ∧ i % low = i % x.places := by
    unfold low; split; swap; · exact ⟨⟨_, fits.places, fits.places ▸ dvd_rfl⟩, room, fun _ _ => ⟨rfl, rfl⟩⟩
    rename_i e; rw [e, one_mul] at room ⊢
    have le : log2 x.starts.2 ≤ log2 x.places := Nat.clog_mono_right _ room
    have := (Nat.pow_le_pow_right two_pos le).trans fits.places.ge
    exact ⟨⟨_, rfl, (pow_dvd_pow _ le).trans fits.places.symm.dvd⟩, Nat.le_pow_clog one_lt_two _, fun i h => by
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt (h.trans_le this), Nat.mod_eq_of_lt (h.trans_le this)]; exact ⟨rfl, rfl⟩⟩
  clear_value low; subst low
  let term (t : ℕ × ℕ) (q : ℕ × F) (i : ℕ) : F := ∑ j ∈ range (2 ^ t.1), (if i = (x.starts.1.lookup t.2).get! + j then 1 else 0) * q.2 * eqAtV (r.take t.1) j
  refine .bind (AtOnce.flatMapM (g := fun t => (coefs.filter (·.1 = t.2)).map (term t)) fun t _ => .mapM_eq fun q _ => (AtOnce.eqArray power).bind fun w h =>
    .pure (funext fun i => sum_congr rfl fun j m => by rw [h.2 j (mem_range.1 m)])) ?_
  rintro _ rfl
  refine AtOnce.vector.bind fun on ⟨_, h⟩ => .pure ⟨rowed_area dvd _, fun _ M g e => ?_⟩
  have high : 0 < x.places / 2 ^ b := Nat.div_pos (Nat.le_of_dvd (fits.places ▸ Nat.two_pow_pos _) dvd) (Nat.two_pow_pos _)
  trans ∑ card ∈ range c, ∑ i ∈ range (x.rows * 2 ^ b), on [i] * (W [card] * M card (x.first + i / 2 ^ b) (i % 2 ^ b))
  · simp only [value_area, KL.sum_range_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun l u => ?_)
    simp [cut_up (mem_range.1 u), high, mul_assoc]
  rw [sum_congr rfl fun card a => sum_congr rfl fun i u => by
    rw [h i (mem_range.1 u), hW _ (mem_range.1 a), (cut i (mem_range.1 u)).1, (cut i (mem_range.1 u)).2, ← List.sum_map_mul_right]]
  simp only [sum_listed, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  refine by_area fun q m => ?_
  obtain ⟨⟨bits, _⟩, k, ⟨⟩⟩ := List.mem_map.1 (mem q m)
  refine ⟨_, by simpa using filter_one (key := ([·.2])) (by rwa [← List.map_eq_flatMap]) k (.head _), ?_⟩
  simp only [← e q m _ k, tensorAt, term, mul_sum, sum_mul, Area.entry, if_pos pos, mul_assoc]
  refine sum_congr rfl fun card _ => sum_comm.trans (sum_congr rfl fun j u => ?_)
  rw [sum_tied (by have := start_room one k; have := mem_range.1 u; omega)]; ring
omit [Setting] in
theorem pick_area {l : List Area} {bits n} (one : (l.flatMap (·.tensors.map (·.2))).Nodup) (m : x ∈ l) (k : (bits, n) ∈ x.tensors) (f : Area → ℕ → F) :
    (l.map fun y => ((y.tensors.filter (·.2 = n)).map (f y ·.1)).sum).sum = f x bits := by
  have own := filter_one (key := ([·.2])) (by rw [← List.map_eq_flatMap]; exact (List.nodup_flatMap.1 one).1 x m) k (.head _)
  have := sum_filtered (l := l) (n ∈ ·.tensors.map (·.2)) fun y => ((y.tensors.filter (·.2 = n)).map (f y ·.1)).sum
  rw [filter_one one m (List.mem_map_of_mem (f := (·.2)) k)] at this
  refine .trans (congrArg _ (List.map_congr_left fun y _ => .symm (ite_eq_left_iff.2 fun no => ?_))) (this.symm.trans (by simp [show x.tensors.filter (·.2 = n) = _ by simpa [eq_comm (a := n)] using own]))
  rw [List.filter_eq_nil_iff.2 fun q u v => no (decide_eq_true (List.mem_map.2 ⟨q, u, of_decide_eq_true v⟩))]; rfl
theorem read_eq {k : Tiles} {bits n} (fits : k.Fits) (m : x ∈ k.2.2.2) (h : (bits, n) ∈ x.tensors) (R) : k.read R n = x.entry R bits n :=
  funext fun p => pick_area fits.2 m h (·.entry R · n p)
theorem gives_onAreas [Judge] {k : Kept.V} {x : List ((ℕ × Summand.V) × Reduced.V)} (fits : Tiles.Fits (Kept.tiles.V k))
    (each : ∀ q ∈ x, OverTensor (Kept.tiles.V k) q.1 ∧ LeftOf r q.1.2 q.2) (long : ∀ a ∈ Kept.claimed.V k (x.map (·.1)), a.bits + log2 c ≤ r.length) :
    Sumcheck.Gives (Kept.onAreas.V k (x.map (·.1)) (x.map (·.2)) r) fun out => (∀ q ∈ out, OverRows (Kept.tiles.V k) q) ∧ (k.Tame → ∀ M,
      (x.map fun q => q.2.owed q.1.2 fun _ => onNumber (Kept.tiles.V k) M q.1).sum = (out.map fun q => q.2.value fun _ => onRow M q).sum) := by
  let coefs := x.map fun q => (q.1.1, Reduced.coef.V q.2 0)
  let g (M : ℕ → ℕ → ℕ → F) n := ((k.tiling.getD []).map fun y => ((y.tensors.filter (·.2 = n)).map fun q => tensorAt r (fun card => y.entry (M card) q.1 n) q.1).sum).sum
  have pick M {y bits n} m h : g M n = _ := pick_area (x := y) (bits := bits) fits.2 m h fun y bits => tensorAt r (fun card => y.entry (M card) bits n) bits
  unfold Kept.onAreas.V; rw [List.zipWith_map, List.zipWith_self]
  refine ((AtOnce.mapM (r := fun y q => OverRows (Kept.tiles.V k) q ∧ (k.Tame → ∀ M, (q.2.value fun _ => onRow M q) =
    ((coefs.filter (·.1 ∈ y.tensors.map (·.2))).map fun q => q.2 * g M q.1).sum)) fun y m => have m' := List.mem_of_mem_filter m
    (once_onRows (fits.1 y m').1 ((List.nodup_flatMap.1 fits.2).1 y m') (fun q u => of_decide_eq_true (List.mem_filter.1 u).2)
      (le_trans le_self_add (long y m))).bind fun S h => .pure ⟨⟨y, m', _, (fits.1 y m').1.room, h.1⟩,
      fun tame M => h.2 (tame.2 y m') M _ fun _ _ _ u => (pick M m' u).symm⟩).mono fun out h => ⟨?_, fun tame M => ?_⟩).gives
  · clear * - h; generalize List.filter _ _ = l at h; induction h <;> simp_all
  rw [sum_related h fun _ _ e => e.2 tame M, by_area (g := fun q => q.2 * g M q.1) (List.forall_mem_map.2 fun q m => ?_), List.map_map]
  · refine congrArg _ (List.map_congr_left fun q m => ?_)
    obtain ⟨⟨y, a, bits, b, cubic⟩, left⟩ := each q m; obtain ⟨axis, owed⟩ := owed_cubic cubic left
    refine (owed _).trans (congrArg _ (.trans (sum_congr rfl fun card u => ?_) (pick M a b).symm))
    rw [axis.eq _ (mem_range.1 u), read_eq fits a b, coinsAt, List.take_of_length_le (by simp; omega)]
  · obtain ⟨⟨y, a, bits, b, -⟩, -⟩ := each q m
    exact ⟨y, filter_one (fits.2.sublist (List.filter_sublist.flatMap _)) (List.mem_filter.2 ⟨a, List.any_eq_true.2
      ⟨_, b, decide_eq_true (List.mem_map_of_mem (List.mem_map_of_mem m))⟩⟩) (List.mem_map_of_mem (f := (·.2)) b), rfl⟩
end Readable.Direct
