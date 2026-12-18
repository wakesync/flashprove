-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The places of a kept oracle's entries in its stack, and what the layout reads there. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.Fits
import KL.BridgeOnto
import KL.GuardOnto
namespace Readable
open KL Finset Function

/-- The column and the row of entry e of a card's share of a part. -/
def cellOf (first rows : ℕ) (parts : List (ℕ × ℕ)) (cards run part card e : ℕ) : List ℕ :=
  let r := ((parts.take part).map (·.1)).sum + e / parts[part]!.2
  [run * card + e % parts[part]!.2, first + cards * (r % rows) + r / rows]
/-- Those of entry n of a tensor with rows of this length. -/
def entryOf (first rows : ℕ) (parts : List (ℕ × ℕ)) (t : Placement) (cards run columns n : ℕ) : List ℕ :=
  cellOf first rows parts cards run t.part (n / columns / t.rows) (t.first + t.pitch * (n / columns % t.rows) + n % columns)
def Kept.entry (k : Kept) (cards run number : ℕ) := entryOf k.first k.rows k.parts k.tensors[number]! cards run
/-- The same with limbs, which are the last index. -/
def Kept.limb (k : Kept) (cards run number columns limbs n : ℕ) : List ℕ := let t := k.tensors[number]!; let m := n / limbs
  cellOf k.first k.rows k.parts cards run t.part (limbs * (m / columns / t.rows) + n % limbs) (t.first + t.pitch * (m / columns % t.rows) + m % columns)
theorem Kept.limb_one (k : Kept) (cards run number columns) : k.limb cards run number columns [].prod = k.entry cards run number columns := by
  funext; simp [limb, entry, entryOf, Nat.mod_one]
def Spot.cell (x : Spot) (cards run : ℕ) := x.kept.limb cards run x.number x.columns.prod x.limb.prod

theorem cut_up {a b m : ℕ} (k : b < m) : (m * a + b) / m = a ∧ (m * a + b) % m = b := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨rfl, rfl⟩
theorem below {a b n m : ℕ} (h : a < n) (k : b < m) : m * a + b < n * m := by
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h); rw [Nat.mul_succ, mul_comm m n] at this; omega
theorem sum_tie {F : Type} [AddCommMonoid F] {X Y n : ℕ} (h : n < X * Y) (f : ℕ → ℕ → F) :
    ∑ x ∈ range (X - 1 + 1), ∑ y ∈ range (Y - 1 + 1), (if n = Y * x + y then f x y else 0) = f (n / Y) (n % Y) := by
  have a : 0 < Y := Nat.pos_of_mul_pos_left (h.trans_le' n.zero_le); have b : 0 < X := Nat.pos_of_mul_pos_right (h.trans_le' n.zero_le)
  rw [Nat.sub_add_cancel a, Nat.sub_add_cancel b, sum_eq_single_of_mem (n / Y) (mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm X Y ▸ h))) fun x _ ne =>
      sum_eq_zero fun y m => if_neg fun e => ne (by rw [e, (cut_up (mem_range.1 m)).1]),
    sum_eq_single_of_mem (n % Y) (mem_range.2 (Nat.mod_lt _ a)) fun y m ne => if_neg fun e => ne (by have := Nat.div_add_mod n Y; omega), Nat.div_add_mod, if_pos rfl]
theorem volume_append (a b : List ℕ) : KL.volume (a ++ b) = KL.volume a * KL.volume b := by simp [KL.volume]
theorem radix_append (e : Env) (a b : List Var) : (radix (a ++ b)).val e = KL.volume (KL.tops b) * (radix a).val e + (radix b).val e := by
  induction a with
  | nil => simp
  | cons v a ih => simp only [List.cons_append, KL.val_radix_cons, ih, KL.tops, List.map_append, volume_append]; ring
namespace Spot
theorem vars_cons (n l first) : vars (n :: l) first = (if n - 1 = 0 then [] else [⟨n - 1, 2 ^ 44 + first⟩]) ++ vars l (first + 1) := by
  simp only [vars, List.mapIdx_cons, List.filter_cons, add_assoc, add_comm 1]; split_ifs <;> simp_all
theorem vars_name : ∀ l first, ∀ v ∈ vars l first, 2 ^ 44 + first ≤ v.name ∧ v.name < 2 ^ 44 + first + l.length
  | [], _, _, m => nomatch m
  | n :: l, first, v, m => by
    rw [vars_cons, List.mem_append] at m
    rcases m with m | m
    · split_ifs at m <;> simp_all
    · have := vars_name l _ v m; simp; omega
theorem vars_nodup : ∀ l first, (vars l first).Nodup
  | [], _ => .nil
  | n :: l, first => by
    rw [vars_cons]; split_ifs; · exact vars_nodup l _
    exact List.nodup_cons.2 ⟨fun m => by have := vars_name _ _ _ m; simp at this, vars_nodup l _⟩
theorem vars_volume : ∀ l first, 0 ∉ l → KL.volume (KL.tops (vars l first)) = l.prod
  | [], _, _ => rfl
  | n :: l, first, h => by
    simp only [List.mem_cons, not_or] at h
    have := vars_volume l (first + 1) h.2
    rw [vars_cons, List.prod_cons, ← this]; split_ifs
    · simp [show n = 1 by omega]
    · simp [KL.tops, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Ne.symm h.1))]
theorem radix_update (l first) (e : Env) (n k i) (h : k < 2 ^ 44) : (radix (vars l first)).val (update e ⟨n, k⟩ i) = (radix (vars l first)).val e :=
  Aff.congr _ fun v m => update_of_ne (by rintro rfl; have := vars_name _ _ _ (by simpa using m); simp only at this; omega) ..
theorem val_add (e) (a b : Aff) : (a + b).val e = a.val e + b.val e := Aff.val_add ..
theorem val_mul (e) (n : ℕ) (a : Aff) : (n * a).val e = n * a.val e := Aff.val_scale ..
end Spot
theorem take_room (l : List (ℕ × ℕ)) {i} (h : i < l.length) : ((l.take i).map (·.1)).sum + l[i]!.1 ≤ (l.map (·.1)).sum := by
  have := List.sum_take_succ (l.map (·.1)) i (by simpa); have := List.Sublist.sum_le_sum (List.take_sublist (i + 1) (l.map (·.1))) (by simp)
  simp_all [List.map_take]
/-- What Kept.fits gives for an entry. -/
theorem Kept.room {k : Kept} {cards run width number row col} (h : k.fits cards run width) (m : number < k.tensors.length) : let t := k.tensors[number]!
    row < t.rows → col < t.pitch → let e := t.first + t.pitch * row + col; let q := k.parts[t.part]!
    e < q.1 * q.2 ∧ q.2 ≤ run ∧ t.part < k.parts.length ∧ ((k.parts.take t.part).map (·.1)).sum + e / q.2 < cards * k.rows := by
  intro t a b e q
  obtain ⟨x, y, z⟩ := of_decide_eq_true h
  obtain ⟨_, u', v⟩ := (Option.any_eq_true ..).mp (z t (by simp [t, m])).2
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 u'; replace v : t.first + t.rows * t.pitch ≤ q.1 * q.2 := by simpa [q, u] using of_decide_eq_true v
  have w : e < q.1 * q.2 := by have := below a b; unfold e; omega
  have := take_room _ u; have := Nat.div_lt_of_lt_mul (mul_comm q.1 _ ▸ w)
  exact ⟨w, (y q (by simp [q, u])).1, u, by unfold q at *; omega⟩
variable {F : Type} [CommRing F] {x : Spot} {cards run : ℕ}
set_option maxHeartbeats 800000 in
theorem Spot.term_val (h : x.fits cards run) (w : List ℕ → F) {e} (he : Ok e) :
    (x.term cards run).val (fun _ => w) 0 e = w (x.cell cards run ((radix (x.head ++ x.lines ++ x.entries ++ x.limbs)).val e)) := by
  obtain ⟨-, ⟨pos, few⟩, ⟨rows, pitch⟩, ⟨m, fit⟩, own, raw⟩ := of_decide_eq_true h
  simp only [List.mem_append, not_or] at pos; obtain ⟨pos, some⟩ := pos
  have vd : KL.volume (KL.tops x.limbs) = _ := vars_volume _ _ some
  have d := (KL.radix_lt he x.limbs).trans_eq vd
  have c := KL.radix_lt he x.entries; have l := KL.radix_lt he x.lines; have a := KL.radix_lt he x.head
  have vc : KL.volume (KL.tops x.entries) = _ := vars_volume _ _ pos.2
  have vl : KL.volume (KL.tops x.lines) = _ := vars_volume _ _ (mt List.mem_of_mem_tail pos.1)
  have va : KL.volume (KL.tops x.head) = _ := vars_volume _ _ (mt List.mem_of_mem_take pos.1)
  have split : (x.rows.take 1).prod * x.rows.tail.prod = cards * x.kept.tensors[x.number]!.rows := by rw [← rows]; cases x.rows <;> simp
  have r := below a l
  rw [vc] at c; rw [vl] at l r; rw [va] at a r; rw [split] at r
  have p := Nat.pos_of_mul_pos_left (r.trans_le' (Nat.zero_le _))
  simp only [radix_append, vc, vl, vd, cell, Kept.limb, cut_up c, cut_up d, cellOf]
  obtain ⟨i, -, -, j⟩ := Kept.room fit m (Nat.mod_lt (x.rows.tail.prod * (radix x.head).val e + (radix x.lines).val e) p) (c.trans_le pitch)
  have one (f : 0 < x.form) : x.rows.tail.prod = x.kept.tensors[x.number]!.rows := by
    have := own f; refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (r.trans_le' (Nat.zero_le _))) ?_
    rw [← split]; revert this; cases x.rows <;> simp +contextual
  unfold term; dsimp only; generalize x.rows.length + x.columns.length + x.limb.length = N at few
  simp only [head, lines, entries, limbs] at *
  generalize x.kept.tensors[x.number]! = t at *; generalize x.kept.parts[t.part]! = q, ((x.kept.parts.take t.part).map (·.1)).sum = s at *
  have u (k) (g : k < 8 := by decide) (l f e n i) := radix_update l f e n (N + k) i (by clear * - few g; omega)
  have u₀ (l f e n i) := radix_update l f e n N i (by clear * - few; omega)
  split <;> simp (maxSteps := 1000000) only [Term.val, sumOver, prodF, List.map, List.prod_cons, List.prod_nil, Head.val, val_add, val_mul, radix_append, vl, u 1, u 2, u 3, u 4, u 5, u₀, Nat.left_eq_add, KL.val_var, KL.val_num,
    update_apply, Var.mk.injEq, Nat.add_left_cancel_iff, Nat.reduceAdd, Nat.reduceEqDiff, and_false, and_self, if_true, if_false, List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, ite_mul, one_mul, zero_mul,
    mul_one, Int.cast_one, sum_ite_irrel, sum_const_zero, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat]
  · simp only [eq_comm (a := _ * _ + _) (b := x.rows.tail.prod * _ + _)]
    rw [sum_tie r, sum_tie i, sum_tie j]
  · rw [one (by omega)] at l i j ⊢; simp only [cut_up l] at i j ⊢; rw [sum_tie i, sum_tie j]
  · have f : 1 < x.form := by rename_i a b; clear * - a b; have : x.form ≠ 0 := a; have : x.form ≠ 1 := b; omega
    rw [one (by omega)] at l j ⊢; simp only [cut_up l, raw f, zero_add, cut_up c] at j ⊢; rw [sum_tie j]
theorem radix_flatten (e : Env) (gs : List (List Var)) : (radix gs.flatten).val e = KL.flat (tops (gs.map (KL.volume <| KL.tops ·))) (gs.map (radix · |>.val e)) ∧
    KL.volume (KL.tops gs.flatten) = KL.volume (tops (gs.map (KL.volume <| KL.tops ·))) := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.flatten_cons, radix_append, ih.1, List.map_cons, tops, KL.flat, KL.volume_cons, Nat.sub_add_cancel (volume_pos _)] at ih ⊢
    rw [← ih.2, mul_comm]; exact ⟨rfl, by simp only [KL.tops, List.map_append, volume_append]⟩
theorem exists_groups : ∀ {gs : List (List Var)} {l}, gs.flatten.Nodup → List.Forall₂ (fun g i => i < KL.volume (KL.tops g)) gs l → ∃ e, Ok e ∧ gs.map (radix · |>.val e) = l
  | _, _, _, .nil => ⟨_, ok_zero, rfl⟩
  | g :: gs, _, n, .cons a b => by
    rw [List.flatten_cons, List.nodup_append] at n
    obtain ⟨e, he, rfl⟩ := exists_groups n.2.1 b; obtain ⟨e', he', rfl, same⟩ := Even.exists_radix n.1 _ a e he
    exact ⟨e', he', congrArg _ (List.map_congr_left fun h m => Aff.congr _ fun v u => same v fun k => n.2.2 v k v (List.mem_flatten.2 ⟨h, m, by simpa using u⟩) rfl)⟩
theorem in_groups {gs : List (List Var)} {l} : List.Forall₂ (fun g i => i < KL.volume (KL.tops g)) gs l ↔ In l (tops (gs.map (KL.volume <| KL.tops ·))) := by
  rw [tops, List.map_map, In, List.forall₂_map_right_iff]
  exact ⟨fun h => h.flip.imp fun _ _ => Nat.le_sub_one_of_lt, fun h => h.flip.imp fun _ _ => Nat.lt_of_le_sub_one (volume_pos _)⟩
theorem Spot.nodup (x : Spot) : (x.head ++ x.lines ++ x.entries ++ x.limbs).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨vars_nodup .., vars_nodup .., ?_⟩, vars_nodup .., ?_⟩, vars_nodup .., ?_⟩ <;>
    (try simp only [List.forall_mem_append]) <;> (repeat' apply And.intro) <;> rintro v a _ b rfl <;> have := vars_name _ _ _ a <;> have := vars_name _ _ _ b <;> simp at * <;> omega
/-- **What the layout reads.** -/
theorem Spot.read {p} [Big p] {E : List Bridge.Entry} (h : x.fits cards run) (found : E.find? (·.n = x.name) = some (x.entry cards run)) (w : List ℕ → ZMod p) (l) :
    Bridge.read E (fun _ => w) x.name l = if In l (tops x.sizes) then w (x.cell cards run (KL.flat (tops x.sizes) l)) else 0 := by
  obtain ⟨⟨all, sizes⟩, -⟩ := of_decide_eq_true h
  have nd : x.groups.flatten.Nodup := all ▸ x.nodup
  simp only [Bridge.read, found, Option.elim, entry, ← sizes, in_groups]
  refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
  obtain ⟨e, he, rfl⟩ := exists_groups nd (in_groups.2 k)
  have (gs : List (List Var)) : (gs.zipWith Even.digits (gs.map (radix · |>.val e))).flatten = gs.flatten.map e := by induction gs <;> simp_all [Even.digits_radix he]
  rw [this, sumT, List.map_singleton, List.sum_singleton, term_val h w (Run.envAt_ok nd (Spec.Ok.tops he _)).1, ← all, ← (radix_flatten ..).1]
  exact congrArg (w <| x.cell cards run ·) (Aff.congr _ fun v m => envAt_map e (by simpa using m))
theorem Spot.size (h : x.fits cards run) : KL.volume (tops x.sizes) = cards * x.kept.tensors[x.number]!.rows * x.columns.prod * x.limb.prod := by
  obtain ⟨⟨all, sizes⟩, ⟨pos, -⟩, ⟨rows, -⟩, -⟩ := of_decide_eq_true h
  simp only [List.mem_append, not_or] at pos
  rw [← sizes, ← (radix_flatten 0 _).2, all, ← rows, KL.tops, List.map_append, List.map_append, List.map_append, volume_append, volume_append, volume_append]
  erw [vars_volume _ _ pos.2, vars_volume _ _ pos.1.2, vars_volume _ _ (mt List.mem_of_mem_tail pos.1.1), vars_volume _ _ (mt List.mem_of_mem_take pos.1.1)]
  cases x.rows <;> simp

/-- Entry j of line i on a card, under the condition of Kept.claim. -/
theorem entry_line {first rows parts cards run columns n m card i j} {t : Placement} (size : n * m = t.rows * columns)
    (h : n ∣ t.rows * t.pitch ∧ (m = t.rows * t.pitch / n ∨ n = t.rows)) (hi : i < n) (hj : j < m) : entryOf first rows parts t cards run columns (m * (n * card + i) + j) =
      cellOf first rows parts cards run t.part card (t.first + t.rows * t.pitch / n * i + j) := by
  have lt := below hi hj; have pos := Nat.pos_of_mul_pos_right ((size ▸ lt).trans_le' (Nat.zero_le _))
  rcases h.2 with e | rfl
  · obtain rfl : columns = t.pitch := Nat.eq_of_mul_eq_mul_left pos (by rw [← size, e, Nat.mul_div_cancel' h.1])
    rw [entryOf, add_assoc t.first, add_comm (_ * _) (_ % _), ← Nat.mod_mul, Nat.div_div_eq_div_mul, ← e, mul_comm t.pitch, ← size, show m * (n * card + i) + j = n * m * card + (m * i + j) by ring,
      (cut_up lt).1, (cut_up lt).2, add_assoc]
  · obtain rfl := Nat.eq_of_mul_eq_mul_left pos size
    simp only [entryOf, cut_up hj, cut_up hi, Nat.mul_div_cancel_left _ pos]

/-! ## Entries lie apart -/
theorem digit_inj {m a b c d : ℕ} (h : b < m) (k : d < m) (e : m * a + b = m * c + d) : a = c ∧ b = d :=
  ⟨by rw [← (cut_up (a := a) h).1, e, (cut_up k).1], by rw [← (cut_up (a := a) h).2, e, (cut_up k).2]⟩
theorem take_mono (l : List (ℕ × ℕ)) {i j} (h : i < j) (k : j < l.length) : ((l.take i).map (·.1)).sum + l[i]!.1 ≤ ((l.take j).map (·.1)).sum := by
  simpa [List.take_take, h.le, h, h.trans k] using take_room (l.take j) (i := i) (by simp; omega)
/-- An entry's card, its row there, and its number in the part. -/
theorem Spot.where (h : x.fits cards run) {i} (hn : i < KL.volume (tops x.sizes)) : let k := x.kept; let t := k.tensors[x.number]!; let c := x.columns.prod; let n := i / x.limb.prod
    (n / c / t.rows < cards ∧ i % x.limb.prod < x.limb.prod) ∧ n / c % t.rows < t.rows ∧ n % c < t.pitch ∧ let e := t.first + t.pitch * (n / c % t.rows) + n % c; let q := k.parts[t.part]!
    e < q.1 * q.2 ∧ q.2 ≤ run ∧ t.part < k.parts.length ∧ ((k.parts.take t.part).map (·.1)).sum + e / q.2 < cards * k.rows := by
  rw [size h] at hn
  have l := Nat.mod_lt i (Nat.pos_of_mul_pos_left (hn.trans_le' (Nat.zero_le _)))
  replace hn := Nat.div_lt_of_lt_mul (mul_comm _ x.limb.prod ▸ hn); generalize i / x.limb.prod = n at *
  obtain ⟨-, -, ⟨-, pitch⟩, ⟨m, fit⟩, -⟩ := of_decide_eq_true h
  have a := Nat.div_lt_of_lt_mul (mul_comm _ x.columns.prod ▸ hn)
  have b := Nat.mod_lt (n / x.columns.prod) (Nat.pos_of_mul_pos_left (a.trans_le' (Nat.zero_le _)))
  have c := (Nat.mod_lt n (Nat.pos_of_mul_pos_left (hn.trans_le' (Nat.zero_le _)))).trans_le pitch
  exact ⟨⟨Nat.div_lt_of_lt_mul (mul_comm cards _ ▸ a), l⟩, b, c, Kept.room fit m b c⟩
theorem Spot.cell_in (h : x.fits cards run) {n} (hn : n < KL.volume (tops x.sizes)) :
    ∃ a b, x.cell cards run n = [a, x.kept.first + b] ∧ a < cards * x.limb.prod * run ∧ b < cards * x.kept.rows := by
  obtain ⟨a, -, -, b, c, -, d⟩ := «where» h hn
  refine ⟨_, _, by rw [cell, Kept.limb, cellOf, add_assoc x.kept.first], below (below a.1 a.2) ((Nat.mod_lt _ (Nat.pos_of_mul_pos_left (b.trans_le' (Nat.zero_le _)))).trans_le c), ?_⟩
  rw [mul_comm cards x.kept.rows] at d ⊢
  exact below (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (d.trans_le' (Nat.zero_le _)))) (Nat.div_lt_of_lt_mul d)
theorem cellOf_inj {first rows cards run p p' a a' e e'} {parts : List (ℕ × ℕ)}
    (h : e < parts[p]!.1 * parts[p]!.2 ∧ parts[p]!.2 ≤ run ∧ p < parts.length ∧ ((parts.take p).map (·.1)).sum + e / parts[p]!.2 < cards * rows)
    (h' : e' < parts[p']!.1 * parts[p']!.2 ∧ parts[p']!.2 ≤ run ∧ p' < parts.length ∧ ((parts.take p').map (·.1)).sum + e' / parts[p']!.2 < cards * rows)
    (same : cellOf first rows parts cards run p a e = cellOf first rows parts cards run p' a' e') : p = p' ∧ a = a' ∧ e = e' := by
  simp only [cellOf, List.cons.injEq, and_true, add_assoc, Nat.add_left_cancel_iff] at same
  have lt {e a b r : ℕ} (h : e < a * b) (k : b ≤ r) : e % b < r := (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (h.trans_le' (Nat.zero_le _)))).trans_le k
  have dv {e a b : ℕ} (h : e < a * b) : e / b < a := Nat.div_lt_of_lt_mul (mul_comm a b ▸ h)
  have u := digit_inj (lt h.1 h.2.1) (lt h'.1 h'.2.1) same.1; have v := digit_inj (dv h.2.2.2) (dv h'.2.2.2) same.2
  have r := Nat.ext_div_mod v.2 v.1; have s := dv h.1; have s' := dv h'.1
  obtain rfl : p = p' := by
    rcases lt_trichotomy p p' with c | c | c; rotate_left; exact c
    all_goals have := take_mono parts c (by first | exact h'.2.2.1 | exact h.2.2.1); generalize e / _ = i, e' / _ = j at r s s'; clear * - r s s' this; omega
  exact ⟨rfl, u.1, Nat.ext_div_mod (Nat.add_left_cancel r) u.2⟩
theorem cell_inj {spots : List Spot} {rows} (fit : ∀ x ∈ spots, x.fits cards run) (h : apart spots cards rows) {x y n m} (hx : x ∈ spots) (hy : y ∈ spots)
    (hn : n < KL.volume (tops x.sizes)) (hm : m < KL.volume (tops y.sizes)) (same : x.cell cards run n = y.cell cards run m) : x = y ∧ n = m := by
  obtain ⟨⟨-, l⟩, a, b, c⟩ := Spot.where (fit x hx) hn; obtain ⟨⟨-, l'⟩, a', b', c'⟩ := Spot.where (fit y hy) hm
  by_cases e : x = y
  · subst e; obtain ⟨-, u, v⟩ := cellOf_inj c c' same
    have := digit_inj b b' (Nat.add_left_cancel ((add_assoc ..).symm.trans (v.trans (add_assoc ..)))); replace u := digit_inj l l' u
    exact ⟨rfl, Nat.ext_div_mod (Nat.ext_div_mod (Nat.ext_div_mod u.1 this.1) this.2) u.2⟩
  obtain ⟨_, _, u, -, _⟩ := Spot.cell_in (fit x hx) hn; obtain ⟨_, _, v, -, _⟩ := Spot.cell_in (fit y hy) hm
  have rows := u.symm.trans (same.trans v); simp only [List.cons.injEq] at rows
  obtain ⟨-, k | k | ⟨k, g⟩⟩ := @List.Pairwise.forall _ _ _ ⟨fun x y k => by simp only [Prod.mk.injEq, ne_eq, eq_comm] at k ⊢; tauto⟩ (of_decide_eq_true h).2 _ hx _ hy e
  iterate 2 omega
  simp only [Prod.mk.injEq] at k; simp only [Spot.cell, Kept.limb, k] at c same
  have := cellOf_inj c c' same; have := below a b; have := below a' b'; omega
/-- **The committed matrix holds any tensors.** -/
theorem spots_onto {spots : List Spot} {rows a b} (fit : ∀ x ∈ spots, x.fits cards run) (h : apart spots cards rows) (room : (∀ x ∈ spots, cards * x.limb.prod * run ≤ a + 1) ∧ rows ≤ b + 1) (f : Spot → ℕ → F) :
    ∃ w, clip [a, b] w = w ∧ ∀ x ∈ spots, ∀ n < KL.volume (tops x.sizes), w (x.cell cards run n) = f x n := by
  classical
  refine ⟨fun c => if k : ∃ q : Spot × ℕ, q.1 ∈ spots ∧ q.2 < KL.volume (tops q.1.sizes) ∧ q.1.cell cards run q.2 = c then f k.choose.1 k.choose.2 else 0, funext fun c => ?_, fun x m n hn => ?_⟩
  · refine ite_eq_left_iff.2 fun no => Eq.symm (dif_neg ?_)
    rintro ⟨q, m, lt, rfl⟩; obtain ⟨_, _, u, _, _⟩ := Spot.cell_in (fit _ m) lt
    have := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true h).1 _ m); have := room.1 _ m
    exact no (u ▸ .cons (by omega) (.cons (by omega) .nil))
  · have k : ∃ q : Spot × ℕ, q.1 ∈ spots ∧ q.2 < KL.volume (tops q.1.sizes) ∧ q.1.cell cards run q.2 = x.cell cards run n := ⟨(x, n), m, hn, rfl⟩
    obtain ⟨u, v⟩ := cell_inj fit h k.choose_spec.1 m k.choose_spec.2.1 hn k.choose_spec.2.2
    simp only [dif_pos k]; rw [v, u]
end Readable
