-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTidy.lean: what the menu's common one-time rules show. -/
import KL.MenuBody
import KL.SuperGadget
namespace KL.Menu
open Finset Function Spec Nemotron
variable {fs : List Family} {W : World} {w : Tensors} {e : Env}

theorem run_of {f : ℕ → ℤ} : ∀ {n}, Bits f n → (∀ j, j + 1 < n → f (j + 1) = 1 → f j = 1) → ∃ k ≤ n, ∀ j < n, f j = if j < k then 1 else 0
  | 0, _, _ => ⟨0, le_rfl, nofun⟩
  | n + 1, b, s => by
    obtain ⟨k, le, h⟩ := run_of (n := n) (fun j m => b j (by omega)) fun j m => s j (by omega)
    obtain z | o := b n n.lt_succ_self
    · exact ⟨k, by omega, Nat.forall_lt_succ_right.2 ⟨h, z.trans (if_neg le.not_gt).symm⟩⟩
    refine ⟨n + 1, le_rfl, Nat.forall_lt_succ_right.2 ⟨fun j m => ?_, by simp [o]⟩⟩
    obtain _ | n := n; · cases m
    have := (h n n.lt_succ_self).symm.trans (s n (by omega) o)
    rw [h j m]; split_ifs at * <;> omega
theorem card_run {P : ℕ → Prop} [DecidablePred P] {n k} (le : k ≤ n) (h : ∀ j < n, P j ↔ j < k) : #{j ∈ range n | P j} = k :=
  (congrArg _ (Finset.ext fun j => by simp only [mem_filter, mem_range]; exact ⟨fun a => (h j a.1).1 a.2, fun a => ⟨by omega, (h j (by omega)).2 a⟩⟩)).trans (card_range k)
theorem sum_bits {α} {g : α → ℤ} : ∀ {l : List α}, (∀ a ∈ l, g a = 0 ∨ g a = 1) → (0 ≤ (l.map g).sum ∧ (l.map g).sum ≤ l.length) ∧ ((l.map g).sum = 0 → ∀ a ∈ l, g a = 0) ∧
    ((l.map g).sum = 1 → ∃ a ∈ l, g a = 1 ∧ (∀ b ∈ l, b = a ∨ g b = 0) ∧ ∀ f : α → ℤ, (l.map fun b => g b * f b).sum = f a)
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨h, t⟩ := List.forall_mem_cons.1 h
    obtain ⟨r, z, o⟩ := sum_bits t
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.forall_mem_cons]
    refine ⟨by clear o; omega, fun s => ⟨by clear o; omega, z (by clear o; omega)⟩, fun s => h.elim (fun h => ?_) fun h => ⟨a, .head _, h, ⟨.inl rfl, fun b m => .inr (z (by simpa [h] using s) b m)⟩, fun f => ?_⟩⟩
    · obtain ⟨b, m, x, y, f⟩ := o (by simpa [h] using s); exact ⟨b, .tail _ m, x, ⟨.inr h, y⟩, by simp [h, f]⟩
    · rw [List.sum_eq_zero (List.forall_mem_map.2 fun b m => by rw [z (by simpa [h] using s) b m, zero_mul])]; simp [h]
theorem bit_of {x : ℤ} (small : 2 * |x| < prime) (h : prime ∣ x - x * x) : x = 0 ∨ x = 1 :=
  (Super.prime_prime.dvd_or_dvd (show prime ∣ (x - 0) * (x - 1) from h.neg_right.trans (dvd_of_eq (by ring)))).imp (eq_of_small · small (by simp)) (eq_of_small · small (by simp))
theorem Mask.runs {m : Mask} (ok : m.ok) (small : ∀ n l, 2 * |W n l| < prime) (h : ∀ a ∈ bitRule m.on :: m.rules, ∀ e, Ok e → prime ∣ a.val W e) :
    m.Runs W.weights ∧ (∀ e, m.entries.val W e = m.live W.weights) ∧ (W ⟨.weight, m.layer, m.key⟩ [0] = 1 → 0 < m.live W.weights) ∧ Bits (W ⟨.weight, m.layer, m.key⟩ [·]) (m.coarse.top + 1) := by
  obtain ⟨g, n, hn⟩ := of_decide_eq_true ok
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (m.axis.top.succ_pos.trans_eq hn)
  have top : m.coarse.top + 1 = n := by rw [coarse, hn, Nat.mul_div_cancel_left _ g]; exact Nat.sub_add_cancel n0
  simp only [rules, List.forall_mem_cons] at h
  have b (j) (hj : j ≤ m.axis.top) : W m.name [j] = 0 ∨ W m.name [j] = 1 := bit_of (small ..) (by simpa [bitRule, Mask.on] using h.1 _ (ok_zero.update hj))
  have rep (j) (hj : j ≤ m.axis.top) : W ⟨.weight, m.layer, m.key⟩ [j / m.grain] = W m.name [j] := by
    have := (h.2.1 _ ((ok_zero.update (v := m.coarse) (i := j / m.grain) (by have := Nat.div_lt_of_lt_mul ((Nat.lt_succ_of_le hj).trans_eq hn); omega)).update (v := m.fine) (Nat.le_sub_one_of_lt (Nat.mod_lt j g)))).neg_right
    refine eq_of_small (by simpa [raw, coarse, fine, Nat.sub_add_cancel g, Nat.div_add_mod] using this) (small ..) (by have := b j hj; rw [abs_le]; omega)
  have bits : Bits (W ⟨.weight, m.layer, m.key⟩ [·]) n := fun j hj => by
    have le : m.grain * j ≤ m.axis.top := by have := Nat.mul_lt_mul_of_pos_left hj g; omega
    simpa only [← rep _ le, Nat.mul_div_cancel_left _ g] using b _ le
  obtain ⟨k, le, run⟩ := run_of bits fun j hj one => by
    have := h.2.2.1 _ (ok_zero.update (v := m.before) (i := j) (by simp only [before]; omega))
    simp only [Ex.val_mul, Ex.val_sum, top] at this
    exact eq_of_small (by simpa [raw, coarse, before, add_comm 1, hj, one] using this) (small ..) (by simp)
  have is (j) (hj : j ≤ m.axis.top) : W m.name [j] = if j < m.grain * k then 1 else 0 := by
    rw [← rep j hj, run _ (Nat.div_lt_of_lt_mul ((Nat.lt_succ_of_le hj).trans_eq hn))]; simp only [Nat.div_lt_iff_lt_mul g, mul_comm]
  have live : m.live W.weights = m.grain * k := card_run (hn ▸ Nat.mul_le_mul_left _ le) fun j hj => by rw [show W.weights _ m.name.key _ = _ from is j (Nat.le_of_lt_succ hj)]; simp
  refine ⟨⟨⟨k, live⟩, live ▸ is⟩, fun e => ?_, fun one => live ▸ Nat.mul_pos g (by have := run 0 n0; split_ifs at this <;> omega), top ▸ bits⟩
  simp only [entries, raw, Ex.val_mul, Ex.val_num, Ex.val_sum, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, update_self, top, live]
  rw [sum_congr rfl fun j hj => run j (mem_range.1 hj), sum_boole, card_run le fun _ _ => .rfl, Nat.cast_mul]

theorem val_byFamily (f) : (byFamily fs f).val W e = own fs W.weights fun F => (f F).val W e := by simp only [byFamily, Ex.val_total, List.map_map]; rfl
variable [Depth]
/-- The model is of the family F. -/
structure Chosen (fs : List Family) (w : Tensors) (F : Family) : Prop where
  mem : F ∈ fs
  tidy : ∀ G ∈ fs, G.Tidy w
  deep : F.Deep w (depth w)
  own : ∀ f, own fs w f = f F
  others : ∀ G ∈ fs, G = F ∨ G.on 0 w "family" = 0
  skip : ∀ i < layers, w (i + 1) skips [0] = if i < depth w then 0 else 1
  bytes : ∀ j ≤ 2, w 0 bytes.name.key [j] = if j < F.head.length then 1 else 0
  lines : ∀ v ≤ line.top, ∑ c ∈ range (inputs.top + 1), w 0 "head/lines" [v, c] ^ 2 ≤ w 0 "model/head_cap" [0] * (1 - w 0 "head/unused" [v]) ∧ 0 ≤ w 0 "head/unused" [v]
  logit : w 0 "model/gain" [0] ^ 2 * w 0 "model/head_cap" [0] * F.squares.val (ofWeights w) (fun _ => 0) ≤ 4096 * logit ^ 2
theorem chosen (ok : ok fs) (h : (common fs).Passes [] w) : ∃ F, Chosen fs w F := by
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  simp only [Menu.ok, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨mok, tame, few, each⟩ := ok
  have z (a m e he) := (h.of_all (.head _) e he).zero a m; have r (a m e he) := (h.of_all (.head _) e he).within a m
  simp only [both, List.forall_mem_append, List.forall_mem_cons (a := _ - _), List.forall_mem_map, List.forall_mem_flatMap, List.mem_range] at z
  obtain ⟨⟨⟨⟨z1, z2, z3, -⟩, ⟨z4, z5⟩, -⟩, z6⟩, z7⟩ := z
  have run (m) (k : m ∈ masks fs) := Mask.runs (mok m k) small (List.forall_mem_cons.2 ⟨z4 m k, z6 m k⟩)
  have bit (i) (hi : i < layers + 1) (k) (m : k ∈ switches fs i) : W.weights i k [0] = 0 ∨ W.weights i k [0] = 1 := bit_of (small ..) (by simpa [bitRule, World.weights] using z5 i hi k m _ ok_zero)
  have fam (F) (m : F ∈ fs) : F.on 0 W.weights "family" = 0 ∨ F.on 0 W.weights "family" = 1 := bit 0 (by omega) _ (List.mem_map_of_mem m)
  have kind (i) (hi : i < layers) (F) (m : F ∈ fs) (k) (a : k ∈ F.whole :: F.parts.flatMap (·.2)) : F.on (i + 1) W.weights k = 0 ∨ F.on (i + 1) W.weights k = 1 := bit (i + 1) (by omega) _ (.tail _ (List.mem_flatMap.2 ⟨F, m, List.mem_map_of_mem a⟩))
  have skip (i) (hi : i < layers) := bit (i + 1) (by omega) skips (.head _)
  have z7 (i hi a m) := z7 i hi a m _ ok_zero
  simp only [layerOnce, List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, and_imp, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_total,
    List.map_map, comp_def, show ∀ (F : Family) i k e, (F.switch i k).val W e = F.on i W.weights k from fun _ _ _ _ => rfl, show ∀ i k e, (word i k).val W e = W.weights i k [0] from fun _ _ _ => rfl, Ex.val_one] at z7
  have num (q) (m : q ∈ numbers) : 0 ≤ W.weights 0 ("model/" ++ q.1) [0] ∧ W.weights 0 ("model/" ++ q.1) [0] < 2 ^ q.2 := (r _ (.tail _ (.tail _ (List.mem_map_of_mem m))) _ ok_zero).imp_right Int.lt_of_le_sub_one
  have unused (v) (hv : v ≤ line.top) := r _ (.tail _ (.head _)) _ (ok_zero.update hv)
  have K : (known fs).Holds W := fun ⟨_, _, key⟩ q s l hl => by
    simp only [known] at s; split_ifs at s with a b g c d f <;> obtain ⟨rfl, rfl⟩ : _ = Kind.weight ∧ _ = 0 := by simpa using a
    · cases s; obtain _ | ⟨hl, ⟨⟩⟩ := hl; subst b; have := (run wide (.head _)).2.2.2.le (Nat.lt_succ_of_le hl); rw [abs_le]; exact ⟨by have := this.1; exact le_trans (by simp) this, this.2⟩
    · cases s; obtain _ | ⟨hl, ⟨⟩⟩ := hl; subst g; rw [show W ⟨_, 0, _⟩ _ = _ from (run wide (.head _)).1.2 _ hl]; split_ifs <;> simp
    · cases s; subst c; obtain ⟨e, he, rfl⟩ := exists_env (by simp [line, inputs]) hl; have := r _ (.head _) e he; simp [abs_le] at this ⊢; omega
    · cases s; subst d; obtain _ | ⟨hl, ⟨⟩⟩ := hl; have := unused _ hl; simp [abs_le] at this ⊢; omega
    · cases s; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hl; rcases bit 0 (by omega) _ f with u | u <;> simp [show W _ _ = _ from u]
    · obtain ⟨n, u, rfl⟩ := Option.map_eq_some_iff.1 s; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hl
      obtain rfl : "model/" ++ n.1 = key := by simpa using List.find?_some u
      have := num n (List.mem_of_find?_eq_some u); push_cast; exact abs_le.2 ⟨le_trans (by simp) this.1, this.2.le⟩
  have room (q m e he) := Room.nonneg K (tame q m) (h.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem m)))) (e := e) he
  simp only [rooms, Ints.atMost, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, (run wide (.head _)).2.1, val_byFamily, sub_nonneg] at room
  have within (i) (hi : i < layers) (F) (m : F ∈ fs) : F.on (i + 1) W.weights F.whole = 0 ∨ F.on (i + 1) W.weights F.whole = 1 ∧ F.on 0 W.weights "family" = 1 := by
    have := ((z7 i hi).2.2 F m).1
    rcases kind i hi F m _ (.head _) with a | a <;> rcases fam F m with b | b <;> simp [a, b, prime_val] at this ⊢
  obtain ⟨F, mem, up, others, own⟩ := (sum_bits fam).2.2 (by
    have := z1 _ ok_zero; have s := (sum_bits fam).1
    simp only [Ex.val_sub, val_byFamily, Menu.own, Ex.val_one, mul_one] at this; have := zero_of_le this; omega)
  obtain ⟨k, le, sk⟩ := run_of (f := fun i => 1 - W.weights (i + 1) skips [0]) (n := layers) (fun i hi => by have := skip i hi; dsimp only; omega) fun i hi one => by
    have := (z7 i (by omega)).2.1 _ hi rfl
    rcases skip i (by omega) with a | a <;> simp only [World.weights] at a one <;> simp [word, World.weights, prime_val, a, one] at this ⊢
  obtain rfl : depth W.weights = k := card_run le fun i hi => by have := sk i hi; split_ifs at this <;> omega
  refine ⟨F, mem, fun G m => ⟨⟨(run _ (.head _)).1, (run _ (.head _)).2.2.1 (eq_of_small (by simpa [Mask.raw] using (z3 _ ok_zero).neg_right) (small ..) (by simp))⟩,
      fun i hi q a => (run q (.tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨G, m, a⟩⟩)))).1, ?_, fun i hi q a => ?_, fun i hi q a one => ?_, num, ?_⟩,
    ⟨le, ?_⟩, own, others, fun i hi => by have := sk i hi; split_ifs at * <;> omega, fun j hj => ?_, fun v hv => ⟨?_, by simpa [World.weights] using (unused v hv).1⟩, ?_⟩
  · rintro (_ | i) hi; exacts [(fam G m).imp_right fun a => ⟨a, a⟩, within i hi G m]
  · have b (k) (c : k ∈ q.2) := kind i hi G m k (.tail _ (List.mem_flatMap.2 ⟨q, a, c⟩))
    exact ⟨eq_of_small (((z7 i hi).2.2 G m).2.1 q a) (small ..) (by have := (sum_bits b).1; have := (each G m).2.1 q a; rw [abs_le]; constructor <;> omega), b⟩
  · have := (((z7 i hi).2.2 G m).2.2 q a).neg_right
    exact (run _ ((each G m).2.2.1 i hi q a)).2.2.1 (eq_of_small (by simpa [one, Mask.raw] using this) (small ..) (by simp))
  · exact ⟨(room.1 _ ok_zero).trans_eq (sq _).symm, (room.2.1 _ ok_zero).trans_eq (by rw [sq, mul_assoc]; rfl)⟩
  · rintro (_ | i) hi; · exact up
    have := (z7 i hi).1
    rw [List.map_congr_left (g := fun G => G.on 0 W.weights "family" * G.on (i + 1) W.weights G.whole) fun G m => by rcases within i hi G m with a | a <;> simp [a], own] at this
    have := zero_of_le this; have := sk i hi; have := within i hi F mem
    show F.on (i + 1) _ F.whole = _; split_ifs at * <;> omega
  · have := z2 _ (ok_zero.update (v := byte) hj)
    rw [Ex.val_sub, val_byFamily, Menu.own, own] at this
    exact eq_of_small (by simpa [Mask.on, bytes, Mask.name, World.weights] using this) (small ..) (by split <;> simp)
  · simpa [lines, sq, word, World.weights] using room.2.2.1 _ (ok_zero.update hv)
  · have := room.2.2.2.1 _ ok_zero
    rwa [Menu.own, own, ← sq, ← Ex.reads_eq (W' := ofWeights W.weights) (D := []) (keys := []) ⟨small, nofun⟩ ⟨fun _ _ => small .., nofun⟩ rfl nofun _ (each F mem).1.2.2 ok_zero] at this
end KL.Menu
