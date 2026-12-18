-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcBackKit.lean: places that hold what the text admits meet their lines. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.CcViewKit
import KL.NarrowMember
import KL.MenuNeat
namespace KL.Menu.Views
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
open Finset Spec Narrow Eval Levers
open Dsl (Value)
section
variable {σ : String → Value}
theorem place_lt : ∀ {shape l}, List.Forall₂ (· < ·) l shape → Spot.place shape l < shape.prod
  | [], _, .nil => Nat.one_pos
  | _ :: d, _, .cons a h => by have := place_lt h; have := Nat.mul_le_mul_right d.prod a; rw [Nat.succ_mul] at this; rw [Spot.place, List.prod_cons]; omega
theorem digit_inj {n a b c d : ℕ} (h : n * a + b = n * c + d) (x : b < n) (y : d < n) : a = c ∧ b = d := by
  have := congrArg (· % n) h; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] at this
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt x) (by omega), this⟩
theorem place_inj : ∀ {shape l l'}, List.Forall₂ (· < ·) l shape → List.Forall₂ (· < ·) l' shape → Spot.place shape l = Spot.place shape l' → l = l'
  | [], _, _, .nil, .nil, _ => rfl
  | _ :: _, _, _, .cons _ h, .cons _ k, e => by
    rw [Spot.place, Spot.place, mul_comm, mul_comm _ (List.prod _)] at e; have := digit_inj e (place_lt h) (place_lt k); rw [this.1, place_inj h k this.2]
theorem array_eq : ∀ {shape shape' f g}, shape'.length = shape.length → Admits σ (.array shape' g) (.array shape f) → ∀ T, List.Forall₂ (· < ·) T shape → f T = g T
  | [], [], _, _, _, h, _, .nil => int_of_isAll h
  | n :: _, _ :: _, f, g, e, h, _, .cons (a := i) a b => by
    simp only [Value.array, Admits, Value.list.injEq, exists_eq_left'] at h; have h := items_admit h; have l := h.length_eq; simp only [List.length_map, List.length_range] at l
    exact array_eq (f := (f <| i :: ·)) (g := (g <| i :: ·)) (Nat.succ_inj.1 e) (by simpa using h.get (i := i) (by simpa [l]) (by simpa)) _ b
theorem part_of {x y} : ∀ {l : List Value}, y ∈ l → x ∈ y.parts → x ∈ Value.partsOfItems l
  | _, .head _, h => List.mem_append_left _ h | _, .tail _ m, h => List.mem_append_right _ (part_of m h)
theorem array_all {n} : ∀ {shape f}, IsConstant n (.array shape f) → ∀ T, List.Forall₂ (· < ·) T shape → f T = n
  | [], _, h, _, .nil => int_of_isAll h
  | _ :: _, _, h, _, .cons a b => array_all (fun x m => h x (.tail _ (part_of (List.mem_map_of_mem (List.mem_range.2 a)) m))) _ b
theorem field_number {o name ts key} {k : ℕ} (h : Admits σ o (.node name ts)) (e : ts.lookup key = some (.int k)) : (o.field key).number = 0 ∨ (o.field key).number = k := by
  cases o <;> try exact .inl rfl
  rw [Admits] at h; obtain ⟨_, ⟨⟩, h⟩ := h; replace h := fields_admit h; unfold Value.field; dsimp only
  induction h with
  | nil => cases e
  | @cons a b _ _ p _ ih =>
    obtain ⟨_, a⟩ := a; obtain ⟨_, _⟩ := b; obtain ⟨⟨⟩, p⟩ := p; rw [List.lookup_cons] at e ⊢; split at e; swap; · exact ih e
    cases e; cases a <;> try exact .inl rfl
    cases ‹Dsl.Atom› <;> try exact .inl rfl
    rw [Admits] at p; exact .inr (by rw [← int_of_isAll p]; rfl)
end
variable [Depth]
def Exact (w : Tensors) (S : Spot) (v : List ℤ) : Prop := (¬Spot.bare v → ∀ q ∈ S.counted.zip v, q.1 ∈ S.masks ∧ (grains q.1).val w = q.2) ∧
  ∀ q ∈ S.keys.zipIdx, ∀ e, Ok e → (∃ m ∈ S.masks, w m.layer m.name.key [e m.axis] = 0) ∨ w S.layer q.1 (vals e S.ixs) = S.due v q.2 (S.vars.map e)
variable {D : Llama.Dial} {w u : Tensors} {X : Scope} {σ : String → Value} {up t o s : Value} {S : Spot} {p : Place} {x : Option Split} {path : String} {v : List ℤ}
local notation "Sh" => Shows (tools D) w X σ
omit [Depth] in
theorem times_zero {W l a e} (h : (∃ c ∈ l, Ex.val W c e = 0) ∨ Ex.val W a e = 0) : (Narrow.times l a).val W e = 0 := by
  induction l with
  | nil => exact h.resolve_left nofun
  | cons c l ih => exact mul_eq_zero.2 (by rcases h with ⟨_, _ | ⟨_, m⟩, z⟩ | z; exacts [.inl z, .inr (ih (.inl ⟨_, m, z⟩)), .inr (ih (.inr z))])
omit [Depth] in
theorem hold_zeros {W} {l : List Ex} (h : ∀ a ∈ l, ∀ e, Ok e → a.val W e = 0) : Rules.Hold { zero := l } W := fun e o => ⟨fun a m => h a m e o ▸ dvd_zero _, nofun, nofun⟩
theorem gated : ∀ L ∈ (tools D).all, L.Gated := by
  refine List.forall_mem_cons.2 ⟨fun _ _ _ _ _ z => hold_zero fun e => mul_eq_zero_of_left (z e) _, List.forall_mem_singleton.2 fun k p s g W z => ?_⟩
  unfold pin; dsimp only; cases spotAt _ p; · exact hold_zeros nofun
  refine hold_zeros (List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun _ _ e _ => times_zero (.inr (mul_eq_zero_of_left (z e) _))⟩)
  split; exacts [nofun, List.forall_mem_map.2 fun _ _ e _ => mul_eq_zero_of_left (z e) _]
theorem obeyed (a : spotAt (kit D) p = some S) (h : homely S v → Exact w S v) (c : Cousins u w) : Obeyed (tools D) u "pin" p v := by
  rintro f _ ⟨⟩ k g W b rfl; simp only [tools, toolsOf, a, Option.all_some] at f; simp only [pin, a, Option.elim] at b ⊢
  obtain ⟨n, h⟩ := h f; have f := (of_decide_eq_true f).1; rw [List.forall_mem_append, List.forall_mem_flatMap] at f
  refine hold_zeros (List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun q m e he => times_zero ((h q m e he).imp (fun ⟨y, m, z⟩ => ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), ?_⟩) fun z => mul_eq_zero_of_right _ ?_)⟩)
  · split; · nofun
    refine List.forall_mem_map.2 fun q m e _ => mul_eq_zero_of_right _ ?_; obtain ⟨y, z⟩ := n ‹_› q m
    rw [Ex.val_sub, Word.val_at (by simp [Word.ok, grains, Ex.free, Ex.names, Mask.raw]), Word.cousin (by simpa [Word.hosted, grains, Ex.names, Mask.raw] using f.2 _ y _ (.head _)) c, z]; exact sub_self _
  swap; · rw [← c _ _ (f.2 _ m _ (.tail _ (.head _)))] at z; simpa [Mask.on] using! z
  rw [← c _ _ (f.1 _ (List.fst_mem_of_mem_zipIdx m))] at z; rw [Ex.val_sub, sub_eq_zero]; refine z.trans ?_; unfold Spot.due; split; · rfl
  rw [Ex.val_leaf, Nemotron.vals_each]
  exact (b.data (_, _, _) (by rw [Spot.data, if_neg ‹_›]; exact List.mem_map_of_mem (List.mem_range.2 (List.mem_zipIdx' m).1)) (S.vars.map e) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v _ => he v)))).symm
theorem exact_of (ok : formed S) (L : ∀ m ∈ S.masks, Kept w m) (n : ¬Spot.bare v → ∀ q ∈ S.counted.zip v, q.1 ∈ S.masks ∧ (grains q.1).val w = q.2)
    (h : ∀ l, List.Forall₂ (· < ·) l (S.axes.flatten.map (real w)) → ∀ q ∈ S.keys.zipIdx, w S.layer q.1 (index S l) = S.due v q.2 l) : Exact w S v := by
  refine ⟨n, fun q m e he => or_iff_not_imp_left.2 fun no => vals_ixs ▸ h _ ?_ q m⟩
  rw [Spot.vars, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; rintro ⟨a, _ | k⟩ y; · exact Nat.lt_succ_of_le (he a)
  obtain rfl : k.axis = a := ((of_decide_eq_true ok).2 _ y k rfl).1; have m : k ∈ S.masks := List.mem_filterMap.2 ⟨_, y, rfl⟩
  by_contra z; exact no ⟨k, m, ((L k m).runs.2 _ (he _)).trans (if_neg z)⟩
/-- It doesn't part from the text, and its numbers are the tensors'. -/
def Good (w : Tensors) (S : Spot) : Tried (List ℤ) → Prop | .error e => e.1 | .ok v => homely S v → Exact w S v
theorem bare_good (L : ∀ m ∈ S.masks, Kept w m) (no : ∀ a, s ≠ .word a) (list : x = none ∨ ∃ n, s = .int n) (r : x.isNone → S.under ≠ [] → ∀ n, s = .int n → formed S ∧ (S.least ≤ n ∧ n ≤ S.most) ∧ |n| ≤ 2 ^ 126) (h : ∀ n, s = .int n → ∀ l, List.Forall₂ (· < ·) l (S.axes.flatten.map (real w)) →
    ∀ q ∈ S.keys.zipIdx, w S.layer q.1 (index S l) = if S.limbs then if q.2 = 0 then n % 2 ^ 48 else n / 2 ^ 48 else n) : Good w S (valueOf S x o s path) := by
  unfold valueOf; dsimp only; split; rotate_left; simp at list; exact absurd rfl (no _); rfl
  split; swap; · exact decide_eq_true fun z => absurd (r z.1 z.2 _ rfl) ‹_›
  exact fun _ => exact_of (And.left ‹_›) L (absurd bare_is.1) fun l a q m => by rw [h _ rfl l a q m, Spot.due, if_pos bare_is.1]; simp only [Spot.single, bare_is.2, List.headD_cons]
omit [Depth] in
/-- Each entry of the tensors is an entry of the text's array. -/
theorem Covers.onto {f} (C : Covers w S f) (deal : S.dealt → ∃ n, S.axes.flatten.map (real w) = [8 * n]) {l} (hl : List.Forall₂ (· < ·) l (S.axes.flatten.map (real w))) {q} (m : q ∈ S.keys.zipIdx) :
    ∃ T, List.Forall₂ (· < ·) T (shapeOf S (real w)) ∧ S.keys.length * S.order (S.axes.flatten.map (real w)) l + q.2 = Spot.place (shapeOf S (real w)) T ∧ f T = w S.layer q.1 (index S l) := by
  have size : (shapeOf S (real w)).prod = S.keys.length * (S.axes.flatten.map (real w)).prod := by
    rw [shapeOf, List.prod_append, List.map_flatten, List.prod_flatten, List.map_map, mul_comm]; refine congrArg₂ _ ?_ rfl; split <;> simp [*]
  unfold Covers at C; generalize shapeOf .. = shape at *; generalize List.map (real w) _ = dims at *
  have order {l} (hl : List.Forall₂ (· < ·) l dims) : S.order dims l < dims.prod ∧ ∀ l', List.Forall₂ (· < ·) l' dims → S.order dims l' = S.order dims l → l' = l := by
    unfold Spot.order; split; swap; · exact ⟨place_lt hl, fun _ h => place_inj h hl⟩
    obtain ⟨n, rfl⟩ := deal ‹_›; obtain _ | @⟨a, _, _, _, y, ⟨⟩⟩ := hl; simp only [List.prod_singleton, List.headD_cons, Nat.mul_div_cancel_left n (show 0 < 8 by omega)]; simp only [mul_comm _ n]
    refine ⟨by have := Nat.mul_le_mul_left n (show a % 8 ≤ 7 by omega); omega, ?_⟩
    rintro _ (_ | @⟨b, _, _, _, z, ⟨⟩⟩) e; have := digit_inj e (show b / 8 < n by omega) (by omega); rw [List.headD_cons] at this; congr 1; omega
  have lt := (List.mem_zipIdx' m).1
  obtain ⟨a, b⟩ := digits_ok (r := []) (l := []) (d := shape) (n := S.keys.length * S.order dims l + q.2) (by have := Nat.mul_le_mul_left S.keys.length (order hl).1; rw [Nat.mul_succ] at this; omega)
  simp only [List.append_nil, List.prod_nil, mul_one, Spot.place, add_zero] at b
  obtain ⟨l', c, q', m', e, z⟩ := C _ a; obtain ⟨i, j⟩ := digit_inj (e.trans b) (List.mem_zipIdx' m').1 lt
  obtain rfl := (order hl).2 _ c i; exact ⟨_, a, b.symm, by rw [z, (List.mem_zipIdx' m).2, (List.mem_zipIdx' m').2]; simp only [j]⟩
/-- A mask's live grains. -/
abbrev ones (w : Tensors) (m : Mask) : ℕ := m.live w / m.grain
theorem Kept.ones {m} (k : Kept w m) (g : 0 < m.grain) : (grains m).val w = ones w m ∧ m.grain * ones w m = m.live w :=
  have e := Nat.mul_div_cancel' k.counts.2; ⟨Int.eq_of_mul_eq_mul_left (by omega) (k.counts.1.trans (by exact_mod_cast e.symm)), e⟩
/-- The text tells how two masks share an axis. -/
def First (w : Tensors) (σ : String → Value) (up : Value) (S : Spot) (x : Split) : Prop := ∀ a b, S.counted = [a, b] → ∀ o, Admits σ o up → let n := ones w a * ones w b; let k := x.first o n
  0 < k → (S.joined ∧ Depth.budgets ≠ [] → ¬dear (k * (n / k))) → k = ones w a
theorem First.few {x} (h : S.counted.length ≤ 1) : First w σ up S x := fun _ _ e => by simp [e] at h
macro "one_mask" : tactic => `(tactic| exact First.few (of_decide_eq_true (by with_unfolding_all rfl)))
theorem value_good {f x} (L : ∀ m ∈ S.masks, Kept w m) (C : Covers w S f) (deal : S.dealt → ∃ n, S.axes.flatten.map (real w) = [8 * n]) (whole : S.limbs = false) (first : First w σ up S x) (b : Admits σ o up) (no : ∀ a, s ≠ .word a)
    (a : ∀ shape g, s = .array shape g → shape = [] ∨ shape.length = (shapeOf S (real w)).length → (∀ n ∈ s.flat, S.least ≤ n) → Admits σ s (.array (shapeOf S (real w)) f)) : Good w S (valueOf S x o s path) := by
  by_cases one : ∃ n, s = .int n
  · obtain ⟨n, rfl⟩ := one; by_cases r : S.least ≤ n; swap; · unfold valueOf; dsimp only; rw [if_neg fun z => r z.2.1.1]; rfl
    refine bare_good L no (.inr ⟨_, rfl⟩) nofun ?_; rintro _ ⟨⟩ l hl q m; obtain ⟨T, y, -, z⟩ := C.onto deal hl m
    rw [← z, whole]; exact array_all (a [] (fun _ => n) rfl (.inl rfl) (List.forall_mem_singleton.2 r)) T y
  unfold valueOf; dsimp only; split; exact absurd ⟨_, rfl⟩ one; rotate_left; exact absurd rfl (no _); rfl
  split; swap; · rfl
  rename_i items _ e k; cases e; obtain ⟨⟨ok, len, pos⟩, fit, among, same⟩ := k; intro home; obtain ⟨-, ⟨head, two⟩, cheap⟩ := of_decide_eq_true home
  replace a := a _ _ same (.inr (by simp [shapeOf])) fun n m => (among n m).1
  have form := (of_decide_eq_true ok).2
  have cnt : S.counted = [] ∨ List.Forall₂ (fun m n => m ∈ S.masks ∧ (grains m).val w = n) S.counted (countsOf S x o (.list items)) := by
    cases ax : S.axes with | nil => exact .inl (by rw [head, ax]; rfl) | cons A rest => ?_
    have sub {y} (m : y ∈ A) : y ∈ S.axes.flatten := by rw [ax]; exact List.mem_append_left _ m
    have k {y m} (z : (y, some m) ∈ A) : m ∈ S.masks ∧ (grains m).val w = ones w m ∧ m.grain * ones w m = m.live w := have i : m ∈ S.masks := List.mem_filterMap.2 ⟨_, sub z, rfl⟩; ⟨i, (L m i).ones (form _ (sub z) m rfl).2.1⟩
    have g {y m} (z : (y, some m) ∈ A) : 0 < m.grain := (form _ (sub z) m rfl).2.1
    have n : items.length / (A.map fun a => a.2.elim (a.1.top + 1) (·.grain)).prod = ((A.filterMap (·.2)).map (ones w)).prod := by
      simp only [shapeOf, ax, List.map_cons, List.cons_append, Value.array, Admits, Value.list.injEq, exists_eq_left'] at a
      rw [(items_admit a).length_eq, List.length_map, List.length_range]; refine Nat.div_eq_of_eq_mul_right (List.prod_pos (List.forall_mem_map.2 fun | (_, none), _ => Nat.succ_pos _ | (_, some _), m => g m)) ?_
      replace k y m z := (@k y m z).2.2; clear * - k; induction A with | nil => rfl | cons y A ih => ?_
      have ih := ih fun y m z => k y m (.tail _ z); obtain ⟨y, _ | m⟩ := y <;> simp only [List.map_cons, List.prod_cons, List.filterMap_cons, ih, real, Option.elim]; · ring
      rw [← k _ _ (.head _)]; ring
    rw [ax, List.headD_cons] at head
    have k {m} (z : m ∈ S.counted) : m ∈ S.masks ∧ (grains m).val w = ones w m := by obtain ⟨⟨y, _⟩, i, ⟨⟩⟩ := List.mem_filterMap.1 (head ▸ z); exact ⟨(k i).1, (k i).2.1⟩
    unfold First at first; unfold countsOf at pos cheap ⊢; simp only [ax, List.headD_cons, Value.items, n, ← head] at pos cheap ⊢
    generalize S.counted = ms at *; obtain _ | ⟨y, _ | ⟨z, _ | _⟩⟩ := ms; exact .inl rfl; exact .inr (.cons (by simpa using k (.head _)) .nil); swap; simp at two
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one] at pos cheap ⊢; have p := Int.natCast_pos.1 (pos _ (.head _))
    have e := first _ _ rfl o b p fun c => by simpa only [List.cons_append, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, ← Nat.cast_mul, Int.toNat_natCast] using cheap c
    rw [e] at p ⊢; rw [Nat.mul_div_cancel_left _ p]; exact .inr (.cons (k (.head _)) (.cons (k (.tail _ (.head _))) .nil))
  generalize Value.list _ = s at *; generalize countsOf .. = c at *
  replace cnt : ∀ q ∈ S.counted.zip (c ++ s.flat), q.1 ∈ S.masks ∧ (grains q.1).val w = q.2 := by
    obtain e | e := cnt; · rw [e]; nofun
    rw [← S.counted.append_nil, List.zip_append e.length_eq, List.zip_nil_left, List.append_nil]; exact fun _ => List.forall₂_zip e
  have no : ¬Spot.bare (c ++ s.flat) := by cases c; exacts [by simp at len; omega, by have := pos _ (.head _); simp [Spot.bare]; omega]
  have live a (m : a ∈ S.axes.flatten) : S.live (c ++ s.flat) a = real w a := by
    obtain ⟨a, _ | k⟩ := a; · rfl
    obtain ⟨q, u, y, z⟩ := (fit _ m).2 k rfl; rw [← (cnt q u).2, y, (L k (List.mem_filterMap.2 ⟨_, m, rfl⟩)).counts.1] at z; exact_mod_cast z
  have shape : shapeOf S (S.live (c ++ s.flat)) = shapeOf S (real w) := congrArg (· ++ _) (List.map_congr_left fun l u => congrArg _ (List.map_congr_left fun a y => live a (List.mem_flatten.2 ⟨l, u, y⟩)))
  rw [shape] at same; refine exact_of ok L (fun _ => cnt) fun l hl q m => ?_; obtain ⟨T, i, y, z⟩ := C.onto deal hl m
  rw [← z, Spot.due, if_neg no, List.map_congr_left live, Spot.table, if_pos hl, y, Spot.numbers, List.drop_left' len]; exact array_eq rfl (same ▸ a :) T i
/-- These masks aren't empty. -/
def Leads (w : Tensors) (lead : List Mask) : Prop := ∀ m ∈ lead, Spec.hosted m.key ∧ w m.layer m.key [0] = 1
theorem pinned_shows {lead laid} (a : spotAt (kit D) p = some S) (l : Leads w lead) (k : ∀ o s path, Admits σ o up → Admits σ s t → Good w S (valueOf S x o (laid s) path)) : Sh up (pinned (kit D) p x lead laid) t := .free fun o s g path b c => by
  have := k o s path b c; by_cases e : s = .secret; · simp [e]
  simp only [if_neg e, Thunk.get, a, Option.elim]; revert this; cases valueOf ..; · exact id
  refine fun h u e _ => List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun m y => .last ?_, List.forall_mem_singleton.2 (.inr (obeyed a h e))⟩
  rw [not_val, show Word.val _ u = u m.layer m.key [0] from rfl, e _ _ (l m y).1, (l m y).2, sub_self]
omit [Depth] in
theorem not_word {shape f} (h : Admits σ s (.array shape f)) (a) : s ≠ .word a := by rintro rfl; cases shape <;> simp [Admits, Value.array] at h
/-- **An array.** -/
theorem array_shows {lead f x} (a : spotAt (kit D) p = some S) (L : ∀ m ∈ S.masks, Kept w m) (C : Covers w S f) (e : t = .array (shapeOf S (real w)) f) (first : First w σ up S x := by one_mask) (l : Leads w lead := by exact nofun)
    (deal : S.dealt → ∃ n, S.axes.flatten.map (real w) = [8 * n] := by exact nofun) (whole : S.limbs = false := by rfl) : Sh up (pinned (kit D) p (some x) lead) t :=
  pinned_shows a l fun _ _ _ b c => value_good L C deal whole first b (not_word (e ▸ c)) fun _ _ _ _ _ => e ▸ c
/-- **A single word.** -/
theorem one_shows {i key bits least} {t : ℤ} (a : spotAt (kit D) p = some (oneWord i key bits least))
    (h : if bits ≤ 48 then w i key [0] = t else w i (key ++ "/low") [0] = t % 2 ^ 48 ∧ w i (key ++ "/high") [0] = t / 2 ^ 48) : Sh up (pinned (kit D) p) (.int t) :=
  pinned_shows a nofun fun _ _ _ _ c => bare_good nofun (not_word (shape := []) (f := fun _ => t) c) (.inl rfl) (fun _ z => absurd rfl z) fun n e l hl => by
    obtain rfl : _ = Value.int n := e; obtain rfl := int_of_isAll c; cases hl; unfold oneWord; split at h <;> rename_i u <;> simp [u, index, h, not_lt.2, not_le.1]
/-- **One number in all entries of a row.** -/
theorem first_shows {key laid y} (a : spotAt (kit D) p = some S) (h : (S.keys = [key] ∧ S.limbs = false) ∧ S.axes = [[(y, none)]]) (k : ∀ s, Admits σ s t → (∀ a, laid s ≠ .word a) ∧ ∀ n, laid s = .int n → ((S.least ≤ n ∧ n ≤ S.most) ∧ |n| ≤ 2 ^ 126) ∧ ∀ j ≤ y.top, w S.layer key (S.ahead ++ [j]) = n) :
    Sh up (pinned (kit D) p none [] laid) t := pinned_shows a nofun fun _ s _ _ c => bare_good (by simp [Spot.masks, h]) (k s c).1 (.inl rfl) (fun _ _ n e => ⟨by simp [formed, Spot.vars, h], ((k s c).2 n e).1⟩) fun n e l hl => by
  rw [h.2] at hl; obtain _ | ⟨z, ⟨⟩⟩ := hl; have := ((k s c).2 n e).2 _ (Nat.le_of_lt_succ z); simpa [h, index]
omit [Depth] in
theorem often_at {f m : ℤ} (c : 0 < 96 / (1 + f) → 96 / (1 + f) ∣ 96 → f = 96 / (96 / (1 + f)) - 1) (e : often s = .int m) (pos : 0 ≤ m) (h : 96 / (1 + f) = 96 / (1 + m)) : f = m := by
  rw [often_int e pos, ← h] at e; obtain rfl : (if 0 < 96 / (1 + f) ∧ 96 / (1 + f) ∣ 96 then 96 / (96 / (1 + f)) - 1 else -1) = m := by simpa [often, Value.rewrite] using e
  split at pos; exacts [by rename_i k; rw [if_pos k]; exact c k.1 k.2, by omega]
/-- **The scales of gates.** -/
theorem scaled_shows {lead f n} (a : spotAt (kit D) p = some S) (L : ∀ m ∈ S.masks, Kept w m) (C : Covers w S f) (z : shapeOf S (real w) = [n]) (e : t = .array [n] fun T => 96 / (1 + f T))
    (c : ∀ j < n, let y := 96 / (1 + f [j]); 0 < y → y ∣ 96 → f [j] = 96 / y - 1) (first : First w σ up S .parts := by one_mask) (l : Leads w lead := by exact nofun)
    (whole : S.limbs = false ∧ S.least = 0 ∧ S.dealt = false := by exact ⟨rfl, rfl, rfl⟩) : Sh up (scaled (kit D) p lead) t := pinned_shows a l fun _ s _ b h => by
  subst e; refine value_good L C (by simp [whole]) whole.1 first b (fun y k => ?_) fun shape g k len r => ?_
  · cases s <;> try (simp [often, Value.rewrite] at k; done)
    cases ‹Dsl.Atom› <;> simp [often, Value.rewrite, Admits, Value.array] at k h
  rw [z] at len ⊢; rw [whole.2.1, k] at r; obtain rfl | len := len
  · have r := r _ (.head _); rw [k]; refine isAll_array ?_; rintro _ (_ | ⟨y, ⟨⟩⟩); exact often_at (c _ y) k r (array_all (shape := [n]) (often_int k r ▸ h :) _ (.cons y .nil))
  obtain ⟨n', rfl⟩ := List.length_eq_one_iff.1 len
  suffices often s = .array [n] f by rw [this]; exact admits_array
  obtain ⟨l, rfl⟩ : ∃ l, s = .list l := by clear * - k; cases s <;> first | exact ⟨_, rfl⟩ | (simp [often, Value.rewrite, Value.array] at k; done) | (rename_i a; cases a <;> simp [often, Value.rewrite, Value.array] at k)
  simp only [Value.array, Admits, Value.list.injEq, exists_eq_left'] at h k r ⊢; replace k := Value.list.inj k; refine congrArg Value.list ?_
  replace c j (m : j ∈ List.range n) := c j (List.mem_range.1 m); generalize List.range n = R at *; generalize List.range n' = R' at *; replace h := items_admit h; clear * - h k r c
  induction R generalizing l R' with
  | nil => cases h; rfl
  | cons i R ih =>
    obtain _ | ⟨y, h⟩ := h; obtain _ | ⟨j, R'⟩ := R'; · cases k
    have e := (List.cons.inj k).1; have p := r _ (.head _)
    exact congrArg₂ _ (e.trans (congrArg _ (often_at (c _ (.head _)) e p (int_of_isAll (often_int e p ▸ y :))).symm)) (ih _ (fun j m => c j (.tail _ m)) _ (fun n m => r n (.tail _ m)) (List.cons.inj k).2 h)
end KL.Menu.Views
