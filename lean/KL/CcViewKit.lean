-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcViewKit.lean: what views read: counts are live sizes, and pinned places hold their tensors. -/
import KL.CcView
import KL.CcLeverOk
import KL.NarrowSound
import KL.MenuBudget
import KL.EvalInt
namespace KL.Menu.Views
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
open Finset Spec Narrow
variable {w : Tensors}
theorem switch_on {F i kind} : (switch F i kind).on w = decide (w i ("mask/" ++ F ++ "/" ++ kind) [0] = 1) := rfl

open Sized KL.Ints in
/-- A word of one limb is the sum of its eight places. -/
theorem told_raw [Depth] {D W i q} (hW : Based D W) (h : (told i q).Hold W) (n : q.2 ≤ 48) : let x := W.weights i ("ints/" ++ q.1) [0]; Ints.word (W.weights i) ("words/" ++ q.1) = x ∧ 0 ≤ x ∧ x < 2 ^ q.2 := by
  unfold told at h; dsimp only at h; rw [if_pos n] at h
  have r := (h _ ok_zero).within _ (.head _); have b : 0 ≤ W.weights i ("ints/" ++ q.1) [0] ∧ W.weights i ("ints/" ++ q.1) [0] < 2 ^ q.2 := ⟨r.1, Int.lt_of_le_sub_one r.2⟩
  have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) n
  refine ⟨?_, b⟩
  rw [Ints.word, sum_congr rfl (g := fun k => if k = 0 then W.weights i ("ints/" ++ q.1) [0] else 0) fun k m => ?_]; · simp
  have z := (h _ (ok_zero.update (v := eight) (Nat.le_of_lt_succ (mem_range.1 m)))).zero _ (.head _)
  refine eq_of_small ?_ (hW.small ..) (by split_ifs <;> rw [abs_le] <;> omega)
  simpa [weight, is, Sized.raw, Menu.word, Nemotron.each, World.weights] using z
variable [Depth]
/-- The word of a mask counts its live grains. -/
def Counts (w : Tensors) (m : Mask) : Prop := m.grain * (grains m).val w = m.live w ∧ m.grain ∣ m.live w
theorem run_of {fs} (ok : Menu.ok fs) (h : (common fs).Passes [] w) {m} (k : m ∈ masks fs) : Counts w m ∧ m.Runs w := by
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  have z (a m e he) := (h.of_all (.head _) e he).zero a m
  have r := Mask.runs (List.all_eq_true.1 (of_decide_eq_true ok).1 m k) small (List.forall_mem_cons.2 ⟨z _ (by simp only [both, List.mem_append, List.mem_map]; exact .inl (.inl (.inr (.inl (.inl ⟨m, k, rfl⟩))))),
    fun a x => z a (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, k, x⟩)))⟩)
  exact ⟨⟨r.2.1 0, r.1.1⟩, r.1⟩
theorem counts {fs} (ok : Menu.ok fs) (h : (common fs).Passes [] w) {m} (k : m ∈ masks fs) : Counts w m := (run_of ok h k).1
attribute [local irreducible] Mask.live
theorem size_val {k ms} (h : ∀ m ∈ ms, Counts w m) : (size k ms).val w = (k * (ms.map (·.live w)).prod : ℕ) ∧ (ms.map (·.grain)).prod ∣ (ms.map (·.live w)).prod ∧ (ms.map (·.live w)).prod ≤ (ms.map (·.axis.top + 1)).prod := by
  have : (ms.map (·.grain)).prod * ((ms.map grains).map (·.val w)).prod = (ms.map (·.live w)).prod ∧ (ms.map (·.grain)).prod ∣ (ms.map (·.live w)).prod ∧ (ms.map (·.live w)).prod ≤ (ms.map (·.axis.top + 1)).prod := by
    induction ms with
    | nil => simp
    | cons m l ih =>
      obtain ⟨a, b⟩ := List.forall_mem_cons.1 h; obtain ⟨x, y, z⟩ := ih b
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]; exact ⟨by rw [← x, ← a.1]; ring, mul_dvd_mul a.2 y, Nat.mul_le_mul (Super.Hybrid.live_le m) z⟩
  exact ⟨by rw [Size.val, size, Nat.cast_mul, Nat.cast_mul, mul_assoc, this.1], this.2⟩
omit [Depth] in
theorem live_parts {K : Parts} {m : Mask} (c : maskOk K m) : m.live (K.seen w) = ((m.inParts K).map (·.live w)).prod := by
  unfold maskOk at c; unfold Mask.inParts
  have v (j) : K.seen w m.layer m.name.key [j] = K.see (ofWeights w) m.name [j] := rfl
  split_ifs at c ⊢ with s <;> obtain ⟨a, b⟩ := of_decide_eq_true c <;> simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
  · simp only [Parts.see, if_pos s, List.headD_cons] at v
    have le : (K.parts m.layer).live w * (K.groups m.layer).live w ≤ 4 * 64 := Nat.mul_le_mul (Super.Hybrid.live_le _) (Super.Hybrid.live_le _)
    rw [Mask.live]; refine (congrArg _ (Finset.ext fun j => ?_)).trans (card_range _)
    rw [mem_filter, v, mem_range, mem_range, a]; change _ ∧ (if j < (K.parts m.layer).live w * (K.groups m.layer).live w then _ else _) = _ ↔ _; split_ifs <;> omega
  obtain ⟨x, y⟩ | ⟨x, y, z⟩ := b <;> simp only [Parts.see, if_neg s, x, a] at v
  · rw [y]; simp only [Mask.live, v]; rfl
  simp only [if_neg y, List.getD_cons_zero, List.modify_id] at v
  unfold Mask.live; exact congrArg _ (Finset.ext fun j => by
    rw [mem_filter, v, mem_filter, mem_range, mem_range]; split_ifs; exacts [and_congr_left' (by dsimp only; omega), iff_of_false (by simp) fun h => by have := h.1; dsimp only at this; omega])
theorem live_raw {K F B i m} (c : Depth.parted → parted K F B) (hi : i ≤ layers) (k : m ∈ F.masks i) : ((raw K m).map (·.live w)).prod = m.live (Levers.seen K w) := by
  unfold raw Levers.seen; split; exacts [(live_parts (((of_decide_eq_true (c ‹_›)).2.2 i hi).1.1 m k)).symm, by simp]
theorem switch_seen {K} {F : Family} {B k} (c : Depth.parted → parted K F B) (m : k ∈ "family" :: F.whole :: F.parts.flatMap fun q => q.1 :: q.2) (i) : Levers.seen K w i (F.key k) [0] = w i (F.key k) [0] := by
  unfold Levers.seen; split; exacts [on_seen (c ‹_›) m i, rfl]
omit [Depth] in
theorem seen_at {K : Parts} {i key l k t} (h : K.own = false ∧ key ≠ K.mask ++ "*" ∧ K.weights.lookup key = some (k, t)) : K.seen w i key l = if l.getD k 0 ≤ t then w i key (l.modify k (if t = 255 then K.place w i else id)) else 0 := by
  simp [Parts.seen, World.weights, Parts.see, Parts.split, Parts.spot, Parts.name, Parts.key, h, ofWeights]; rfl

/-! ## Nodes, cases and counts -/
open Dsl (Value)
open Eval Levers
variable {D : Llama.Dial} {held : String → Value}
local notation "Has" => Narrow.Is (levers D) w held
theorem node_is {name l ts} (h : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Has q.2 r.2) l ts) : Has (.node name l) (.node name ts) :=
  .node (by induction h with | nil => rfl | cons a _ ih => exact congrArg₂ _ a.1 ih) fun _ m => (List.forall₂_zip h m).2
theorem list_is {l ts} (h : List.Forall₂ Has l ts) : Has (.list l) (.list ts) := .list h.length_eq fun _ m => List.forall₂_zip h m
/-- A goal for each field that isn't the same constant on both sides. -/
macro "fields" : tactic => `(tactic| (refine node_is ?_; repeat' first | exact .nil | refine .cons ⟨rfl, .atom⟩ ?_ | refine .cons ⟨rfl, ?_⟩ ?_))
theorem either {a b : Narrow.Word} {u v s t} {c : Prop} [Decidable c] (x : c → a.val w = 1 ∧ Has u s) (y : ¬c → b.val w = 1 ∧ Has v t) : Has (.cases [(a, u), (b, v)]) (if c then s else t) := by
  split; exacts [.cases (.head _) (x ‹_›).1 (x ‹_›).2, .cases (.tail _ (.head _)) (y ‹_›).1 (y ‹_›).2]
/-- The word private admits it. -/
abbrev Numeric (t : Value) : Prop := ∀ σ, Admits σ .secret t
theorem hidden_is {t} (c : Numeric t := by exact fun _ => .inr nofun) : Has hidden t := .free fun _ s _ _ _ e _ _ _ => by split at e; exacts [by subst s; exact c _, nomatch e]
/-- The mask's words count and tell its live entries. -/
structure Kept (w : Tensors) (m : Mask) : Prop where
  counts : Counts w m
  runs : m.Runs w
  bits : ∀ j, m.grain * j ≤ m.axis.top → ((bits m).at j).val w = if m.grain * j < m.live w then 1 else 0
theorem kept_of {fs} (ok : Menu.ok fs) (h : (common fs).Passes [] w) {m} (k : m ∈ masks fs) : Kept w m := by
  have r := run_of ok h k; refine ⟨r.1, r.2, fun j hj => ?_⟩
  obtain ⟨g, n, hn⟩ := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true ok).1 m k); obtain ⟨x, e⟩ := r.1.2
  have : j < n := lt_of_mul_lt_mul_left (a := m.grain) (by omega) (Nat.zero_le _)
  refine (((countable ok h).1 m k).2 j (by rw [Mask.coarse, hn, Nat.mul_div_cancel_left _ g]; dsimp only; omega)).trans ?_
  simp only [e, Nat.mul_div_cancel_left _ g, Nat.mul_lt_mul_left g]
theorem counting_is {k ms n} (h : ∀ m ∈ ms, Kept w m) (e : n = k * (ms.map (·.live w)).prod) (pos : 0 < n) : (counting k ms).Is w n := by
  obtain ⟨a, b, c⟩ := size_val (k := k) fun m u => (h m u).counts; subst e
  refine ⟨a, ⟨Nat.le_of_dvd pos (Nat.mul_dvd_mul_left k b), Nat.mul_le_mul_left k c⟩, fun f u => ⟨le_rfl, fun j _ lt => ?_⟩⟩
  unfold counting at u lt ⊢; dsimp only at u lt ⊢; split at u <;> cases u
  have k0 := Nat.pos_of_mul_pos_right pos; simp only [size, List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc, Nat.mul_lt_mul_left k0] at lt ⊢
  exact (h _ (.head _)).bits j (Nat.le_of_lt_succ lt)
theorem count_is {k ms} {n : ℕ} (h : ∀ m ∈ ms, Kept w m) (e : n = k * (ms.map (·.live w)).prod) (pos : 0 < n) : Has (count k ms) (.int n) := .count (counting_is h e pos)
theorem used_is {u : ℕ → Bool} (h : ∀ v < tokens, u v = decide (w 0 "head/unused" [v] ≠ 0)) : Has used (usedTokens tokens u) := .free fun _ s g _ l e all on _ => by
  have key (n : ℕ) (le : n ≤ tokens) (m : Hold (levers D) w [.lever "tokens" ⟨0, "model/head"⟩ g [n]]) : usedTokens tokens u = if n = tokens then .word "all" else .int n := by
    obtain ⟨_, ⟨⟩, k⟩ := m _ (.head _) on; replace k v (hv : v < tokens) : u v = decide (n ≤ v) := by rw [h v hv, show w 0 _ [v] = _ from k v hv]; simp
    have c : (List.range tokens).countP (!u ·) = n := by
      obtain ⟨x, y⟩ := Nat.exists_eq_add_of_le le
      rw [List.countP_congr (q := (· < n)) fun v m => by simp [k v (List.mem_range.1 m)], y, List.range_add, List.countP_append, List.countP_eq_length.2 (by simp), List.countP_eq_zero.2 (by simp)]; simp
    simp only [usedTokens, c]; exact if_congr .rfl rfl (if_pos fun v hv => by simp [k v (by omega), hv])
  split at e <;> (try split at e) <;> cases e
  · unfold usedTokens; dsimp only; split_ifs; exacts [.inl rfl, .inr nofun, .inr nofun]
  · exact (key _ le_rfl all).trans (if_pos rfl)
  rename_i n k; lift n to ℕ using k.1.le; rw [key n (by omega) all, if_neg (by omega)]; exact isAll_int _

/-! ## Pinned places -/
omit [Depth] in
section
theorem mem_parts {x} : ∀ {l : List Value}, x ∈ Value.partsOfItems l → ∃ y ∈ l, x ∈ y.parts
  | _ :: _, m => (List.mem_append.1 m).elim (⟨_, .head _, ·⟩) fun m => (mem_parts m).imp fun _ k => ⟨.tail _ k.1, k.2⟩
theorem array_parts : ∀ {shape f x}, x ∈ (Value.array shape f).parts → (∃ l, x = .list l) ∨ ∃ T, List.Forall₂ (· < ·) T shape ∧ x = .int (f T)
  | [], _, _, m => .inr ⟨[], .nil, List.mem_singleton.1 m⟩
  | _ :: _, _, _, m => (List.mem_cons.1 m).elim (.inl ⟨_, ·⟩) fun m => by
    obtain ⟨_, u, m⟩ := mem_parts m; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 u
    exact (array_parts m).imp_right fun ⟨T, a, b⟩ => ⟨i :: T, .cons (List.mem_range.1 hi) a, b⟩
theorem array_congr : ∀ {shape f g}, (∀ T, List.Forall₂ (· < ·) T shape → f T = g T) → Value.array shape f = Value.array shape g
  | [], _, _, h => congrArg Value.int (h [] .nil)
  | _ :: _, _, _, h => congrArg Value.list (List.map_congr_left fun _ m => array_congr fun _ a => h _ (.cons (List.mem_range.1 m) a))
theorem admits_array {σ shape f} : Admits σ (.array shape f) (.array shape f) := admits_self _ fun x m => by obtain ⟨_, rfl⟩ | ⟨_, -, rfl⟩ := array_parts m <;> rfl
theorem isAll_array {n shape f} (h : ∀ T, List.Forall₂ (· < ·) T shape → f T = n) : IsConstant n (.array shape f) := fun x m => by
  obtain ⟨_, rfl⟩ | ⟨T, a, rfl⟩ := array_parts m; exacts [.inr rfl, .inl (h T a ▸ rfl)]
/-- The live size of an axis, and the index of the tensors at a place on the axes. -/
def real (w : Tensors) (a : Var × Option Mask) : ℕ := a.2.elim (a.1.top + 1) (·.live w)
def index (S : Spot) (l : List ℕ) : List ℕ := S.ahead ++ match S.joined, S.vars, l with | true, _ :: b :: _, x :: y :: r => ((b.top + 1) * x + y) :: r | _, _, l => l
theorem vals_ixs {S : Spot} {e} : vals e S.ixs = index S (S.vars.map e) := by
  unfold Spot.ixs index; rw [vals, List.map_append, List.map_map]; refine congrArg₂ _ (List.map_id _) ?_
  rcases S.joined <;> rcases S.vars with _ | ⟨_, _ | _⟩ <;> simp [Nemotron.each, Nemotron.val_two, Function.comp_def]
/-- A number for all entries, or the array itself. -/
def Laid (S : Spot) (s : Value) (shape : List ℕ) (f : List ℕ → ℤ) : Prop := (∃ n, s = .int n ∧ (S.least ≤ n ∧ n ≤ S.most) ∧ ∀ T, List.Forall₂ (· < ·) T shape → f T = n) ∨ s = .array shape f ∧ ∀ n ∈ s.flat, S.least ≤ n ∧ n ≤ S.most
theorem Laid.admits {S s shape f σ} (h : Laid S s shape f) : Admits σ s (.array shape f) := by obtain ⟨_, rfl, -, h⟩ | ⟨rfl, -⟩ := h; exacts [isAll_array h, admits_array]
/-- Each entry of the text's array is an entry of the tensors. -/
def Covers (w : Tensors) (S : Spot) (f : List ℕ → ℤ) : Prop := let shape := shapeOf S (real w); let dims := S.axes.flatten.map (real w)
  ∀ T, List.Forall₂ (· < ·) T shape → ∃ l, List.Forall₂ (· < ·) l dims ∧ ∃ q ∈ S.keys.zipIdx, S.keys.length * S.order dims l + q.2 = Spot.place shape T ∧ f T = w S.layer q.1 (index S l)
/-- A number's digits along these sizes, and those of an index. -/
def digits : List ℕ → ℕ → List ℕ | [], _ => [] | [_], n => [n] | _ :: d, n => n / d.prod :: digits d (n % d.prod)
def spread : List (List ℕ) → List ℕ → List ℕ | d :: ds, n :: T => digits d n ++ spread ds T | _, _ => []
theorem digits_ok {r l} : ∀ {d n}, n < List.prod d → List.Forall₂ (· < ·) (digits d n) d ∧ Spot.place (d ++ r) (digits d n ++ l) = n * r.prod + Spot.place r l
  | [], n, h => by obtain rfl : n = 0 := by simpa using h
                   exact ⟨.nil, by simp [digits]⟩
  | [_], _, h => ⟨.cons (by simpa using h) .nil, rfl⟩
  | a :: b :: d, n, h => by
    rw [List.prod_cons] at h; have k := digits_ok (r := r) (l := l) (Nat.mod_lt n (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)))
    refine ⟨.cons (Nat.div_lt_of_lt_mul (mul_comm a _ ▸ h)) k.1, (congrArg (_ + ·) k.2).trans ?_⟩
    rw [← add_assoc, show ((b :: d).append r).prod = _ from List.prod_append, ← mul_assoc, ← add_mul, Nat.div_add_mod']
theorem spread_ok : ∀ {ds : List (List ℕ)} {T}, List.Forall₂ (· < ·) T (ds.map (·.prod)) → List.Forall₂ (· < ·) (spread ds T) ds.flatten ∧ Spot.place ds.flatten (spread ds T) = Spot.place (ds.map (·.prod)) T
  | [], _, .nil => ⟨.nil, rfl⟩
  | _ :: _, _, .cons a h => ⟨List.rel_append (digits_ok (r := []) (l := []) a).1 (spread_ok h).1, (digits_ok a).2.trans (by rw [(spread_ok h).2, List.prod_flatten]; rfl)⟩
/-- One tensor in the order of the text. -/
theorem covers {S : Spot} {key} (k : S.keys = [key] ∧ S.dealt = false) : Covers w S fun T => w S.layer key (index S (spread (S.axes.map (·.map (real w))) T)) := fun T h => by
  have e : shapeOf S (real w) = (S.axes.map (·.map (real w))).map (·.prod) := by simp [shapeOf, k]
  rw [e] at h ⊢; have := spread_ok h; rw [← List.map_flatten] at this
  exact ⟨_, this.1, (key, 0), by simp [k], by simpa [k, Spot.order] using this.2, rfl⟩
end
def Lit (w : Tensors) (S : Spot) : Prop := (∀ m ∈ S.masks, Kept w m) ∧ ∀ q ∈ S.under, w q.1 q.2 [0] = 1
variable {S : Spot} {p : Place} {x : Option Split} {up s : Value} {path : String} {v : List ℤ}
theorem entry (ok : formed S) (L : Lit w S) (P : S.Pinned v w) {l} (hl : List.Forall₂ (· < ·) l (S.axes.flatten.map (real w))) {q} (m : q ∈ S.keys.zipIdx) (small : Spot.bare v → |S.single v q.2| ≤ 2 ^ 126) :
    w S.layer q.1 (index S l) = S.due v q.2 l := by
  obtain ⟨one, ok⟩ := of_decide_eq_true ok
  obtain ⟨e, he, rfl⟩ := exists_env (l := l) one (by
    unfold tops Spot.vars; rw [List.map_map]; rw [List.forall₂_map_right_iff] at hl ⊢
    refine List.forall₂_iff_zip.2 ⟨hl.length_eq, fun {i a} u => ?_⟩; have := List.forall₂_zip hl u; obtain ⟨a, _ | k⟩ := a; · exact Nat.le_of_lt_succ this
    obtain rfl : k.axis = a := (ok _ (List.of_mem_zip u).2 k rfl).1
    exact Nat.le_of_lt_succ (this.trans_le (Super.Hybrid.live_le k)))
  rw [← vals_ixs]; refine P.2 q m e he (List.forall_mem_append.2 ⟨List.forall_mem_map.2 L.2, List.forall_mem_map.2 fun k u => ?_⟩) small
  obtain ⟨a, y, z⟩ := List.mem_filterMap.1 u; rw [Spot.vars, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at hl
  have := hl a y; simp only [real, z, Option.elim, Function.comp, ← (ok a y k z).1] at this
  simpa [Mask.on, ofWeights] using! ((L.1 k u).runs.2 _ (he _)).trans (if_pos this)
omit [Depth] in
theorem bare_is {n : ℤ} : let v := .replicate (max 1 S.counted.length) 0 ++ [n]; Spot.bare v ∧ S.numbers v = [n] := by
  obtain ⟨k, e⟩ : ∃ k, max 1 S.counted.length = k + 1 := ⟨_, (Nat.sub_add_cancel (le_max_left ..)).symm⟩
  exact ⟨by simp [e, Spot.bare, List.replicate_succ], List.drop_left' List.length_replicate⟩
/-- One number stands in all live entries, or in two limbs. -/
theorem single_of (e : valueOf S none up s path = .ok v) (L : Lit w S) (P : S.Pinned v w) : ∃ n, s = .int n ∧ (S.least ≤ n ∧ n ≤ S.most) ∧ ∀ l, List.Forall₂ (· < ·) l (S.axes.flatten.map (real w)) →
    ∀ q ∈ S.keys.zipIdx, w S.layer q.1 (index S l) = if S.limbs then if q.2 = 0 then n % 2 ^ 48 else n / 2 ^ 48 else n := by
  unfold valueOf at e; dsimp only at e; split at e <;> (try split at e) <;> (try cases e) <;> try contradiction
  rename_i n k; refine ⟨n, rfl, k.2.1, fun l hl q m => ?_⟩; have := abs_le.1 k.2.2
  rw [entry k.1 L P hl m fun _ => by simp only [Spot.single, bare_is.2, List.headD_cons]; split_ifs <;> rw [abs_le] <;> omega, Spot.due, if_pos bare_is.1]; simp only [Spot.single, bare_is.2, List.headD_cons]
theorem laid_of {f} (e : valueOf S x up s path = .ok v) (L : Lit w S) (P : S.Pinned v w) (whole : S.limbs = false) (C : Covers w S f) : Laid S s (shapeOf S (real w)) f := by
  by_cases one : ∃ n, s = .int n
  · obtain ⟨n, rfl⟩ := one; obtain ⟨_, a, b, c⟩ := single_of (up := up) (path := path) (show valueOf S none up (.int n) path = .ok v by unfold valueOf at e ⊢; dsimp only at e ⊢; split at e; exacts [(if_pos ‹_›).trans e, nomatch e]) L P
    exact .inl ⟨_, a, b, fun T hT => let ⟨l, hl, q, m, _, z⟩ := C T hT; z.trans ((c l hl q m).trans (by simp [whole]))⟩
  unfold valueOf at e; dsimp only at e; split at e <;> (try split at e) <;> (try cases e); · exact absurd ⟨_, rfl⟩ one
  rename_i k; obtain ⟨⟨ok, len, pos⟩, fit, among, same⟩ := k; generalize Value.list _ = s at *; generalize countsOf .. = c at *
  have no : ¬Spot.bare (c ++ s.flat) := by cases c; exacts [by simp at len; omega, by have := pos _ (.head _); simp [Spot.bare]; omega]
  have live a (m : a ∈ S.axes.flatten) : S.live (c ++ s.flat) a = real w a := by
    obtain ⟨a, _ | k⟩ := a; · rfl
    obtain ⟨le, y⟩ := fit _ m; obtain ⟨q, u, y', z⟩ := y k rfl; obtain ⟨rfl, g, top⟩ := (of_decide_eq_true ok).2 _ m k rfl
    have d := (P.1 no q u).mul_left k.grain; have r := (L.1 k (List.mem_filterMap.2 ⟨_, m, rfl⟩)).counts.1; have := Super.Hybrid.live_le (w := w) k
    rw [y', mul_sub, r, ← z] at d; have := zero_of_le d; simp only [real, Option.elim] at *; omega
  have shape : shapeOf S (S.live (c ++ s.flat)) = shapeOf S (real w) := congrArg (· ++ _) (List.map_congr_left fun l u => congrArg _ (List.map_congr_left fun a y => live a (List.mem_flatten.2 ⟨l, u, y⟩)))
  rw [shape] at same; refine .inr ⟨same.trans (array_congr fun T hT => ?_), among⟩
  obtain ⟨l, hl, q, m, y, z⟩ := C T hT
  rw [z, entry ok L P hl m (absurd · no), Spot.due, if_neg no, List.map_congr_left live, Spot.table, if_pos hl, y, Spot.numbers, List.drop_left' len]
theorem pinned_is {lead laid t} (a : spotAt (kit D) p = some S)
    (k : ∀ up s path v, (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → valueOf S x up (laid s) path = .ok v → S.Pinned v w → ∀ σ, Admits σ s t) (c : Numeric t := by exact fun _ => .inr nofun) : Has (pinned (kit D) p x lead laid) t := .free fun up s g path l e all on σ => by
  split at e; · subst s; exact c _
  simp only [Thunk.get, a, Option.elim] at e; obtain ⟨v, e, rfl⟩ := map_ok e; obtain ⟨y, z⟩ := List.forall_mem_append.1 all; obtain ⟨_, ⟨⟩, z⟩ := z _ (.head _) on
  exact k up s path v (fun m u c => y _ (List.mem_map_of_mem u) (on.add (by simp [c]))) ‹_› (z S a) σ
/-- **An array.** -/
theorem array_is {lead f t} (a : spotAt (kit D) p = some S) (h : (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → Lit w S ∧ Covers w S f ∧ t = .array (shapeOf S (real w)) f) (whole : S.limbs = false := by rfl)
    (c : Numeric t := by exact fun _ => .inr nofun) : Has (pinned (kit D) p x lead) t := pinned_is (c := c) a fun _ _ _ _ u e P _ => let ⟨L, C, z⟩ := h u; z ▸ (laid_of e L P whole C).admits
/-- **A single word.** -/
theorem one_is {i key bits least} {t : ℤ} (a : spotAt (kit D) p = some (oneWord i key bits least))
    (h : ∀ n, least ≤ n ∧ n < 2 ^ bits → (if bits ≤ 48 then w i key [0] else w i (key ++ "/low") [0] + 2 ^ 48 * w i (key ++ "/high") [0]) = n → t = n) : Has (pinned (kit D) p) (.int t) := pinned_is a fun _ _ _ _ _ e P _ => by
  obtain ⟨n, rfl, r, c⟩ := single_of e ⟨nofun, nofun⟩ P; replace c := c [] .nil
  rw [h n ⟨r.1, Int.lt_of_le_sub_one r.2⟩ ?_]; · exact isAll_int _
  unfold oneWord at c; split <;> rename_i u <;> simp only [u, if_true, if_false] at c
  · exact (c _ (.head _)).trans (if_neg (by simpa using u))
  have a := c _ (.head _); have b := c _ (.tail _ (.head _)); simp [index, show 48 < bits by omega] at a b; omega
/-- **One number in all entries of a row.** -/
theorem first_is {key} (a : spotAt (kit D) p = some S) (L : Lit w S) (h : (S.keys = [key] ∧ S.limbs = false ∧ index S [0] = [0]) ∧ ∃ v, S.axes = [[(v, none)]]) : Has (pinned (kit D) p) (.int (w S.layer key [0])) :=
  pinned_is a fun _ _ _ _ _ e P _ => by
    obtain ⟨n, rfl, -, c⟩ := single_of e L P; obtain ⟨⟨k, b, i⟩, v, h⟩ := h
    have := c [0] (by simp [h, real]) (key, 0) (by simp [k]); rw [i, b] at this; exact this ▸ isAll_int _
omit [Depth] in
theorem often_int {m} (h : often s = .int m) (pos : 0 ≤ m) : s = .int (96 / (1 + m)) := by
  cases s <;> try (simp [often, Value.rewrite] at h; done)
  rename_i a; cases a <;> try (simp [often, Value.rewrite] at h; done)
  rename_i n; obtain rfl : (if 0 < n ∧ n ∣ 96 then 96 / n - 1 else -1) = m := by simpa [often, Value.rewrite] using h
  split at pos; swap; · omega
  rename_i k; obtain ⟨a, c, b⟩ := k; rw [if_pos ⟨a, c, b⟩, b, Int.mul_ediv_cancel_left _ a.ne', add_sub_cancel, Int.mul_ediv_cancel _ (by rintro rfl; omega)]
/-- **The scales of gates.** -/
theorem scaled_is {lead f n t} (a : spotAt (kit D) p = some S) (h : (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → Lit w S ∧ Covers w S f ∧ shapeOf S (real w) = [n] ∧ t = .array [n] (fun T => 96 / (1 + f T)))
    (whole : S.limbs = false ∧ S.least = 0 := by exact ⟨rfl, rfl⟩) (c : Numeric t := by exact fun _ => .inr nofun) : Has (scaled (kit D) p lead) t := pinned_is (c := c) a fun _ s _ _ u e P _ => by
  obtain ⟨L, C, z, rfl⟩ := h u; have := laid_of e L P whole.1 C; rw [z] at this
  obtain ⟨m, e, r, c⟩ | ⟨e, r⟩ := this; · rw [often_int e (whole.2 ▸ r.1)]; exact isAll_array fun T k => by rw [c T k]
  suffices s = .array [n] (fun T => 96 / (1 + f T)) by rw [this]; exact admits_array
  rw [e] at r; simp only [Value.array] at e r ⊢; generalize List.range n = R at *
  obtain ⟨l, rfl⟩ : ∃ l, s = .list l := by clear * - e; cases s <;> first | exact ⟨_, rfl⟩ | (simp [often, Value.rewrite] at e; done) | (rename_i a; cases a <;> simp [often, Value.rewrite] at e)
  replace e := Value.list.inj e; congr 1; clear * - e r whole
  induction R generalizing l with
  | nil => cases l; exacts [rfl, nomatch e]
  | cons i R ih => cases l; · cases e
                   exact congrArg₂ _ (often_int (List.cons.inj e).1 (whole.2 ▸ (r _ (.head _)).1)) (ih (fun n m => r n (.tail _ m)) _ (List.cons.inj e).2)

/-! ## Hosts -/
theorem gain_is : Has (pinned (kit D) ⟨0, "model/gain"⟩) (.int (w 0 "model/gain" [0])) := one_is (i := 0) (key := "model/gain") (bits := 7) (least := 0) rfl fun _ _ => id
theorem host_is {scheme F kind place es homes ts} {f : ℕ → Value} (on : (switch F 0 "family").val w = 1) (deep : depth w ≠ 0 ∧ depth w ≤ layers) (val : ∀ i < layers, (switch F (i + 1) kind).val w = if i < depth w then 1 else 0)
    (h : ∀ i < depth w, Has (place (i + 1)) (f i)) (k : ∀ x ∈ ts, x.1 ≠ "layers" ∧ ∃ v ∈ es.lookup x.1, Has v x.2) : Host.Is (levers D) w held ⟨scheme, switch F 0 "family", places F kind place, es, homes⟩ ((List.range (depth w)).map f) ts where
  on := on
  deep := by simp [places]; omega
  live i hi := by simpa [places] using val i (by simpa [places] using hi)
  layers q m := by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; simp [places] at hi ⊢; exact h i hi.2
  ends := k
end KL.Menu.Views
