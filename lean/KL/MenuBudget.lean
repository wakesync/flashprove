-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuBudget.lean: the budgets of a class as one-time rules on its masks. -/
import KL.BudgetFacts
import KL.MenuTidy
import KL.MenuLine
import KL.Narrow
namespace KL.Menu
open Finset Function Spec Budget
/-- Up to a chunk all layers are causal. -/
def switchKey [Depth] : Budget.Kind → String
  | .stream => "" | .layer => "mask/ints/block" | .routed => "mask/ints/experts" | .causal => if Depth.far then "mask/ints/far" else "mask/ints/block" | .tiled => "mask/wide/block" | .ranked => "mask/wide/experts"
  | .queryNorm => "mask/wide/q" | .keyNorm => "mask/wide/k" | .outNorm => "mask/wide/o" | .downNorm => "mask/wide/down"
  | .mamba => "mask/super/state_space" | .narrow => "mask/super/narrow" | .wide => "mask/super/wide" | .attention => "mask/super/attention" | .latent | .fine | .coarse => "mask/super/experts"
def ofInts (k : Budget.Kind) : Bool := k ∈ [.layer, .routed, .causal]
def ofWide (k : Budget.Kind) : Bool := k ∈ [.tiled, .ranked, .queryNorm, .keyNorm, .outNorm, .downNorm]
/-- The mask that counts a size: whether each layer has its own, and its key. -/
def maskKey (k : Budget.Kind) : Budget.Size → Bool × String := let by' (a b c : String) := if ofInts k then a else if ofWide k then b else c; fun
  | .width => (false, "mask/d0") | .keys => (false, by' "mask/head0" "mask/wide_head0" "mask/key_head") | .queries => (false, by' "mask/query" "" "mask/query0")
  | .parts => (true, by' "mask/dense" "mask/wide/dense" "") | .groups => (true, by' "mask/dense_groups" "mask/wide/dense_groups" "")
  | .neurons => (false, by' "mask/routed0" "mask/wide_group" "mask/m0") | .experts => (false, by' "mask/expert0" "mask/wide_expert" "mask/expert")
  | .chosen => (ofWide k, by' "" "mask/wide/chosen" "mask/pick") | .scans => (false, "mask/group") | .pairs => (false, "mask/member0") | .shared => (false, "mask/s0") | .bytes => (true, "mask/bytes")
/-- The live grains, divided by n and rounded up. -/
def Mask.upper (m : Mask) (n : ℕ) : Ex := if n = 1 then .sum m.coarse (m.raw (.on [m.coarse])) else let u : Var := ⟨m.coarse.top / n, 95⟩; .sum u (.sum m.coarse (.tie (var m.coarse) ⟨0, [(n, u)]⟩ * m.raw (.on [m.coarse])))
variable [Depth] (bounds : List (List ℕ))
section
variable (ms : ℕ → List Mask) (sw : ℕ → List String)
omit [Depth] in
def maskIn (i : ℕ) (k : Budget.Kind) (s : Budget.Size) : Option Mask := let q := maskKey k s; (ms (if q.1 then i + 1 else 0)).find? (·.key = q.2)
/-- The class has this kind at the place. In the class far the family wide is off. -/
def offeredIn (i : ℕ) (k : Budget.Kind) : Bool := k = .stream ∨ switchKey k ∈ sw (i + 1) ∧ ¬(Depth.far ∧ ofWide k) ∧ k ≠ if Depth.grain = 256 then .coarse else .fine
def fullest : Counts := ⟨offeredIn sw, fun i k s => (maskIn ms i k s).elim 0 (·.coarse.top + 1)⟩
def costEx (q : ℕ × Cost) : Ex := let k := q.2.kind
  .num q.2.factor * ((if k = .stream then [] else [word (q.1 + 1) (switchKey k)]) ++ q.2.sizes.map fun s => (maskIn ms q.1 k s.1).elim 0 (·.upper s.2)).foldr (· * ·) 1
/-- Each line once, without the kinds that the class lacks. -/
def budgetLines : List Line := (((bounds.flatMap (Budget.lines layers)).map fun l => { l with costs := l.costs.filter fun q => offeredIn sw q.1 q.2.kind }).filter (·.costs ≠ [])).eraseDups
def budgetRoom (l : Line) : Room := Ints.atMost "budget" [] (.total (l.costs.map (costEx ms))) (.num l.most) (max l.most 1).size
/-- Keys tell masks apart, and no sum wraps. -/
def affordableIn (all : List Line) : Bool := (∀ i ≤ layers, ((ms i).map (·.key)).Nodup) ∧ ∀ l ∈ all, l.most < 2 ^ 40 ∧ l.sum (fullest ms sw) < 2 ^ 100
@[noinline] def budgetRulesIn : Rules := let all := budgetLines bounds sw; if affordableIn ms sw all then .all (all.mapIdx fun k l => (budgetRoom ms l).rules k) else { zero := [1] }
end
variable (fs : List Family) (w : Tensors)
omit [Depth] in
def masksAt (i : ℕ) : List Mask := wide :: fs.flatMap (·.masks i)
omit [Depth] in
abbrev maskOf := maskIn (masksAt fs)
abbrev offered := offeredIn (switches fs)
abbrev affordable := affordableIn (masksAt fs) (switches fs) (budgetLines bounds (switches fs))
/-- **What the masks and switches count.** -/
def counted : Counts where
  has i k := offered fs i k ∧ (k = .stream ∨ w (i + 1) (switchKey k) [0] = 1)
  size i k s := (maskOf fs i k s).elim 0 fun m => m.live w / m.grain
def budgetRules : Rules := if bounds = [] then {} else budgetRulesIn bounds (masksAt fs) (switches fs)
omit [Depth] in
def stored {α} (a : Array α) (f : ℕ → α) (i : ℕ) : α := match a[i]? with | some x => x | none => f i
def budgetRulesFast : Rules := if bounds = [] then {} else let all := Array.range (layers + 1); budgetRulesIn bounds (stored (all.map (masksAt fs)) (masksAt fs)) (stored (all.map (switches fs)) (switches fs))
omit [Depth] in
@[csimp] theorem budgetRules_eq : @budgetRules = @budgetRulesFast := by
  have e {α : Type} (f : ℕ → α) (n) : stored ((Array.range n).map f) f = f := funext fun i => by by_cases h : i < n <;> simp [stored, h]
  funext; simp only [budgetRules, budgetRulesFast, e]
/-- **The require lines as further rules.** -/
def budgeting (D : Llama.Dial) : Narrow.More := { rules := budgetRules bounds (families D), keys := if bounds = [] then [] else ["budget"] }

variable {fs w bounds} {W : World}
omit [Depth] in
theorem Mask.raw_run {m : Mask} (ok : m.ok) (small : ∀ n l, 2 * |W n l| < prime) (h : ∀ a ∈ bitRule m.on :: m.rules, ∀ e, Ok e → prime ∣ a.val W e) :
    m.live W.weights / m.grain ≤ m.coarse.top + 1 ∧ ∀ j ≤ m.coarse.top, W.weights m.layer m.key [j] = if j < m.live W.weights / m.grain then 1 else 0 := by
  obtain ⟨⟨⟨k, live⟩, run⟩, -⟩ := Mask.runs ok small h
  obtain ⟨g, n, hn⟩ := of_decide_eq_true ok
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (m.axis.top.succ_pos.trans_eq hn)
  have top : m.coarse.top + 1 = n := by rw [coarse, hn, Nat.mul_div_cancel_left _ g]; exact Nat.sub_add_cancel n0
  have le : m.live W.weights ≤ m.axis.top + 1 := (card_filter_le ..).trans_eq (card_range _)
  refine ⟨top ▸ Nat.div_le_of_le_mul (hn ▸ le), fun j hj => ?_⟩
  have lt : m.grain * j ≤ m.axis.top := by have := Nat.mul_lt_mul_of_pos_left (show j < n by omega) g; omega
  have := (h _ (.tail _ (.head _)) _ (ok_zero.update (v := m.coarse) hj)).neg_right
  have r : W m.name [m.grain * j] = _ := run _ lt
  rw [live, Nat.mul_div_cancel_left _ g]; rw [live] at r; simp only [Nat.mul_lt_mul_left g] at r; rw [← r]
  exact eq_of_small (by simpa [raw, coarse, fine, Nat.sub_add_cancel g, World.weights] using this) (small ..) (by rw [r]; split <;> simp)
omit [Depth] in
theorem Mask.val_upper {m : Mask} {k n e} (pos : 0 < n) (le : k ≤ m.coarse.top + 1) (h : ∀ j ≤ m.coarse.top, W.weights m.layer m.key [j] = if j < k then 1 else 0) : (m.upper n).val W e = Budget.up k n := by
  have u {x j} : j < Budget.up x n ↔ j * n < x := by rw [Budget.up, Nat.lt_div_iff_mul_lt pos]; omega
  unfold upper; split
  · subst n; simp only [raw, Ex.val_sum, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, update_self]
    refine (sum_congr rfl fun j hj => h j (Nat.le_of_lt_succ (mem_range.1 hj))).trans ?_; rw [sum_boole, card_run le fun _ _ => .rfl]; simp [Budget.up]
  · have t {j} : j < m.coarse.top / n + 1 ↔ j * n ≤ m.coarse.top := Nat.lt_succ_iff.trans (Nat.le_div_iff_mul_le pos)
    rw [Ex.val_sum]; refine (sum_congr rfl (g := fun j => if j * n < k then 1 else 0) fun j hj => ?_).trans (by rw [sum_boole, card_run (k := Budget.up k n) (le_of_forall_lt fun j x => t.2 (by have := u.1 x; omega)) fun _ _ => u.symm])
    have := t.1 (mem_range.1 hj); rw [← h _ this]
    simp [raw, Aff.val, var, coarse, mul_comm n, World.weights] at this ⊢; omega
/-- Masks are runs, and switches bits. -/
def Countable (fs : List Family) (w : Tensors) : Prop := (∀ m ∈ masks fs, m.live w / m.grain ≤ m.coarse.top + 1 ∧ ∀ j ≤ m.coarse.top, w m.layer m.key [j] = if j < m.live w / m.grain then 1 else 0) ∧
  ∀ i ≤ layers, ∀ k ∈ switches fs i, w i k [0] = 0 ∨ w i k [0] = 1
theorem countable (ok : ok fs) (h : (common fs).Passes [] w) : Countable fs w := by
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  have z (a m e he) := (h.of_all (.head _) e he).zero a m
  simp only [both, List.forall_mem_append, List.forall_mem_cons (a := _ - _), List.forall_mem_map, List.forall_mem_flatMap, List.mem_range] at z
  obtain ⟨⟨⟨-, ⟨z4, z5⟩, -⟩, z6⟩, -⟩ := z
  exact ⟨fun m k => Mask.raw_run (List.all_eq_true.1 (of_decide_eq_true ok).1 m k) small (List.forall_mem_cons.2 ⟨z4 m k, z6 m k⟩),
    fun i hi k m => bit_of (small ..) (by simpa [bitRule, World.weights] using z5 i (by omega) k m _ ok_zero)⟩
theorem maskOf_mem {i k s m} (hi : i < layers) (h : maskOf fs i k s = some m) : m ∈ masks fs := by
  unfold maskOf maskIn masksAt at h
  obtain rfl | x := List.mem_cons.1 (List.mem_of_find?_eq_some h); exacts [.head _, .tail _ (.tail _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 (by split <;> omega), x⟩))]
theorem maskOf_eq {i k s m} (a : affordable bounds fs) (hi : i < layers) (x : m ∈ masksAt fs (if (maskKey k s).1 then i + 1 else 0)) (e : m.key = (maskKey k s).2) : maskOf fs i k s = some m := by
  obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun y : Mask => y.key = (maskKey k s).2) |>.2 ⟨m, x, decide_eq_true e⟩)
  exact h.trans (congrArg _ (List.inj_on_of_nodup_map ((of_decide_eq_true a).1 _ (by split <;> omega)) (List.mem_of_find?_eq_some h) x ((of_decide_eq_true (List.find?_some (p := fun y : Mask => y.key = (maskKey k s).2) h)).trans e.symm)))
theorem val_cost (c : Countable fs W.weights) {q : ℕ × Cost} {e} (hi : q.1 < layers) (ok : q.2.ok) (o : offered fs q.1 q.2.kind) : (costEx (masksAt fs) q).val W e = q.2.at (counted fs W.weights) q.1 := by
  have p : ∀ l : List (Budget.Size × ℕ), (∀ s ∈ l, 0 < s.2) → ((l.map fun s => (maskOf fs q.1 q.2.kind s.1).elim 0 (·.upper s.2)).foldr (· * ·) (1 : Ex)).val W e = ((l.map fun s => Budget.up ((counted fs W.weights).size q.1 q.2.kind s.1) s.2).prod : ℕ) := by
    intro l h; induction l with
    | nil => rfl
    | cons s l ih =>
      obtain ⟨a, b⟩ := List.forall_mem_cons.1 h
      rw [List.map_cons, List.foldr_cons, Ex.val_mul, ih b, List.map_cons, List.prod_cons, Nat.cast_mul]; congr 1; dsimp only [counted]
      cases x : maskOf fs q.1 q.2.kind s.1
      · simp [Budget.up, Nat.div_eq_of_lt (Nat.sub_one_lt a.ne')]
      · have := c.1 _ (maskOf_mem hi x); exact Mask.val_upper a this.1 this.2
  replace p := p q.2.sizes fun s m => (of_decide_eq_true (List.all_eq_true.1 ok s m)).2
  simp only [costEx, Cost.at, Ex.val_mul, Ex.val_num]; split
  · rw [List.nil_append, p, if_pos (by simp [counted, offeredIn, *]), Nat.cast_mul]
  rename_i n; rw [List.singleton_append, List.foldr_cons, Ex.val_mul, p, show (word _ _).val W e = W.weights _ _ [0] from rfl]
  obtain z | z := c.2 _ hi _ ((of_decide_eq_true o).resolve_left n).1
  · rw [z, if_neg (by simp [counted, z, n])]; simp
  · rw [z, if_pos (by simp [counted, z, o])]; simp
theorem line_ok {l} (m : l ∈ budgetLines bounds (switches fs)) : ∀ q ∈ l.costs, q.1 < layers ∧ q.2.ok ∧ offered fs q.1 q.2.kind := by
  obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_eraseDups.1 m)).1
  obtain ⟨b, -, m⟩ := List.mem_flatMap.1 n
  exact fun q y => have y := List.mem_filter.1 y; ⟨lines_near x m q y.1, lines_ok x m q y.1, y.2⟩
theorem val_room (c : Countable fs W.weights) {l} (m : l ∈ budgetLines bounds (switches fs)) (e) : (budgetRoom (masksAt fs) l).a.val W e = l.most - l.sum (counted fs W.weights) ∧ l.sum (counted fs W.weights) ≤ l.sum (fullest (masksAt fs) (switches fs)) := by
  refine ⟨?_, List.sum_le_sum fun q y => Cost.mono fun h => ⟨(of_decide_eq_true h).1, fun s _ => ?_⟩⟩
  · simp only [budgetRoom, Ints.atMost, Ex.val_sub, Ex.val_num, Ex.val_total, List.map_map, Line.sum, Nat.cast_list_sum]
    exact congrArg _ (congrArg _ (List.map_congr_left fun q y => have z := line_ok m q y; val_cost c z.1 z.2.1 z.2.2))
  · dsimp only [counted, fullest, maskOf]; cases x : maskIn (masksAt fs) q.1 q.2.kind s.1; exacts [le_rfl, (c.1 _ (maskOf_mem (line_ok m q y).1 x)).1]
theorem keeps_iff : Keeps layers bounds (counted fs w) ↔ ∀ l ∈ budgetLines bounds (switches fs), l.sum (counted fs w) ≤ l.most := by
  have s (l : List (ℕ × Cost)) : ((l.filter fun q => offered fs q.1 q.2.kind).map fun q => q.2.at (counted fs w) q.1).sum = (l.map fun q => q.2.at (counted fs w) q.1).sum := by
    induction l with | nil => rfl | cons q l ih => rw [List.filter_cons]; split <;> simp_all [Cost.at, counted]
  simp only [budgetLines, List.mem_eraseDups, List.mem_filter, and_imp, List.forall_mem_map, Line.sum, s, Keeps]
  refine forall₂_congr fun l _ => ⟨fun h _ => h, fun h => ?_⟩
  by_contra n; refine n (h (decide_eq_true fun e => n ?_)); rw [← s, e]; exact Nat.zero_le _
theorem afforded (h : (budgetRules bounds fs).Hold W) (some : bounds ≠ []) : affordable bounds fs := by
  rw [budgetRules, if_neg some, budgetRulesIn] at h; split at h; exacts [by assumption, absurd ((h _ ok_zero).zero _ (.head _)) (by simp [prime_val])]
/-- **The rules show the budgets.** -/
theorem budgeted (c : Countable fs W.weights) (h : (budgetRules bounds fs).Hold W) : Keeps layers bounds (counted fs W.weights) := keeps_iff.2 fun l m => by
  have some : bounds ≠ [] := by rintro rfl; cases m
  have k := afforded h some; rw [budgetRules, if_neg some, budgetRulesIn, if_pos k] at h
  obtain ⟨a, b⟩ := (of_decide_eq_true k).2 l m; obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
  obtain ⟨v, le⟩ := val_room c m fun _ => 0
  have := room_nonneg (h.of_all (List.mem_mapIdx.2 ⟨k, lt, rfl⟩)) (by simp only [budgetRoom, Ints.atMost]; split <;> simp [Ints.anyCard]) (by have := Nat.size_le.2 (show max (budgetLines bounds (switches fs))[k].most 1 < 2 ^ 40 by omega); simp only [budgetRoom, Ints.atMost]; omega) ok_zero (by rw [v, abs_le]; omega)
  omega
/-- **And sizes within the budgets pass them.** -/
theorem budget_fills (c : Countable fs w) (a : affordable bounds fs) (k : Keeps layers bounds (counted fs w)) : Fills (Keyed ["budget"]) fun W => W.weights = w → (budgetRules bounds fs).Hold W := by
  unfold budgetRules; split; · exact .none fun _ _ _ _ => ⟨nofun, nofun, nofun⟩
  rw [budgetRulesIn, if_pos a]
  refine (Fills.layers (Q := fun i W => ∀ lt : i < (budgetLines bounds (switches fs)).length, W.weights = w → ((budgetRoom (masksAt fs) (budgetLines bounds (switches fs))[i]).rules i).Hold W) fun i => if lt : i < _ then ?_ else .none fun _ x => absurd x lt).imp
    fun W h e => .all fun r m => by obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact h i lt e
  have m := List.getElem_mem lt; generalize_proofs at m; simp only [lt, forall_true_left]; generalize (budgetLines bounds (switches fs))[i] = l at m ⊢
  have le := keeps_iff.1 k l m
  refine (fill_room "budget" _ _ (fun _ => l.most - l.sum (counted fs w)) (fun _ _ _ => rfl) fun _ _ => ⟨by omega, ?_⟩).imp fun W p e => p _ fun x _ => e ▸ (val_room (e ▸ c) m x).1
  have : max l.most 1 < 128 ^ (((max l.most 1).size + 6) / 7) := (Nat.lt_size_self _).trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  exact (show _ ≤ ((max l.most 1 : ℕ) : ℤ) by omega).trans_lt (by exact_mod_cast this)
end KL.Menu
