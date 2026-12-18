-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsBudgetOk.lean: weights in a class's format meet the demands that pass the test. -/
import KL.LotsBudget
import KL.NarrowSound
namespace KL.Menu.Afford
open Spec Budget _root_.KL.Even
section
variable (W : World)
abbrev live (m : Mask) : ℕ := m.live W.weights / m.grain
def Lit.True (x : Lit) : Prop := x.1.kind = .weight ∧ W ⟨.weight, x.1.layer, x.1.key⟩ [x.2.1] = if x.2.2 then 1 else 0
def worth (k : Sizes) : ℕ := (k.map fun q => Budget.up (live W q.1) q.2).prod
def Mono.val (x : Mono) : ℕ := if ∀ k ∈ x.kinds, W ⟨.weight, x.layer, k⟩ [0] = 1 then x.coef * worth W x.sizes else 0
def total (l : List Mono) : ℕ := (l.map (·.val W)).sum
def plain (l : List Mono) : ℕ := (l.map fun x => x.coef * worth W x.sizes).sum
def Fact.Lean (f : Fact) : Prop := f.lean → ∀ x y, f.masks = [x, y] → fewest (live W x) (live W y)
def Fact.True (f : Fact) : Prop := f.least ≤ (f.masks.map (live W)).prod ∧ (f.masks.map (live W)).prod ≤ f.most
def Fact.Holds (f : Fact) : Prop := f.Lean W ∧ ((∀ x ∈ f.gate, x.True W) → f.True W)
def Good (cases : ℕ → List Cases) : Prop := ∀ i, ∀ K ∈ cases i, ∃ s ∈ K.2, (∀ k ∈ K.1, k ∈ s.1 ↔ W ⟨.weight, i, k⟩ [0] = 1) ∧ ∀ f ∈ s.2, f.Lean W ∧ f.True W
end
variable {W : World}
theorem lits_val {a l} (e) (h : lits a = some l) (t : ∀ x ∈ l, Lit.True W x) : a.val W e = 1 := by
  replace t (x : Lit) (m : x ∈ l) : W x.1 [x.2.1] = if x.2.2 then 1 else 0 := by rw [← (t x m).2, ← (t x m).1]
  fun_induction lits a generalizing l
  case case6 a b x y => simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨_, p, _, q, rfl⟩ := h; rw [List.forall_mem_append] at t; rw [Ex.val, x p t.1, y q t.2]; rfl
  all_goals cases h <;> simp_all [Ex.val, vals, Ix.val]
theorem live_le (m : Mask) : live W m ≤ m.coarse.top + 1 := (Nat.div_le_div_right ((Finset.card_filter_le ..).trans_eq (Finset.card_range _))).trans le_tsub_add
theorem up_mono {a b d} (h : a ≤ b) : Budget.up a d ≤ Budget.up b d := Nat.div_le_div_right (by omega)
section
variable {act : List Fact} (h : ∀ f ∈ act, f.Lean W ∧ f.True W)
include h
theorem within_mem (m) : live W m ∈ within act m := List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le (live_le m)), List.all_eq_true.2 fun f k => by
  obtain ⟨k, e⟩ := List.mem_filter.1 k; simpa [Fact.True, of_decide_eq_true e] using (h f k).2⟩
theorem boxed_le (k) : worth W k ≤ boxed act k := List.prod_le_prod' fun _ _ => up_mono (le_foldr_max (within_mem h _))
theorem bound_le (k) : worth W k ≤ bound act k := List.foldrRecOn (motive := (worth W k ≤ ·)) _ _ (boxed_le h k) fun b hb f m => by
  split; swap; · exact hb
  rename_i x y e; dsimp only; split_ifs; · exact hb
  refine le_min hb ?_
  rw [worth, ← ((List.filter_append_perm (·.1 ∈ [x, y]) k).map _).prod_eq, List.map_append, List.prod_append]
  refine Nat.mul_le_mul (le_foldr_max (List.mem_flatMap.2 ⟨_, within_mem h x, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨within_mem h y, decide_eq_true ?_⟩, congrArg _ (List.map_congr_left fun q j => ?_)⟩⟩)) (boxed_le h _)
  · exact and_assoc.1 ⟨by simpa [Fact.True, e] using (h f m).2, ((h f m).1 · _ _ e)⟩
  · have := (List.mem_filter.1 j).2; split_ifs <;> simp_all
omit h in
theorem plain_split (k) (l : List Mono) : plain W l = weight k l * worth W k + plain W (l.filter (·.sizes ≠ k)) := by
  unfold plain weight; induction l with | nil => simp | cons x l ih => by_cases e : x.sizes = k <;> simp [e] at ih ⊢ <;> rw [ih] <;> ring
theorem excess_le (c n d l) : plain W d ≤ c * plain W l + excess act c n d l := by
  fun_induction excess act c n d l
  · rename_i n x d l a ih; rw [plain_split x.sizes (x :: d), plain_split x.sizes l, List.filter_cons_of_neg (by simp), mul_add, ← mul_assoc]
    have := Nat.mul_le_mul_right (worth W x.sizes) (le_tsub_add (a := c * weight x.sizes l) (b := weight x.sizes (x :: d))); have := Nat.mul_le_mul_left a (bound_le h x.sizes)
    rw [add_mul] at *; rw [show (if a = 0 then 0 else _) = a * bound act x.sizes by split <;> simp [*]]; simp only [a] at *; omega
  · exact le_add_left (List.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (bound_le h _))
end
theorem total_split (p : Mono → Bool) (l) : total W l = total W (l.filter p) + total W (l.filter (!p ·)) := by rw [total, ← ((List.filter_append_perm p l).map _).sum_eq, List.map_append, List.sum_append]; rfl
theorem beyond_le {cases} (g : Good W cases) (c n d l e) (h : beyond cases c n d l = some e) : total W d ≤ c * total W l + e := by
  induction n generalizing d l e <;> rcases d with _ | ⟨x, d⟩ <;> try first | exact Nat.zero_le _ | cases h
  rename_i n ih; simp only [beyond, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨K, f, r, k, rfl⟩ := h; obtain ⟨s, m, on, act⟩ := g _ K (List.mem_of_find?_eq_some f)
  generalize ho : (fun y : Mono => decide (y.layer = x.layer ∧ y.kinds ⊆ K.1)) = own at k ⊢
  have eq (l : List Mono) : total W (l.filter own) = plain W ((l.filter own).filter (·.kinds ⊆ s.1)) := by
    have : ∀ y ∈ l.filter own, y.layer = x.layer ∧ y.kinds ⊆ K.1 := fun y j => by subst ho; exact of_decide_eq_true (List.mem_filter.1 j).2
    generalize l.filter own = l at this; unfold total plain; induction l with | nil => rfl | cons y l ih => ?_
    obtain ⟨⟨a, b⟩, z⟩ := List.forall_mem_cons.1 this
    have : (∀ k ∈ y.kinds, W ⟨.weight, y.layer, k⟩ [0] = 1) ↔ y.kinds ⊆ s.1 := forall₂_congr fun k j => a ▸ (on k (b j)).symm
    rw [List.map_cons, List.sum_cons, ih z, Mono.val, List.filter_cons]; by_cases u : y.kinds ⊆ s.1 <;> simp [this, u]
  have a := ih _ _ _ k; have b := excess_le act c ((x :: d).filter own).length (((x :: d).filter own).filter (·.kinds ⊆ s.1)) ((l.filter own).filter (·.kinds ⊆ s.1))
  have z := le_foldr_max (List.mem_map_of_mem (f := fun s => excess s.2 c ((x :: d).filter own).length (((x :: d).filter own).filter (·.kinds ⊆ s.1)) ((l.filter own).filter (·.kinds ⊆ s.1))) m)
  rw [total_split own (x :: d), total_split own l, eq, eq l, List.filter_cons_of_neg (p := (!own ·)) (by subst ho; simpa using List.find?_some f), mul_add]; subst ho; dsimp only at *; omega
theorem worth_tidy (k) : worth W (tidy k) = worth W k := ((sorted_perm ..).map _).prod_eq
theorem gate_on {g : Narrow.Gate} {l : List (List Lit)} (h : g.mapM (lits ·.ex) = some l) (t : ∀ x ∈ l.flatten, Lit.True W x) : ∀ b ∈ g, ∀ e, b.ex.val W e = 1 := by
  induction g generalizing l with | nil => nofun | cons b g ih => ?_
  simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨_, p, _, q, rfl⟩ := h
  rw [List.flatten_cons, List.forall_mem_append] at t; exact List.forall_mem_cons.2 ⟨(lits_val · p t.1), ih q t.2⟩
theorem foldr_min_le {x c : ℕ} : ∀ {l : List ℕ}, x ∈ l → l.foldr min c ≤ x
  | _ :: _, h => (List.mem_cons.1 h).elim (fun h => h ▸ min_le_left _ _) fun h => (min_le_right _ _).trans (foldr_min_le h)
theorem joined_holds {facts levers x} (h : ∀ f ∈ facts, Fact.Holds W f) (said : Narrow.Line.Holds levers W.weights x) (bits : ∀ g picks, x = .one g picks → ∀ p ∈ picks, 0 ≤ W.weights 0 p [0] ∧ W.weights 0 p [0] ≤ 1) : ∀ f ∈ joined facts x, f.Holds W := by
  unfold joined; split; swap; · nofun
  rename_i g picks; simp only [List.mem_flatMap, List.mem_filterMap, Option.mem_toList, Option.map_eq_some_iff]
  rintro _ ⟨l, e, f, m, hs, k, rfl⟩
  have under' {p f} (m : f ∈ under facts p) : f.Lean W ∧ (W.weights 0 p [0] = 1 → (∀ x ∈ f.gate, x.True W) → f.True W) := by
    obtain ⟨f, k, rfl⟩ := List.mem_map.1 m; have := h f (List.mem_filter.1 k).1
    exact ⟨this.1, fun o t => this.2 fun x j => (em _).elim (fun (u : x = _) => by subst u; exact ⟨rfl, o⟩) fun u => t x ((List.mem_erase_of_ne u).2 j)⟩
  refine ⟨by obtain ⟨_, j, m⟩ := List.mem_flatten.1 m; obtain ⟨p, -, rfl⟩ := List.mem_map.1 j; exact (under' m).1, fun t => ?_⟩
  rw [List.forall_mem_append] at t
  obtain ⟨p, j, o⟩ : ∃ p ∈ picks, W.weights 0 p [0] = 1 := by
    by_contra! n; have := said fun b m => gate_on (W := ofWeights W.weights) e t.1 b m _
    rw [List.sum_eq_zero (List.forall_mem_map.2 fun p m => by have := bits _ _ rfl p m; have := n p m; omega)] at this; simp [prime_val] at this
  obtain ⟨y, i, u⟩ : ∃ y ∈ hs, List.find? (fun h : Fact => h.gate ⊆ f.gate ∧ (h.masks = f.masks ∨ h.void)) (under facts p) = some y := by
    have := List.mem_map_of_mem (f := under facts) j; generalize picks.map _ = all at k this; clear * - k this
    induction all generalizing hs with | nil => cases this | cons a all ih => ?_
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at k; obtain ⟨_, a, _, q, rfl⟩ := k
    rcases this with _ | ⟨_, z⟩; exacts [⟨_, .head _, a⟩, (ih _ q z).imp fun _ => .imp_left (.tail _)]
  obtain ⟨s, v⟩ := of_decide_eq_true (List.find?_some u :); have z := (under' (List.mem_of_find?_eq_some u)).2 o fun x m => t.2 x (s m)
  have n : ¬ y.void := fun n => by obtain ⟨a, b⟩ := of_decide_eq_true n; simpa [a, b] using z.2
  rw [Fact.True, v.resolve_right n] at z
  exact ⟨(foldr_min_le (List.mem_map_of_mem (List.mem_filter.2 ⟨i, by simpa using n⟩))).trans z.1, z.2.trans (le_foldr_max (List.mem_map_of_mem i))⟩
theorem either_holds {bit facts} (bits : ∀ n, bit n → n.kind = .weight ∧ 0 ≤ W n [0] ∧ W n [0] ≤ 1) (h : ∀ f ∈ facts, Fact.Holds W f) : ∀ f ∈ either bit facts, f.Holds W := by
  refine List.forall_mem_append.2 ⟨?_, h⟩
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨f, ⟨m, -⟩, ⟨⟨_, i, k⟩, _, b⟩, ⟨-, u, rfl⟩, y, e, rfl⟩; obtain ⟨rfl, u⟩ := bits _ u
  refine ⟨(h f m).1, fun t => ?_⟩
  obtain ⟨-, s, v⟩ := of_decide_eq_true (List.find?_some e :)
  by_cases o : W ⟨.weight, i, k⟩ [0] = if b then 1 else 0
  · have z := (h f m).2 fun x j => (em _).elim (fun (c : x = _) => c ▸ ⟨rfl, o⟩) fun c => t x (List.mem_filter.2 ⟨j, decide_eq_true c⟩)
    exact ⟨le_trans (by dsimp only; split_ifs <;> simp) z.1, z.2.trans (le_max_left ..)⟩
  have z := (h y (List.mem_filter.1 (List.mem_of_find?_eq_some e)).1).2 fun x j => (List.mem_cons.1 (s j)).elim (· ▸ ⟨rfl, by dsimp only at u; cases b <;> simp at o ⊢ <;> omega⟩) (t x)
  have n : ¬ y.void := fun n => by obtain ⟨a, b⟩ := of_decide_eq_true n; simpa [a, b] using z.2
  rw [Fact.True, v.resolve_right n] at z
  exact ⟨(if_neg n).trans_le ((min_le_right ..).trans z.1), z.2.trans (le_max_right ..)⟩
theorem short_holds {ms a f} (e : short ms a = some f) (h : ∀ e, Ok e → prime ∣ a.val W e) : f.Holds W := by
  have go {m : Mask} {v : Var} {g} (t : m.axis.top = v.top) (z : (∀ x ∈ g, Lit.True W x) → prime ∣ W m.name [v.top]) : Fact.Holds W ⟨g, [m], 0, v.top, false⟩ := ⟨nofun, fun k => ⟨Nat.zero_le _, (mul_one _).trans_le ((Nat.div_le_self ..).trans
    ((Finset.card_le_card fun j i => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 i; rw [Finset.mem_range] at a ⊢; refine lt_of_le_of_ne (b := v.top) (by omega) fun u => ?_
      have := z k; rw [← u, show W m.name [j] = 1 from b] at this; simp [prime_val] at this).trans_eq (Finset.card_range _)))⟩⟩
  simp only [short] at e
  split at e <;> split at e <;> first | cases e | skip
  all_goals
    obtain ⟨⟨s, two⟩, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨m, k, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨n, t⟩ := of_decide_eq_true (List.find?_some k :)
    simp only [List.cons.injEq, and_true] at s; obtain ⟨rfl, rfl, rfl, rfl⟩ := s; refine go t fun g => ?_
    have := h _ (ok_zero.update (le_refl (Var.top ‹Var›))); rw [n]
  · obtain ⟨a, b⟩ := g _ (.head _); rw [← a] at b; simpa [Ex.val, show W _ [0] = 0 from b, show Var.top ‹Var› ≠ 0 by omega, show Var.top ‹Var› ≠ 1 by omega] using this
  simpa [Ex.val, show Var.top ‹Var› ≠ 0 by omega, show Var.top ‹Var› ≠ 1 by omega] using this
theorem bits_in {once} (hold : Rules.Hold once W) (n) (h : (bitsIn once).contains n) : n.kind = .weight ∧ 0 ≤ W n [0] ∧ W n [0] ≤ 1 := by
  obtain ⟨q, m, e⟩ := List.mem_filterMap.1 (by simpa only [bitsIn, Std.HashSet.contains_ofList, List.contains_iff_mem] using h); obtain ⟨⟨a, b, c⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  have := (hold _ ok_zero).within q m; have z := vals_le (e := fun _ => 0) ok_zero (b ▸ List.forall₂_refl _ : List.Forall₂ (· ≤ ·) (q.2.1.map Ix.top) [0])
  generalize vals _ _ = l at this z; obtain _ | ⟨z, ⟨⟩⟩ := z; cases Nat.le_zero.1 z; exact ⟨a, by simpa [c] using this⟩
variable [Depth] {fs : List Family}
section
variable {ms : ℕ → List Mask} {sw : ℕ → List String} (C : Countable fs W.weights) (K : ∀ i, ∀ m ∈ bytes :: ms i, m ∈ masks fs)
include C K
theorem mask_run {n m} (h : maskAt ms n = some m) : (n = ⟨.weight, m.layer, m.key⟩ ∧ m ∈ masks fs) ∧ ∀ j ≤ m.coarse.top, W ⟨.weight, m.layer, m.key⟩ [j] = if j < live W m then 1 else 0 :=
  have k := K _ _ (List.mem_of_find?_eq_some h); ⟨⟨of_decide_eq_true (List.find?_some h :), k⟩, (C.1 m k).2⟩
theorem factOf_holds {l} (h : ¬ ∀ x ∈ l, Lit.True W x) : (factOf ms l).Holds W := by
  unfold factOf; cases e : List.findSome? _ l; · exact ⟨nofun, (absurd · h)⟩
  obtain ⟨⟨n, j, b⟩, -, e'⟩ := List.exists_of_findSome?_eq_some e; obtain ⟨m, u, rfl⟩ := Option.map_eq_some_iff.1 e'; obtain ⟨e, le⟩ := Option.filter_eq_some_iff.1 u
  obtain ⟨⟨rfl, -⟩, r⟩ := mask_run C K e; have := r j (of_decide_eq_true le); have := live_le (W := W) m
  refine ⟨nofun, fun t => by_contra fun n => h fun x i => (em _).elim (fun (u : x = _) => u ▸ ⟨rfl, ?_⟩) fun u => t x ((List.mem_erase_of_ne u).2 i)⟩
  cases b <;> simp [Fact.True] at n ⊢ <;> split_ifs at * <;> omega
theorem asked_le (t : List Lots.Count) : (t.map (·.of W)).prod ≤ (asked ms sw t).val W := by
  refine le_of_le_of_eq (b := (t.foldr (times ms sw) ⟨1, 0, [], []⟩).val W) ?_ (by simp only [asked, Mono.val, worth_tidy])
  induction t with | nil => simp [Mono.val, worth] | cons x t ih => ?_
  rw [List.map_cons, List.prod_cons, List.foldr_cons]; refine (Nat.mul_le_mul_left _ ih).trans ?_; generalize List.foldr _ _ t = u
  have all : x.of W ≤ x.top + 1 := List.countP_le_length.trans_eq List.length_range
  have wide : x.of W * u.val W ≤ Mono.val W { u with coef := (x.top + 1) * u.coef } := by unfold Mono.val; split_ifs; exacts [(Nat.mul_le_mul_right _ all).trans_eq (mul_assoc ..).symm, le_rfl]
  unfold times; split; · exact wide
  rename_i n e; split_ifs with z y; swap; · exact (Nat.mul_le_mul_right _ all).trans_eq (by simp [z])
  · obtain ⟨_, i, k⟩ := n; obtain ⟨a, rfl, -, b⟩ := y; by_cases o : W ⟨.weight, i, k⟩ [0] = 1 <;> rcases b with b | rfl <;> simp [Lots.Count.of, Mono.val, *]
  split; swap; · exact wide
  rename_i m f; obtain ⟨f, y⟩ := Option.filter_eq_some_iff.1 f; obtain ⟨a, b, c⟩ := of_decide_eq_true y; obtain ⟨⟨rfl, -⟩, r⟩ := mask_run C K f
  have : x.of W ≤ Budget.up (live W m) x.step := by
    rw [Lots.Count.of, List.countP_eq_length_filter, ← List.length_range (n := Budget.up ..)]
    refine (List.subperm_of_subset (List.nodup_range.filter _) fun i j => List.mem_range.2 ?_).length_le
    obtain ⟨j, o⟩ := List.mem_filter.1 j; have := r _ ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (List.mem_range.1 j))).trans c)
    rw [Budget.up, Nat.lt_div_iff_mul_lt b, mul_comm]; simp [e, a, this] at o; omega
  unfold Mono.val; split_ifs; exacts [(Nat.mul_le_mul_right _ this).trans_eq (mul_left_comm ..), le_rfl]
omit K in
theorem grains_val {m} (k : m ∈ masks fs) (e) : (grains m).val (ofWeights W.weights) e = live W m := (Mask.val_upper (W := ofWeights W.weights) one_pos (C.1 m k).1 (C.1 m k).2).trans (by simp [Budget.up])
theorem sizeOf_val {l s} (h : sizeOf ms l = some s) : (∀ m ∈ s.2, m ∈ masks fs) ∧ ((∀ x ∈ s.1, Lit.True W x) → (l.map (·.val W.weights)).prod = (s.2.map (live W)).prod) := by
  induction l generalizing s with | nil => cases h; simp | cons x l ih => ?_
  obtain ⟨r, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, v⟩ := ih a; split at h
  · rename_i m f; cases h; obtain ⟨f, y⟩ := Option.filter_eq_some_iff.1 f; obtain ⟨_, -, f⟩ := Option.bind_eq_some_iff.1 f; have k := (mask_run C K f).1.2
    exact ⟨List.forall_mem_cons.2 ⟨k, u⟩, fun t => by rw [List.map_cons, List.prod_cons, v t, Narrow.Word.val, of_decide_eq_true y, grains_val C k]; simp⟩
  obtain ⟨_, f, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨u, fun t => by rw [List.forall_mem_append] at t; rw [List.map_cons, List.prod_cons, v t.2, Narrow.Word.val, lits_val (W := ofWeights W.weights) _ f t.1, one_mul]⟩
theorem bounding_holds {lean : Bool} {g a low high f} (L : lean → Lean fs W.weights) (e : bounding ms lean g a low high = some f) (h : Narrow.On W.weights g → high < 2 ^ 99 → 0 ≤ a.val W.weights → a.val W.weights < 2 ^ 99 → low ≤ a.val W.weights ∧ a.val W.weights ≤ high) : f.Holds W := by
  obtain ⟨l, k, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨⟨pos, small⟩, e⟩ := Option.ite_none_right_eq_some.1 e
  replace h t := h (fun b m => gate_on (W := ofWeights W.weights) k t b m _) small
  rcases (Option.orElse_eq_some ..).1 e with e | ⟨-, e⟩ <;> obtain ⟨s, u, rfl⟩ := Option.map_eq_some_iff.1 e <;> obtain ⟨e, y⟩ := Option.filter_eq_some_iff.1 u <;> replace y := of_decide_eq_true y
  · simp only [Option.bind_eq_some_iff] at e; obtain ⟨_, -, _, -, e⟩ := e; obtain ⟨⟨-, i⟩, r⟩ := mask_run C K e
    have v : a.val W.weights = a.unit * (live W s + 1 - if 0 < live W s then 1 else 0) := by
      rw [Narrow.Size.val, show a.words.map (·.val W.weights) = (a.words.map (·.ex)).map (·.val (ofWeights W.weights) 0) from by rw [List.map_map]; rfl, y.1, ← r 0 (Nat.zero_le _)]; simp [grains_val C i, Mask.raw]; exact .inl rfl
    refine ⟨nofun, fun t => ⟨Nat.zero_le _, (Nat.le_div_iff_mul_le pos).2 ?_⟩⟩
    have := Nat.mul_le_mul_left a.unit (live_le (W := W) s); replace y := y.2; replace h := h t; rw [v] at h; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    split_ifs at h with z; swap; · simp [Nat.eq_zero_of_not_pos z]
    rw [add_sub_cancel_right, ← Nat.cast_mul] at h; rw [mul_comm]; rw [mul_add] at this y; omega
  obtain ⟨u, v⟩ := sizeOf_val C K e
  refine ⟨fun z a b (q : s.2 = _) => have z := of_decide_eq_true z; L z.1 a (u _ (q ▸ .head _)) b (u _ (q ▸ .tail _ (.head _))) (q ▸ z.2), fun t => ?_⟩
  rw [List.forall_mem_append] at t; replace h := h t.1; rw [Narrow.Size.val, v t.2, ← Nat.cast_mul] at h
  have := Nat.mul_le_mul_left a.unit (List.prod_le_prod' (l := s.2) fun m _ => live_le (W := W) m)
  exact ⟨Nat.div_le_of_le_mul (by dsimp only at *; omega), (Nat.le_div_iff_mul_le pos).2 (by rw [mul_comm]; dsimp only at *; omega)⟩
theorem facts_hold {lean : Bool} {once levers lines F} (L : lean → Lean fs W.weights) (ch : Chosen fs W.weights F) (hold : Rules.Hold once W) (said : Narrow.Hold levers W.weights lines) : ∀ f ∈ factsOf fs lean ms once lines, f.Holds W := by
  refine List.foldrRecOn (motive := fun l => ∀ f ∈ l, Fact.Holds W f) _ _ ?_ fun l h x m => List.forall_mem_append.2 ⟨joined_holds h (said x (List.mem_filter.1 m).1) ?_, h⟩; swap
  · rintro g picks rfl p j; obtain ⟨y, i, e⟩ := List.mem_filterMap.1 (of_decide_eq_true (List.mem_filter.1 m).2 j); split at e <;> cases e
    exact (said _ i).imp_left (Int.natCast_nonneg _).trans
  refine either_holds (bits_in hold) (either_holds (bits_in hold) ?_)
  have none {a l} (e : lits (match a with | .add (.leaf n [.on [_]]) (.num 0) => .leaf n [.num 0] | _ => a) = some l) (m : a ∈ once.zero) (t : ∀ x ∈ l, Lit.True W x) : False := by
    have z := (hold _ ok_zero).zero a m; have := lits_val (fun _ => 0) e t; split at this <;> simp_all [prime_val, Ex.val]
  simp only [List.forall_mem_append, List.forall_mem_map, List.mem_filterMap, List.mem_filter, lineFacts]
  refine ⟨⟨⟨⟨fun f ⟨a, m, e⟩ => short_holds e fun e he => (hold e he).zero a m, fun l ⟨⟨a, m, e⟩, _⟩ => ⟨nofun, (none e m · |>.elim)⟩⟩, fun G m => ⟨nofun, fun t => ⟨Nat.zero_le _, ?_⟩⟩⟩, fun l ⟨a, m, e⟩ => factOf_holds C K (none e m)⟩, fun f ⟨x, m, e⟩ => ?_⟩
  · obtain rfl := (ch.others G m).resolve_right fun z => zero_ne_one (z.symm.trans (t _ (.head _)).2)
    refine (mul_one _).trans_le ((Nat.div_le_self ..).trans ((Finset.card_le_card fun j k => ?_).trans_eq (Finset.card_range _)))
    obtain ⟨a, b⟩ := Finset.mem_filter.1 k; have := b.symm.trans (ch.bytes j (Nat.le_of_lt_succ (Finset.mem_range.1 a))); simpa using this
  have s := said x m; split at e
  · obtain ⟨l, k, rfl⟩ := Option.map_eq_some_iff.1 e; exact factOf_holds C K fun t => s fun b m => gate_on (W := ofWeights W.weights) k t b m _
  · exact bounding_holds C K L e fun o _ a b => ⟨a, s o (by rw [abs_le]; omega)⟩
  · exact bounding_holds C K L e fun o _ a b => by have := zero_of_le (s o); simp only [Narrow.Size.val, List.map_nil, List.prod_nil, mul_one] at *; omega
  · obtain ⟨y, i, e⟩ := List.exists_of_findSome?_eq_some e; split at e; swap; · cases e
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e; have k : _ ∧ _ := said _ i
    refine bounding_holds C K L e' fun o _ a b => ?_
    have d := zero_of_le (s o); generalize Narrow.Size.val _ _ = v at d a b ⊢; simp only [Narrow.Size.val, List.map, List.prod_cons, List.prod_nil, mul_one, Narrow.own_val] at d; rename_i step _ _ low _ _ _
    have := mul_le_mul_of_nonneg_left k.1 (Int.natCast_nonneg step); have := mul_le_mul_of_nonneg_left k.2 (Int.natCast_nonneg step); zify at *; have := mul_nonneg (Int.natCast_nonneg step) (Int.natCast_nonneg low); omega
  cases e
end
theorem truth_true {F G : Family} (ch : Chosen fs W.weights F) (m : G ∈ fs) {i keys s} (hi : i ≤ layers) (bit : ∀ k ∈ keys, W ⟨.weight, i, k⟩ [0] = 0 ∨ W ⟨.weight, i, k⟩ [0] = 1) (on : ∀ k ∈ keys, k ∈ s ↔ W ⟨.weight, i, k⟩ [0] = 1)
    (whole) (u : whole ∈ s → whole = G.key G.whole ∧ whole ∈ keys) (x) (h : truth (F.key "family") (switches fs 0) i whole keys s x) : x.True W := by
  have up : F.on 0 W.weights "family" = 1 := by simpa [Family.lead] using ch.deep.2 0 (Nat.zero_le _)
  obtain ⟨⟨_, j, k⟩, _, b⟩ := x; obtain ⟨⟨rfl, rfl⟩, h'⟩ := of_decide_eq_true h; clear h; have h := h'; clear h'; refine ⟨rfl, ?_⟩; dsimp only at h ⊢
  split_ifs at h with z
  · obtain ⟨a, e⟩ := h; subst z; obtain ⟨H, n, rfl⟩ := List.mem_map.1 a
    cases b; exacts [(ch.others H n).resolve_left fun y => of_decide_eq_false e (y ▸ rfl), by rw [of_decide_eq_true e]; exact up]
  rcases h with ⟨rfl, a, e⟩ | ⟨lt, rfl, rfl, a⟩; · cases b; exacts [(bit k a).resolve_right fun y => of_decide_eq_false e ((on k a).2 y), (on k a).1 (of_decide_eq_true e)]
  obtain ⟨rfl, y⟩ := u a; have o := (on _ y).1 a; have l (n) (h : n ≠ 0) : G.lead n = G.whole := if_neg h
  have := (ch.tidy G m).lead i hi; rw [l i (by omega), show G.on i W.weights G.whole = 1 from o] at this
  obtain rfl := (ch.others G m).resolve_right (by omega); have a := ch.deep.2 i hi; have b := ch.deep.2 j (by omega)
  rw [l _ (by omega)] at a b; rw [show G.on i W.weights G.whole = 1 from o] at a; exact b.trans (if_pos (by split_ifs at a <;> omega))
omit [Depth] in
theorem active_some {facts t} (s) (h : ∀ f ∈ facts, Fact.Holds W f) (k : ∀ x, t x → x.True W) : ∃ act, active facts t s = some (s, act) ∧ ∀ f ∈ act, f.Lean W ∧ f.True W := by
  have a f (m : f ∈ facts.filter (·.gate.all t)) : f.Lean W ∧ f.True W := have m := List.mem_filter.1 m; (h f m.1).imp_right (· fun x j => k x (List.all_eq_true.1 m.2 x j))
  refine ⟨_, if_neg fun v => ?_, a⟩; obtain ⟨f, m, v⟩ := List.any_eq_true.1 v; obtain ⟨x, y⟩ := of_decide_eq_true v; simpa [x, y] using (a f m).2.2
theorem cases_good {facts F} (ch : Chosen fs W.weights F) (h : ∀ f ∈ facts, Fact.Holds W f) : Good W (casesAt fs (fs.map fun G => (G.key G.whole, keysOf G, states G)) facts (F.key "family")) := fun i K m => by
  unfold casesAt at m; dsimp only at m; split_ifs at m with z lt; swap; · cases m
  · obtain rfl := List.mem_singleton.1 m; subst z
    have t := truth_true ch ch.mem (keys := []) (s := []) (Nat.zero_le _) nofun nofun "" nofun
    obtain ⟨act, e, a⟩ := active_some [F.key "family"] h t
    refine ⟨_, Option.mem_toList.2 e, fun k j => ?_, a⟩
    have := (t (⟨.weight, 0, k⟩, 0, decide (k = F.key "family")) (by simp [truth, j])).2; by_cases e : k = F.key "family" <;> simp_all
  simp only [List.map_map, List.mem_map] at m; obtain ⟨G, m, rfl⟩ := m; obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z; have T := ch.tidy G m
  have part q (j : q ∈ G.parts) := T.parts i (by omega) q j
  have bit k (j : k ∈ keysOf G) : W ⟨.weight, i + 1, k⟩ [0] = 0 ∨ W ⟨.weight, i + 1, k⟩ [0] = 1 := by
    obtain ⟨x, y, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 j); obtain rfl | y := List.mem_cons.1 y; · exact (T.lead (i + 1) (by omega)).imp_right And.left
    obtain ⟨q, a, b⟩ := List.mem_flatMap.1 y; exact (part q a).2 x b
  have mem {k} (j : k ∈ G.whole :: G.parts.flatMap (·.2)) : G.key k ∈ keysOf G := List.mem_dedup.2 (List.mem_map_of_mem j)
  have on k (j : k ∈ keysOf G) : k ∈ (keysOf G).filter (W ⟨.weight, i + 1, ·⟩ [0] = 1) ↔ W ⟨.weight, i + 1, k⟩ [0] = 1 := by simp [j]
  obtain ⟨act, e, a⟩ := active_some _ (fun f j => h f (List.mem_filter.1 j).1) (truth_true ch m (by omega) bit on _ fun _ => ⟨rfl, mem (.head _)⟩)
  refine ⟨_, List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨List.mem_sublists.2 List.filter_sublist, List.all_eq_true.2 fun q j => decide_eq_true fun hq => ?_⟩, e⟩, on, a⟩
  have k {x} (y : x ∈ q.2) := on _ (mem (.tail _ (List.mem_flatMap.2 ⟨q, j, y⟩)))
  have : ∀ l ⊆ q.2, (l.map (G.on (i + 1) W.weights)).sum = l.countP (G.key · ∈ (keysOf G).filter (W ⟨.weight, i + 1, ·⟩ [0] = 1)) := fun l s => by
    induction l with | nil => rfl | cons x l ih => ?_
    rw [List.map_cons, List.sum_cons, ih (List.subset_of_cons_subset s), List.countP_cons]; simp only [k (s (.head _))]
    rcases (part q j).2 x (s (.head _)) with o | o <;> rw [o] <;> simp [show W _ _ = _ from o, add_comm]
  have := (part q j).1.trans (this _ fun _ => id); simp only [on _ hq]
  rcases bit _ hq with o | o <;> rw [show G.on (i + 1) W.weights q.1 = _ from o] at this <;> simp only [o, zero_ne_one, if_true, if_false] <;> omega
theorem paid_le {ms} (K : ∀ i ≤ layers, ms i = masksAt fs i) {l : List (ℕ × Cost)} (h : ∀ q ∈ l, q.1 < layers ∧ offered fs q.1 q.2.kind) : total W (l.filterMap (paid ms)) ≤ (l.map fun q => q.2.at (counted fs W.weights) q.1).sum := by
  induction l with | nil => rfl | cons q l ih => ?_
  obtain ⟨⟨a, b⟩, h⟩ := List.forall_mem_cons.1 h; rw [List.filterMap_cons, List.map_cons, List.sum_cons]; split; · exact le_add_left (ih h)
  rename_i x e; refine Nat.add_le_add (le_of_eq ?_) (ih h); obtain ⟨s, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have : worth W s = (q.2.sizes.map fun y => Budget.up ((counted fs W.weights).size q.1 q.2.kind y.1) y.2).prod := by
    generalize q.2.sizes = z at e'; clear e; induction z generalizing s with | nil => cases e'; rfl | cons y z ih => ?_
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at e'; obtain ⟨_, ⟨m, u, rfl⟩, _, v, rfl⟩ := e'
    rw [maskIn, K _ (by split <;> omega)] at u; rw [List.map_cons, List.prod_cons, ← ih _ v]; simp only [counted, maskOf, maskIn, u]; rfl
  unfold Cost.at; rw [← this]; split_ifs with z <;> simp_all [Mono.val, worth_tidy, counted, World.weights]
/-- **All demands are met.** -/
theorem met {bounds once levers lines demands} (c : faults fs bounds once lines demands = []) (ok : ok fs) (h : (common fs).Passes [] W.weights) (hold : once.Hold W) (said : Narrow.Hold levers W.weights lines)
    (keeps : Keeps layers bounds (counted fs W.weights)) (lean : bounds = [] → Lean fs W.weights) : ∀ d ∈ demands, d.Met W := fun d m => by
  have same {α : Type} (f : ℕ → α) (n) : stored ((Array.range n).map f) f = f := funext fun i => by by_cases h : i < n <;> simp [stored, h]
  have cut {α : Type} (f : ℕ → List α) (i) : stored ((Array.range (layers + 1)).map f) (fun _ => []) i = if i ≤ layers then f i else [] := by by_cases h : i ≤ layers <;> simp [stored, h]
  obtain ⟨F, ch⟩ := chosen ok h; have C := countable ok h
  simp only [faults, parAll, List.map_map, same, List.flatten_eq_nil_iff, List.forall_mem_map, Function.comp_apply, Task.spawn] at c
  replace c := c F ch.mem; generalize hms : stored (Array.map (masksAt fs) _) _ = ms at c
  have K i : ∀ m ∈ bytes :: ms i, m ∈ masks fs := List.forall_mem_cons.2 ⟨.tail _ (.head _), fun x j => by
    rw [← hms, cut] at j; split_ifs at j; swap; · cases j
    obtain rfl | j := List.mem_cons.1 j; exacts [.head _, .tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), j⟩))]⟩
  have good := cases_good ch (facts_hold (lean := bounds.isEmpty) C K (fun e => lean (List.isEmpty_iff.1 e)) ch hold said)
  generalize hf : casesAt fs _ _ _ = f at c good
  have first : f 0 ≠ [] := hf ▸ List.cons_ne_nil _ _
  generalize hc : stored (Array.map f _) _ = cases at c
  have g : Good W cases := fun i k j => by rw [← hc, cut] at j; split_ifs at j; exacts [good i k j, nomatch j]
  rw [if_neg fun z => by
    rw [← hc, cut, if_pos (Nat.zero_le _)] at z; obtain ⟨k, j⟩ := List.exists_mem_of_ne_nil _ first; obtain ⟨s, y, -⟩ := good 0 k j; rw [of_decide_eq_true (List.all_eq_true.1 z k j)] at y; cases y] at c
  simp only [par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq] at c
  obtain ⟨l, j, e, b, le⟩ := c d m; have := beyond_le g _ _ _ _ _ b
  have z : total W l.1 ≤ l.2.1 := by
    obtain rfl | j : l = _ ∨ l ∈ _ := (List.mem_append.1 j).elim (fun j => .inr (List.mem_filter.1 (List.mem_filter.1 j).1).1) fun j => (List.mem_cons.1 j).imp_right fun j => (List.mem_filter.1 j).1; · rfl
    obtain ⟨x, y, rfl⟩ := List.mem_map.1 j
    exact (paid_le (fun i hi => by rw [← hms, cut, if_pos hi]) fun q k => (line_ok y q k).imp_right And.right).trans (keeps_iff.1 keeps x y)
  refine le_trans ?_ (this.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _).trans le))
  rw [total, List.map_map]; exact List.sum_le_sum fun t _ => asked_le C K t
end KL.Menu.Afford
