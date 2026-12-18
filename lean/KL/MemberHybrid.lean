-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybrid.lean: a network of int_hybrid in bounds is laid in a class's tensors, and what a class's tensors hold is in bounds. -/
import KL.MemberHybridForms
import KL.MemberEnds
namespace KL.Eval.Hybrid
open Finset Allow.HybridFormat Allow.ClassFormat
open Conditions (Everywhere live)
open Conditions.Hybrid (Sizes ranges Allows)
export Conditions.Hybrid (sizes)
export Allow.HybridFormat (sizesOf)
export Super.Hybrid (lit)
open Nemotron (Layer)
open Spec (Tensors)
open Menu (Depth layers tokens Has Outer Owed Off lone' owner Mask begins)
open Super.Hybrid (Shape key family)
def Tag.names : Tag → List String | .mamba h => ["state_space", if h then "wide" else "narrow"] | .attention => ["layer", "attention"] | .moe t => ["layer", "experts", if t then "three_bytes" else "two_bytes"]
/-- The switches that are on. -/
def kinds (l : List Block) : List String := (if l.length = 1 then ["through"] else []) ++ l.flatMap (·.kind.tag.names)
def allKinds : List String := ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]
def pieces (l : List Block) : ℕ := if "three_bytes" ∈ kinds l then 3 else if "two_bytes" ∈ kinds l then 2 else 0
def switchWords (l : List Block) : List (String × (List ℕ → ℤ)) := ("mask/bytes", leading (pieces l)) :: ("mask/bytes*", leading (pieces l)) :: allKinds.map fun k => ("mask/super/" ++ k, lone' (if k ∈ kinds l then 1 else 0))
variable (Z : Sizes)
def layerOf (l : List Block) : Layer := fun k => ((l.flatMap (·.entries Z)).find? (·.1.key = k)).elim 0 fun e => e.1.laid e.2
def Formed (l : List Block) : Prop := l = [] ∨ l.map (fun b : Block => b.kind matches .mamba2 _) ∈ [[false], [true, false]]
variable [Depth] (N : Network scheme)
def counts : List (String × ℕ × ℕ) := [("group", Z.groups, 1), ("member0", Z.heads, 2), ("query0", Z.queries, 4), ("key_head", Z.keyHeads, 1), ("pick", Z.picks, 1), ("expert", Z.experts, 1), ("m0", Z.neurons, Depth.grain), ("s0", Z.shared, 256)]
def scalars (ε : ℤ) : List (String × ℤ) := [("start_count", Z.width), ("start_epsilon/low", ε % 2 ^ 48), ("start_epsilon/high", ε / 2 ^ 48), ("group_epsilon", Z.ε)]
def modelWords (ε : ℤ) : List (String × (List ℕ → ℤ)) := ("mask/super/family", lone' 1) :: (scalars Z ε).map (fun x => ("model/super/" ++ x.1, lone' x.2)) ++
  (counts Z).flatMap fun x => [("mask/" ++ x.1 ++ "*", leading x.2.1), ("mask/" ++ x.1, leading (x.2.1 / x.2.2))]
def layerAt (i : ℕ) : List Block := N.layers.getD i []
/-- **The family's tensors.** -/
def own : Tensors := fun i k => if 256 < i then layerOf Z (layerAt N (i - 257)) k else ((if i = 0 then modelWords Z (Ends.eps N.ends) else switchWords (layerAt N (i - 1))).lookup k).getD 0
def outer (κ : ℤ) : Outer := let E : Ends := N.ends; .of N.layers.length E.d_model 3 91 45 0 κ E.scale (E.embedding · ·) (E.head · ·) E.unused
def neurons : ℕ := 8192 / Depth.grain * Depth.grain - 1
def cutRooms : Sizes := ⟨8192, 8, 16, 16, 32, 64, 0, neurons + 1, 8192, 0⟩
/-- The masks' sizes keep rooms and grains. Those of kinds that the network lacks are free. -/
structure Roomy : Prop where
  under : Under Z cutRooms
  picks : Z.picks ≤ Depth.picks.1
  steps : ∀ x ∈ counts Z, 0 < x.2.2 ∧ x.2.2 ∣ x.2.1
  eps : Z.ε ∈ Set.Ico (2 ^ 20) (2 ^ 33)
structure Fits : Prop extends Roomy Z where
  (vocab : Ends.vocab N.ends = tokens) (depth : N.layers.length ≤ layers) (width : Ends.d_model N.ends = Z.width)
  sized : ∀ b ∈ N.layers.flatten, Kind.Has Z (Block.kind b)
  stepped : 512 ∣ Z.width ∧ ∀ b ∈ N.layers.flatten, Block.kind b matches .mamba2 _ → 8192 < Ends.context N.ends → Z.groups = 8
variable {Z N} {l : List Block} {y w : Tensors} {i : ℕ}
section
omit [Depth]
theorem lookup_of {α} {x : String × α} : ∀ {T : List (String × α)}, (T.map (·.1)).Nodup → x ∈ T → T.lookup x.1 = some x.2
  | (k, f) :: T, n, m => by
    rcases List.mem_cons.1 m with rfl | m; · simp
    have : x.1 ≠ k := fun e => (List.nodup_cons.1 n).1 (List.mem_map.2 ⟨x, m, e⟩)
    rw [List.lookup_cons, beq_false_of_ne this]; exact lookup_of n.of_cons m
theorem Formed.cases (h : Formed l) : l = [] ∨ ∃ b : Block, (b.kind.tag = .attention ∨ ∃ t, b.kind.tag = .moe t) ∧ (l = [b] ∨ ∃ a : Block, ∃ h, a.kind.tag = .mamba h ∧ l = [a, b]) := by
  refine h.imp_right fun h => ?_
  have k (b : Block) (e : (b.kind matches .mamba2 _) = false) : b.kind.tag = .attention ∨ ∃ t, b.kind.tag = .moe t := by obtain ⟨_ | _ | _, _⟩ := b; exacts [(nomatch e), .inl rfl, .inr ⟨_, rfl⟩]
  obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := l <;> simp only [List.map, List.mem_cons, List.cons.injEq, reduceCtorEq, List.not_mem_nil, and_false, or_false, false_or, and_true] at h
  · exact ⟨a, k a h, .inl rfl⟩
  · obtain ⟨_ | _ | _, _⟩ := a; exacts [⟨b, k b h.2, .inr ⟨_, _, rfl, rfl⟩⟩, (nomatch h.1), nomatch h.1]
theorem layerOf_at (h : Formed l) : ∀ b ∈ l, ∀ e ∈ b.entries Z, layerOf Z l e.1.key = e.1.laid e.2 := fun b m e k => by
  have keys (b : Block) : (b.entries Z).map (·.1.key) = (b.kind.tag.forms widest).map (·.key) := by obtain ⟨_ | _ | _, _⟩ := b <;> rfl
  have n : ((l.flatMap (·.entries Z)).map (·.1.key)).Nodup := by
    obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := h.cases <;> simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, keys, *] <;> decide +kernel
  have m := List.mem_flatMap.2 ⟨b, m, k⟩
  unfold layerOf; cases f : List.find? _ _; · simpa using List.find?_eq_none.1 f e m
  rw [List.inj_on_of_nodup_map n (List.mem_of_find?_eq_some f) m (of_decide_eq_true (List.find?_some f :))]; rfl
theorem layerOf_live {k x} (h : layerOf Z l k x ≠ 0) : ∃ b ∈ l, ∃ f ∈ b.kind.tag.forms Z, f.key = k ∧ List.Forall₂ (· < ·) x f.sizes := by
  unfold layerOf at h; cases f : List.find? _ _ <;> rw [f] at h; · exact absurd rfl h
  obtain ⟨b, m, e⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
  exact ⟨b, m, _, (List.of_mem_zip e).1, of_decide_eq_true (List.find?_some f :), by_contra fun c => h (if_neg c)⟩
theorem live_leading {n m} (h : n ≤ m) : live (leading n) m = n := by rw [live, Nat.count_eq_card_filter_range]; exact Menu.card_run h fun _ _ => by simp [leading]
theorem layer_eq (far S) : layer far S (@sizesOf S).width y i = ((if lit y i "through" then [] else [Tag.mamba (lit y i "wide")]) ++ [if lit y i "attention" then Tag.attention else .moe (lit y i "three_bytes")]).map (Tag.read (@sizesOf S) far (y (256 + i))) := by
  unfold layer last; split <;> split <;> rfl
end
theorem few_neurons : neurons + 1 ≤ 8192 := by have := Nat.div_mul_le_self 8192 Depth.grain; unfold neurons; omega
theorem cut_under : Under cutRooms widest := by have := few_neurons; simp [Under, cutRooms, widest]; omega
theorem cut_inside {t : Tag} (u : Under Z cutRooms) {f} (m : f ∈ t.forms Z) {x} (h : List.Forall₂ (· < ·) x f.sizes) : f.key ≠ "*" ∧ ∀ q, (f.key, q) ∈ cuts → x.getD q.1 0 ≤ q.2 := by
  obtain ⟨g, a, b, -, d⟩ := Tag.under u f m
  have k : ∀ g ∈ everyForm cutRooms, g.key ≠ "*" ∧ ∀ q, (g.key, q) ∈ cuts → g.sizes[q.1]? = some (q.2 + 1) := fun g m => by
    refine (show _ ∧ ∀ q, _ → _ from ?_).imp_right fun h q m => h q (cuts_are m); revert g
    simp [everyForm, mambaForms, attentionForms, moeForms, closing, cutRooms, Super.Mamba.last, neurons]
  refine b ▸ (k g a).imp_right fun k q m => ?_
  obtain ⟨p, e⟩ := List.getElem?_eq_some_iff.1 (k q m); have h := lt_le h d
  have := h.get (h.length_eq ▸ p) p; rw [List.getD_eq_getElem _ _ (h.length_eq ▸ p)]; simp only [List.get_eq_getElem, e] at this; omega
theorem plain_keys (c : Cuts y w) (i) : ∀ k ∈ "mask/d0*" :: "mask/bytes*" :: (scalars cutRooms 0).map ("model/super/" ++ ·.1) ++ ("family" :: allKinds).map ("mask/super/" ++ ·), y i k = w i k := fun k m => funext fun x => by
  refine (c i k x (by revert k; simp [scalars, allKinds])).1 fun q n => absurd (cuts_are n) ?_
  clear n; revert k; simp [scalars, allKinds]
theorem super_masks (i) : let all : List Mask := [⟨0, "mask/group", ⟨7, 8⟩, 1⟩, ⟨0, "mask/member0", ⟨15, 9⟩, 2⟩, ⟨0, "mask/query0", ⟨15, 17⟩, 4⟩, ⟨0, "mask/key_head", ⟨31, 16⟩, 1⟩, ⟨0, "mask/pick", ⟨Depth.picks.2 - 1, 23⟩, 1⟩,
      ⟨0, "mask/expert", ⟨63, 22⟩, 1⟩, ⟨0, "mask/m0", ⟨neurons, 24⟩, Depth.grain⟩, ⟨0, "mask/s0", ⟨8191, 25⟩, 256⟩]
    Menu.super.masks 0 = all ∧ Menu.super.masks (i + 1) = [⟨i + 1, "mask/bytes", ⟨2, 37⟩, 1⟩] ∧
    Menu.super.needs i = ["layer", "state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip (Menu.wide :: all) := by
  have k (m : Mask) (h : m.key ≠ "") : m.inParts Menu.pickParts = [{ m with axis := if m.axis = ⟨31, 23⟩ then ⟨Depth.picks.2 - 1, 23⟩ else m.axis }] := by
    rw [Mask.inParts, if_neg fun e => h (by simpa [Mask.name, Menu.pickParts, Menu.Family.placing] using (of_decide_eq_true e).2)]
    by_cases p : Depth.picks.2 - 1 = 31 <;> by_cases q : m.axis = ⟨31, 23⟩ <;> simp [Menu.Parts.short, Menu.pickParts, Menu.Family.placing, p, q, eq_comm (b := m.axis)]
  let all : List Mask := [⟨0, "mask/group", ⟨7, 8⟩, 1⟩, ⟨0, "mask/member0", ⟨15, 9⟩, 2⟩, ⟨0, "mask/query0", ⟨15, 17⟩, 4⟩, ⟨0, "mask/key_head", ⟨31, 16⟩, 1⟩, ⟨0, "mask/pick", ⟨31, 23⟩, 1⟩,
      ⟨0, "mask/expert", ⟨63, 22⟩, 1⟩, ⟨0, "mask/m0", ⟨neurons, 24⟩, Depth.grain⟩, ⟨0, "mask/s0", ⟨8191, 25⟩, 256⟩]
  have a : Menu.leaner.masks 0 = all := by with_unfolding_all rfl
  have b : Menu.leaner.masks (i + 1) = [⟨i + 1, "mask/bytes", ⟨2, 37⟩, 1⟩] := by with_unfolding_all rfl
  have c : Menu.leaner.needs i = ["layer", "state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip (Menu.wide :: all) := by with_unfolding_all rfl
  simp [Menu.super, Menu.Family.inParts.eq_1 Menu.pickParts, a, b, c, all, k, Menu.wide, Menu.channel]
theorem picks_le : Depth.picks.1 ≤ Depth.picks.2 ∧ Depth.picks.2 ≤ 32 := by unfold Depth.picks; split <;> simp <;> omega
omit [Depth] in
theorem key_is (k) : key k = "mask/super/" ++ k := by unfold key; simp only [String.reduceAppend]

/-! ## From the format -/
theorem seen_few {k t n} (h : k ≠ "*" ∧ (0, t) ∈ rooms k) : live (seen w 0 k) n ≤ t + 1 := by
  rw [live, Nat.count_eq_card_filter_range]
  refine (card_le_card fun j m => mem_range.2 (by_contra fun c => ?_)).trans_eq (card_range _)
  have := (mem_filter.1 m).2; rw [seen_is _ _ _ _ h.1, if_neg fun a => c (Nat.lt_succ_of_le (a _ h.2))] at this; cases this
theorem sizes_under : Under (sizes (seen w)) cutRooms := by
  have a (k n) : max 1 (live (seen w 0 k) (n + 1)) ≤ n + 1 := max_le (by omega) (Nat.count_le ..)
  have b {k t n} h := max_le (Nat.le_add_left 1 t) (seen_few (w := w) (k := k) (n := n) h)
  exact ⟨a _ _, b ⟨by decide, .head _⟩, a _ _, a _ _, a _ _, a _ _, b ⟨by decide, .head _⟩, b ⟨by decide, .head _⟩⟩
theorem Tag.has (t : Tag) (far v) : (t.read Z far v).kind.Has Z := by cases t <;> simp [read, closed, Kind.Has, mamba, Hybrid.attention, Hybrid.moe, Hybrid.mamba]
omit [Depth] in
theorem Kind.Has.agree {a b : Kind} (h : a.Has Z) (k : b.Has Z) : a.Agree b := by cases a <;> cases b <;> simp_all [Kind.Has, Kind.Agree]
attribute [local irreducible] Mask.live Menu.depth in
/-- **What the format holds is in bounds**, through any view. -/
theorem bounds_of_format {fs B S far context} (p : Menu.parted Menu.superParts family B ∧ Menu.parted Menu.pickParts Menu.leaner B) (C : Menu.Chosen fs w Menu.super) (A : Common fs w Menu.super (Menu.depth w) (Menu.width w)) (F : Menu.super.Format w)
    (c : Cuts y w) (s : @sizesOf S = sizes (seen w)) (long : far = decide (8192 < context)) (eight : far → ∀ i < layers, w (i + 1) "mask/super/state_space" [0] = 1 → ∀ j ≤ 7, w 0 "mask/group*" [j] = 1) :
    Held (read far S y tokens context w) := by
  have T := tidy_seen p (C.tidy _ C.mem); obtain ⟨a1, a2, -, a4⟩ := allows p (C.tidy _ C.mem) F
  have D : family.Deep (seen w) _ := Menu.deep_seen p.1 (Menu.deep_seen p.2 C.deep)
  have wd : Menu.width w = (@sizesOf S).width := by rw [s, ← sizes_eq, ← Menu.width_seen p.2, ← Menu.width_seen p.1]; exact (Super.Hybrid.width_is T).symm
  have same (i k m) := (plain_keys c i k m).trans (plain_keys (seen_cuts w) i k m).symm
  have sw (i) : ∀ k ∈ allKinds, lit y i k = decide (seen w i ("mask/super/" ++ k) [0] = 1) := fun k m => by rw [lit, key_is, same i _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (.tail _ m)))))]
  have u := sizes_under (w := w)
  have each : ∀ b ∈ (read far S y tokens context w).layers.flatten, ∃ i < Menu.depth w, ∃ t : Tag, b = t.read (sizes (seen w)) far (y (256 + (i + 1))) ∧ ∀ k ∈ t.names, seen w (i + 1) ("mask/super/" ++ k) [0] = 1 := fun b m' => by
    obtain ⟨_, n, k'⟩ := List.mem_flatten.1 m'; obtain ⟨i, m, rfl⟩ := List.mem_map.1 n; rw [List.mem_range] at m
    rw [wd, layer_eq, s] at k'; obtain ⟨t, k, rfl⟩ := List.mem_map.1 k'
    have x := Super.Hybrid.switches T (m.trans_le D.1); have z : seen w (i + 1) (key "layer") [0] = _ := D.2 (i + 1) (m.trans_le D.1)
    have sw := sw (i + 1); simp only [allKinds, key_is, List.forall_mem_cons, if_pos (Nat.succ_le_of_lt m)] at sw x z
    refine ⟨i, m, t, rfl, ?_⟩
    simp only [sw, List.mem_append, List.mem_ite_nil_left, List.mem_singleton, decide_eq_true_eq] at k
    obtain ⟨k, rfl⟩ | rfl := k <;> [skip; split] <;> simp only [Tag.names, List.forall_mem_cons, decide_eq_true_eq, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;> (try split) <;> omega
  simp only [List.forall_mem_cons] at a1
  refine ⟨⟨by simpa [read] using A.deep.1.ne', List.forall_mem_map.2 fun i _ => ?_⟩, fun b m b' m' => ?_, ⟨?_, ?_⟩, fun b m => ?_⟩
  · unfold layer last; split <;> split <;> simp [first, closed]
  · obtain ⟨_, -, t, rfl, -⟩ := each b m; obtain ⟨_, -, t', rfl, -⟩ := each b' m'; exact (t.has ..).agree (t'.has ..)
  · show IsUnsigned 69 (y 0 _ [0] + 2 ^ 48 * y 0 _ [0]); rw [same 0 _ (by simp [scalars]), same 0 "model/super/start_epsilon/high" (by simp [scalars]), IsUnsigned]
    simp only [String.reduceAppend] at a1; omega
  · have le : Menu.width w ≤ 8192 := Menu.width_le w
    have e := (Menu.squares_are ⟨none⟩ (C.tidy _ C.mem).width.1).2.1; have := A.width.1
    show EndsFit _ _ _ _ _ _ _ (2270 ^ 2 * (Menu.width w : ℤ)); rw [← e]
    refine (A.endsFit fun v hv => ⟨fun c hc => if_pos ⟨hv, by omega⟩, fun j _ c hc => ?_, ?_⟩).1
    · show w 0 _ [v, _] = _; rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]; rfl
    have := (A.ends.2.2.2.2.2.1 v hv).1; rw [Set.mem_Icc] at this; exact decide_eq_true_iff.trans (by omega)
  obtain ⟨i, hi, t, rfl, on⟩ := each b m; replace hi := hi.trans_le D.1
  obtain ⟨r, -, b1, b2, b3, b4, b5, b6⟩ := a4 i hi
  have st (kind k t n g r) (m : (kind, (⟨0, k, ⟨t, n⟩, g⟩ : Mask)) ∈ family.needs (i + 1) ∧ (⟨0, k, ⟨t, n⟩, g⟩ : Mask) ∈ Super.Hybrid.masks (i + 1)) (o : seen w (i + 1) ("mask/super/" ++ kind) [0] = 1)
      (le : max 1 (live (seen w 0 (k ++ "*")) (t + 1)) ≤ g * r) : ∃ x ∈ Icc 1 r, max 1 (live (seen w 0 (k ++ "*")) (t + 1)) = g * x := by
    have p := T.needs i hi _ m.1 (key_is kind ▸ o :); obtain ⟨x, e⟩ := (Super.Hybrid.runs T hi _ m.2).1
    rw [show live _ _ = g * x from (live_eq ..).symm.trans e] at *; rw [e] at p; rw [max_eq_right p] at *
    exact ⟨x, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left p, Nat.le_of_mul_le_mul_left le (Nat.pos_of_mul_pos_right p)⟩, rfl⟩
  have one {x n} (h : max 1 x ≤ n) := mem_Icc.2 ⟨le_max_left 1 x, h⟩
  have x := Super.Hybrid.switches T hi
  simp only [List.forall_mem_cons, key_is] at b6 x
  have all : t.Sized (sizes (seen w)) far ∧ t.Allowed (sizes (seen w)) (seen w (256 + (i + 1))) ∧ Shut (seen w (256 + (i + 1))) t.key := by
    obtain ⟨-, u1, u2, u3, u4, u5, u6, u7⟩ := u
    rcases t with h | _ | h <;> simp only [Tag.names, List.forall_mem_cons] at on
    · refine ⟨⟨⟨one u1, fun f => u1.antisymm (le_max_of_le_right ?_), st _ "mask/member0" 15 9 2 8 ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.head _))⟩ on.1 u2⟩, le_max_left .., max_lt (by norm_num) (min_lt_of_left_lt a1.2.2.2.1.2)⟩, ?_⟩
      · rw [live, Nat.count_eq_card_filter_range]
        refine (card_range 8).symm.trans_le (card_le_card fun j m => mem_filter.2 ⟨range_mono (by decide) m, ((seen_cuts w 0 "mask/group*" _ (by decide)).1 fun q n => ?_).trans (eight f i hi ?_ j (by simp at m; omega))⟩)
        · have := cuts_are n; simp at this m; subst this; exact Nat.le_of_lt_succ m
        exact (congrFun (plain_keys (seen_cuts w) _ _ (by simp [allKinds])) _).symm.trans on.1
      cases h; exacts [⟨⟨b1 on.1, b4 on.2.1⟩, b6.1 on.2.1⟩, ⟨⟨b1 on.1, b5 on.2.1⟩, b6.2.1 on.2.1⟩]
    · exact ⟨⟨one u4, st _ "mask/query0" 15 17 4 4 ⟨.tail _ (.tail _ (.tail _ (.head _))), .tail _ (.tail _ (.tail _ (.head _)))⟩ on.2.1 u3⟩, b2 on.2.1, b6.2.2.1 on.2.1⟩
    have e : decide (seen w (i + 1) ("mask/super/" ++ "three_bytes") [0] = 1) = h := by cases h <;> simp only [if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at on ⊢ <;> omega
    exact ⟨⟨one u5, le_max_left 1 _, one (u6.trans few_neurons), st _ "mask/s0" 16383 25 256 32 ⟨List.mem_of_getElem? (i := 8) rfl, List.mem_of_getElem? (i := 8) rfl⟩ on.2.1 u7⟩, e ▸ b3 on.2.1, b6.2.2.2.1 on.2.1⟩
  have b := (Tag.read_iff (all := false) (fun j u => (all.2.2 j u).1) all.1).2 ⟨Tag.ranged (u.trans cut_under) r, all.2⟩
  show Block.Held _ (Menu.width w) _; rw [wd, s, show decide (8192 < Ends.context (read far S y tokens context w).ends) = far from long.symm]
  exact ((Tag.same fun f m x k => ((seen_cuts w _ _ _ (cut_inside u m k).1).1 (cut_inside u m k).2).trans ((c _ _ _ (cut_inside u m k).1).1 (cut_inside u m k).2).symm).written b).2
end KL.Eval.Hybrid
