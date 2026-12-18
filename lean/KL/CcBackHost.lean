-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcBackHost.lean: nodes, cases, counts and ends on the way back, and the families that are off. -/
import KL.CcBackKit
import KL.MemberLined
namespace KL.Menu
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
open Finset Spec Narrow Eval Levers
open Dsl (Value)
variable [Depth] {D : Llama.Dial} {w u : Tensors} {X : Scope} {σ : String → Value} {up t : Value} {z : Prop} {i : ℕ}
local notation "Sh" => Shows (Views.tools D) w X σ
local notation "St" => Still (Views.tools D) w
namespace Views
theorem node_shows {name l ts} (h : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Sh (.node name ts) q.2 r.2) l ts) : Sh up (.node name l) (.node name ts) :=
  .node (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ => And.left)) : _ = _) fun _ m => (List.forall₂_zip h m).2
/-- A goal for each field that isn't the same constant on both sides. -/
macro "shows" : tactic => `(tactic| (refine node_shows ?_; repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ⟨rfl, .atom⟩ ?_ | refine List.Forall₂.cons ⟨rfl, ?_⟩ ?_))
theorem list_shows {l ts} (h : List.Forall₂ (Sh up) l (t :: ts)) (n : ∃ a b, t = .node a b) : Sh up (.list l) (.list (t :: ts)) :=
  .list h.length_eq (fun _ k => by obtain ⟨a, b, rfl⟩ := n; simpa using k _ (.tail _ (.head _))) fun _ m => List.forall₂_zip h m
theorem left_shows {a b : Narrow.Word} {x y} (on : a.val w = 1) (h : Sh up x t) (off : b.val w = 0) (k : b.leads ∨ St True y) : Sh up (.cases [(a, x), (b, y)]) t :=
  .cases (a := []) on h (List.forall_mem_singleton.2 ⟨off, k.imp_right Still.dead⟩)
theorem right_shows {a b : Narrow.Word} {x y} (on : b.val w = 1) (h : Sh up y t) (off : a.val w = 0) (k : a.leads ∨ St True x) : Sh up (.cases [(a, x), (b, y)]) t :=
  .cases (a := [_]) (b := []) on h (List.forall_mem_singleton.2 ⟨off, k.imp_right Still.dead⟩)
theorem hidden_shows : Sh up hidden t := .free fun _ s _ _ _ _ => by by_cases e : s = .secret <;> simp [e, refuse]
theorem count_shows {k ms} {n : ℕ} (h : ∀ m ∈ ms, Kept w m) (e : n = k * (ms.map (·.live w)).prod) (pos : 0 < n) : Sh up (count k ms) (.int n) := by
  refine .count (counting_is h e pos) ?_; unfold counting; dsimp only; split; swap; · rfl
  have f {m : Mask} (k : Kept w m) (p : 0 < m.live w) : ∃ x, m.live w = m.grain * x ∧ 0 < m.grain ∧ 0 < x ∧ x ≤ m.coarse.top + 1 := by
    obtain ⟨x, e⟩ := k.counts.2; have le := Super.Hybrid.live_le (w := w) m; rw [e] at p le; have g := Nat.pos_of_mul_pos_right p
    exact ⟨x, e, g, Nat.pos_of_mul_pos_left p, ((Nat.le_div_iff_mul_le g).2 (mul_comm x _ ▸ le)).trans le_tsub_add⟩
  rename_i a b; simp only [List.map, List.prod_cons, List.prod_nil, mul_one, size] at e ⊢; have p := Nat.pos_of_mul_pos_left (e ▸ pos)
  obtain ⟨x, ex, g, x0, x1⟩ := f (h a (.head _)) (Nat.pos_of_mul_pos_right p); obtain ⟨y, ey, g', -, y1⟩ := f (h b (.tail _ (.head _))) (Nat.pos_of_mul_pos_left p)
  have : n / (k * (a.grain * b.grain)) = x * y := Nat.div_eq_of_eq_mul_right (by have := Nat.pos_of_mul_pos_right (e ▸ pos); positivity) (by rw [e, ex, ey]; ring)
  rw [this]; exact List.any_eq_true.2 ⟨x, List.mem_range'_1.2 (by omega), decide_eq_true ⟨Dvd.intro _ rfl, by rwa [Nat.mul_div_cancel_left _ x0]⟩⟩
theorem tokens_obeyed {n : ℕ} {p} (h : ∀ v < Menu.tokens, w 0 "head/unused" [v] = if v < n then 0 else 1) (c : Cousins u w) : Obeyed (tools D) u "tokens" p [n] := by
  rintro - _ ⟨⟩ k g W b rfl; simp only [Levers.tokens, List.headD_cons, Int.toNat_natCast] at b ⊢
  refine hold_zeros (List.forall_mem_singleton.2 fun e he => mul_eq_zero_of_right _ ?_); have x := he high; have y := he low
  have := h (512 * e high + e low) (by have := tokens_le.1; simp [Menu.tokens] at x y this ⊢; omega); rw [← c _ _ (by decide +kernel)] at this
  simp only [Ex.val_mul, Ex.val_sub, Levers.past, edge, rest, along_val b (.head _) he, along_val b (.tail _ (.head _)) he, along_val b (.tail _ (.tail _ (.head _))) he, Ex.val_leaf, vals_cons, vals_nil, Nemotron.val_two, low_top, decide_eq_true_eq] at y ⊢
  rw [show W _ _ = _ from this]; split_ifs <;> omega
theorem used_shows {f : ℕ → Bool} (h : ∀ v < Menu.tokens, w 0 "head/unused" [v] = if f v then 1 else 0) : Sh up used (usedTokens Menu.tokens f) := .free fun _ s g _ _ a => by
  have key (n : ℕ) (e : (List.range Menu.tokens).countP (!f ·) = n) (k : ∀ v < n, ¬f v) u (c : Cousins u w) (_ : On u g) : ∀ x ∈ [Line.lever "tokens" ⟨0, "model/head"⟩ g [n]], x.Met (tools D) u :=
    List.forall_mem_singleton.2 (.inr (tokens_obeyed (fun v hv => ?_) c)); swap
  · rw [h v hv]; split_ifs with x y y; exacts [absurd x (k v y), rfl, rfl, by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 y); obtain ⟨m, r⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ..).trans hv.le)
      rw [r, List.range_add, List.countP_append, List.countP_eq_length.2 (by simpa using k), List.length_range, Nat.add_eq_left, List.countP_eq_zero] at e
      exact absurd (by simpa using x) (e _ (List.mem_map_of_mem (List.mem_range.2 (show j < m by omega))))]
  unfold usedTokens at a; dsimp only at a; split <;> rename_i e <;> split at e <;> (try split at e) <;> cases e <;> try first | rfl | exact fun _ _ _ => List.forall_mem_nil _
  · split_ifs at a with x <;> simp only [Admits, reduceCtorEq, Value.atom.injEq] at a
    exact key _ x fun v hv => by simpa using List.countP_eq_length.1 (x.trans List.length_range.symm) v (List.mem_range.2 hv)
  split_ifs at a with x y; exacts [by simpa using a _ (self_part _), int_of_isAll a ▸ key _ rfl y, by simpa using a _ (self_part _)]
theorem gain_shows : Sh up (pinned (kit D) ⟨0, "model/gain"⟩) (.int (w 0 "model/gain" [0])) := one_shows (i := 0) (key := "model/gain") (bits := 7) (least := 0) rfl rfl
theorem ends_show {fs} {ts : List (String × Value)} (f : (model fs ⟨8, 1, 32, false⟩).Format w) (k : Kept w wide) (pos : 0 < width w) (e : ts.lookup "vocab" = some (.int Menu.tokens) ∧ ts.lookup "used_tokens" = some (usedTokens Menu.tokens (w 0 "head/unused" [·] ≠ 0)) ∧
    ts.lookup "d_model" = some (.int (width w)) ∧ ts.lookup "context" = some (.int Depth.context)) : ∀ q ∈ ends, ∃ x ∈ ts.lookup q.1, Sh up q.2 x := by
  simp only [ends, List.forall_mem_cons]
  refine ⟨⟨_, e.1, .atom⟩, ⟨_, e.2.1, used_shows fun v hv => ?_⟩, ⟨_, e.2.2.1, count_shows (List.forall_mem_singleton.2 k) (by simp [width]) pos⟩, ⟨_, e.2.2.2, .atom⟩, nofun⟩
  have := (f.2 v hv).1.1 rfl; simp; omega
omit [Depth] in
theorem role_home {H : Narrow.Host} {j m x h} (e : (scope H j m).roles.lookup x = some (.home h)) : h ∈ H.homes.flatMap (·.2) := by
  obtain k | k := List.mem_append.1 (of_lookup e)
  · obtain ⟨q, a, k⟩ := List.mem_flatMap.1 k; obtain ⟨r, b, ⟨⟩⟩ := List.mem_map.1 k; exact List.mem_flatMap.2 ⟨q, a, (List.of_mem_zip b).2⟩
  obtain ⟨q, -, k⟩ := List.mem_map.1 k; have := congrArg (·.2) k; dsimp only at this; split at this <;> cases this

/-! ## Behind shut gates -/
theorem hidden_still : St z hidden := ⟨fun _ _ _ _ _ e _ _ => by dsimp only at e; split at e <;> cases e; nofun, nofun⟩
theorem pinned_still {K p x lead laid} : St z (pinned K p x lead laid) := ⟨fun _ s _ _ _ e _ k => by
  dsimp only at e; split at e; · cases e; nofun
  simp only [Thunk.get] at e; cases a : spotAt K p <;> rw [a] at e; · cases e
  obtain ⟨v, -, rfl⟩ := map_ok e; exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => k.append, List.forall_mem_singleton.2 (.inl k)⟩, nofun⟩
theorem used_still : St z used := ⟨fun _ _ _ _ _ e _ k => by dsimp only at e; split at e <;> (try split at e) <;> cases e <;> simp [Line.Met, k], nofun⟩
theorem biased_still : St z Wide.biased := ⟨fun _ _ _ _ _ e _ k => by dsimp only at e; split at e <;> (try split at e) <;> cases e <;> simp [Line.Met, k.append], nofun⟩
theorem mask_still : St z (Wide.mask i) := ⟨fun _ s _ _ _ e _ k => by
  unfold Wide.window at e; dsimp only at e; by_cases c : s = .choice (.word "causal") (.node "window" [("length", .upTo shortest (32 * Reach.spans - 1) 1)]); · rw [if_pos c] at e; cases e; nofun
  rw [if_neg c] at e; split at e <;> (try split_ifs at e) <;> cases e <;> simp [Line.Met, Wide.loses, k], nofun⟩
theorem node_still {n l} (h : ∀ q ∈ l, St z q.2) : St z (.node n l) := ⟨trivial, List.forall_mem_map.2 h⟩
theorem cases_still {l} (h : ∀ q ∈ l, (z → q.1.switch → q.1.val w = 0) ∧ St z q.2) : St z (.cases l) := ⟨fun a q m => (h q m).1 a, List.forall_mem_map.2 fun q m => (h q m).2⟩
theorem list_still {l} (h : ∀ q ∈ l, St z q) : St z (.list l) := ⟨trivial, h⟩
theorem once_still {n v} (h : St z v) : St z (.once n v) := ⟨trivial, List.forall_mem_singleton.2 h⟩
theorem atom_still {x} : St z (.atom x) := ⟨trivial, nofun⟩
theorem count_still {x} : St z (.count x) := ⟨trivial, nofun⟩
omit [Depth] in
theorem no_switch {x : Narrow.Word} {k : String} (e : x.key = k) (h : ¬k.startsWith "mask/") : z → x.switch → x.val w = 0 := fun _ a => absurd (e ▸ a) h
/-- These switches are off. -/
abbrev Shuts (w : Tensors) (F : String) (i : ℕ) (l : List String) : Prop := ∀ k ∈ l, (switch F i k).val w = 0
/-- Down a view; h shuts its switches. -/
macro "still" h:term : tactic => `(tactic| repeat' first
  | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨?_, ?_⟩ | refine ⟨by first | exact fun a _ => $h a _ (by decide) | exact no_switch rfl (of_decide_eq_true (by computes)), ?_⟩
  | exact atom_still | exact count_still | refine node_still ?_ | refine cases_still ?_ | refine list_still ?_ | refine once_still ?_ | exact pinned_still | exact hidden_still | exact used_still | exact mask_still | exact biased_still)
variable {K : Kit}
theorem Ints.place_still (h : z → Shuts w "ints" i (["plain", "experts"] ++ ["far", "near"]) ∨ ¬Depth.far ∧ Shuts w "ints" i ["plain", "experts"]) : St z (Ints.place K i) := by
  unfold Ints.place Ints.attention; split
  · replace h a := (h a).resolve_right (·.1 ‹_›); still h
  · replace h a : Shuts w "ints" i ["plain", "experts"] := (h a).elim (fun x k m => x k (List.mem_append_left _ m)) And.right; still h
theorem Super.place_still (h : z → Shuts w "super" i ["state_space", "through", "attention", "experts", "wide", "narrow", "two_bytes", "three_bytes"]) : St z (Super.place K i) := by
  unfold Super.place Super.mixer; split <;> still h
theorem Wide.place_still (h : z → Shuts w "wide" i ["q", "k", "o", "down"]) : St z (Wide.place K i) := by still h
abbrev kinds : List String := ["family", "block", "layer", "plain", "experts", "far", "near", "state_space", "through", "attention", "wide", "narrow", "two_bytes", "three_bytes", "q", "k", "o", "down"]
def hostOf (K : Kit) : Owner → Narrow.Host | .super => Super.host K | .wide => Wide.host K | _ => Ints.host K
theorem host_still (o : Owner) (h : z → ∀ i ≤ layers, Shuts w o.word i kinds) : St z (hostOf K o).view := by
  have no (a : z) : Shuts w "" 0 [] := nofun
  cases o <;> refine list_still (List.forall_mem_cons.2 ⟨cases_still (List.forall_mem_map.2 fun i m => have h a := h a (i + 1) (List.mem_range.1 m); ⟨fun a _ => h a _ (by decide), ?_⟩), List.forall_mem_map.2 (by still no)⟩)
  exacts [Ints.place_still fun a => .inl fun k m => h a k (by revert k; decide), Ints.place_still fun a => .inl fun k m => h a k (by revert k; decide), Super.place_still fun a k m => h a k (by revert k; decide), Wide.place_still fun a k m => h a k (by revert k; decide)]
theorem host_shows {scheme F kind place es homes m} (on : (switch F 0 "family").val w = 1) (val : ∀ i < layers, (switch F (i + 1) kind).val w = if i < depth w then 1 else 0) (dead : ∀ i < layers, ¬i < depth w → St True (place (i + 1)))
    (h : ∃ s ∈ (Dsl.Model.layers m).alternatives, Deep s (depth w) ∧ ∀ i < depth w, Meets (tools D) w X σ (layerAt s i) (place (i + 1))) {ts : List (String × Value)} (a : ∀ x ∈ ts, Admits σ ((m.field x.1).inLayer (depth w)) x.2)
    (k : ∀ q ∈ es, ∃ x ∈ ts.lookup q.1, Sh default q.2 x) : Host.Shows (tools D) w X σ ⟨scheme, switch F 0 "family", places F kind place, es, homes⟩ m (depth w) where
  on := on
  live i hi := by have hi : i < layers := by simpa [places] using hi
                  have := val i hi; simp only [places, List.getElem_map, List.getElem_range]; split_ifs at this ⊢; exacts [this, ⟨this, (dead i hi ‹_›).dead⟩]
  layers := h.imp fun s => .imp_right (.imp_right fun h i _ lt => by simpa [places] using h i lt)
  ends q y := let ⟨x, e, s⟩ := k q y; ⟨σ, x, fun _ _ _ => rfl, a _ (of_lookup e), s⟩
/-- One value for each variable serves all layers. -/
theorem layers_meet {m : Value} {f : ℕ → Value} {place : ℕ → Narrow.View} {n} (a : AdmitsLayers σ m ((List.range n).map f)) (h : ∀ i < n, Sh default (place i) (f i)) : ∃ s ∈ m.alternatives, Deep s n ∧ ∀ i < n, Meets (tools D) w X σ (layerAt s i) (place i) :=
  (Narrow.stacked a).imp fun _ => .imp_right (.imp (by simp) fun k i lt => ⟨σ, _, fun _ _ _ => rfl, by have := k i (by simpa); rwa [List.getElem_map, List.getElem_range] at this, h i lt⟩)
/-- The dense neurons lie in the fewest parts, but where budgets may ask for others. -/
def Least (w : Tensors) (a b : Mask) : Prop := ones w a = partsOf (ones w a * ones w b) ∨ Depth.budgets ≠ [] ∧ dear (ones w a * ones w b)
theorem Least.first {S : Spot} {a b} (h : Least w a b) (e : S.counted = [a, b] ∧ S.joined) : First w σ up S .parts := fun _ _ k _ _ p c => by
  cases e.1.symm.trans k; refine h.elim Eq.symm fun y => absurd ?_ (c ⟨e.2, y.1⟩)
  have : ∀ n ≤ 96, dear n → partsOf n * (n / partsOf n) = n := by decide +kernel
  exact (this _ (of_decide_eq_true y.2).2.1 y.2).symm ▸ y.2
theorem first_by {S : Spot} {a b name ts key} (e : S.counted = [a, b]) : (ts.lookup key = some (.int (b.live w)) → First w σ (.node name ts) S (.inner key b.grain)) ∧ (ts.lookup key = some (.int (ones w a)) → First w σ (.node name ts) S (.outer key)) := by
  refine ⟨fun y _ _ k o h p _ => ?_, fun y _ _ k o h p _ => ?_⟩ <;> cases e.symm.trans k <;> simp only [Split.first] at p ⊢ <;> obtain x | x := field_number h y <;> rw [x] at p ⊢
  exacts [by simp at p, Nat.mul_div_cancel _ (Nat.div_pos_iff.1 p).1, by simp at p]
end Views
open Views
/-- **A member's lines.** -/
theorem patched_of {spec : Dsl.Spec} {lines who m j n} (tidy : Narrow.tidy (tools D) (hosts D) spec.families) (c : compile D spec = .ok lines) (p : who.Present) (mem : (m, j) ∈ spec.families.zipIdx 1) (scheme : m.scheme = (hostOf (kit D) who).scheme)
    (h : (hostOf (kit D) who).Shows (tools D) w (scope (hostOf (kit D) who) j m) σ m n) (off : ∀ o, o ≠ .all → o ≠ who → Has w o 0) (small : Tiny w) : Patched D lines w := by
  obtain ⟨a, b, e, k⟩ : ∃ a b : List Owner, hosts D = a.map (hostOf (kit D)) ++ hostOf (kit D) who :: b.map (hostOf (kit D)) ∧ ∀ o ∈ a ++ b, o ≠ .all ∧ o ≠ who := by
    let l (x : Bool) (o : Owner) := if x then [o] else []
    cases who; exacts [p.elim, ⟨[], l Depth.super .super ++ l Depth.broad .wide, by simp only [hosts, l, show _ = true from p]; split_ifs <;> simp [hostOf]⟩,
      ⟨l Depth.ints .ints, l Depth.broad .wide, by simp only [hosts, l, show _ = true from p]; split_ifs <;> simp [hostOf]⟩, ⟨l Depth.ints .ints ++ l Depth.super .super, [], by simp only [hosts, l, show _ = true from p]; split_ifs <;> simp [hostOf]⟩]
  unfold compile at c; rw [e] at c tidy
  refine member_fills gated c tidy (fun G m => ?_) mem scheme h (fun G m => ?_) small
  · rw [← List.map_cons, ← List.map_append] at m; obtain ⟨o, -, rfl⟩ := List.mem_map.1 m; exact (host_still (w := w) o False.elim).calm
  rw [← List.map_append] at m; obtain ⟨o, y, rfl⟩ := List.mem_map.1 m; have := layers_le; replace k := k o y
  have own : ∀ x ∈ kinds, ownerOf ("mask/" ++ o.word ++ "/" ++ x) = o := by cases o; exact absurd rfl k.1; all_goals decide +kernel
  have z i (hi : i ≤ layers) : Shuts w o.word i kinds := fun x v => congrFun (off o k.1 k.2 i _ ((owner_low (by omega) _).trans (own x v))) _
  exact ⟨by cases o <;> exact z 0 (Nat.zero_le _) _ (.head _), (host_still (D := D) o fun _ => z).dead⟩
end KL.Menu
