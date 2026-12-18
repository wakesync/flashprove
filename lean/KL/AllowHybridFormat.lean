-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowHybridFormat.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowHybridExact
import KL.MenuLean
import KL.CondHybrid
/-! The plain condition Hybrid.Allows (KL/CondHybrid) is the implementation's format of the hybrid family. -/
open Finset
open Conditions (Tensors Everywhere)
open Conditions.Hybrid (Lengths ShortLines squared AllowsHeads AllowsAttention AllowsExperts Allows Sizes sizes ranges)
namespace Allow.HybridFormat
theorem seen_at (K : KL.Menu.Parts) (own : K.own = false) (mask : K.mask = "") (w : Tensors) (i k l) (star : k ≠ "*") (h : ∀ q ∈ K.weights.lookup k, q.2 ≠ 255) :
    K.seen w i k l = if ∀ q ∈ K.weights.lookup k, l.getD q.1 0 ≤ q.2 then w i k l else 0 := by
  show K.see (KL.Spec.ofWeights w) ⟨.weight, i, k⟩ l = _
  have key : ∀ n, K.name n = n := fun n => by unfold KL.Menu.Parts.name KL.Menu.Parts.key; rw [own]; simp
  unfold KL.Menu.Parts.see
  rw [if_neg (fun s => star (by have := of_decide_eq_true s; rw [mask] at this; exact this.2)), show K.spot ⟨.weight, i, k⟩ = K.weights.lookup k from rfl]
  generalize K.weights.lookup k = o at h
  rcases o with _ | ⟨a, b⟩
  · simp [key]; rfl
  · simp [key, show b ≠ 255 from h _ rfl]; rfl
section
variable [KL.Menu.Depth]
/-- The tensors as the family has them. -/
def seen (w : Tensors) : Tensors := KL.Menu.superParts.seen (KL.Menu.pickParts.seen w)
def rooms (k : String) : List (ℕ × ℕ) := (KL.Menu.superParts.weights.lookup k).toList ++ (KL.Menu.pickParts.weights.lookup k).toList
theorem mem_lookup {α} {k : String} {x : α} : ∀ {l : List (String × α)}, l.lookup k = some x → (k, x) ∈ l
  | (a, b) :: l, h => by rw [List.lookup_cons] at h; split at h; exacts [by rename_i e; cases h; rw [eq_of_beq e]; exact .head _, .tail _ (mem_lookup h)]
def cuts := KL.Menu.superParts.weights ++ KL.Menu.pickParts.weights
theorem cuts_are {k q} (m : (k, q) ∈ cuts) : let n := 8192 / KL.Menu.Depth.grain * KL.Menu.Depth.grain - 1
    (k, q) ∈ ["mask/group*", "x", "x_bias", "x_taps", "bc", "bc_bias", "bc_taps", "z", "z_scale", "step", "step_scale", "step_bias", "rate", "skip", "floor"].map (·, 0, 7) ++
      [("out", 1, 7), ("wide_out", 1, 7), ("mask/m0*", 0, n), ("up", 2, n), ("grade", 2, n), ("down", 4, n), ("mask/s0*", 0, 8191), ("shared_up", 0, 8191), ("shared_down", 1, 8191)] ∨ (k, q) = ("mask/pick*", 0, KL.Menu.Depth.picks.2 - 1) := by
  refine (List.mem_append.1 m).imp_right fun m => ?_
  obtain ⟨x, a, e⟩ := List.mem_map.1 m
  rw [← e, List.mem_singleton.1 (List.mem_of_mem_erase a)]
theorem cuts_ne {k q} (m : (k, q) ∈ cuts) : q.2 ≠ 255 := by
  have n (g : ℕ) : 8192 / g * g - 1 ≠ 255 := by
    have := Nat.div_add_mod' 8192 g; rcases g.eq_zero_or_pos with rfl | p; · simp
    have := Nat.mod_lt 8192 p; intro e; have : g ≤ 8192 / g * g := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun z => by simp [z] at e); omega
  have p : KL.Menu.Depth.picks.2 ≤ 32 := by unfold KL.Menu.Depth.picks; split <;> simp <;> omega
  rcases cuts_are m with h | h; swap; · cases h; dsimp only; omega
  have := n KL.Menu.Depth.grain; obtain ⟨a, b⟩ := q; generalize 8192 / KL.Menu.Depth.grain * KL.Menu.Depth.grain - 1 = x at *; simp at h; dsimp only; omega
theorem rooms_cut {k q} (m : q ∈ rooms k) : (k, q) ∈ cuts := List.mem_append.2 ((List.mem_append.1 m).imp (fun m => mem_lookup (Option.mem_toList.1 m)) fun m => mem_lookup (Option.mem_toList.1 m))
theorem seen_is (w i k l) (star : k ≠ "*") : seen w i k l = if ∀ q ∈ rooms k, l.getD q.1 0 ≤ q.2 then w i k l else 0 := by
  have h : ∀ q ∈ rooms k, q.2 ≠ 255 := fun q m => cuts_ne (rooms_cut m)
  simp only [rooms, List.forall_mem_append, Option.mem_toList] at h ⊢
  rw [seen, seen_at _ rfl rfl _ _ _ _ star h.1, seen_at _ rfl rfl _ _ _ _ star h.2, ← ite_and]; congr
/-- y has the entries of w within the class's rooms, and else these or 0. -/
def Cuts (y w : Tensors) : Prop := ∀ i k l, k ≠ "*" → ((∀ q, (k, q) ∈ cuts → l.getD q.1 0 ≤ q.2) → y i k l = w i k l) ∧ (w i k l = 0 → y i k l = 0)
theorem seen_cuts (w) : Cuts (seen w) w := fun i k l s => by rw [seen_is _ _ _ _ s]; exact ⟨fun h => if_pos fun q m => h q (rooms_cut m), fun z => by rw [z, ite_self]⟩
end
open KL (Var tops volume)
open KL.Spec (Range)
open KL.Super.Hybrid
deriving instance DecidableEq for Range
theorem every_nil {P} : Everywhere [] P ↔ P [] := by simp [Conditions.Everywhere]
theorem every_cons {n ns P} : Everywhere (n :: ns) P ↔ ∀ j ∈ range n, Everywhere ns fun l => P (j :: l) :=
  ⟨fun h j m l k => h _ (.cons (mem_range.1 m) k), by rintro h _ (_ | ⟨a, b⟩); exact h _ (mem_range.2 a) _ b⟩
theorem every_and {ns} {P Q : List ℕ → Prop} : Everywhere ns (fun l => P l ∧ Q l) ↔ Everywhere ns P ∧ Everywhere ns Q := by simp [Conditions.Everywhere, forall_and]
theorem every_le {ts : List ℕ} {P} : (∀ l, List.Forall₂ (· ≤ ·) l ts → P l) ↔ Everywhere (ts.map (· + 1)) P := by simp [Conditions.Everywhere, Nat.lt_succ_iff]
theorem along_eq (f : List ℕ → ℤ) : ∀ vs l, along vs (f · ^ 2) l = squared f ((tops vs).map (· + 1)) l
  | [], _ => rfl
  | v :: vs, l => show ∑ j ∈ range (v.top + 1), along vs _ (l ++ [j]) = ∑ j ∈ range (v.top + 1), _ from sum_congr rfl fun _ _ => along_eq f vs _
def Rest (q : Weight) (v : String → List ℕ → ℤ) : Prop := (q.range.limbs ≠ 0 → Everywhere ((tops (q.lines ++ q.line)).map (· + 1)) fun l => q.least ≤ v q.key l ∧ v q.key l ≤ q.most) ∧ match q.bound with
  | .none => True | .length most n inputs => Lengths (v q.key) ((tops q.lines).map (· + 1)) ((tops q.line).map (· + 1)) (volume (tops inputs)) (most ^ 2 * n)
  | .total most => Everywhere ((tops q.lines).map (· + 1)) fun l => along q.line (|v q.key ·|) l ≤ most
section
variable [Shape] [Bytes] {v : String → List ℕ → ℤ}
def sizesOf : Sizes := ⟨d.top + 1, group.top + 1, head.top + 1, query.top + 1, keyHead.top + 1, expert.top + 1, pick.top + 1, neuron.top + 1, shared.top + 1, Shape.least⟩
def resized (u : Var) : Var := ([d, group, head, query, keyHead, expert, neuron, shared, piece].find? (·.name = u.name)).getD u
end
theorem room_axes : ∀ r ∈ roomList, ∀ u ∈ r.axes, ∀ x ∈ [(6, 8191), (8, 15), (9, 15), (17, 15), (16, 31), (22, 63), (24, 16127), (25, 16383), (37, 2)], x.1 = u.name → u.top = x.2 := by decide +kernel
section
variable [Shape] [Bytes] {v : String → List ℕ → ℤ} (R : ∀ r ∈ roomList, r.Holds v) (p : piece.top ≤ 2 ∧ neuron.top ≤ 16127)
include R p
theorem kept_iff {L : List Weight} (L0 : List Weight) (e : L.map (·.range) = L0.map fun q => { q.range with axes := q.range.axes.map resized }) (m : ∀ q ∈ L0, q.range.limbs = 0 → q.range ∈ roomList) :
    Kept L v ↔ ∀ q ∈ L, Rest q v := forall₂_congr fun q k => and_congr (by
  rw [← every_le]; refine ⟨fun h _ => h, fun h => ?_⟩
  by_cases z : q.range.limbs = 0; swap; · exact h z
  obtain ⟨r, a, b⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem k)
  show q.range.Holds v; rw [← b] at z ⊢; intro l hl
  refine R _ (m r a z) l ?_
  have le : ∀ u ∈ r.range.axes, (resized u).top ≤ u.top := fun u c => by
    have t := room_axes _ (m r a z) u c; have := fits; unfold resized
    rcases f : List.find? _ _ with _ | x; · exact le_rfl
    have n := of_decide_eq_true (List.find?_some f :); have i := List.mem_of_find?_eq_some f
    simp only [List.forall_mem_cons] at t; simp only [List.mem_cons, List.not_mem_nil, or_false] at i; show x.top ≤ _
    clear * - t n i this p; rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at n <;> omega
  dsimp only at hl; generalize r.range.axes = vs at hl le; clear * - hl le
  induction vs generalizing l with
  | nil => exact hl
  | cons u vs ih => obtain _ | ⟨x, y⟩ := hl; exact .cons (x.trans (le u (.head _))) (ih _ y fun u c => le u (.tail _ c))) (by
  cases q.bound <;> simp only [implies_true, every_le, Lengths, along_eq])
theorem heads_iff : Kept MambaRules.weights v ∧ MambaRules.Extra v ↔ AllowsHeads sizesOf v := by
  have x : MambaRules.Extra v ↔ Everywhere [group.top + 1, head.top + 1] fun l => 0 ≤ v "floor" l ∧ |v "skip" l| ≤ 32735 * 2 ^ (v "floor" l).toNat := by
    simp only [every_cons, every_nil, mem_range, Nat.lt_succ_iff]; rfl
  rw [kept_iff R p (@MambaRules.weights KL.Super.Hybrid.rooms) (by same_terms) (by decide +kernel), x]
  simp [MambaRules.weights, MambaRules.channels, MambaRules.heads, MambaRules.states, Rest, Weight.range, AllowsHeads, ShortLines, sizesOf, every_and, abs_le, along, volume, tops]
  constructor <;> intro h <;> simp only [h, and_self]
theorem ends_iff (key : String) : (Everywhere [8] (0 ≤ v (key ++ "_least") ·) ∧ Everywhere [8] (v (key ++ "_least") · ≤ 4194304)) ∧ Alike v key ↔
    ∀ j < 8, v (key ++ "_keep") [j] = v (key ++ "_keep") [0] ∧ v (key ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22) := by
  simp only [every_cons, every_nil, mem_range, Alike, Set.mem_Icc, forall_and]; exact and_comm
theorem last_iff (f : Bool) : let key := if f then "wide_out" else "out"; Kept (MambaRules.lastWeights f) v ∧ Alike v key ↔
    Lengths (v key) [sizesOf.width] [sizesOf.groups, sizesOf.heads, 64] sizesOf.groups (if f then 8 * 9955842 ^ 2 else 8 * 2 ^ 36) ∧
    ∀ j < 8, v (key ++ "_keep") [j] = v (key ++ "_keep") [0] ∧ v (key ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22) := by
  dsimp only; rw [← ends_iff R p, kept_iff R p (@MambaRules.lastWeights KL.Super.Hybrid.rooms f) (by cases f <;> as_aux_lemma => same_terms) (by revert f; decide +kernel)]
  cases f <;> simp [MambaRules.lastWeights, MambaRules.channels, cutWords, Rest, Weight.range, sizesOf, every_and, volume, tops, and_assoc]
theorem attention_iff : Kept attentionWeights v ∧ Alike v "o" ↔ AllowsAttention sizesOf v ∧ ∀ j < 8, v ("o" ++ "_keep") [j] = v ("o" ++ "_keep") [0] ∧ v ("o" ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22) := by
  rw [← ends_iff R p, kept_iff R p (@attentionWeights KL.Super.Hybrid.rooms) (by same_terms) (by decide +kernel)]
  simp [attentionWeights, cutWords, Rest, Weight.range, AllowsAttention, ShortLines, sizesOf, every_and, volume, tops, and_assoc]
theorem experts_iff (f : Bool) (b : piece.top + 1 = if f then 3 else 2) : pick.top + 1 ≤ 8 * (expert.top + 1) ∧ (Kept (expertWeights f) v ∧ ExpertRules.Extra v) ∧ Alike v "shared_down" ↔
    AllowsExperts sizesOf f v ∧ ∀ j < 8, v ("shared_down" ++ "_keep") [j] = v ("shared_down" ++ "_keep") [0] ∧ v ("shared_down" ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22) := by
  rw [← ends_iff R p, kept_iff R p (@expertWeights KL.Super.Hybrid.rooms ⟨2⟩ f) (by same_terms) (by clear b; revert f; decide +kernel)]
  cases f <;> simp [expertWeights, cutWords, Rest, Weight.range, AllowsExperts, ShortLines, sizesOf, every_and, abs_le, volume, tops, b, ExpertRules.Extra, squared, Nat.lt_succ_iff] <;>
    constructor <;> intro h <;> clear * - h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> assumption
end
theorem live_eq (m : KL.Menu.Mask) (w) : m.live w = (List.range (m.axis.top + 1)).countP fun j => w m.layer (m.key ++ "*") [j] = 1 := by rw [List.countP_eq_length_filter]; rfl
theorem sizes_shape (w) : @sizesOf (shapeOf w) = Sizes.mk (topOf w 0 6 + 1) (topOf w 0 8 + 1) (topOf w 0 9 + 1) (topOf w 0 17 + 1) (topOf w 0 16 + 1) (topOf w 0 22 + 1) (topOf w 0 23 + 1) (topOf w 0 24 + 1) (topOf w 0 25 + 1)
    (max (2 ^ 20) (min (w 0 "model/super/group_epsilon" [0]) (2 ^ 40))) := by
  have g (a b c d e f g h i l p) : @sizesOf ⟨a, b, c, d, e, f, g, h, i, l, p⟩ = ⟨a + 1, b + 1, c + 1, d + 1, e + 1, g + 1, f + 1, h + 1, i + 1, l⟩ := rfl
  unfold shapeOf; rewrite [g]; with_reducible rfl
theorem sizes_eq (w) : @sizesOf (shapeOf w) = sizes w := by
  have t (n k top g) (h : (⟨0, k, ⟨top - 1, n⟩, g⟩ : KL.Menu.Mask) ∈ masks 0 ∧ top - 1 + 1 = top) : topOf w 0 n + 1 = max 1 ((List.range top).countP fun j => w 0 (k ++ "*") [j] = 1) := by
    have := top_is (w := w) h.1; rw [live_eq] at this; dsimp only at this; rw [h.2] at this; omega
  rewrite [sizes_shape]
  rewrite [t 6 "mask/d0" 8192 512 (by decide +kernel), t 8 "mask/group" 16 1 (by decide +kernel), t 9 "mask/member0" 16 2 (by decide +kernel), t 17 "mask/query0" 16 4 (by decide +kernel), t 16 "mask/key_head" 32 1 (by decide +kernel),
    t 22 "mask/expert" 64 1 (by decide +kernel), t 23 "mask/pick" 32 1 (by decide +kernel), t 24 "mask/m0" 16128 128 (by decide +kernel), t 25 "mask/s0" 16384 256 (by decide +kernel)]
  unfold sizes Conditions.live Nat.count
  simp only [String.reduceAppend]
theorem small (w) : (sizes w).neurons ≤ 16128 := max_le (by decide) (List.countP_le_length.trans List.length_range.le)
theorem ranges_iff (v) : (∀ r ∈ roomList, r.Holds v) ↔ ∀ name sizes least most, (name, sizes, least, most) ∈ ranges → Everywhere sizes (v name · ∈ Set.Icc least most) := by
  refine Iff.trans (b := ∀ x ∈ ranges, Everywhere x.2.1 (v x.1 · ∈ Set.Icc x.2.2.1 x.2.2.2)) ?_ ⟨fun h _ _ _ _ m => h _ m, fun h x m => h _ _ _ _ m⟩
  rw [show ranges = roomList.map fun r => (r.key, (tops r.axes).map (· + 1), r.least, r.most) by decide +kernel, List.forall_mem_map]
  exact forall₂_congr fun r m => every_le
attribute [local irreducible] sizes
variable [KL.Menu.Depth]
open KL.Menu (layers Depth.picks)
/-- The blocks of one layer. -/
theorem layer_iff {w} (T : family.Tidy w) {i} (hi : i < layers) (R : ∀ r ∈ roomList, r.Holds (w (256 + (i + 1))))
    (B : ∀ j < 3, w (i + 1) "mask/bytes*" [j] = w (i + 1) (key "three_bytes") [0] + if j < 2 then w (i + 1) (key "two_bytes") [0] else 0) :
    let N := sizes w; let v := w (256 + (i + 1)); let s (kind : String) := w (i + 1) (key kind) [0]
    (s "experts" = 1 → picked w ≤ 8 * housed w) ∧ @Live (shapeOf w) (bytesOf w (i + 1)) w (i + 1) ↔
    (s "state_space" = 1 → AllowsHeads N v) ∧ (s "attention" = 1 → AllowsAttention N v) ∧ (s "experts" = 1 → AllowsExperts N (s "three_bytes" = 1) v) ∧
    (s "narrow" = 1 → Lengths (v "out") [N.width] [N.groups, N.heads, 64] N.groups (8 * 2 ^ 36)) ∧ (s "wide" = 1 → Lengths (v "wide_out") [N.width] [N.groups, N.heads, 64] N.groups (8 * 9955842 ^ 2)) ∧
    ∀ x ∈ [("narrow", "out"), ("wide", "wide_out"), ("attention", "o"), ("experts", "shared_down")], s x.1 = 1 → ∀ j < 8, v (x.2 ++ "_keep") [j] = v (x.2 ++ "_keep") [0] ∧ v (x.2 ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22) := by
  have z := sizes_eq w; have sm := small w
  have n : ∀ q ∈ family.needs (i + 1), w (i + 1) (key q.1) [0] = 1 → 0 < q.2.live w := T.needs i hi
  have t5 : @Shape.pick (shapeOf w) = picked w - 1 := top_is (m := (masks 0).getD 5 KL.Menu.wide) (by decide +kernel)
  have t6 : @Shape.expert (shapeOf w) = housed w - 1 := top_is (m := (masks 0).getD 6 KL.Menu.wide) (by decide +kernel)
  have n6 (u) : 0 < housed w := n ("experts", (masks 0).getD 6 KL.Menu.wide) (by simp [family, masks, grained]) u
  have p2 : @Bytes.top (bytesOf w (i + 1)) ≤ 2 := min_le_right ..
  have pb (u : w (i + 1) (key "experts") [0] = 1) : @Bytes.top (bytesOf w (i + 1)) + 1 = if lit w (i + 1) "three_bytes" then 3 else 2 := by
    have t : @Bytes.top (bytesOf w (i + 1)) = _ := top_is (m := (masks (i + 1)).getD 9 KL.Menu.wide) (by simp [masks])
    rw [t, pieces T hi B u]; cases lit w (i + 1) "three_bytes" <;> rfl
  generalize shapeOf w = S at *; generalize bytesOf w (i + 1) = Y at *
  have p : piece.top ≤ 2 ∧ neuron.top ≤ 16127 := ⟨p2, by have : neuron.top + 1 = (sizes w).neurons := congrArg (·.neurons) z; omega⟩
  have h1 := heads_iff R p; have h2 := last_iff R p false; have h3 := last_iff R p true; have h4 := attention_iff R p
  have h5 (u) := (and_congr_left' (show picked w ≤ 8 * housed w ↔ Shape.pick + 1 ≤ 8 * (Shape.expert + 1) by have := n6 u; omega)).trans (experts_iff R p _ (pb u))
  simp only [z, Bool.false_eq_true, if_false, if_true, String.reduceAppend] at h1 h2 h3 h4 h5
  simp only [List.forall_mem_cons, String.reduceAppend]
  exact ⟨fun ⟨f, L⟩ => ⟨fun u => h1.1 (L.mamba u), fun u => (h4.1 (L.attention u)).1, fun u => ((h5 u).1 ⟨f u, L.experts u⟩).1, fun u => (h2.1 (L.narrow u)).1, fun u => (h3.1 (L.wide u)).1,
      fun u => (h2.1 (L.narrow u)).2, fun u => (h3.1 (L.wide u)).2, fun u => (h4.1 (L.attention u)).2, fun u => ((h5 u).1 ⟨f u, L.experts u⟩).2, nofun⟩,
    fun ⟨a, b, c, d, e, d', e', b', c', _⟩ => ⟨fun u => ((h5 u).2 ⟨c u, c' u⟩).1, fun u => h1.2 (a u), fun u => h2.2 ⟨d u, d' u⟩, fun u => h3.2 ⟨e u, e' u⟩, fun u => h4.2 ⟨b u, b' u⟩, fun u => ((h5 u).2 ⟨c u, c' u⟩).2⟩⟩
theorem exact_iff {w} (T : family.Tidy w) : Exact w ↔ Allows layers Depth.picks.1 w := by
  have wd : KL.Menu.width w = (sizes w).width := (width_is T).symm.trans (congrArg (·.width) (sizes_eq w))
  have pk : picked w = Conditions.live (w 0 "mask/pick*") 32 := live_eq ..
  have k (x) : key x = "mask/super/" ++ x := by unfold key; simp only [String.reduceAppend]
  have L := @layer_iff _ w T
  simp only [k, ranges_iff] at L
  constructor
  · rintro ⟨a, b, p, r, y, f, l⟩
    simp only [k, ranges_iff, wd] at b r y f
    exact ⟨a, b, pk ▸ p, fun i hi => ⟨r i hi, y i hi, (L hi (r i hi) (y i hi)).1 ⟨f i hi, l i hi⟩⟩⟩
  rintro ⟨a, b, p, h⟩
  have g (i hi) := (L hi (h i hi).1 (h i hi).2.1).2 (h i hi).2.2
  refine ⟨a, ?_, pk ▸ p, ?_, ?_, ?_, fun i hi => (g i hi).2⟩ <;> simp only [k, ranges_iff, wd]
  exacts [b, fun i hi => (h i hi).1, fun i hi => (h i hi).2.1, fun i hi => (g i hi).1]
variable {B : KL.Spec.Batch} (p : KL.Menu.parted KL.Menu.superParts family B ∧ KL.Menu.parted KL.Menu.pickParts KL.Menu.leaner B) {W : Tensors} (T : KL.Menu.super.Tidy W)
include p T
theorem tidy_seen : family.Tidy (seen W) := KL.Menu.tidy_seen p.1 (KL.Menu.tidy_seen p.2 T)
theorem allows (F : KL.Menu.super.Format W) : Allows layers Depth.picks.1 (seen W) := (exact_iff (tidy_seen p T)).1 (exact_of (tidy_seen p T) F)
theorem format_iff (small : ∀ i k l, 2 * |W i k l| < KL.Spec.prime) : KL.Menu.super.Format W ↔ Allows layers Depth.picks.1 (seen W) :=
  have s (K : KL.Menu.Parts) (w : Tensors) (h : ∀ i k l, 2 * |w i k l| < KL.Spec.prime) (i k l) : 2 * |K.seen w i k l| < KL.Spec.prime := KL.Menu.Parts.small (W := KL.Spec.ofWeights w) (fun _ _ => h ..) _ _
  ⟨allows p T, fun A => ((exact_iff (tidy_seen p T)).2 A).passes (tidy_seen p T) (s _ _ (s _ _ small))⟩
omit p T
/-- The family's own keys, beside the layers from 256 on. -/
def owns (k : String) : Bool := k ∈ ["start_count", "start_epsilon/low", "start_epsilon/high", "group_epsilon"].map ("model/super/" ++ ·) ++
  ["family", "layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"].map ("mask/super/" ++ ·) ++
  ["group", "member0", "query0", "key_head", "pick", "expert", "m0", "s0", "bytes"].flatMap fun x => ["mask/" ++ x, "mask/" ++ x ++ "*"]
/-- **A family that is off** passes with zeros. -/
theorem off (h : ∀ i k, 256 ≤ i ∨ owns k → W i k = 0) : Allows layers Depth.picks.1 (seen W) := by
  have z (i k) (m : (256 ≤ i ∨ owns k) ∧ k ≠ "*") : seen W i k = 0 := funext fun l => by rw [seen_is _ _ _ _ m.2, h i k m.1]; simp
  have o (i k) (m : owns k ∧ k ≠ "*") := z i k ⟨.inr m.1, m.2⟩
  refine ⟨fun x m => ?_, ?_, ?_, fun i _ => ⟨fun n s a b m l _ => ?_, ?_⟩⟩
  · dsimp only; rw [o _ _ (by revert x; decide +kernel)]; simp
  · rw [o _ _ (by decide +kernel)]; simp
  · rw [o _ _ (by decide +kernel)]; simp [Conditions.live]
  · have := (by decide +kernel : ∀ x ∈ ranges, x.1 ≠ "*" ∧ x.2.2.1 ≤ 0 ∧ 0 ≤ x.2.2.2) _ m
    dsimp only; rw [z _ _ ⟨.inl (by omega), this.1⟩]; exact this.2
  have s : ∀ x ∈ ["state_space", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"], seen W (i + 1) ("mask/super/" ++ x) = 0 := fun x m => o _ _ (by revert x; decide +kernel)
  simp only [List.forall_mem_cons] at s ⊢
  simp [s, o _ "mask/bytes*" (by decide +kernel), -String.reduceAppend]
end Allow.HybridFormat
