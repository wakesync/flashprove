-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BudgetRead.lean: the network in a class's weights keeps the require lines. -/
import KL.CcViewKit
import KL.ReadFrame
import KL.ReadInts
import KL.ReadGeneral
import KL.ReadHybridHeld
import KL.ReachFurther
namespace KL.Menu
open Spec Budget
open Dsl (Model Scheme Value)
attribute [-instance] Depth.plain Spec.Reach.short
attribute [local instance] Depth.reach
attribute [local irreducible] Mask.live
variable [P : Depth] {fs gs : List Family} {w y : Tensors} {F : Family} {Q : Mask → Prop} {bounds : List (List ℕ)} {D : Llama.Dial}
/-- The family is the model's, and reads w as y. -/
structure Stationed (fs : List Family) (w : Tensors) (F : Family) (y : Tensors) (Q : Mask → Prop) : Prop where
  (tidy : F.Tidy y) (deep : F.Deep y (depth w)) (format : F.Format y)
  switch : ∀ i, ∀ k ∈ F.whole :: F.parts.flatMap (·.2), F.key k ∈ switches fs (i + 1) ∧ y (i + 1) (F.key k) [0] = w (i + 1) (F.key k) [0]
  mask : ∀ i ≤ layers, ∀ m ∈ F.masks i, Q m → ∃ x ∈ masksAt fs i, x.key = m.key ∧ x.grain = m.grain ∧ x.live w = m.live y
theorem stationed (e : masksAt gs = masksAt fs ∧ switches gs = switches fs) (k : ok gs) (h : (body gs).Format w) (m : F ∈ gs) (on : F.on 0 w "family" = 1) : Stationed fs w F w fun _ => True := by
  obtain ⟨G, C⟩ := chosen k h.1
  obtain rfl := (C.others F m).resolve_right (on ▸ one_ne_zero)
  exact ⟨C.tidy _ m, C.deep, h.2 _ m, fun i k x => ⟨e.2 ▸ .tail _ (List.mem_flatMap.2 ⟨F, m, List.mem_map_of_mem x⟩), rfl⟩, fun i _ x a _ => ⟨x, e.1 ▸ .tail _ (List.mem_flatMap.2 ⟨F, m, a⟩), rfl, rfl, rfl⟩⟩
theorem Stationed.seen {K ms ax B} (S : Stationed fs w (F.inParts K ms ax) y Q) (c : parted K F B) : Stationed fs w F (K.seen y) fun m => K.split m.name = false ∧ Q { m with axis := K.short m.axis } :=
  ⟨tidy_seen c S.tidy, deep_seen c S.deep, S.format, fun i k x => (S.switch i k x).imp_right (on_seen c (.tail _ ((List.mem_cons.1 x).elim (· ▸ .head _) fun x => let ⟨q, a, b⟩ := List.mem_flatMap.1 x; .tail _ (List.mem_flatMap.2 ⟨q, a, .tail _ b⟩))) _).trans,
    fun i hi m a q => by
      have e : m.inParts K = [_] := if_neg (q.1 ▸ Bool.false_ne_true)
      obtain ⟨x, u, v⟩ := S.mask i hi _ (List.mem_flatMap.2 ⟨m, a, e ▸ .head _⟩) q.2
      exact ⟨x, u, v.1, v.2.1, by rw [v.2.2, Views.live_parts (((of_decide_eq_true c).2.2 i hi).1.1 m a), e]; simp⟩⟩
theorem Stationed.size (S : Stationed fs w F y Q) (a : affordable bounds fs) {i} (hi : i < layers) {k s} (m : Mask) (x : m ∈ F.masks (if (maskKey k s).1 then i + 1 else 0)) (q : Q m) (e : m.key = (maskKey k s).2 := by rfl) :
    (counted fs w).size i k s = m.live y / m.grain := by
  obtain ⟨z, u, v⟩ := S.mask _ (by split <;> omega) m x q
  simp only [counted, maskOf_eq a hi u (v.1.trans e), Option.elim, v.2]
theorem Stationed.has (S : Stationed fs w F y Q) {i k key} (x : key ∈ F.whole :: F.parts.flatMap (·.2)) (e : switchKey k = F.key key) (n : k ≠ .stream ∧ ¬(Depth.far ∧ ofWide k) ∧ k ≠ if Depth.grain = 256 then .coarse else .fine) :
    (counted fs w).has i k ↔ F.on (i + 1) y key = 1 := by have := S.switch i key x; simp only [counted, offered, offeredIn, e, n, this, Family.on, ne_eq, not_false_eq_true, and_self, false_or, true_and, decide_eq_true_eq]
theorem size_width {i k} : (counted fs w).size i k .width = width w / 512 := rfl
omit P in
def schemeOf (k : Budget.Kind) : Scheme := if ofInts k then .transformer else if ofWide k then .general else .hybrid
/-- A layer's text and the masks count alike. -/
def Alike (fs : List Family) (w : Tensors) (S : Scheme) (i parts : ℕ) (blocks : List Value) : Prop := parts ∈ Dsl.Cost.partings S blocks ∧ ∀ k ≠ .stream, schemeOf k = S →
  (Dsl.Cost.has S Depth.grain blocks k ↔ (counted fs w).has i k) ∧ ((counted fs w).has i k → ∀ s ∈ k.reads, Dsl.Cost.steps S Depth.grain blocks (width w) parts s = (counted fs w).size i k s)
structure Agrees (fs : List Family) (w : Tensors) (model : Model) (parts : ℕ → ℕ) : Prop where
  wide : model.width.most = width w
  live : ∀ i < depth w, Alike fs w model.scheme i (parts i) (model.blocks i)
  idle : ∀ i, depth w ≤ i → model.blocks i = [] ∧ parts i = 1
omit P in
theorem has_scheme {S step blocks k} (h : Dsl.Cost.has S step blocks k) (n : k ≠ .stream) : schemeOf k = S ∧ blocks ≠ [] := by
  refine ⟨by cases k <;> first | exact absurd rfl n | exact (of_decide_eq_true h).1.symm, ?_⟩
  rintro rfl; cases k <;> first | exact absurd rfl n | (revert h; cases S <;> simp [Dsl.Cost.has, Dsl.Cost.causal, Dsl.Cost.block, Dsl.Cost.plain, Dsl.Cost.size, Value.field, Value.isWord, Value.isNode, Value.most])
variable {model : Model} {parts : ℕ → ℕ} (A : Agrees fs w model parts)
include A
theorem Agrees.parted (i) : parts i ∈ Dsl.Cost.partings model.scheme (model.blocks i) := (lt_or_ge i (depth w)).elim (A.live i · |>.1) fun h => by rw [(A.idle i h).1, (A.idle i h).2]; cases model.scheme <;> decide
theorem Agrees.keeps (k : Budget.Keeps layers bounds (counted fs w)) : Budget.Keeps layers bounds (model.counts Depth.grain parts) := k.mono fun i _ x h => by
  by_cases n : x = .stream; · subst n; exact ⟨by simp [counted, offeredIn], List.forall_mem_singleton.2 (congrArg (· / 512) A.wide).le⟩
  have s := has_scheme h n; have := (A.live i (not_le.1 fun g => s.2 (A.idle i g).1)).2 x n s.1
  exact ⟨this.1.1 h, fun z m => (A.wide ▸ this.2 (this.1.1 h) z m :).le⟩
/-- The way back, if no other switch is on. -/
theorem Agrees.back (off : ∀ i < layers, ∀ k ≠ .stream, w (i + 1) (switchKey k) [0] = 1 → i < depth w ∧ schemeOf k = model.scheme) (k : Budget.Keeps layers bounds (model.counts Depth.grain parts)) : Budget.Keeps layers bounds (counted fs w) := k.mono fun i hi x h => by
  by_cases n : x = .stream; · subst n; exact ⟨rfl, List.forall_mem_singleton.2 (congrArg (· / 512) A.wide).ge⟩
  have s := off i hi x n ((of_decide_eq_true h).2.resolve_left n); have := (A.live i s.1).2 x n s.2
  exact ⟨this.1.2 h, fun z m => (A.wide ▸ this.2 h z m :).ge⟩
omit A
omit P in
theorem blocks_text {S : Eval.Scheme} {E : S.Ends} {n} {f : ℕ → List S.Block} (i) : (Eval.Network.written ⟨E, (List.range n).map f⟩).blocks i = if i < n then (f i).map (S.written · |>.inLayer i) else [] := by
  have r (g) (l : List Value) : Value.rewriteItems g l = l.map (·.rewrite g) := by induction l <;> simp [Value.rewriteItems, *]
  split <;> simp [Model.blocks, Model.layers, Model.field, Model.value, Value.field, Eval.Network.written, Value.entry, Value.inLayer, Value.rewrite, Value.items, *]
theorem agrees {S : Eval.Scheme} {E : S.Ends} {f : ℕ → List S.Block} {p : ℕ → ℕ} (a : (Eval.Network.written ⟨E, (List.range (depth w)).map f⟩).width.most = width w) (h : ∀ i < depth w, Alike fs w S.numerics i (p i) ((f i).map (S.written · |>.inLayer i))) :
    Agrees fs w (Eval.Network.written ⟨E, (List.range (depth w)).map f⟩) fun i => if i < depth w then p i else 1 :=
  ⟨a, fun i hi => by rw [blocks_text, if_pos hi, if_pos hi]; exact h i hi, fun i hi => ⟨(blocks_text i).trans (if_neg hi.not_gt), if_neg hi.not_gt⟩⟩
theorem far_same (x) [Reach.Deal] : masksAt (Reach.families x) = masksAt (@Reach.families _ x ⟨2⟩) ∧ switches (Reach.families x) = switches (@Reach.families _ x ⟨2⟩) := by
  rw [Reach.families_mix]; constructor <;> funext i <;> simp only [masksAt, switches, List.flatMap_map, List.map_map] <;> rfl
theorem families_countable (s : fulfilled D) (h : (body (families D)).Format w) : Countable (families D) w := by
  cases f : Depth.far; · exact countable (of_decide_eq_true (of_decide_eq_true (fulfilled.near s f)).1).2.1 h.1
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let N := Reach.dealOf farthest
  replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ h)
  have := countable (of_decide_eq_true k).1.2.2 h.1
  rw [Reach.families_mix] at this; simpa only [e, Countable, masks, switches, List.flatMap_map, List.map_map] using! this
omit P in
/-- Parts of dense neurons. -/
theorem split_in {S blocks} {p g : Mask} (n : S ≠ .hybrid) (e : Dsl.Cost.dense blocks = p.live w * g.live w) (pos : 0 < p.live w * g.live w) (a : p.axis.top = 3 ∧ g.axis.top = 63 := by exact ⟨rfl, rfl⟩) :
    p.live w ∈ Dsl.Cost.partings S blocks ∧ Dsl.Cost.dense blocks / p.live w = g.live w := by
  have := Super.Hybrid.live_le (w := w) p; have := Super.Hybrid.live_le (w := w) g; have z := Nat.pos_of_mul_pos_right pos
  simp only [Dsl.Cost.partings, if_neg n, e, List.mem_filter, Nat.mul_mod_right, Nat.mul_div_cancel_left _ z]; simp; omega
theorem framed_budgets {spec : Dsl.Spec} (h : spec.framed = .ok (.menu P D)) : spec.budgets = .ok Depth.budgets ∧ Depth.grain = spec.step ∧ ∃ l, narrowing D = some l := by
  obtain ⟨b, t, l, e, -, u, -, back⟩ := Dsl.Spec.framed_ok h; obtain ⟨z, rfl⟩ := Ends.Lineup.menu.inj e
  have g : 128 * (spec.step / 128) = spec.step := by unfold Dsl.Spec.step; dsimp only; split <;> rfl
  rw [z]; refine ⟨?_, ?_, l, back⟩ <;> unfold Dsl.Spec.graded <;> cases spec.far <;> assumption
theorem affordable_of_format {l} (e : narrowing D = some l) (f : (narrow D).Format w) (some : Depth.budgets ≠ []) : affordable Depth.budgets (families D) := let ⟨_, _, _, H⟩ := more_passes e f.2; afforded H some
theorem required {spec : Dsl.Spec} (h : spec.framed = .ok (.menu P D)) {family} (m : family ∈ spec.families) (A : spec.Affords family model) (some : Depth.budgets ≠ []) :
    ∃ parts : ℕ → ℕ, (∀ i < layers, parts i ∈ Dsl.Cost.partings model.scheme (model.blocks i)) ∧ Budget.Keeps layers Depth.budgets (model.counts Depth.grain parts) := by
  obtain ⟨u, g, -⟩ := framed_budgets h; have v := (Dsl.Spec.budgets_ok u family m).1
  rw [(Eval.framed_sizes h).1.2.2, g, ← v]; exact (A fun e => some (by rw [← v, e]; rfl)).1 (v ▸ some)
theorem affords {spec : Dsl.Spec} (h : spec.framed = .ok (.menu P D)) (s : fulfilled D) (f : (narrow D).Format w) {family} (m : family ∈ spec.families) (A : affordable Depth.budgets (families D) → ∃ parts, Agrees (families D) w model parts)
    (floor : family.scheme = .transformer → Depth.far → ∀ g < model.depth / 4, ∃ j < 4, Dsl.Cost.causal (model.blocks (4 * g + j))) : spec.Affords family model := fun _ => by
  obtain ⟨⟨-, -, d⟩, ⟨far, -⟩, -⟩ := Eval.framed_sizes h
  obtain ⟨u, x, l, back⟩ := framed_budgets h
  obtain ⟨v, c⟩ := Dsl.Spec.budgets_ok u family m
  refine ⟨fun some => ?_, fun line k y => ?_⟩
  · obtain ⟨-, W, rfl, H⟩ := more_passes back f.2
    rw [v] at some ⊢; obtain ⟨p, A⟩ := A (afforded H some)
    exact ⟨p, fun i _ => A.parted i, d ▸ x ▸ A.keeps (budgeted (families_countable s (format_is ▸ f.1 :)) H)⟩
  · have := c line k y; rw [this.2.2]; exact floor this.1 (far.trans (decide_eq_true this.2.1))
end KL.Menu

namespace KL.Eval
open Spec Menu Budget Dsl.Cost
attribute [-instance] Depth.plain Spec.Reach.short
attribute [local instance] Depth.reach
attribute [local irreducible] Mask.live
theorem General.text (A : General.Attention) (B : General.TiledMLP) (i step width p) : let l := [A.written.inLayer i, B.written.inLayer i]; let h := has .general step l; let s := steps .general step l width p
    (h .tiled = true ∧ h .ranked = decide (Dsl.Scheme.general = .general ∧ B.top_k ≠ 0) ∧ h .queryNorm = (A.q_norm matches .HeadNorm ..) ∧ h .keyNorm = (A.k_norm matches .HeadNorm ..) ∧ h .outNorm = (A.out_norm matches .OutNorm ..) ∧ h .downNorm = (B.out_norm matches .OutNorm ..)) ∧
    dense l = 0 + B.dense_tiles ∧ s .keys = A.heads / 4 ∧ s .neurons = B.expert_tiles ∧ s .experts = B.experts / 8 ∧ s .chosen = B.top_k := by
  refine ⟨⟨by computes, by computes, ?_, ?_, ?_, ?_⟩, by computes, by computes, by computes, by computes, by computes⟩
  · unfold General.Attention.written; cases A.q_norm <;> computes
  · unfold General.Attention.written; cases A.k_norm <;> computes
  · unfold General.Attention.written; cases A.out_norm <;> computes
  · unfold General.TiledMLP.written; cases B.out_norm <;> computes
theorem Transformer.text (A : Int.Attention) (B : Int.FeedForward) (i step width p) : let l := [A.written.inLayer i, B.written.inLayer i]; let h := has .transformer step l; let s := steps .transformer step l width p
    (h .layer = true ∧ h .routed = B.routed.isSome ∧ causal l = A.mask.isNone) ∧ dense l = B.mlp.hidden / 128 ∧ s .keys = A.kvHeads / 4 ∧ s .queries = A.heads / A.kvHeads ∧
    ∀ E ∈ B.routed, s .neurons = E.expert.hidden / 128 ∧ s .experts = E.experts / 32 := by
  refine ⟨⟨by computes, ?_, ?_⟩, ?_, by computes, by computes, ?_⟩
  · unfold Int.FeedForward.written; cases B.routed <;> computes
  · unfold Int.Attention.written; cases A.mask <;> computes
  · unfold Int.FeedForward.written; cases B.routed; · computes
    refine Eq.trans ?_ (Nat.zero_add _); computes
  · unfold Int.FeedForward.written; rintro E e; rw [e]; constructor <;> computes
theorem Hybrid.text (far Z y j i step width p) : let l := (Hybrid.layer far Z width y j).map (·.written.inLayer i); let h := has .hybrid step l; let s := steps .hybrid step l width p; let on := Super.Hybrid.lit y j
    (h .mamba = !on "through" ∧ h .narrow = (!on "through" && !on "wide") ∧ h .wide = (!on "through" && on "wide") ∧ h .attention = on "attention" ∧ h .latent = !on "attention" ∧
      h .fine = (h .latent && step = 256) ∧ h .coarse = (h .latent && step ≠ 256)) ∧ (on "through" = false → s .scans = Z.group + 1 ∧ s .pairs = (Z.group + 1) * (Z.head + 1) / (Z.group + 1) / 2) ∧
    (on "attention" = true → s .keys = Z.keyHead + 1 ∧ s .queries = (Z.keyHead + 1) * (Z.query + 1) / (Z.keyHead + 1) / 4) ∧
    (on "attention" = false → s .neurons = (Z.neuron + 1) / step ∧ s .experts = 8 * (Z.expert + 1) / 8 ∧ s .chosen = Z.pick + 1 ∧ s .shared = (Z.shared + 1) / 256 ∧ s .bytes = Super.Experts.bytes (on "three_bytes")) := by
  unfold Hybrid.layer Hybrid.first Hybrid.last; dsimp only
  generalize Super.Hybrid.lit y j "through" = a, Super.Hybrid.lit y j "wide" = b, Super.Hybrid.lit y j "attention" = c, Super.Hybrid.lit y j "three_bytes" = d
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, by simp [Dsl.Cost.has], by simp [Dsl.Cost.has]⟩, ?_, ?_, ?_⟩
  iterate 5 cases a <;> cases b <;> cases c <;> computes
  all_goals rintro rfl
  · constructor <;> computes
  · cases a <;> constructor <;> computes
  · cases a <;> cases d <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> computes
variable {spec : Dsl.Spec} [P : Depth] {D : Llama.Dial} {w : Tensors} {bounds}
section
variable (s : fulfilled D) (p : Depth.parted) (h : (body (families D)).Format w) (a : affordable bounds (families D))
include s p h a
theorem General.agrees (has : Depth.broad) (on : w 0 "mask/wide/family" [0] = 1) : Agrees (families D) w (General.read w).written fun i => if i < depth w then (broadParts.parts (i + 1)).live w else 1 := by
  have f : Depth.far = false := by cases f : Depth.far; exacts [rfl, absurd has (by simp [(far_parted f).2.1])]
  have c := of_decide_eq_true (of_decide_eq_true (fulfilled.near s f)).1; have g := (c.2.2.2.2.2.2.2.2 has).1
  have R := stationed ⟨rfl, rfl⟩ c.2.1 h (F := broad) (families_near (D := D) f ▸ mem_nearby.2 (.inl ⟨p, .inr (.inr ⟨has, rfl⟩)⟩)) on; have S := R.seen g
  refine Menu.agrees (by computes) fun i hi => ?_
  have lt := hi.trans_le S.deep.1; have up : Broad.family.on (i + 1) _ "block" = 1 := (S.deep.2 _ lt).trans (if_pos hi)
  have de := Views.live_parts (w := w) (((of_decide_eq_true g).2.2 _ lt).1.1 (Broad.denseMask (i + 1)) (.head _))
  generalize broadParts.seen w = v at *
  have need (k m) (x : (k, m) ∈ Broad.family.needs (i + 1)) : Broad.family.on (i + 1) v k = 1 → 0 < m.live v := S.tidy.needs i lt _ x
  simp only [Broad.family, Broad.whole, Broad.part, Nat.add_one_ne_zero, if_false, List.map, List.tail, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at need
  have n1 := need _ _ (.inr (.inl ⟨rfl, rfl⟩)) up; have n2 := need _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩))) up
  have d1 : 2 ∣ Broad.headMask.live v := (S.tidy.masks 0 (Nat.zero_le _) _ (.head _)).1; have d2 : 8 ∣ Broad.expertMask.live v := (S.tidy.masks 0 (Nat.zero_le _) _ (.tail _ (.tail _ (.head _)))).1
  letI := Broad.shape (i + 1) v
  obtain ⟨⟨t1, t2, t3, t4, t5, t6⟩, u1, u2, u3, u4, u5⟩ := General.text (attentionOf (v 0) (v (i + 1))) (tiledOf (v (i + 1))) i Depth.grain (Menu.width w) ((broadParts.parts (i + 1)).live w)
  replace de : _ = (broadParts.parts (i + 1)).live w * (broadParts.groups (i + 1)).live w := de.trans (congrArg _ (mul_one _))
  have q := split_in (S := .general) nofun (u1.trans ((Nat.zero_add _).trans ((Nat.sub_add_cancel n2).trans de))) (de ▸ n2)
  have keys {k} (e : maskKey k .keys = (false, "mask/wide_head0") := by rfl) := u2.trans (((show (Broad.headMask.live v - 1 + 1) * 2 / 4 = Broad.headMask.live v / 2 by omega)).trans (S.size a lt (k := k) (s := .keys) Broad.headMask (by rw [e]; exact .head _) ⟨by computes, trivial⟩ (by rw [e]; rfl)).symm)
  have parts {k} (e : maskKey k .parts = (true, "mask/wide/dense") := by rfl) := (Nat.div_one _).symm.trans (R.size a lt (k := k) (s := .parts) (broadParts.parts (i + 1)) (by rw [e]; exact .head _) trivial (by rw [e]; rfl)).symm
  have sw (k key) (x : key ∈ ["block", "plain", "experts", "q", "k", "o", "down"]) (e : switchKey k = Broad.family.key key) (n : ofWide k) : (Menu.counted (families D) w).has i k ↔ Broad.lit (v (i + 1)) key = 1 :=
    Broad.on_is key ▸ S.has x e ⟨(by rintro rfl; cases n), by simp [f], by split <;> rintro rfl <;> cases n⟩
  refine ⟨q.1, fun k n e => ?_⟩
  cases k <;> (try cases e) <;> simp only [Kind.reads, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨iff_of_true t1 ((sw .tiled "block" (by simp) rfl rfl).2 (Broad.on_is _ ▸ up)), fun _ => ⟨rfl, keys, parts, q.2.trans ((Nat.div_one _).symm.trans (R.size a lt (broadParts.groups (i + 1)) (.tail _ (.head _)) trivial).symm)⟩⟩
  · rw [sw .ranked "experts" (by simp) rfl rfl]; refine ⟨(Eq.congr_left t2).trans (by simp [tiledOf]), fun z => ?_⟩
    have z' := (Broad.on_is _).trans z; have := need _ _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) z'; have := need _ _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) z'; have := need _ _ (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))) z'
    rw [S.size a lt (s := .neurons) Broad.groupMask (.tail _ (.head _)) ⟨by computes, trivial⟩, S.size a lt (s := .experts) Broad.expertMask (.tail _ (.tail _ (.head _))) ⟨by computes, trivial⟩, S.size a lt (s := .chosen) (Broad.chosenMask (i + 1)) (.tail _ (.head _)) ⟨by computes, trivial⟩]
    refine ⟨rfl, u3.trans (show _ - 1 + 1 = _ / 1 by omega), u4.trans (show (if Broad.expertMask.live v - 1 = 0 then 8 else Broad.expertMask.live v - 1 + 1) / 8 = _ / 8 by split <;> omega), u5.trans ((if_pos z).trans (show _ - 1 + 1 = _ / 1 by omega))⟩
  · rw [sw .queryNorm "q" (by simp) rfl rfl]; exact ⟨(Eq.congr_left t3).trans (by simp only [attentionOf, headScale]; split_ifs <;> simp [*]), fun _ => keys⟩
  · rw [sw .keyNorm "k" (by simp) rfl rfl]; exact ⟨(Eq.congr_left t4).trans (by simp only [attentionOf, headScale]; split_ifs <;> simp [*]), fun _ => keys⟩
  · rw [sw .outNorm "o" (by simp) rfl rfl]; exact ⟨(Eq.congr_left t5).trans (by simp only [attentionOf, outScale]; split_ifs <;> simp [*]), fun _ => ⟨rfl, keys⟩⟩
  · rw [sw .downNorm "down" (by simp) rfl rfl]; exact ⟨(Eq.congr_left t6).trans (by simp only [tiledOf, outScale]; split_ifs <;> simp [*]), fun _ => ⟨rfl, parts⟩⟩
theorem Transformer.agrees (far : Depth.far = decide (8192 < Depth.context)) (has : Depth.ints) (on : w 0 "mask/ints/family" [0] = 1) : Agrees (families D) w (Transformer.readInts w D).written fun i => if i < depth w then ((intsParts D).parts (i + 1)).live w else 1 := by
  obtain ⟨S, pg, fa⟩ : let v := (intsParts D).seen w; let K := intsParts D; Stationed (families D) w Sized.family v (· ∈ Sized.family.masks 0) ∧ (∀ i < layers, let n := (Menu.counted (families D) w).size i .layer
      n .parts = (K.parts (i + 1)).live w / 1 ∧ n .groups = (K.groups (i + 1)).live w / 1 ∧ (Sized.denseMask (i + 1)).live v = (K.parts (i + 1)).live w * ((K.groups (i + 1)).live w * 1)) ∧
      (Depth.far → ∀ i, (Menu.counted (families D) w).has i .causal ↔ v (i + 1) "mask/ints/far" [0] = 1) := by
    have u {K : Menu.Parts} (e : K.mask = "mask/dense") : ∀ m ∈ Sized.family.masks 0, K.split m.name = false ∧ True := by simp [Sized.family, Parts.split, e, Mask.name, Sized.queryMask, Sized.headMask, Sized.groupMask, Sized.expertMask]
    cases f : Depth.far
    · have c := of_decide_eq_true (of_decide_eq_true (fulfilled.near s f)).1; have g := (c.2.2.2.2.2.2.2.1 p).1
      have R := stationed ⟨rfl, rfl⟩ c.2.1 h (F := Menu.ints D) (families_near (D := D) f ▸ mem_nearby.2 (.inl ⟨p, .inl ⟨has, rfl⟩⟩)) on; have S := R.seen g
      exact ⟨{ S with mask i hi m x q := S.mask i hi m x (u rfl m q) }, fun i lt => ⟨R.size a lt _ (.head _) trivial, R.size a lt _ (.tail _ (.head _)) trivial, Views.live_parts (((of_decide_eq_true g).2.2 _ lt).1.1 _ (.head _))⟩, nofun⟩
    obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let N := Reach.dealOf farthest
    replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ h)
    obtain ⟨⟨-, -, o⟩, -, ⟨g, -⟩, -⟩ := of_decide_eq_true k
    have R := stationed (e ▸ far_same x) o h ((Reach.mem_families x).2 (.inl ⟨has, rfl⟩)) on; have S := R.seen g; have de i (lt : i < layers) : (Sized.denseMask (i + 1)).live ((Reach.intsParts x).seen w) = _ := Views.live_parts (((of_decide_eq_true g).2.2 (i + 1) lt).1.1 _ (by simp [Reach.Int.family, Sized.family]))
    have two (i) : (Reach.ints x).masks (i + 1) = [(intsParts ⟨some x⟩).parts (i + 1), (intsParts ⟨some x⟩).groups (i + 1)] := by computes
    have T := Reach.Int.tidy_old S.tidy; have F := Reach.Int.format_old S.format; rw [ints_seen_far] at S T F de; rw [← (far_parted f).2.2] at T F
    exact ⟨⟨T, S.deep, F, fun i k m => S.switch i k (List.mem_append_left ["near", "far"] m), fun i hi m x q => S.mask i hi m x (u rfl m q)⟩, fun i lt => ⟨R.size a lt ((intsParts _).parts (i + 1)) (show _ ∈ (Reach.ints x).masks (i + 1) from two i ▸ .head _) trivial, R.size a lt ((intsParts _).groups (i + 1)) (show _ ∈ (Reach.ints x).masks (i + 1) from two i ▸ .tail _ (.head _)) trivial, (de i lt).trans (by computes)⟩,
      fun _ i => S.has (key := "far") (by simp [Reach.Int.family]) (if_pos f) ⟨nofun, nofun, by split <;> nofun⟩⟩
  refine Menu.agrees (by computes) fun i hi => ?_
  have lt := hi.trans_le S.deep.1; have up : Sized.family.on (i + 1) _ "block" = 1 := (S.deep.2 _ lt).trans (if_pos hi); obtain ⟨p1, p2, de⟩ := pg i lt
  generalize (intsParts D).seen w = v at *
  have need (k m) (x : (k, m) ∈ Sized.family.needs (i + 1)) : Sized.family.on (i + 1) v k = 1 → 0 < m.live v := S.tidy.needs i lt _ x
  have n1 := need "block" Sized.headMask (by simp [Sized.family, Sized.whole]) up; have n2 := need "block" (Sized.denseMask (i + 1)) (by simp [Sized.family, Sized.whole]) up
  obtain ⟨⟨t1, t2, t3⟩, u1, u2, u3, u4⟩ := Transformer.text (attentionOf (sharedOf v) Depth.context (v (i + 1))) (feedOf (sharedOf v) (v (i + 1)) ((Sized.denseMask (i + 1)).live v)) i Depth.grain (Menu.width w) (((intsParts D).parts (i + 1)).live w)
  rw [mul_one] at de; have q := split_in (S := .transformer) nofun (u1.trans ((Nat.mul_div_cancel_left _ (by decide)).trans de)) (de ▸ n2)
  have size (k s m) (x : m ∈ Sized.family.masks 0) (e : maskKey k s = (false, m.key) := by rfl) := (S.size a lt (k := k) (s := s) m (by rw [e]; exact x) x (by rw [e])).symm
  have heads (k) (e : maskKey k .keys = (false, Sized.headMask.key) ∧ maskKey k .queries = (false, Sized.queryMask.key) := by exact ⟨rfl, rfl⟩) := And.intro (u2.trans (size k _ _ (.tail _ (.head _)) e.1))
    (u3.trans (((Nat.mul_div_cancel_left _ n1).trans (Nat.div_one _).symm).trans (size k _ _ (.head _) e.2)))
  have sw (k key) (x : key ∈ ["block", "plain", "experts"]) (e : switchKey k = Sized.family.key key) (n : ofInts k) := S.has (i := i) x e ⟨(by rintro rfl; cases n), by cases k <;> simp [ofInts, ofWide] at n ⊢, by split <;> rintro rfl <;> cases n⟩
  refine ⟨q.1, fun k n e => ?_⟩
  cases k <;> (try cases e) <;> simp only [Kind.reads, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨iff_of_true t1 ((sw .layer _ (.head _) rfl rfl).2 up), fun _ => ⟨rfl, (heads _).1, (heads _).2, (p1.trans (Nat.div_one _)).symm, q.2.trans (p2.trans (Nat.div_one _)).symm⟩⟩
  · rw [sw .routed "experts" (by simp) rfl rfl, Sized.on_is]; refine ⟨(Eq.congr_left t2).trans (by simp [feedOf]), fun z => ?_⟩
    have := u4 _ (if_pos z)
    exact ⟨rfl, this.1.trans (((Nat.mul_div_cancel_left _ (by decide)).trans (Nat.div_one _).symm).trans (size _ _ Sized.groupMask (by simp [Sized.family]))), this.2.trans ((Nat.mul_div_mul_left _ 4 (show 0 < 8 by decide)).trans (size _ _ Sized.expertMask (by simp [Sized.family])))⟩
  refine ⟨(decide_eq_true_iff.trans (and_iff_right rfl)).trans ((Eq.congr_left t3).trans ?_), fun _ => heads _⟩
  cases f : Depth.far <;> rw [f] at far
  · exact iff_of_true (by simp [attentionOf, not_lt.1 (of_decide_eq_false far.symm)]) ((sw .causal _ (.head _) (if_neg (by simp [f])) rfl).2 up)
  · rw [fa f]; simp [attentionOf, (of_decide_eq_true far.symm).not_ge]
omit s p h in
theorem Hybrid.alike {F y Q far vocab context} {Z : Super.Hybrid.Shape} (S : Stationed (families D) w F y Q) (name : F.key = Super.Hybrid.key ∧ F.whole = "layer" ∧ F.parts = Super.Hybrid.family.parts) {g m q k t e n z : Mask} {b : ℕ → Mask}
    (ms : F.masks 0 = [g, m, q, k, t, e, n, z] ∧ ∀ i, F.masks (i + 1) = [b i] ∧ (F.needs (i + 1)).tail = ["state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip (F.masks 0)) (all : ∀ i, ∀ x ∈ F.masks i, Q x)
    (keys : (F.masks 0).map (fun x => (x.key, x.grain, min (x.live y - 1) x.axis.top)) = [("mask/group", 1, Z.group), ("mask/member0", 2, Z.head), ("mask/query0", 4, Z.query), ("mask/key_head", 1, Z.keyHead), ("mask/pick", 1, Z.pick), ("mask/expert", 1, Z.expert),
      ("mask/m0", Depth.grain, Z.neuron), ("mask/s0", 256, Z.shared)])
    (bytes : ∀ i < layers, ((b i).key = "mask/bytes" ∧ (b i).grain = 1) ∧ (y (i + 1) (Super.Hybrid.key "experts") [0] = 1 → (b i).live y = Super.Experts.bytes (Super.Hybrid.lit y (i + 1) "three_bytes"))) :
    Agrees (families D) w (Hybrid.read far Z y vocab context w).written fun i => if i < depth w then 1 else 1 := by
  refine Menu.agrees (by computes) fun i hi => ?_
  have T := Hybrid.text far Z y (i + 1) i Depth.grain (Menu.width w) 1
  change Menu.Alike _ _ .hybrid _ _ (List.map (·.written.inLayer i) (layer far Z (Menu.width w) y (i + 1))); dsimp only at T; generalize List.map _ _ = l at T ⊢; refine ⟨.head _, fun x nx ex => ?_⟩
  have lt := hi.trans_le S.deep.1; have up : F.on (i + 1) y F.whole = 1 := (S.deep.2 _ lt).trans (if_pos hi); have r := S.tidy.parts i lt
  have need := fun x u => S.tidy.needs i lt x (List.mem_of_mem_tail ((ms.2 i).2 ▸ u))
  have size (k s) (x : Mask) (u : x ∈ F.masks 0) {key gr top} (c : x.key = key ∧ x.grain = gr ∧ min (x.live y - 1) x.axis.top = top) (pos : 0 < x.live y) (e : maskKey k s = (false, key) := by rfl) : (top + 1) / gr = (Menu.counted (families D) w).size i k s := by
    have := Super.Hybrid.live_le (w := y) x; rw [S.size a lt x (by rw [e]; exact u) (all _ _ u) (by rw [e, c.1]), c.2.1, show top + 1 = x.live y by omega]
  have sw (k key) (x : key ∈ Super.Hybrid.family.parts.flatMap (·.2)) (e : switchKey k = Super.Hybrid.key key) (n : k ≠ .stream ∧ ofWide k = false) (c : k ≠ if Depth.grain = 256 then .coarse else .fine := by split <;> nofun) :=
    S.has (i := i) (.tail _ (name.2.2 ▸ x)) (name.1 ▸ e) ⟨n.1, by simp [n.2], c⟩
  have off {k} (c : k = if Depth.grain = 256 then Kind.coarse else .fine) : ¬(Menu.counted (families D) w).has i k := fun z => (of_decide_eq_true (of_decide_eq_true z).1).elim (by rintro rfl; split at c <;> cases c) (·.2.2 c)
  have by' (k) (e : maskKey k .bytes = (true, "mask/bytes") := by rfl) := S.size a lt (k := k) (s := .bytes) (b i) (by rw [e, if_pos rfl, (ms.2 i).1]; exact .head _) (all (i + 1) _ ((ms.2 i).1 ▸ .head _)) (by rw [e, (bytes i lt).1.1])
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7⟩, u1, u2, u3⟩ := T
  simp only [Family.on, name, ms.1, Super.Hybrid.family, List.forall_mem_cons, List.map, List.sum_cons, List.sum_nil, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq, (bytes i lt).1.2, Nat.div_one] at up r need keys sw by'
  replace size k s x (u : x ∈ [g, m, q, _, t, e, n, z]) := @size k s x (ms.1 ▸ u)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := keys; obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := need; have bt := (bytes i lt).2
  simp only [Nat.mul_div_cancel_left _ (Nat.succ_pos _), t5, Super.Hybrid.lit, decide_eq_true_eq, decide_eq_false_iff_not] at t1 t2 t3 t4 t6 t7 u1 u2 u3 bt
  simp only [Super.Hybrid.lit] at t5
  have d {x} := (Nat.div_one x).symm
  obtain ⟨f, hf⟩ : ∃ f : String → ℤ, ∀ k, y (i + 1) (Super.Hybrid.key k) [0] = f k := ⟨_, fun _ => rfl⟩
  simp only [hf] at up r sw n1 n2 n3 n4 n5 n6 n7 n8 bt t1 t2 t3 t4 t5 t6 t7 u1 u2 u3
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ : (¬f "through" = 1 ↔ f "state_space" = 1) ∧ (¬f "through" = 1 ∧ ¬f "wide" = 1 ↔ f "narrow" = 1) ∧ (¬f "through" = 1 ∧ f "wide" = 1 ↔ f "wide" = 1) ∧ (¬f "attention" = 1 ↔ f "experts" = 1) ∧
    (f "narrow" = 1 → f "state_space" = 1) ∧ (f "wide" = 1 → f "state_space" = 1) := by clear * - r up; omega
  have moe (k) (z : f "experts" = 1) (c : maskKey k .neurons = (false, "mask/m0") ∧ maskKey k .experts = (false, "mask/expert") ∧ maskKey k .bytes = (true, "mask/bytes") := by exact ⟨rfl, rfl, rfl⟩) := have u := u3 (o4.2 z)
    And.intro (u.1.trans (size k _ n (by simp) s7 (n7 z) c.1)) (And.intro (u.2.1.trans (d.trans (size k _ e (by simp) s6 (n6 z) c.2.1))) (u.2.2.2.2.trans ((bt z).symm.trans (by' k c.2.2).symm)))
  cases x <;> (try cases ex) <;> simp only [Kind.reads, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact absurd rfl nx
  · rw [sw .mamba "state_space" (by simp) rfl ⟨nofun, rfl⟩]; exact ⟨(Eq.congr_left t1).trans (by simpa using o1), fun z => have u := u1 (o1.2 z); ⟨rfl, u.1.trans (d.trans (size _ _ g (by simp) s1 (n1 z))), u.2.trans (size _ _ m (by simp) s2 (n2 z))⟩⟩
  · rw [sw .narrow "narrow" (by simp) rfl ⟨nofun, rfl⟩]; exact ⟨(Eq.congr_left t2).trans (by simpa using o2), fun z => ⟨rfl, (u1 (o1.2 (o5 z))).2.trans (size _ _ m (by simp) s2 (n2 (o5 z)))⟩⟩
  · rw [sw .wide "wide" (by simp) rfl ⟨nofun, rfl⟩]; exact ⟨(Eq.congr_left t3).trans (by simpa using o3), fun z => ⟨rfl, (u1 (o1.2 (o6 z))).2.trans (size _ _ m (by simp) s2 (n2 (o6 z)))⟩⟩
  · rw [sw .attention "attention" (by simp) rfl ⟨nofun, rfl⟩]; exact ⟨(Eq.congr_left t4).trans (by simp), fun z => ⟨rfl, (u2 z).1.trans (d.trans (size _ _ k (by simp) s4 (n4 z))), (u2 z).2.trans (size _ _ q (by simp) s3 (n3 z))⟩⟩
  · rw [sw .latent "experts" (by simp) rfl ⟨nofun, rfl⟩]; exact ⟨(Eq.congr_left t5).trans (by simpa using o4), fun c => have u := u3 (o4.2 c); ⟨rfl, (moe _ c).1, u.2.2.1.trans (d.trans (size _ _ t (by simp) s5 (n5 c))), u.2.2.2.1.trans (size _ _ z (by simp) s8 (n8 c))⟩⟩
  all_goals by_cases c : Depth.grain = 256
  · rw [sw .fine "experts" (by simp) rfl ⟨nofun, rfl⟩ (by simp [c])]; exact ⟨(Eq.congr_left t6).trans (by simpa [c] using o4), (moe _ ·)⟩
  · exact ⟨iff_of_false (fun z => by simp [c] at t6; exact absurd (t6.symm.trans z) nofun) (off (if_neg c).symm), (absurd · (off (if_neg c).symm))⟩
  · exact ⟨iff_of_false (fun z => absurd (t7.symm.trans z) (by simp [c])) (off (if_pos c).symm), (absurd · (off (if_pos c).symm))⟩
  · rw [sw .coarse "experts" (by simp) rfl ⟨nofun, rfl⟩ (by simp [c])]; exact ⟨(Eq.congr_left t7).trans (by simpa [c] using o4), (moe _ ·)⟩
theorem Hybrid.agrees (has : Depth.super) (on : w 0 "mask/super/family" [0] = 1) (context) : Agrees (families D) w (Hybrid.opened context w).written fun i => if i < depth w then 1 else 1 := by
  have u {K L : Menu.Parts} (e : K.mask = "" ∧ L.mask = "") (m : Mask) (n : m.key ≠ "") : K.split m.name = false ∧ L.split { m with axis := K.short m.axis }.name = false ∧ True := by simp [Parts.split, e, Mask.name, n, -String.empty_append]
  unfold Hybrid.opened; split <;> rename_i f
  · obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let N := Reach.dealOf farthest
    replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ h)
    obtain ⟨⟨-, -, o⟩, -, ⟨-, g, g'⟩, -⟩ := of_decide_eq_true k
    have S := ((stationed (e ▸ far_same x) o h ((Reach.mem_families x).2 (.inr (.inl ⟨has, rfl⟩))) on).seen g').seen g
    refine alike a S ⟨rfl, rfl, rfl⟩ ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ (fun i m k => u ⟨rfl, rfl⟩ m ?_) (by computes) fun i lt => ⟨⟨rfl, rfl⟩, fun z => (Super.Hybrid.Far.counted S.tidy S.format lt z).1⟩
    revert m; cases i <;> simp [Super.Hybrid.Far.family, Super.Hybrid.Far.masks, Super.Hybrid.grained]
  replace f := Bool.eq_false_iff.2 f; have c := of_decide_eq_true (of_decide_eq_true (fulfilled.near s f)).1; have g := (c.2.2.2.2.2.2.2.1 p).2
  have S := ((stationed ⟨rfl, rfl⟩ c.2.1 h (F := Menu.super) (families_near (D := D) f ▸ mem_nearby.2 (.inl ⟨p, .inr (.inl ⟨has, rfl⟩)⟩)) on).seen g.2).seen g.1
  simp only [Says.Menu.view, if_pos p]
  refine alike a S ⟨rfl, rfl, rfl⟩ ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ (fun i m k => u ⟨rfl, rfl⟩ m ?_) (by computes) fun i lt => ⟨⟨rfl, rfl⟩, fun z => (Super.Hybrid.counted S.tidy S.format lt z).1⟩
  revert m; cases i <;> simp [Super.Hybrid.family, Super.Hybrid.masks, Super.Hybrid.grained]
end
variable (h : spec.framed = .ok (.menu P D)) (s : fulfilled D) (f : (narrow D).Format w) {family} (m : family ∈ spec.families)
include h s f m
theorem General.affords (name : family.scheme = .general) (has : Depth.broad) (on : w 0 "mask/wide/family" [0] = 1) : spec.Affords family (General.read w).written :=
  Menu.affords h s f m (fun a => ⟨_, agrees s (framed_parted h) (format_is ▸ f.1 :) a has on⟩) (nomatch name.symm.trans ·)
theorem Hybrid.affords (name : family.scheme = .hybrid) (has : Depth.super) (on : w 0 "mask/super/family" [0] = 1) (context) : spec.Affords family (Hybrid.opened context w).written :=
  Menu.affords h s f m (fun a => ⟨_, agrees s (framed_parted h) (format_is ▸ f.1 :) a has on context⟩) (nomatch name.symm.trans ·)
theorem Transformer.affords (has : Depth.ints) (on : w 0 "mask/ints/family" [0] = 1) : spec.Affords family (Transformer.readInts w D).written := by
  obtain ⟨⟨-, c, -⟩, ⟨far, -⟩, -⟩ := framed_sizes h
  refine Menu.affords h s f m (fun a => ⟨_, agrees s (framed_parted h) (format_is ▸ f.1 :) a (c ▸ far) has on⟩) fun _ z g hg => ?_
  have fm : (body (families D)).Format w := (format_is ▸ f.1 :); have H := (further_of s z fm).1.1 has
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s z).1; let N := Reach.dealOf farthest
  replace fm : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ fm)
  have R := stationed (fs := Reach.families x) ⟨rfl, rfl⟩ (of_decide_eq_true k).1.2.2 fm ((Reach.mem_families x).2 (.inl ⟨has, rfl⟩)) on
  replace hg : g < depth w / 4 := hg.trans_eq (congrArg (· / 4) (by simp [Dsl.Model.depth, Dsl.Model.layers, Dsl.Model.field, Dsl.Model.value, Dsl.Value.field, Network.written, Dsl.Value.most, readInts, readAs, listed]))
  have le := R.deep.1; obtain ⟨j, hj, y⟩ := H.floored g (by omega) ((R.deep.2 (4 * g + 4) (by omega)).trans (if_pos (by omega)))
  refine ⟨3 - j, by omega, ?_⟩
  rw [readInts, readAs, listed, blocks_text, if_pos (by omega)]
  refine (Transformer.text _ _ _ 0 0 0).1.2.2.trans ?_
  rw [show 4 * g + (3 - j) + 1 = 4 * g + 4 - j by omega]; exact congrArg Option.isNone (if_pos (.inr y))
end KL.Eval
