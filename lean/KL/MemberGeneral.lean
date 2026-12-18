-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneral.lean: a network of int_general in range has tensors in the class's format, which read back as the same function. -/
import KL.MemberGeneralThin
import KL.MemberGeneralBack
import KL.MemberLined
set_option maxRecDepth 20000
namespace KL.Eval.General
open Finset Allow.WideEq Allow.WideShared Allow.ClassFormat Broad
open Spec (Tensors Reach Cousins)
open Menu (Depth layers tokens Has broad)
open Conditions (IsSingle HasBits Unsigned)
variable {N : Network scheme} {M : TiledMLP} {C : Choice}
theorem pair_iff {i A} : pair N i = some (A, M) ↔ N.layers[i]? = some [.attention A, .tiledMLP M] := ⟨fun h => by unfold pair paired at h; split at h <;> cases h; assumption, congrArg paired⟩
/-- The least bound on a table's entries. -/
noncomputable def RoPE.root (R : RoPE) (m : ℕ) : ℕ := sInf {r : ℕ | R.ModulusAtMost m r}
theorem RoPE.rooted {R : RoPE} {m} (h : R.InBounds m) : R.ModulusAtMost m (R.root m) ∧ IsUnsigned 14 (R.root m) ∧ ∀ S : RoPE, S.Eqv R → ∀ ρ, 0 ≤ ρ → S.ModulusAtMost m ρ → R.root m ≤ ρ := by
  have s : (11586 : ℕ) ∈ {r : ℕ | R.ModulusAtMost m r} := fun y a k b t c => by
    obtain ⟨⟨p, q⟩, u, v⟩ : IsSigned 14 (R.table m y k t).1 ∧ IsSigned 14 (R.table m y k t).2 := (h y a k b).2.2 t c
    have := sq_le_sq' p q.le; have := sq_le_sq' u v.le; show (R.table m y k t).1 ^ 2 + (R.table m y k t).2 ^ 2 ≤ _; omega
  refine ⟨Nat.sInf_mem ⟨_, s⟩, ⟨Int.natCast_nonneg _, by have : R.root m ≤ _ := Nat.sInf_le s; omega⟩, fun S e ρ p u => ?_⟩
  lift ρ to ℕ using p; refine Int.ofNat_le.2 (Nat.sInf_le fun y a k b t c => ?_)
  simpa only [RoPE.table, vec_get, e.1 y a k b 0 two_pos, e.1 y a k b 1 one_lt_two, e.2 y a k b] using u y a k b t c
theorem start_to [Reach] {E : Ends} {T : Bool → RoPE} {d ω} (t : ∀ b, (T b).InBounds (32 * Reach.spans)) (n : E.embedding_norm.InBounds 1 40 (4227200 * ω)) (bias : E.bias_block < d / 512 ∧ d ≤ 8192) : ∃ a, let o := opening (32 * Reach.spans) E T a
    (Fit o ∧ ∀ b, a "roots" [b] = (T (b = 1)).root (32 * Reach.spans)) ∧ ∀ L : Conditions.Wide.Layer, Laid o L.w → L.n = d ∧ L.ω = ω ∧ L.long = Reach.long ∧ (∀ b, L.turn b = L.w "words/roots" [b]) → Four L.w ∧ L.AllowedStart := by
  obtain ⟨n1, n2, n3, g, cg, n4, x, n5, n6, n7, n8⟩ := n; have sp := rows_are
  obtain ⟨a, ea⟩ : ∃ a, ahead [("longest", fun _ => x), ("roots", fun l => (T (l.headD 0 = 1)).root (32 * Reach.spans))] 0 = a := ⟨_, rfl⟩; refine ⟨a, ?_⟩
  have r b : a "roots" [b] = (T (b = 1)).root (32 * Reach.spans) := by rw [← ea]; looked; rfl
  have f1 : Fit (ones 0 E.embedding_norm.words a) := fit_ones a <| by spread [singles, RMSNorm.words, ← ea, cg]; looked; exact ⟨n1, n4, ⟨n5.1, by have := n5.2; omega⟩, n2⟩
  have fit : Fit (opening (32 * Reach.spans) E T a) := List.forall_mem_append.2 ⟨f1, by
    have s {k} {x : ℤ × ℤ} (h : Menu.Small (2 ^ k - 1) x) : IsSigned (k + 1) x.1 ∧ IsSigned (k + 1) x.2 := by have := abs_le.1 h.1; have := abs_le.1 h.2; simp only [IsSigned, Nat.add_sub_cancel]; omega
    have z b y i k j := (t b y i k j).sizes (by omega)
    spread [r]
    exact ⟨fun _ _ => (RoPE.rooted (t _)).2.1, fun _ _ => by split <;> decide, fun _ _ => by split <;> decide, fun u c _ _ y i k j => ((t _ y i k j).2.2 u c).1, fun u c _ _ y i k j => ((t _ y i k j).2.2 u c).2,
      fun u c _ _ y i k j => (s ((z _ y i k j).1 u c.le)).1, fun u c _ _ y i k j => (s ((z _ y i k j).1 u c.le)).2, fun _ _ y i k j => (s ((z _ y i k j).1 _ le_rfl)).1, fun _ _ y i k j => (s ((z _ y i k j).1 _ le_rfl)).2,
      fun u c _ _ y i k j => (s ((z _ y i k j).2 u (by omega))).1, fun u c _ _ y i k j => (s ((z _ y i k j).2 u (by omega))).2⟩⟩
  refine ⟨⟨fit, r⟩, fun L k e => ?_⟩
  obtain ⟨k1, k2⟩ := List.forall_mem_append.1 k; have S q u := (laid_ones a f1 k1 q u).2; have v := Laid.in k2; have R := (List.forall_mem_append.1 (fit.all k)).2
  spread [singles, RMSNorm.words, ← ea, cg] at S; looked at S; spread [IsSigned, IsUnsigned, r] at v R; obtain ⟨v1, v2, v3, v4, v5, -⟩ := v
  refine ⟨fun q u => (laid_ones a f1 k1 q (List.mem_append_left _ u)).1, ?_⟩
  spread [Conditions.Wide.Layer.AllowedStart, Conditions.Wide.Layer.words, Conditions.Wide.Layer.number, Conditions.NormTakes, HasBits, Unsigned, R, S, e, and_self, true_and, Allow.ClassKind.positions_eq]
  refine ⟨fun c u => by rw [v3 c u, v2 _ (by omega)]; simp [Ends.constant, ← ite_and, and_comm], fun _ => ⟨?_, fun u c b i y j k l => ?_, ⟨n3, n6, n5.2, n8⟩, n7⟩⟩
  · rw [sum_congr rfl fun c u => v2 c (by have := mem_range.1 u; omega)]; simpa using bias.1
  rw [v4 u c b i y j k l, v5 u c b i y j k l, v1 b i]; exact (RoPE.rooted (t _)).1 y j k l u c
attribute [local instance] Depth.reach
variable [P : Depth] {D : Llama.Dial}
/-- What depends on the host. -/
structure Within (N : Network scheme) : Prop where
  ends : Ends.vocab N.ends = tokens ∧ Ends.context N.ends = Depth.context
  depth : 0 < N.layers.length ∧ N.layers.length ≤ layers
  steps : 512 ∣ Ends.d_model N.ends ∧ ∀ x ∈ N.layers, ∀ A M, x = [.attention A, .tiledMLP M] → 4 ∣ A.heads ∧ 8 ∣ M.experts
  fixed : (Depth.context = 1024 ∨ Depth.context = 8191) ∧ ∀ x ∈ N.layers, ∀ A M, x = [.attention A, .tiledMLP M] → A.pv_shift = (if Depth.context ≤ 1024 then 40 else 43) ∧ A.min_reciprocal = if Depth.context ≤ 1024 then 0 else 18
def Choice.Suits (C : Choice) (N : Network scheme) : Prop := (∀ b, (C.table b).InBounds (32 * Reach.spans)) ∧
  ∀ i, ∀ x ∈ pair N i, ((C.parts i).1 ≤ 4 ∧ (C.parts i).2 ≤ 64 ∧ x.2.dense_tiles = (C.parts i).1 * (C.parts i).2) ∧ ∀ R ∈ x.1.pos, R.written = (C.table (C.pick i)).written
/-- The tensors are those of lay, and the family sees its tables. -/
def Lays (N : Network scheme) (C : Choice) (w : Tensors) : Prop := (Sits N C ∧ ∀ i, (pair N i).isSome ↔ i < Menu.depth w) ∧ ∃ a, Has w .wide (lay N C a) ∧ ∀ i ≤ layers, Fit (tableAt N C a i) ∧ Laid (tableAt N C a i) (K.seen w i)
theorem Lays.tables {w} (h : Lays N C w) (b : Bool) : (C.table b).Eqv (rope (K.seen w 0) b.toNat) := by
  obtain ⟨-, a, -, l⟩ := h; have v := Laid.in (List.forall_mem_append.1 (l 0 (Nat.zero_le _)).2).2; spread [] at v; obtain ⟨-, -, -, -, -, v3, v4, -, -, v7, -⟩ := v
  have pick : decide (b.toNat = 1) = b := by cases b <;> rfl
  refine ⟨fun y m n j u v => ?_, fun y m n j => ((v7 0 (by have := rows_are; omega) _ b.toNat_lt y m n j).trans (by rw [pick]; rfl)).symm⟩
  interval_cases u; exacts [((v3 1 (by decide) _ b.toNat_lt y m n j).trans (by rw [pick, Menu.turnPower_one]; rfl)).symm, ((v4 1 (by decide) _ b.toNat_lt y m n j).trans (by rw [pick, Menu.turnPower_one]; rfl)).symm]
theorem lay_none {a i} (p : pair N i = none) (k) : lay N C a (i + 1) k = 0 := funext fun l => by_contra fun z => by simpa [tableAt, marks, p] using lay_cases z
theorem idle {w : Tensors} {i} (z : ∀ k, k ≠ "mask/wide/dense*" ∧ Menu.ownerOf (keyOf k) = .wide → ∀ l, K.seen w i k l = 0) : let L := @view _ (shape i (K.seen w)) (K.seen w) i; Four L.w ∧ L.Allowed := by
  split_ands; all_goals spelt [Four, Conditions.Wide.Layer.Allowed, Conditions.Wide.LayerInRange, Conditions.NeuronsInRange, IsSingle]; simp (disch := decide +kernel) only [z]; simp
section
variable {a : ℕ → Ints.Layer} {w : Tensors} (S : Sits N C) (h : Has w .wide (lay N C a))
include S h
theorem lit_of {n} (deep : ∀ i, (pair N i).isSome ↔ i < n) (wide : 0 < Menu.width w) : Lit broad w True n := by
  obtain ⟨y, e, h1, h2, h3, -, s⟩ := S; simp only [mem_Icc] at h1 h2 h3 s
  have g (m : Menu.Mask) (k) (u : m.key = k) (hi : m.layer ≤ layers) {x} (c : count N C m.layer (k ++ "*") = x ∧ count N C m.layer k = x / m.grain) (r : 0 < m.grain ∧ x ≤ m.axis.top + 1 ∧ m.grain ∣ x)
    (o : ∀ t ∈ [k ++ "*", k], Menu.ownerOf t = .wide ∧ ¬Menu.begins "wide/" t := by decide +kernel) : Gives w m x := gives_run r.1 r.2.1 r.2.2 (u ▸ c.1 ▸ has_mask h hi _ (o _ (.head _))) (u ▸ c.2 ▸ has_mask h hi _ (o _ (.tail _ (.head _))))
  have g1 := g headMask "mask/wide_head0" rfl (Nat.zero_le _) (x := y.1.heads / 2) (by tally [headMask, e, and_self]) (by simp [headMask, tops]; omega)
  have g2 := g groupMask "mask/wide_group" rfl (Nat.zero_le _) (x := y.2.expert_tiles) (by tally [groupMask, e, and_self]) (by simp [groupMask, tops]; omega)
  have g3 := g expertMask "mask/wide_expert" rfl (Nat.zero_le _) (x := y.2.experts) (by tally [expertMask, e, and_self]) (by simp [expertMask, tops]; omega)
  have g4 i (hi : i < layers) : let n f := (pair N i).elim 0 f; Gives w (K.parts (i + 1)) (n fun _ => (C.parts i).1) ∧ Gives w (K.groups (i + 1)) (n fun _ => (C.parts i).2) ∧ Gives w (chosenMask (i + 1)) (n (·.2.top_k)) := by
    have s := s i
    refine ⟨g (K.parts (i + 1)) "mask/wide/dense" rfl hi ?_ ?_, g (K.groups (i + 1)) "mask/wide/dense_groups" rfl hi ?_ ?_, g (chosenMask (i + 1)) "mask/wide/chosen" rfl hi ?_ ?_⟩ <;> simp only [Menu.Parts.parts, Menu.Parts.groups, chosenMask, count, marks] <;>
      generalize pair N i = x at s <;> cases x <;> tally [and_self] <;> simp_all [Menu.Parts.part, Menu.Parts.group, tops]
  have on i (hi : i < layers) : ∀ k ∈ ["block", "plain", "experts", "q", "k", "o", "down"], broad.on (i + 1) w k = ((pair N i).any fun x => ((switches x.1 x.2).lookup k).getD false).toNat := by
    have k k : broad.on (i + 1) w k = w (i + 1) ("mask/wide/" ++ k) [0] := rfl
    spread [k]; simp (disch := decide +kernel) only [fun k u => has_mask h hi k u, count, marks]; cases pair N i <;> tally [Option.any, show ∀ b : Bool, leading b.toNat [0] = b.toNat by decide, and_self]; rfl
  have up : broad.on 0 w "family" = 1 := (congrFun (has_mask h (Nat.zero_le _) "mask/wide/family") _).trans (by tally [e]; rfl)
  have lead i (hi : i < layers) : broad.on (i + 1) w (broad.lead (i + 1)) = (pair N i).isSome.toNat := (on i hi _ (.head _)).trans (by cases pair N i <;> rfl)
  refine ⟨fun | 0, _ => ?_ | i + 1, hi => ?_, fun | 0, _, _ => up | i + 1, hi, u => by rw [lead i hi, (deep i).2 u.2]; rfl, fun | 0, _, u => absurd ⟨trivial, Nat.zero_le _⟩ u | i + 1, hi, u => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [show broad.masks 0 = [headMask, groupMask, expertMask] by computes]; spread []; exact ⟨⟨_, g1⟩, ⟨_, g2⟩, _, g3⟩
  · rw [show broad.masks (i + 1) = [K.parts (i + 1), K.groups (i + 1), chosenMask (i + 1)] by computes]; spread []; exact ⟨⟨_, (g4 i hi).1⟩, ⟨_, (g4 i hi).2.1⟩, _, (g4 i hi).2.2⟩
  · rw [lead i hi, Bool.eq_false_iff.2 fun x => u ⟨trivial, (deep i).1 x⟩]; rfl
  · have o := on i hi; have b (c : Bool) : (c.toNat : ℤ) = 0 ∨ (c.toNat : ℤ) = 1 := by cases c <;> simp
    rw [show broad.parts = family.parts from rfl]; spread [family] at o ⊢; simp only [o, b, List.sum_cons, List.sum_nil, add_zero, and_true]
    cases pair N i <;> tally [Option.any]; · rfl
    rename_i x; by_cases c : x.2.top_k = 0 <;> simp [c]
  have o := on i hi; have t := g4 i hi; have s := s i
  rw [show broad.needs (i + 1) = [("block", Menu.wide), ("block", headMask), ("block", K.parts (i + 1)), ("block", K.groups (i + 1)), ("experts", expertMask), ("experts", groupMask), ("experts", chosenMask (i + 1))] by computes]
  spread [] at o ⊢; simp only [o, g1.live, g2.live, g3.live, t.1.live, t.2.1.live, t.2.2.live]
  generalize pair N i = x at s; obtain _ | x := x; · simp
  have := s x rfl; tally [Option.any]; refine ⟨fun _ => wide, ?_, ?_, ?_, ?_, ?_, fun u => Nat.pos_of_ne_zero fun c => by simp [c] at u⟩ <;> omega
theorem shaped {i x} (p : pair N i = some x) : let v := K.seen w; let Z := shape (i + 1) v; (x.1.heads = heads ∧ x.1.heads / 2 = Z.p + 1 ∧ x.2.experts = Z.e + 1 ∧ 8 ∣ experts) ∧
    (x.2.dense_tiles = Z.n + 1 ∧ x.2.experts = experts ∧ x.2.expert_tiles = Z.r + 1 ∧ (x.2.top_k ≠ 0 → x.2.top_k = Z.k + 1)) ∧ (K.parts (i + 1)).live w = (C.parts i).1 ∧ ∀ q ∈ switches x.1 x.2, v (i + 1) ("mask/wide/" ++ q.1) [0] = q.2.toNat := by
  obtain ⟨y, e, h1, h2, h3, -, s⟩ := S; obtain ⟨hi, s0, s1, s2, s3, s4⟩ := s i x p; simp only [mem_Icc] at h1 h2 h3 s1 s2
  have l (m : Menu.Mask) (k) (e : m.name.key = k) (u : Allow.WideEq.moved.lookup k = none ∧ k ≠ "mask/wide/dense*" ∧ ¬Menu.Parts.shared k = false := by decide +kernel) : m.live (K.seen w) = m.live w := by unfold Menu.Mask.live; rw [e, seen_shared w _ k u]
  have l1 := (l headMask "mask/wide_head0*" rfl).trans (has_live h (Nat.zero_le _) "mask/wide_head0*" ⟨rfl, rfl⟩ (by tally [e]; show _ ≤ 64; omega))
  have l2 := (l groupMask "mask/wide_group*" rfl).trans (has_live h (Nat.zero_le _) "mask/wide_group*" ⟨rfl, rfl⟩ (by tally [e]; exact h3.2))
  have l3 := (l expertMask "mask/wide_expert*" rfl).trans (has_live h (Nat.zero_le _) "mask/wide_expert*" ⟨rfl, rfl⟩ (by tally [e]; exact h2.1.2))
  have l4 := (l (chosenMask (i + 1)) "mask/wide/chosen*" rfl).trans (has_live h hi "mask/wide/chosen*" ⟨rfl, rfl⟩ (by tally [p]; exact s4))
  have l5 := has_live h hi (m := K.parts (i + 1)) "mask/wide/dense*" ⟨rfl, rfl⟩ (by tally [p]; exact s1.2)
  have l6 := has_live h hi (m := K.groups (i + 1)) "mask/wide/dense_groups*" ⟨rfl, rfl⟩ (by tally [p]; exact s2.2)
  have l7 := (dense_live (w := w) (i + 1)).1; tally [e, p] at l1 l2 l3 l4 l5 l6; rw [l5, l6, ← s3] at l7; have := s3 ▸ Nat.mul_pos s1.1 s2.1
  refine ⟨?_, ?_, l5, ?_⟩; iterate 2 (unfold experts; dsimp only [heads, Shape.p, Shape.e, Shape.k, Sized.Shape.n, Sized.Shape.r]; split <;> omega)
  spread [switches]; simp (disch := decide +kernel) only [seen_shared, fun k u => has_mask h hi k u]; tally [p, show ∀ b : Bool, leading b.toNat [0] = b.toNat by decide, and_self]
end
omit P in
theorem canon {x : ℤ} (h : IsUnsigned 7 (timesOf x)) : let t := timesOf x; let y := 96 / (1 + t); 0 < y → y ∣ 96 → t = 96 / y - 1 := by
  have : 0 ≤ x ∧ x ≤ 96 := by
    have := h.1; unfold timesOf at this; split at this; · omega
    exact ⟨not_lt.1 fun c => by have := Int.ediv_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ 96 by decide) c.le; omega, not_lt.1 fun c => by have := Int.ediv_eq_zero_of_lt (by decide) c; omega⟩
  obtain ⟨a, b⟩ := this; clear h; interval_cases x <;> decide
/-- What the lines ask beside the format. -/
theorem Lays.more {w} (h : Lays N C w) : let v := K.seen w; let c (t : ℤ) := let y := 96 / (1 + t); 0 < y → y ∣ 96 → t = 96 / y - 1
    (∀ i < Menu.depth w, w (i + 1) "wide/words/pick" [(!C.pick i).toNat] = 0) ∧ (∀ i < layers, Menu.depth w ≤ i → ∀ k ∈ ["q", "k", "o", "down"], w (i + 1) ("mask/wide/" ++ k) [0] = 0) ∧ (w 0 "mask/wide_expert" [0] = 1 ∧ w 0 "mask/wide_group" [0] = 1) ∧
    (∀ i < Menu.depth w, ∀ r < 8, w (i + 1) "wide/words/rule" [7, r] = 0) ∧ ∀ i < Menu.depth w, (∀ g < (denseMask (i + 1)).live v, c (v (i + 1) "words/times" [g])) ∧ ∀ g < groupMask.live v, c (v (i + 1) "words/routed_times" [g]) := by
  obtain ⟨⟨S, deep⟩, a, h, l⟩ := h; intro v c
  have k i (hi : i < Menu.depth w) : v (i + 1) "words/pick" [(!C.pick i).toNat] = 0 ∧ (∀ r, v (i + 1) "words/rule" [7, r] = 0) ∧ (∀ g < (denseMask (i + 1)).live v, c (v (i + 1) "words/times" [g])) ∧ ∀ g < groupMask.live v, c (v (i + 1) "words/routed_times" [g]) := by
    obtain ⟨x, p⟩ := Option.isSome_iff_exists.1 ((deep i).2 hi); have z := (shaped S h p).2.1; obtain ⟨_, -, -, -, -, -, s⟩ := S; have l := l _ (s i x p).1; rw [tableAt, p] at l
    have f := (List.forall_mem_append.1 l.1).2; replace l := (List.forall_mem_append.1 l.2).2; have u := Laid.in l; dsimp only [Sized.Shape.n, Sized.Shape.r] at z
    spread [attending, feeding, headed, tiling] at f l u
    refine ⟨by cases e : C.pick i <;> simp [v, l, Entry.at, e], by simp [v, l, Entry.at], fun g m => ?_, fun g m => ?_⟩ <;> simp (disch := omega) only [v, u] at m ⊢ <;> refine canon ?_ <;> simp (disch := omega) only [f]
  obtain ⟨y, e, -, h2, h3, -⟩ := S; simp only [mem_Icc] at h2 h3
  refine ⟨fun i hi => (congrFun (seen_own w _ "words/pick" (by decide +kernel)) _).symm.trans (k i hi).1, fun i hi u x m => ?_, ?_, fun i hi r _ => (congrFun (seen_own w _ "words/rule" (by decide +kernel)) _).symm.trans ((k i hi).2.1 r), fun i hi => (k i hi).2.2⟩
  · rw [h _ _ ((Menu.owner_low (by have := Menu.layers_le; omega) _).trans (by revert x; decide +kernel)), lay_none (Option.not_isSome_iff_eq_none.1 fun z => u.not_gt ((deep i).1 z))]; rfl
  rw [has_mask h (Nat.zero_le _) "mask/wide_expert", has_mask h (Nat.zero_le _) "mask/wide_group"]; tally [e]; exact ⟨if_pos (by omega), if_pos h3.1⟩
/-- **A member has tensors in the format that read back as written.** -/
theorem seated (s : Menu.fulfilled D) (b : Depth.broad) (W : Within N) (B : InBounds N) (c : C.Suits N) : Menu.Seated D .wide read N (fun i => (C.parts i).1) (Lays N C) := by
  obtain ⟨f, low, near⟩ : Depth.fixed ∧ Depth.least = 1024 ∧ ¬Depth.far := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | exact ⟨rfl, rfl, Bool.false_ne_true⟩ | cases b
  obtain ⟨_, g⟩ := served (Menu.near_suited s).1 b; have rows := rows_up b W.fixed.1; have sp := rows_are
  have fx i x (p : pair N i = some x) : x.1.pv_shift = (if 32 * Reach.spans = 1024 then 40 else 43) ∧ x.1.min_reciprocal = if 32 * Reach.spans = 1024 then 0 else 18 := by
    have := W.fixed.2 _ (List.mem_of_getElem? (pair_iff.1 p)) _ _ rfl; rw [← rows]; rcases W.fixed.1 with k | k <;> rw [k] at this ⊢ <;> exact this
  simp only [InBounds, W.ends.2, rows, W.ends.1] at B
  obtain ⟨H, X, G, _, ω, η, ⟨bias, ⟨hH, -⟩, hX, hG, -⟩, ⟨roots, ends, norm⟩, L⟩ := B
  obtain ⟨κ, fits⟩ := EndsFit.fits (b := 1) (by rwa [one_mul]) roots (nil_unsigned 14) W.depth W.steps.1; have wd : _ ∧ Ends.d_model N.ends ≤ 8192 ∧ _ := fits.width
  have deep i : (pair N i).isSome ↔ i < N.layers.length := ⟨fun u => by obtain ⟨x, u⟩ := Option.isSome_iff_exists.1 u; exact (List.getElem?_eq_some_iff.1 (pair_iff.1 u)).1,
    fun u => by obtain ⟨_, _, e, -⟩ := L _ (List.getElem_mem u); rw [pair_iff.2 (e ▸ List.getElem?_eq_getElem u)]; rfl⟩
  have each i x (p : pair N i = some x) : (x.1.heads = H ∧ x.2.experts = X ∧ x.2.expert_tiles = G) ∧ ∃ u v, 0 ≤ v ∧ x.1.InBounds (Ends.d_model N.ends) (32 * Reach.spans) ω η u v ∧ x.2.InBounds (Ends.d_model N.ends) ω η u v := by
    obtain ⟨_, _, ⟨⟩, u, v⟩ := L _ (List.mem_of_getElem? (pair_iff.1 p)); exact ⟨⟨u.1, u.2.1, u.2.2.1⟩, v⟩
  have S : Sits N C := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((deep 0).2 W.depth.1); have u := (each 0 y e).1; have st := W.steps.2 _ (List.mem_of_getElem? (pair_iff.1 e)) _ _ rfl
    refine ⟨y, e, ⟨u.1 ▸ hH, st.1⟩, ⟨u.2.1 ▸ hX, st.2⟩, u.2.2 ▸ hG, wd.2.1, fun i x p => ?_⟩
    obtain ⟨v, _, _, -, -, ⟨⟨_, r, _, t, z⟩, k, -⟩, -⟩ := each i x p; have q := (c.2 i x p).1; have := (q.2.2 ▸ z ▸ Nat.mul_pos (mem_Icc.1 r).1 (mem_Icc.1 t).1).ne'
    exact ⟨((deep i).1 (p ▸ rfl)).trans_le W.depth.2, by omega, mem_Icc.2 ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul this), q.1⟩, mem_Icc.2 ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul this), q.2.1⟩, q.2.2, k⟩
  have ⟨_, first, four, eight, _⟩ := S; rw [(each 0 _ first).1.1] at four; rw [(each 0 _ first).1.2.1] at eight; replace hH := four; replace hX := eight
  obtain ⟨a0, ⟨f0, r0⟩, st⟩ := start_to c.1 norm ⟨bias, wd.2.1⟩
  let turn (b : ℕ) : ℤ := if b < 2 then (C.table (b = 1)).root (32 * Reach.spans) else 0
  have pick (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl
  have aid i : ∃ a, ∀ x, pair N i = some x → let t := entries (Ends.d_model N.ends) (32 * Reach.spans) x.1 x.2 (C.pick i) a
      (Fit t ∧ Quiet x.1 x.2 a) ∧ ∀ w (sw : String → ℤ), Laid t w → (∀ q ∈ switches x.1 x.2, sw q.1 = q.2.toNat) → (viewed (Ends.d_model N.ends) x.1 x.2 Reach.long ω η turn w sw).Allowed := by
    cases p : pair N i with | none => exact ⟨0, fun _ e => by cases e⟩ | some x =>
    obtain ⟨u, _, _, v, y, z⟩ := each i x p
    refine (layer_to (turn := turn) (pick := C.pick i) Allow.ClassKind.positions_eq y z ⟨v, roots.1.1⟩ (by omega) (by omega) (fx i x p) fun R m ρ r t => ?_).imp fun a h _ e => by cases e; exact h
    simp only [turn, Bool.toNat_lt, if_true, pick]; exact (RoPE.rooted (c.1 _)).2.2 R (RoPE.written_eq.1 ((c.2 i x p).2 R m)) ρ r t
  choose a1 A1 using aid; let a : ℕ → Ints.Layer | 0 => a0 | i + 1 => a1 i
  have at' {i x} (p : pair N i = some x) : tableAt N C a (i + 1) = entries (Ends.d_model N.ends) (32 * Reach.spans) x.1 x.2 (C.pick i) (a1 i) := by rw [tableAt, p]; rfl
  have fit : ∀ i, Fit (tableAt N C a i) | 0 => f0 | i + 1 => by cases p : pair N i; exacts [by rw [tableAt, p]; exact List.forall_mem_nil _, at' p ▸ (A1 i _ p).1.1]
  have laid w (h : Has w .wide (lay N C a)) i hi := seen_laid h hi (S.roomy i).1 (S.roomy (a := a) i).2
  have first w h := Laid.in (List.forall_mem_append.1 (laid w h 0 (Nat.zero_le _))).2; spread [] at first
  generalize eO : Menu.Outer.of .. = O at fits
  have o w (u : Has w .all O.tensors) : w 0 "model/wide" [0] = ω ∧ w 0 "model/half_root" [0] = η ∧ w 0 "model/gain" [0] = Ends.logit_scale N.ends ∧ Menu.width w = Ends.d_model N.ends ∧ Menu.depth w = N.layers.length ∧ ∀ i, (shape i (K.seen w)).c + 1 = Ends.d_model N.ends := by
    have d := u.width fits.width.2; have e := u.depth fits.depth.2; have k1 := u.word (.head _); have k2 := u.word (.tail _ (.head _)); have k3 := u.word (k := "gain") (x := O.gain) (by simp)
    subst eO; exact ⟨k1, k2, k3, d, e, fun _ => (congrArg (· - 1 + 1) ((Menu.width_seen g).trans d)).trans (Nat.sub_add_cancel wd.1)⟩
  have dO : O.depth = N.layers.length := eO ▸ rfl
  refine ⟨O, lay N C a, ⟨lay_tiny fit, eO ▸ rfl, fun w u h => dO ▸ lit_of S h deep ((o w u).2.2.2.1 ▸ wd.1), fun w t u h T => (wide_format g T t).2 fun i hi => ?_, fun w u => ?_, fun _ => ⟨fun k j => ⟨nofun, fun _ x i y l => ?_⟩, fun _ i hi => ?_⟩⟩, dO, fun w u h => ?_⟩
  · have k1 : K.seen w 0 "model/wide" [0] = ω := (congrFun (seen_shared w 0 _ (by decide +kernel)) _).trans (o w u).1; have k2 : K.seen w 0 "model/half_root" [0] = η := (congrFun (seen_shared w 0 _ (by decide +kernel)) _).trans (o w u).2.1
    have d := (o w u).2.2.2.2.2 i; obtain _ | i := i; · exact st _ (laid w h 0 hi) ⟨d, k1, rfl, fun _ => rfl⟩
    cases p : pair N i with
    | none => exact idle fun k n l => by rw [seen_is _ _ _ n.1, h _ _ ((Menu.owner_low (by have := Menu.layers_le; omega) _).trans n.2), lay_none p]; split; exacts [rfl, ite_self _]
    | some x =>
    have l := at' p ▸ laid w h _ hi; obtain ⟨z, y, -, q⟩ := shaped S h p
    have r : (fun b => K.seen w 0 "words/roots" [b]) = turn := funext fun b => (congrFun (laid w h 0 (Nat.zero_le _) _ (List.mem_append_right _ (.head _))) _).trans (by simp [Entry.at, helper, word, turn, a, r0])
    refine ⟨(in_range (A1 i x p).1.1 l).1, ?_⟩; have := (A1 i x p).2 _ (fun k => K.seen w (i + 1) ("mask/wide/" ++ k) [0]) l q
    rwa [viewed, ← d, z.2.1, z.2.2.1, y.2.2.1, y.1, ← k1, ← k2, ← r] at this
  · rw [Menu.familyOf, show Spec.Ex.val _ _ _ = _ from (Menu.squares_are D (u.wide fits.width.2).runs).2.2, (o w u).1]; exact fits
  · obtain ⟨-, -, -, v1, v2, v3, v4, v5, v6, v7, v8⟩ := first _ fun _ _ _ => rfl
    simp (disch := decide +kernel) only [seen_own, String.reduceAppend] at v1 v2 v3 v4 v5 v6 v7 v8
    exact Menu.evenly_of (h := "wide/") (c.1 (x = 1) y l k j) ⟨fun u m => Prod.ext (v3 u (by omega) x i y l k j) (v4 u (by omega) x i y l k j), Prod.ext (v5 x i y l k j) (v6 x i y l k j),
      fun u m => Prod.ext (v7 u (by omega) x i y l k j) (v8 u (by omega) x i y l k j), fun u m => Prod.ext (v1 u m x i y l k j) (v2 u m x i y l k j)⟩
  · unfold Conditions.Wide.HasWindow; cases p : pair N i with
    | none => exact ⟨_, min_le_right .., fun x u y v => by rw [lay_none p, if_neg (by omega)]; rfl⟩
    | some x =>
    have l := Laid.in (List.forall_mem_append.1 (List.forall_mem_append.1 (at' p ▸ laid _ (fun _ _ _ => rfl) _ hi)).2).1; spread [attending] at l
    obtain ⟨-, _, _, -, ⟨y, -⟩, -⟩ := each i x p
    refine ⟨x.1.mask.getD (32 * Reach.spans), ?_, fun s m u n => (congrFun (seen_own _ (i + 1) "words/far" (by decide +kernel)) _).symm.trans (l.2.2.2.2.2.2.2.2.1 s m u n)⟩
    revert y; cases x.1.mask; exacts [fun _ => min_le_right .., fun y => (min_le_left ..).trans (low ▸ (y _ rfl).1)]
  obtain ⟨-, -, k3, d, e, z⟩ := o w u; have v2 := (first w h).2.1; have ls : Lays N C w := ⟨⟨S, e ▸ deep⟩, a, h, fun i hi => ⟨fit i, laid w h i hi⟩⟩
  suffices E : Eqv N (read w) from ⟨⟨thin S f (fun i x p => (A1 i x p).1.2) h (by have := u.wide fits.width.2; rwa [← eO] at this), (absurd · near)⟩, fun i hi k m => by
    obtain ⟨x, p⟩ := Option.isSome_iff_exists.1 ((deep i).2 (dO ▸ hi)); obtain rfl : k = "mask/wide/dense" := by simpa using m
    exact (shaped S h p).2.2.1, ⟨E.written.1.symm, E.written.2.symm⟩, E.alike, ls⟩
  refine ⟨⟨⟨W.ends.1, d.symm, W.ends.2, ?_, ?_, k3.symm⟩, ?_⟩, List.forall₂_iff_get.2 ⟨((List.length_map _).trans (List.length_range.trans e)).symm, fun i hi _ => ?_⟩⟩
  · refine ((List.findIdx_eq (by simpa [d] using bias)).2 ⟨by simp [v2 _ (show Ends.bias_block N.ends < 16 by omega)], fun j m => ?_⟩).symm
    simp [v2 j (by omega), m.ne]
  · have t := words_are (List.forall_mem_append.1 f0).1 (List.forall_mem_append.1 (laid w h 0 (Nat.zero_le _))).1; obtain ⟨-, -, -, _, cg, -⟩ := norm
    spread [singles, RMSNorm.words, cg] at t; looked at t; simp only [read, readAs, endsOf, normOf, String.reduceAppend, t, if_true, ← cg]
  · rw [W.ends.1]; subst eO
    exact ⟨fun v m => by simp [read, readAs, endsOf, (u.ends m).2.2, Menu.Outer.of], fun v m x y => ((if_pos ⟨m, by omega⟩).trans (((u.ends m).1 x).trans (if_pos y))).symm,
      fun v m x y => by simpa [read, readAs, endsOf, Menu.Outer.of, y] using ((u.ends m).2.1 0 x (by omega)).symm⟩
  obtain ⟨x, p⟩ := Option.isSome_iff_exists.1 ((deep i).2 hi); obtain ⟨-, _, _, -, y, t⟩ := each i x p; obtain ⟨q, r, -, lit⟩ := shaped S h p
  have l := at' p ▸ laid w h _ (hi.trans_le W.depth.2); have ft := (A1 i x p).1.1; let _ := shape (i + 1) (K.seen w); rw [← z (i + 1)] at l ft y t ⊢
  refine ⟨_, _, _, _, (List.getElem?_eq_some_iff.1 (pair_iff.1 p)).2, (List.getElem_map _).trans (by rw [List.getElem_range]; rfl), attention_back (v := K.seen w 0) ft l lit rfl y q.1 (fx _ _ p) fun R m => ?_, tiled_back ft l lit t r q.2.2.2⟩
  have k := RoPE.written_eq.1 ((c.2 i x p).2 R m); have t := ls.tables (C.pick i)
  exact ⟨fun y m n j u v => (k.1 y m n j u v).trans (t.1 y m n j u v), fun y m n j => (k.2 y m n j).trans (t.2 y m n j)⟩
end KL.Eval.General
