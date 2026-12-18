-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralFits.lean: the blocks read from a layer in the family wide's format are in range. -/
import KL.EvalBoundsGeneral
import KL.SeatGeneralTiles
import KL.MemberLines
import KL.AllowWideShared
import KL.AllowClassKind
namespace KL.Eval.General
open Finset KL.Broad
open Ints (Layer word)
open Spec (Reach)
open Conditions (IsSingle HasBits Unsigned Everywhere innerOver gaugeOf hiddenPositions NeuronsInRange)
open Conditions.Wide (LayerInRange)
open Allow.WideShared (single_word ev_nil ev_cons)
variable [Reach] [Z : Shape] {m w : Layer} {ω η : ℤ}
abbrev seenAs (m w : Layer) (ω η : ℤ) : Conditions.Wide.Layer := ⟨w, fun k => w ("mask/wide/" ++ k) [0], Z.c + 1, Z.p + 1, Z.e + 1, Z.r + 1, range (Z.n + 1), ω, η, fun a => m "words/roots" [a], Reach.long⟩
macro "spelt" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
  String.reduceAppend, String.append_assoc, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, HasBits, Unsigned, ev_nil, ev_cons, $l,*] $[$loc]?)
omit [Reach]
theorem bytes_at {n x j c} (h : c < Z.c + 1) : bytesAt n x ((Z.c + 1) * j + c) = x [j, c] := by simp only [bytesAt, Nat.mul_add_div Z.c.succ_pos, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, add_zero]
theorem short_of {K κ n u} {x : List ℕ → ℤ} (b : ∀ j < (gaugeOf K).1.length, ∀ c < Z.c + 1, IsSigned 8 (x (u ++ [j, c]))) (h : innerOver K (Z.c + 1) x u u ≤ κ) : ShortCodedRow (gaugeOf K).1 (Z.c + 1) κ (bytesAt n fun k => x (u ++ k)) :=
  ⟨fun j a c k => by rw [bytes_at k]; exact b j a c k, (inner_eq fun _ _ _ k => ⟨(bytes_at (x := fun k => x (u ++ k)) k).symm, (bytes_at (x := fun k => x (u ++ k)) k).symm⟩).symm.trans_le h⟩
theorem rows_of {key ℓ} (h : ∀ c < Z.c + 1, ∑ h ∈ range (Z.p + 1), ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ k ∈ range 64, w key [c, h, y, p, k] ^ 2 ≤ ℓ ^ 2) : ShortRows (Z.c + 1) (heads * 128) (outOf w key ·) ℓ := fun c k =>
  ((tiles heads fun g e => w key (c :: spot g e) ^ 2).trans (all_heads fun h y p k => w key [c, h, y, p, k] ^ 2)).trans_le (h c k)
omit Z
theorem rows_are : ∀ [Reach], 32 * Reach.spans = 1024 ∧ Reach.more = 0 ∧ Reach.long = false ∨ 32 * Reach.spans = 8192 ∧ Reach.more = 3 ∧ Reach.long = true | ⟨false⟩ => .inl ⟨rfl, rfl, rfl⟩ | ⟨true⟩ => .inr ⟨rfl, rfl, rfl⟩
theorem spot_at {h p c} (k : c < 64) : spot h (64 * p + c) = [h / 2, h % 2, p, c] := by rw [spot, show (64 * p + c) / 64 = p by omega, show (64 * p + c) % 64 = c by omega]
theorem takes_of {e b ℓ} (four : ∀ x ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)], IsSingle w x.1 x.2) (h : Conditions.NormTakes w e b 50 ℓ) (f : w "words/outer_floor" [0] ≤ w "words/longest" [0]) : (normOf w "outer" true).InBounds e b ℓ := by
  have wd x k := single_word (four x k); have r x k := (four x k).1; spelt [] at wd r
  simp only [RMSNorm.InBounds, normOf, String.reduceAppend, wd, if_true]
  exact ⟨r.1, r.2.2.2, h.1, _, rfl, r.2.1, _, ⟨r.2.2.1.1, h.2.2.1⟩, h.2.1, f, h.2.2.2⟩
theorem tile_of {L : Conditions.Wide.Layer} {half front n g x t} (R : NeuronsInRange L.w half front n [("loudness", 11), ("peaks", 24)]) (k : g < n) (h : L.GroupFits half x g) :
    TileInBounds (acts L.w half t g) (scales L.w half t g) (L.w ("words/" ++ half ++ "peaks") [g]) := by
  obtain ⟨-, -, s, hs, u⟩ := R; obtain ⟨a, b, c, -⟩ := h
  have u x j := u x j [g] (.cons k .nil); simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at u
  obtain ⟨u1, -, u3, u4, u5, u6, u7, -⟩ := u
  obtain ⟨⟨p, q, r⟩, B⟩ := (bent_iff (c := fun j k => L.w ("words/" ++ half ++ "silu") [g, j, k]) fun _ _ _ _ => rfl).1 b; dsimp only at p
  have e : scales L.w half t g = L.w ("words/" ++ half ++ "gates") [g] := by show _ / _ = _; rw [← p, Int.mul_ediv_cancel _ (by omega)]
  rw [e]; simp only [Conditions.Wide.Layer.words, ← String.append_assoc] at c
  exact ⟨u3, _, activation_iff.2 ⟨⟨fun j y => ⟨fun i z => s [g, j, i] (.cons k (.cons y (.cons z .nil))), a j y⟩, u4.1.lt_of_ne (fun z => by rw [← z] at p; omega), q, ⟨_, p.symm⟩, u7.1, r⟩, _, _, _, ⟨hs [g] (.cons k .nil), u5, u6⟩, B⟩, c⟩
theorem below_of {L : Conditions.Wide.Layer} {k} (S : ∀ x ∈ [("plain_" ++ k, 20), (k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46)], IsSingle L.w x.1 x.2) (F : L.FactorFits k) :
    let x := word L.w ("words/plain_" ++ k); let f := L.number (k ++ "_factor"); (0 ≤ x ∧ x ≤ f) ∧ (L.switch k = 1 → FactorAtMost (word L.w ("words/" ++ k ++ "_eps")) (word L.w ("words/" ++ k ++ "_target")) f) := by
  have wd x k := single_word (S x k); have r x k := (S x k).1; simp only [List.forall_mem_cons] at wd r
  rw [show "words/plain_" ++ k = "words/" ++ ("plain_" ++ k) from String.append_assoc (s₁ := "words/") (s₂ := "plain_"), String.append_assoc, String.append_assoc, wd.1, wd.2.1, wd.2.2.1]
  exact ⟨⟨r.1.1, F.1⟩, fun u => ⟨r.2.1, r.2.2.1, _, r.2.2.2.1, (F.2 u).2⟩⟩
variable [Reach] [Z : Shape] (z : Z.ok) (R : LayerInRange (hiddenPositions Reach.long) w)
include z R
theorem head_of {k h f} {g : ℕ → ℤ} (mk : k ∈ ["q", "k"]) (hh : h < heads) (e : ∀ p < 2, ∀ c < 64, f [h / 2, h % 2, p, c] = g (64 * p + c)) (H : (seenAs m w ω η).HeadFits k (h / 2) (h % 2) f) : let N := (seenAs m w ω η).number
    HeadInBounds (Z.c + 1) h (headScale w k) (coded3 w k h ·) g (byHead 64 (w ("words/" ++ k) [·, ·, ·]) h) (N (k ++ "_factor")) (N "often") (N "head_sum") (N "root") (w ("words/" ++ (k ++ "_length")) [h / 2, h % 2]) := by
  have U x j := R.2.2.1 x (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, mk, j⟩)); spelt [] at U
  have T := single_word (R.1 (k ++ "_target", 60) (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_append_left ["o", "down"] mk, by simp⟩)))
  obtain ⟨s, -, -, least, sq, most, reach, len⟩ := U; obtain ⟨A, rad, long⟩ := H
  have a : h / 2 < 64 := by have := z.2.2.2.1; unfold heads at hh; omega
  have y : h % 2 < 2 := by omega
  replace A p (hp : p < 2) c (hc : c < 64) := A (p, c) (mem_product.2 ⟨mem_range.2 hp, mem_range.2 hc⟩)
  spelt [] at A rad long ⊢
  refine ⟨len _ a _ y, _, _, most _ a _ y, reach _ a _ y, fun c hc => ⟨s _ a _ y c hc, (A 0 two_pos c hc).2.1⟩, long, ?_⟩
  by_cases b : w ("words/" ++ (k ++ "_squared")) [h / 2, h % 2] = 1
  · simp only [b, if_true] at A rad
    refine .inl ⟨_, _, _, _, if_pos (A 0 two_pos 0 (by omega)).2.2.1, (HasRadius.congr fun _ _ _ _ => by simp).1 rad, fun p hp c hc => ⟨_, least _ a _ y p hp c hc, ?_⟩⟩
    simp only [firstOf, byHead, spot_at hc, String.append_assoc, T]; exact ⟨(A p hp c hc).1, (A p hp c hc).2.2.2⟩
  have b0 : w ("words/" ++ (k ++ "_squared")) [h / 2, h % 2] = 0 := by have := sq _ a _ y; omega
  simp only [b, if_false] at A
  refine .inr ⟨fun c hc => (A 0 two_pos c hc).2.2, (HasRadius.congr fun x p u q => ?_).1 rad⟩
  simp only [mem_product, mem_range] at p q
  rw [b0, sub_zero, one_mul, e _ p.1 _ p.2, e _ q.1 _ q.2, inner_eq (K := .finest) (a := coded3 w k h (64 * x.1 + x.2)) (b := coded3 w k h (64 * u.1 + u.2)) fun _ _ _ c => by simp only [coded3, bytes_at c, spot_at p.2, spot_at q.2, and_self]]; rfl
theorem scale_of {k} (mk : k ∈ ["q", "k"]) (F : (seenAs m w ω η).FactorFits k) : (headScale w k).AtMost heads ((seenAs m w ω η).number (k ++ "_factor")) := by
  have U x j := R.2.2.1 x (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, mk, j⟩)); spelt [] at U
  have B := below_of (fun x j => R.1 x (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_append_left ["o", "down"] mk, List.mem_append_left [_] j⟩))) F
  have := z.2.2.2.1
  unfold headScale; split; swap; · exact B.1
  simp only [String.append_assoc] at B ⊢
  exact ⟨B.2 ‹_›, fun h (a : h < (Z.p + 1) * 2) => ⟨fun e b => U.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega), fun g (b : g < (Z.p + 1) * 2) => U.2.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega)⟩⟩
omit z in
theorem out_of {k b n p} {s : Mat ℤ} (mk : k ∈ ["o", "down"]) (F : (seenAs m w ω η).FactorFits k) (h : ∀ c < Z.c + 1, ∀ i < n, IsSigned b (s c i)) : (outScale w k s p).AtMost b (Z.c + 1) n ((seenAs m w ω η).number (k ++ "_factor")) := by
  have B := below_of (fun x j => R.1 x (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_append_right ["q", "k"] mk, List.mem_append_left [_] j⟩))) F
  unfold outScale; split; exacts [⟨B.2 ‹_›, h⟩, B.1]
theorem attention_of (P : Placed m w) (low : 1024 ≤ reach w) (turn : ∀ t < 32 * Reach.spans, ∀ a < 2, ∀ y < 2, ∀ k < 64, m "words/cos" [t, a, y, k] ^ 2 + m "words/sin" [t, a, y, k] ^ 2 ≤ m "words/roots" [a] ^ 2) (roots : ∀ a < 2, 0 ≤ m "words/roots" [a]) :
    let L := seenAs m w ω η; let N := L.number; (∀ k ∈ ["q", "k", "o", "down"], L.FactorFits k) → L.AttentionFits → L.LengthsFit →
    (attentionOf m w).InBounds (Z.c + 1) (32 * Reach.spans) ω η (N "middle") (L.switch "o" * N "aside" * N "second_o_line" * (N "heads_root" * N "peak")) := by
  intro L N F ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨pick, root, far⟩, A⟩ ⟨⟨hr, _⟩, ⟨lo, _⟩, so, _, ⟨mid, _, top, _⟩, eps, _⟩
  have wd x k := single_word (R.1 x k); have s k n (j : (k, n) ∈ _ := by simp) : IsUnsigned n (N k) := (R.1 (k, n) j).1; have B := R.2.1; have U x j := R.2.2.1 x (List.mem_append_left _ j)
  spelt [] at wd B U
  obtain ⟨n, -, win⟩ := P.2; have re := reach_eq win; obtain ⟨c, -, -, p, -⟩ := id z
  have is := rows_are
  replace A h (k : h < (Z.p + 1) * 2) := A (h / 2) (show _ < Z.p + 1 by omega) (h % 2) (by omega)
  refine ⟨fun x k => ?_, N "cap", N "often", N "head_sum", N "peak", N "root", N "q_factor", N "k_factor", N "o_factor", N "heads_root", N "o_line", fun h => w "words/q_length" [h / 2, h % 2], fun h => w "words/k_length" [h / 2, h % 2],
    ?_, ⟨a1, a2, a3, a4, a5⟩, fun h (k : h < (Z.p + 1) * 2) e he => ⟨?_, ?_⟩, ⟨scale_of z R (.head _) (F _ (.head _)), scale_of z R (.tail _ (.head _)) (F _ (.tail _ (.head _))), ?_⟩, fun h (k : h < (Z.p + 1) * 2) => ?_,
    ⟨?_, fun x k i (j : i < (Z.p + 1) * 2 * 128) => B.2.2.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega), rows_of lo,
      out_of R (.head _) (F _ (by simp)) fun x k i (j : i < (Z.p + 1) * 2 * 128) => B.2.2.2.2.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega), fun _ _ _ _ e => ?_⟩, mid, top, rfl, ?_⟩
  · simp only [attentionOf, Option.mem_def] at k; split at k <;> cases k; omega
  · simp only [List.forall_mem_cons]
    exact ⟨s _ 44, s _ 16, ⟨(s _ 22).1, a6⟩, s _ 14, s _ 20, s _ 20, s _ 20, s _ 8, s _ 16, nofun⟩
  · have q := (A h k).2.2.2.1; simp only [List.forall_mem_cons] at q ⊢
    refine ⟨short_of (K := .finest) (fun j (a : j < 3) x y => B.1 _ ?_ _ ?_ _ ?_ _ ?_ _ a _ (by omega)) (q.1 _ ?_ _ ?_), short_of (K := .finest) (fun j (a : j < 3) x y => B.2.1 _ ?_ _ ?_ _ ?_ _ ?_ _ a _ (by omega)) (q.2.1 _ ?_ _ ?_),
      short_of (K := .finest) (fun j (a : j < 3) x y => B.2.2.1 _ ?_ _ ?_ _ ?_ _ ?_ _ a _ (by omega)) (q.2.2.1 _ ?_ _ ?_), nofun⟩ <;> omega
  · have q := (A h k).2.2.1; spelt [] at q; exact ⟨q.1 _ (by omega) _ (by omega), q.2 _ (by omega) _ (by omega)⟩
  · have st := s "still" 1; have p0 := U.1 0 two_pos; have p1 := U.1 1 one_lt_two
    have go a (k : a < 2) (le : m "words/roots" [a] ≤ N "root") : (rope m a).ModulusAtMost (32 * Reach.spans) (N "root") := fun y b x c t d => by rw [P.1 a k y b x c t d]; exact (turn t d a k y b x c).trans (pow_le_pow_left₀ (roots a k) le 2)
    simp only [L, N, sum_range_succ, sum_range_zero, zero_add, IsUnsigned] at pick root st; spelt [] at pick root st
    simp only [attentionOf]; split_ifs with u v
    · exact go 0 two_pos (by rw [u, show w "words/pick" [1] = 0 by omega] at root; show _ ≤ w "words/root" [0]; omega)
    · exact go 1 one_lt_two (by rw [v, show w "words/pick" [0] = 0 by omega] at root; show _ ≤ w "words/root" [0]; omega)
    rw [show w "words/pick" [0] = 0 by omega, show w "words/pick" [1] = 0 by omega] at root; show 1 ≤ w "words/root" [0]; omega
  · obtain ⟨q, q', -, -, score, o, least⟩ := A h k; have mix := U.2.2.2.1 (h / 2) (by omega) (h % 2) (by omega)
    refine ⟨head_of z R (.head _) k (fun _ _ _ _ => rfl) q, head_of z R (.tail _ (.head _)) k (fun _ _ _ c => by simp only [attentionOf, firstOf, spot_at c]; rfl) q', fun x y => U.2.2.1 _ (by omega) _ (by omega) _ y,
      le_trans (add_le_add (sum_congr rfl fun x y => ?_).le ?_) score, mix, ?_, ?_⟩
    · rw [mem_range] at y; simp only [show (h - h % 2 + x) / 2 = h / 2 by omega, show (h - h % 2 + x) % 2 = x by omega]; rfl
    · split; · exact (s _ 38).1
      rename_i u; have u : reach w ≠ 32 * Reach.spans := fun v => u (if_pos v)
      have := far (Reach.spans - 1) (by rw [Allow.ClassKind.spans_eq]; omega) 63 (by omega)
      rwa [show L.words "far" _ = _ from win _ (by omega) _ (by omega), if_pos (by omega)] at this
    · rw [exp_eq]; rcases is with q | q <;> simp only [attentionOf, q]; exacts [by simpa using mix.1, least q.2.2]
    · rw [Allow.ClassKind.extra_eq] at o; simp only [L] at o; spelt [] at o
      rcases is with q | q <;> simp only [attentionOf, q, N, L] at o ⊢ <;> spelt [] <;> omega
  · refine le_of_eq_of_le ?_ hr; simp [attentionOf, heads, L]; ring
  · simp only [attentionOf, outScale] at e; split at e <;> cases e
    rename_i u; exact ⟨_, _, congrArg some wd.2.2.1, s "aside" 22, s "second_o_line" 16, rows_of (so u), by rw [show L.switch "o" = 1 from u, one_mul]; rfl⟩
  simp only [attentionOf, normOf, String.reduceAppend, wd]; exact ⟨s "inner_eps" 90, eps, s "inner_floor" 34⟩
theorem tiled_of {aside} (parts : ∃ p ∈ Icc 1 4, ∃ g ∈ Icc 1 64, Z.n + 1 = p * g) (eight : Z.e ≠ 0 ∨ Broad.lit w "experts" = 1 → 8 ∣ Z.e + 1) (four : ∀ x ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)], IsSingle w x.1 x.2) :
    let L := seenAs m w ω η; let N := L.number; aside = L.switch "o" * N "aside" * N "second_o_line" * (N "heads_root" * N "peak") → 0 ≤ L.switch "experts" → L.FactorFits "down" → L.NeuronsFit → L.LengthsFit → (L.switch "experts" = 1 → L.ExpertsFit) →
    (tiledOf w).InBounds (Z.c + 1) ω η (N "middle") aside := by
  intro L N e on F ⟨cap, G, hl⟩ ⟨⟨_, dr⟩, ⟨_, dl⟩, _, dn, ⟨_, last, _, top⟩, _, o, fl⟩ X
  have wd x k := single_word (R.1 x k); have s k n (j : (k, n) ∈ _ := by simp) : IsUnsigned n (N k) := (R.1 (k, n) j).1; have B := R.2.1; have U x j := R.2.2.1 x (List.mem_append_left _ j)
  have D := R.2.2.2.1; have E := R.2.2.2.2; unfold NeuronsInRange at D E
  spelt [] at wd B U D E
  obtain ⟨c, n, r, -, few, k8⟩ := id z; obtain ⟨-, -, -, -, bias, bonus, rule, most⟩ := U
  have pl x (k : x < experts) : place x < 256 := by
    by_cases y : Z.e = 0; · simp only [place, experts, y, if_true] at k ⊢; omega
    have := place_lt (eight (.inl y)) (experts_eq (eight (.inl y)) ▸ k); omega
  have lines {half} {u : List ℕ} {t i} (G : L.GroupFits half u (i / 128)) key (j : key ∈ ["gate", "up"]) (b : ∀ j < 2, ∀ c < Z.c + 1, IsSigned 8 (w (half ++ key) (u ++ [i / 128, i % 128] ++ [j, c]))) : ShortCodedRow gaugeOfTwo (Z.c + 1) (N "inner_cap") (into w (half ++ key) u t i) := by
    have := short_of (K := .fine) (n := 2) b (G.2.2.2 key j _ (Nat.mod_lt _ (by omega))); simp only [List.append_assoc] at this; exact this
  replace G g (k : g < Z.n + 1) := G g (mem_range.2 k)
  refine ⟨⟨parts, by simp only [tiledOf]; split <;> omega, ?_⟩, N "inner_cap", N "h_length", N "down_factor", N "dense_root", N "down_line", N "end", L.switch "experts" * N "routed_down_line" * (∑ r ∈ range 8, L.words "largest" [r]) * N "loudest",
    (w "words/peaks" [·]), ?_, cap, fun g (k : g < Z.n + 1) => ⟨tile_of (L := L) R.2.2.2.1 (by omega) (G g k), D.2.2.2.2.2.1 g (by omega)⟩, fun i (k : i < (Z.n + 1) * 128) => ⟨lines (G _ (by omega)) _ (.head _) fun j a x y => D.1.1 _ (by omega) _ (by omega) _ a _ (by omega),
      lines (G _ (by omega)) _ (.tail _ (.head _)) fun j a x y => D.1.2 _ (by omega) _ (by omega) _ a _ (by omega), fun x y => D.2.1 _ (by omega) _ (by omega) _ (by omega)⟩, hl,
    ⟨le_of_eq_of_le (by simp [tiledOf, L]; ring) dr, fun x y => (tiles _ fun g j => (w "down" [x, g, j] * w "words/loudness" [g]) ^ 2).trans_le (dl x y),
      out_of R (.tail _ (.head _)) F fun x y i (j : i < (Z.n + 1) * 128) => B.2.2.2.2.2.2 _ (by omega) _ (by omega) _ (by omega), fun _ _ _ _ e => ?_⟩,
    ⟨mul_nonneg (mul_nonneg (mul_nonneg on (s _ 28).1) (sum_nonneg fun x y => (most x (mem_range.1 y)).1)) (s _ 40).1, fun u => ?_⟩, ?_, top, takes_of four o fl⟩
  · simp only [TiledMLP.ExpertsTyped, tiledOf, routerOf, wd]
    exact ⟨s "lift" 46, s "by_sigmoid" 22, fun x y => ⟨bias _ (pl x y), bonus _ (pl x y)⟩, fun x y => rule x (by omega), fun g y => ⟨E.2.2.2.2.2.1 g (by omega), ⟨_, E.2.2.2.2.1 g (by omega), rfl⟩, E.2.2.1 g (by omega)⟩⟩
  · simp only [List.forall_mem_cons, tiledOf, wd]; exact ⟨s _ 44, s _ 31, s _ 20, s _ 8, s _ 28, s "keep" 22, nofun⟩
  · simp only [tiledOf, outScale, String.reduceAppend, wd] at e; split at e <;> cases e
    exact ⟨rfl, dn ‹_›⟩
  swap; · simp only [tiledOf, wd, e]; exact last
  replace u : Broad.lit w "experts" = 1 := by_contra fun v => u (if_neg v)
  obtain ⟨w1, lift, sh, flat, loud, X⟩ := X u; have ee := experts_eq (eight (.inr u))
  have lt x (k : x < experts) := (place_lt (eight (.inr u)) (ee ▸ k)).1
  refine ⟨⟨(Nat.le_of_dvd Z.e.succ_pos (eight (.inr u))).trans_eq ee.symm, w1⟩, N "routed_down_line", N "loudest", (L.words "largest" [·]), (w "words/routed_peaks" [·]), s _ 28, s _ 40, ?_, fun g (k : g < Z.r + 1) => tile_of (L := L) R.2.2.2.2 (by omega) ((X 0 Z.e.succ_pos).2.2.1 g k), loud,
    fun x k => ⟨fun y j => (tiles _ fun g j => w "routed_down" [place x, y, g, j] ^ 2).trans_le ((X _ (lt x k)).2.2.2 y j), fun i (j : i < (Z.r + 1) * 128) => have G := (X _ (lt x k)).2.2.1 (i / 128) (show _ < Z.r + 1 by omega)
      ⟨lines G _ (.head _) fun j a _ y => E.1.1 _ (pl x k) _ (by omega) _ (by omega) _ a _ (by omega), lines G _ (.tail _ (.head _)) fun j a _ y => E.1.2 _ (pl x k) _ (by omega) _ (by omega) _ a _ (by omega),
        fun _ y => E.2.1 _ (pl x k) _ (by omega) _ (by omega) _ (by omega)⟩⟩, by rw [show L.switch "experts" = 1 from u, one_mul]⟩
  simp only [Router.InBounds, tiledOf, routerOf, wd]
  refine ⟨lift, fun x k => ⟨fun _ y => B.2.2.2.2.1 _ (pl x k) _ (by omega), (X _ (lt x k)).1, (X _ (lt x k)).2.1⟩, N "flat", or_iff_not_imp_left.2 fun f => ?_, fun x k => ⟨most x k, by rw [ee]; exact sh x k⟩⟩
  have p x (k : x ∈ range (Z.e + 1)) := (bonus x (by have := mem_range.1 k; omega)).1
  have q := (add_eq_zero_iff_of_nonneg (s _ 22).1 (sum_nonneg p)).1 (flat.resolve_left f)
  exact ⟨by have := s "flat" 1; unfold IsUnsigned at this; omega, q.1, fun x k => (sum_eq_zero_iff_of_nonneg p).1 q.2 _ (mem_range.2 (lt x k))⟩
end KL.Eval.General
