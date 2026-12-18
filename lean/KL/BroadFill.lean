-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadFill.lean: honest tables of a layer of the family wide, if its numbers fit (after WideFits). -/
import KL.BroadForced
import KL.BroadFillRanks
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (pA cA member code_bits)
open Sized (folded channel dense line val_line)
open Wide (yA five)
variable [Z : Shape] [Reach] {W : World} {e : Env} {B : Batch} {a s t i : ℕ}
local notation "w₀" => World.weights W 0
local notation "wᵢ" => World.weights W i
omit Z in
theorem keys_filled {l K n y v Y Z} (hl : vals e (tok B K) = l) (h : Laid W ⟨.cell, i, "keys"⟩ l (keyFields n Y Z)) (hy : y.val W e = Y) (hv : v.val W e = Z) (hq : W ⟨.cell, i, "k"⟩ l = round Y n)
    (small : |round Y n| ≤ 2 ^ 94) (hZ : |Z| ≤ 8257120) : (keys B i K n y v).own.At W e ∧ spell (planes W ⟨.cell, i, "keys"⟩ l) (n + 8) 15 = clamp (round Z 8 + 2 ^ 14) 9 6 := by
  subst hl
  have p := spell_mod h.2.2; have q := h.2.2.2.1 (clamp_range _ 9 6).1 (clamp_range _ 9 6).2; have r := h.2.2.2.2
  simp only [zero_add] at p q r
  have cl := clamp_fill (c := cell i "keys" (tok B K)) (f := n + 17) (first := n + 23) r (clamp_top' (low := 9) h.1 q) (by rw [abs_le] at hZ; rw [Ints.round]; omega)
  refine ⟨tab_of h.1 (zero_cons.2 ⟨rounded_fill h.2 hy hq, zero_cons.2 ⟨?_, cl.1⟩⟩) (whole_of (hq ▸ small)), q⟩
  have u := cl.2
  values [hv, p, q] at u ⊢
  exact dvd_eq (by generalize clamp .. = z at *; rw [Ints.round] at u; omega)
section
variable (m w : Layer) (X : ℕ → Row) (B i t) (G : List ℕ → ℤ)
def normTables (key : String) (x : List ℕ → ℤ) : List (String × (List ℕ → List (ℕ × ℤ))) := let q l := x l + word w ("words/" ++ key ++ "_eps")
  [(key ++ "/roots", fun l => [(51, (q l).sqrt), (52, q l - (q l).sqrt * (q l).sqrt), (52, 2 * (q l).sqrt - (q l - (q l).sqrt * (q l).sqrt))]), (key ++ "/factors", fun l => divided 20 51 (word w ("words/" ++ key ++ "_target")) ((q l).sqrt + 1))]
def four {α} (f : ℕ → ℕ → ℕ → ℕ → α) : List ℕ → α := five fun a b c d _ => f a b c d
def onNeuron {α} (f : ℕ → ℤ → ℤ → α) : List ℕ → α := four fun g j _ _ => let sum key := line codeFine (input m (coded m w X t · / 8)) fun k => w key (g :: j :: k); f g (sum "gate") (sum "up")
def radicand (key : String) : List ℕ → ℤ := four fun h y _ _ => if key ∈ ["q", "k"] then squares m w X key t h y else squared (if key = "o" then output m w X "second_o" t else second m w (coded m w X t))
def bodyTables : List (String × (List ℕ → List (ℕ × ℤ))) := [
  ("queries", four fun h y p c => [(31, (rotated m w X "q" t h y p c + 2 ^ (31 - 1)) % 2 ^ 31)]), ("keys", four fun h y p c => keyFields 31 (rotated m w X "k" t h y p c) (sums m w X "v" t [h, y, p, c])),
  ("heads", four fun h y _ _ => letI := folded B; headFields i (w "words/o" [h, y]) (score m w X t h y) t B), ("scores", fun l => letI := folded B; (expAt i).fields (G l + -1) []),
  ("o/rest", four fun h y p c => [(40 + Reach.more, (averaged (w "words/o" [h, y]) (score m w X t h y) (value m w X · h y p c) t + 2 ^ (39 + Reach.more)) % 2 ^ (40 + Reach.more))]),
  ("o", four fun h y p c => [(16, attend (w "words/o" [h, y]) (score m w X t h y) (value m w X · h y p c) t + 2 ^ 15)]),
  ("inner/length", fun _ => inner.rootFields w (middle m w X t)), ("inner/scale", fun _ => inner.scaleFields w (middle m w X t)),
  ("inner", fun l => inner.innerFields w (middle m w X t) 0 (l.getD 0 0)), ("neurons", onNeuron t m w X (neuronFields w ""))] ++ normedKinds.flatMap fun k => normTables w k (radicand t m w X k)
def bodyStores : List (String × (List ℕ → ℤ)) := let one (f : ℕ → ℤ) (l : List ℕ) := f (l.getD 0 0); let code := coded m w X t; [
  ("q/sum", sums m w X "q" t), ("k/sum", sums m w X "k" t), ("q", four (turned m w X "q" t)), ("k", four (turned m w X "k" t)), ("v", four (value m w X t)),
  ("coarse", fun l => exp.value coarse (G l)), ("fine", fun l => exp.value fine (G l)), ("at_top", fun l => if G l = 0 then 1 else 0), ("P", fun l => power (G l)),
  ("mix", four fun h y p c => mix (score m w X t h y) (value m w X · h y p c) t), ("o/value", four fun h y p c => attend (w "words/o" [h, y]) (score m w X t h y) (value m w X · h y p c) t - 128),
  ("second_o/sums", one (output m w X "second_o" t)), ("middle", one (middle m w X t)), ("inner/features", four fun j c _ _ => codeFine.feature (input m (code · / 8) c) j),
  ("u", onNeuron t m w X fun _ _ U => U), ("a", onNeuron t m w X fun n G _ => siluForm w "" n (scaled w "" n G) 0),
  ("b", onNeuron t m w X fun n G _ => siluForm w "" n (scaled w "" n G) 1), ("s", onNeuron t m w X fun n G _ => silu w "" n (scaled w "" n G)), ("h", onNeuron t m w X (neuron w "")),
  ("second_down/sums", one (second m w code)), ("end", one (ending m w X t))]
variable (L : Starts) (Y : ℕ → ℕ → Row) (a s W)
def scoreAt (r h y : ℕ) : ℤ := cross m w (Y t) (t - B.start L a s t) (Y r) (r - B.start L a s r) h y (if t / 32 < r / 32 then 0 else w "words/far" [t / 32 - r / 32, 32 + t % 32 - r % 32])
def tileGap : List ℕ → ℤ := letI := folded B; four fun p h y j => let u := 32 * tileRow t + p; let r := 32 * tileColumn t + j
  Ints.gap i (score m w (Y u) (u - B.start L a s u) h y) u (B.start L a s u) r (scoreAt B a s u m w L Y r h y)
def Bodied : Prop := let G := tileGap B a s t i m w L Y
  (∀ q ∈ bodyTables B (t - B.start L a s t) i m w (Y t) G, ∀ l, Laid W ⟨.cell, i, q.1⟩ (a :: s :: t :: l) (q.2 l)) ∧ ∀ q ∈ bodyStores (t - B.start L a s t) m w (Y t) G, ∀ l, Keeps W i q.1 (a :: s :: t :: l) (q.2 l)
end
def bodyKeys : List String := (["queries", "keys", "heads", "scores", "o/rest", "o", "inner/length", "inner/scale", "inner", "neurons"] ++ normKeys) ++
  ["q/sum", "k/sum", "q", "k", "v", "coarse", "fine", "at_top", "P", "mix", "o/value", "second_o/sums", "middle", "inner/features", "u", "a", "b", "s", "h", "second_down/sums", "end"]
theorem body_made (B i m w L) (X : ℕ → ℕ → ℕ → ℕ → Row) : Fills (KeyedAt i bodyKeys) fun W => ∀ a s t, Bodied W B a s t i m w L (X a s) := Wide.fills_rows (fun _ _ _ => ⟨rfl, rfl⟩) (by decide)
omit Z in
theorem normed_fill {key us y x} (H : Here B a s t e) (T : ∀ q ∈ normTables wᵢ key x, ∀ l, Laid W ⟨.cell, i, q.1⟩ (a :: s :: t :: l) (q.2 l)) (R : Roots wᵢ key (x (us.map e))) (u : lit wᵢ key = 1) (hy : y.val W e = x (us.map e)) :
    (normed B i key us y).At W e := by
  obtain ⟨⟨f0, f1⟩, f2, f3⟩ := R u
  obtain ⟨b, r1, r2, r3, -⟩ := T _ (.head _) (us.map e); obtain ⟨b', r4, r5, r6, -⟩ := T _ (.tail _ (.head _)) (us.map e)
  have q := Norm.sqrt_is f0
  have := Int.emod_nonneg (word wᵢ ("words/" ++ key ++ "_target")) (Int.lt_add_one_of_le q.1).ne'; have := Int.emod_lt_of_pos (word wᵢ ("words/" ++ key ++ "_target")) (Int.lt_add_one_of_le q.1)
  have : x (us.map e) + word wᵢ ("words/" ++ key ++ "_eps") - _ * _ ≤ 2 * _ := sub_le_iff_le_add.2 (Int.le_of_lt_add_one (q.2.2.trans_eq (by ring)))
  simp only [zero_add, Nat.reduceAdd] at r1 r2 r3 r4 r5 r6
  refine ⟨show Zero _ W e from ?_, List.forall_mem_cons.2 ⟨by values [H.tok]; exact b _, List.forall_mem_singleton.2 (by values [H.tok]; exact b' _)⟩, nofun⟩
  values [normed, H.tok, hy, r1 q.1 f1, r2 (by omega) (by omega), r3 (by omega) (by omega), r4 f2 f3, r5 (by omega) (by omega), r6 (by omega) (by omega)]
  exact ⟨dvd_eq (by ring), dvd_eq (by ring), dvd_eq (Int.ediv_mul_add_emod ..), dvd_eq (by ring)⟩
attribute [local irreducible] Curve.value Curve.gate first sums rotated attend neuron line
theorem layer_fill [Sized.Halved B] (hB : B.tiled) (hW : Based (Sized.tiles B ++ data B) W) {L} (hL : Lays B L W) (F : Facts w₀ wᵢ) (h0 : i ≠ 0) (up : ∀ e, (awake (i - 1)).val W e = 1) {X : ℕ → ℕ → ℕ → ℕ → Row}
    (own : ∀ a s t r, B.start L a s r = B.start L a s t → X a s r = X a s t)
    (far : ∀ a s, ∀ t < 32 * B.spans, ∀ r < 32 * B.spans, ∀ h y, Head h y 0 0 → |scoreAt B a s t w₀ wᵢ L (X a s) r h y| ≤ 2 ^ 34 - 256)
    (fits : ∀ a s, ∀ t < 32 * B.spans, Fits w₀ wᵢ (X a s t) (t - B.start L a s t)) (M : ∀ a s t, Bodied W B a s t i w₀ wᵢ L (X a s)) (R : Routed W a s t i w₀ wᵢ (middle w₀ wᵢ (X a s t) (t - B.start L a s t))) (H : Here B a s t e)
    (hX : W ⟨.cell, i - 1, "carry"⟩ [a, s, t] = (X a s t (t - B.start L a s t)).carry ∧ Fed W (i - 1) a s t (X a s t (t - B.start L a s t)) ∧ W ⟨.cell, i - 1, "stream/x"⟩ [a, s, t, e channel] = sixteenths ((X a s t (t - B.start L a s t)).code (e channel)))
    (last : (∀ c < Z.c + 1, W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending w₀ wᵢ (X a s t) (t - B.start L a s t) c) → (closing B i).At W e) :
    (layer B i).At W e ∧ ((promisedWhole B i).At W e ∧ (inner.inner B i none).own.At W e) ∧ (lit wᵢ "experts" = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e) ∧ ∀ k ∈ normedKinds, lit wᵢ k = 1 → (further B i k).At W e := by
  letI := folded B
  simp only [Bodied, bodyTables, bodyStores, List.cons_append, List.nil_append, List.forall_mem_cons, forall_and] at M
  obtain ⟨⟨t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s18, s21, s22, s23, s24, s25, s26, s27, -⟩ := M
  have big {x A : ℤ} (h : |x| ≤ A) (hA : A ≤ 2 ^ 126 := by norm_num) : |x| ≤ 2 ^ 126 := h.trans hA
  have sp := H.span hB; have ht : t < 32 * B.spans := by omega
  have lt : (t - B.start L a s t) < 32 * Reach.spans := by have : B.spans ≤ Reach.spans := (Folds.out (B := B) rfl).2; omega
  have he := H.ok; have hd := head_of he; have hc : e channel < Z.c + 1 := Nat.lt_succ_of_le (he channel)
  have fit := fits a s t ht; have fh := fit.heads _ _ _ _ hd
  have Sm : Summed W i a s t (t - B.start L a s t) (X a s t) := by
    simp only [Summed, List.forall_mem_cons, String.reduceAppend]
    exact ⟨fun _ _ _ _ m => s1 a s t _ (big (F.sums _ _ (by simp) m)), fun _ _ _ _ m => s2 a s t _ (big (F.sums _ _ (by simp) m)), nofun⟩
  have v (t h y p c) : W ⟨.cell, i, "v"⟩ [a, s, t, h, y, p, c] = value w₀ wᵢ (X a s t) (t - B.start L a s t) h y p c := s5 a s t [h, y, p, c] (big value_le)
  have qk (t) (ht : t < 32 * B.spans) (h y p c) (m : Head h y p c) : W ⟨.cell, i, "q"⟩ [a, s, t, h, y, p, c] = turned w₀ wᵢ (X a s t) "q" (t - B.start L a s t) h y p c ∧ W ⟨.cell, i, "k"⟩ [a, s, t, h, y, p, c] = turned w₀ wᵢ (X a s t) "k" (t - B.start L a s t) h y p c :=
    have k := ((fits a s t ht).heads _ _ _ _ m).1; ⟨s3 a s t [h, y, p, c] (big (k _ (.head _)).2), s4 a s t [h, y, p, c] (big (k _ (.tail _ (.head _))).2)⟩
  have att (h y p c) (m : Head h y p c) : let o := attend (wᵢ "words/o" [h, y]) (score w₀ wᵢ (X a s t) (t - B.start L a s t) h y) (value w₀ wᵢ (X a s t) · h y p c) (t - B.start L a s t)
      W ⟨.cell, i, "o/value"⟩ [a, s, t, h, y, p, c] + 128 = o ∧ |o| ≤ 2 ^ 15 := by
    have b := (fit.heads _ _ _ _ m).2.2
    have := abs_le.1 ((attend_le (S := score w₀ wᵢ (X a s t) (t - B.start L a s t) h y) (U := (value w₀ wᵢ (X a s t) · h y p c)) lt b.1 fun r _ => value_le).2.trans (Int.add_one_le_of_lt (Int.ediv_lt_of_lt_mul (two_pow_pos _) b.2)))
    exact ⟨eq_sub_iff_add_eq.1 (s11 a s t [h, y, p, c] (abs_le.2 (by simp only [four, five, List.getD_cons_zero, List.getD_cons_succ]; omega))), abs_le.2 (by omega)⟩
  have hid (g) (hg : g < Z.n + 1) (j) (hj : j < 128) := have k := ((fit.plain g (by omega)).2 j hj).2
    And.intro (show W ⟨.cell, i, "h"⟩ [a, s, t, g, j] = hidden w₀ wᵢ "" [] (coded w₀ wᵢ (X a s t) (t - B.start L a s t) · / 8) g j from s25 a s t [g, j] (big k)) k
  have ob (c) (hc : c < Z.c + 1) := And.intro (output_val F (H.update channel (Nat.le_of_lt_succ hc)) (.tail _ (.head _)) att).2 (dense_val F (H.update channel (Nat.le_of_lt_succ hc)) hid).1.2
  simp only [update_self] at ob
  have o2 (c) (m : c < Z.c + 1) : W ⟨.cell, i, "second_o/sums"⟩ [a, s, t, c] = output w₀ wᵢ (X a s t) "second_o" (t - B.start L a s t) c := s12 a s t [c] (big (ob c m).1)
  have d2 (c) (m : c < Z.c + 1) : W ⟨.cell, i, "second_down/sums"⟩ [a, s, t, c] = second w₀ wᵢ (coded w₀ wᵢ (X a s t) (t - B.start L a s t)) c := s26 a s t [c] (big (ob c m).2)
  have nm {k us y} (m : k ∈ normedKinds) := normed_fill (key := k) (us := us) (y := y) H fun q u => t12 a s t q (List.mem_flatMap.2 ⟨k, m, u⟩)
  have nq {k} (m : k ∈ ["q", "k"]) := have m' : k ∈ normedKinds := by simp at m ⊢; tauto
    have r : radicand (t - B.start L a s t) w₀ wᵢ (X a s t) k (Broad.H.map e) = _ := if_pos m
    have n u := nm m' (r ▸ (fh.1 k m).1) u (r ▸ val_squares H Sm m)
    And.intro n (turned_val ⟨hB, hL, rfl⟩ H Sm m (normed_forced F m' fun u => ⟨n u, val_squares H Sm m, big (F.squares _ _ m (by omega))⟩).1)
  have no u := nm (k := "o") (us := []) (by simp) fit.outputs.1 u (val_squared H o2)
  have nd u := nm (k := "down") (us := []) (by simp) fit.outputs.2 u (val_squared H d2)
  have fo := (normed_forced F (by simp) fun u => ⟨no u, val_squared H o2, big (abs_squared F.ok fun c m => (ob c m).1)⟩).1
  have fd := (normed_forced F (by simp) fun u => ⟨nd u, val_squared H d2, big (abs_squared F.ok fun c m => (ob c m).2)⟩).1
  have mid (c) (m : c < Z.c + 1) : W ⟨.cell, i, "middle"⟩ [a, s, t, c] = middle w₀ wᵢ (X a s t) (t - B.start L a s t) c := s13 a s t [c] (big (fit.small c m).1)
  have en (c) (m : c < Z.c + 1) : W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending w₀ wᵢ (X a s t) (t - B.start L a s t) c := s27 a s t [c] (big (fit.small c m).2)
  have ro u := routed_fill (hW.mono (List.subset_append_right ..)) F u H R fit.inner (fit.routed u) (t9 a s t []) (mid _ hc)
  have cr := Norm.code_range (w := wᵢ) (V := middle w₀ wᵢ (X a s t) (t - B.start L a s t)) (roomy 0).2 (e channel)
  have cd : spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, e channel]) inner.shift 14 = coded w₀ wᵢ (X a s t) (t - B.start L a s t) (e channel) := Nat.zero_add inner.shift ▸ (t10 a s t [_]).2.2.1 cr.1 cr.2
  have f1 (j) (m : j < codeFine.length) (c) (_ : c < Z.c + 1) : W ⟨.cell, i, "inner/features"⟩ [a, s, t, j, c] = codeFine.feature (input w₀ (coded w₀ wᵢ (X a s t) (t - B.start L a s t) · / 8) c) j := s18 a s t [j, c] (big (Code.abs_feature fine_ok _ m))
  have pl (key) : (plainSum B i key).val W e = _ := val_line H (f := two) (us := [dense, member]) (by decide) (by simp) f1
  have hg : e dense ≤ Z.n := he dense
  have hj : e member < 128 := Nat.lt_succ_of_le (he member)
  have u := s21 a s t [e dense, e member] ((abs_line F.ok fine_ok _ fun f (_ : f < 2) c _ => F.abs "up" (axes := [dense, member, two, channel]) (-128) 127 (n := 0) (l := [e dense, e member, f, c]) listed inside).trans (by decide))
  have sv := sums_val ⟨hB, hL, rfl⟩ H hX.2.1
  have kf := keys_filled (H.tok Q) (t3 a s t _) (nq (.tail _ (.head _))).2 (sv "v") (qk t ht _ _ _ _ hd).2 ((fh.1 _ (.tail _ (.head _))).2.trans (by norm_num)) fh.2.1
  refine ⟨?_, ⟨⟨nofun, nofun, ?_⟩, Norm.inner_fill (roomy 0).2 fit.inner H (t9 a s t []) nofun (by simp) (mid _ hc) (t10 a s t [_]) (R.x _)⟩, (ro · |>.1), ?_⟩; rotate_left
  · values [promisedWhole, honest, List.forall_mem_cons, ← abs_le, H.tok, qk _ ht _ _ _ _ hd, (hid _ (Nat.lt_succ_of_le hg) _ hj).1]
    exact ⟨(fh.1 _ (.head _)).2, (fh.1 _ (.tail _ (.head _))).2, (hid _ (Nat.lt_succ_of_le hg) _ hj).2, nofun⟩
  · simp only [List.forall_mem_cons]
    refine ⟨(nq (.head _)).1, (nq (.tail _ (.head _))).1, fun u => .all (List.forall_mem_cons.2 ⟨no u, List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, nofun, nofun⟩⟩),
      fun u => .all (List.forall_mem_cons.2 ⟨nd u, List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, nofun, nofun⟩⟩), nofun⟩
    · values [if_true, onChannels, H.tok, String.reduceAppend, o2 _ hc, (output_val F H (.tail _ (.head _)) att).1, sub_self, dvd_zero]
    · values [String.reduceEq, if_false, onChannels, H.tok, String.reduceAppend, d2 _ hc, (dense_val F H hid).1.1, sub_self, dvd_zero]
  rw [layer, if_neg h0]
  refine .all ?_
  simp only [List.forall_mem_cons]
  have si := silu_le (F.short _ hg); have n := fit.plain _ hg
  refine ⟨last en, queries_fill (H.tok Q) (t2 a s t _) (nq (.head _)).2 (qk t ht _ _ _ _ hd).1 ((fh.1 _ (.head _)).2.trans (by norm_num)), kf.1, ⟨show Zero _ W e from ?_, nofun, nofun⟩, ?_,
    (Norm.words_fill (roomy 0).2 fit.inner rfl H mid (t8 a s t []) (t9 a s t []) 0).1, neurons_fill (half := "") (l := [a, s, t, e dense, e member]) rfl (Ix.val_one _) (by values [H.token]) (t11 a s t _) (pl _)
      (s22 a s t _ (si _).1) (s23 a s t _ (si _).2.1) (s24 a s t _ (si _).2.2) u (hid _ (Nat.lt_succ_of_le hg) _ hj).1 n.1 (n.2 _ hj).1 ((n.2 _ hj).2.trans (by norm_num)), ⟨show Zero _ W e from ?_, nofun, nofun⟩, nofun⟩
  · have k2 := kf.2
    values [Nat.reduceAdd] at k2
    values [project, keyTable, keys, tab, H.tok, sv, k2, v, s1 a s t _ (big (F.sums _ _ (by simp) hd)), s2 a s t _ (big (F.sums _ _ (by simp) hd))]
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
  · have : e Axis.key ≤ 31 := he Axis.key
    have tl := tile_from hB (he (Axis.tile B)); have ot : B.start L a s t ≤ t := start_le
    have H0 : Here B a s (32 * tileRow (e (Axis.tile B)) + e pos) (update e B.span (tileRow (e (Axis.tile B)))) := ⟨he.update inside, by simp [H.card], by simp [H.slot], by simp [row]⟩
    have sv := score_at hB hW H0 (k := tileColumn (e (Axis.tile B))) (j := e Axis.key) (by simpa [Ints.Near] using And.intro tl.2.2.2.1 tl.2.2.1) (by omega)
      fun z p c m => ⟨(qk _ (by omega) _ z p c m).1, (qk _ (by omega) _ z p c m).2⟩
    rw [atKey, update_self, ← tl.2.1] at sv
    exact attention_fill hB (hW.mono (List.subset_append_left ..)) hL (by simp) (S := fun a s => four fun h y _ _ t r => scoreAt B a s t w₀ wᵢ L (X a s) r h y)
      (Y := fun a s => four fun h y _ _ t => score w₀ wᵢ (X a s t) (t - B.start L a s t) h y)
      (fun e he t m r m' => have : r / 32 < B.spans := most_lt (by omega) m'.2; (far _ _ t m r (by omega) _ _ (by have := head_of he; simp; omega)).trans_eq (by rw [Ints.most, topBits, if_pos (.inr rfl)]))
      (fun e _ t _ => by
        intro o r m; have : o ≤ t := start_le; have : o % 32 = 0 := Nat.mul_mod_right ..
        have q := start_between (B := B) (L := L) (a := e B.card) (s := e B.slot) (t := t) (r := o + r) (Nat.le_add_right ..) (by omega)
        simp only [four, five, scoreAt, own _ _ _ _ q, q, cross, score, show o + r - B.start L (e B.card) (e B.slot) t = r from Nat.add_sub_cancel_left ..]
        rw [if_neg (by omega)]; congr 3 <;> [skip; congr 1] <;> omega)
      (fun e _ => by values [tiled]; exact ⟨t5 _ _ _ _, s6 _ _ _ _, s7 _ _ _ _, s8 _ _ _ _, s9 _ _ _ _⟩) (fun e _ => by values [vals_tok]; exact t4 _ _ _ _) H (Nat.add_sub_cancel' ot).symm rfl
      (Eq.trans (by simp [scoreOf, triangle, datum, row]) (sv.trans (by
        simp [four, five, scoreAt, cross, Nat.mul_add_div, Nat.div_eq_of_lt sp.2.1, Nat.mod_eq_of_lt sp.2.1, Nat.div_eq_of_lt (Nat.lt_succ_of_le this), Nat.mod_eq_of_lt (Nat.lt_succ_of_le this)])))
      (fun r m => ⟨by have q := start_between (B := B) (L := L) (a := a) (s := s) (t := t) (r := B.start L a s t + r) (Nat.le_add_right ..) (by omega)
                      have := v (B.start L a s t + r) (e hA) (e yA) (e pA) (e cA); rwa [own _ _ _ _ q, q, Nat.add_sub_cancel_left] at this, value_le⟩)
      rfl rfl fh.2.2 (H.tok _) (t6 a s t _) (t7 a s t _) (s10 a s t _) (eq_sub_of_add_eq (att _ _ _ _ hd).1)
  · have x : lit wᵢ "experts" * (routedOf B i).val W e = lit wᵢ "experts" * routed w₀ wᵢ (coded w₀ wᵢ (X a s t) (t - B.start L a s t)) (e channel) := by rcases F.kind with u | u; exacts [by simp [u], by rw [(ro u.2).2]]
    values [block, val_features (n := (coded w₀ wᵢ (X a s t) (t - B.start L a s t) · / 8)) F H (val_inner F (fun _ => val_coded H fun k m => cd ▸ code_bits ((t10 a s t [_]).1 (inner.shift + 14)) m le_rfl) fun _ => (R.coded H).2), f1 _ (Nat.lt_succ_of_le (he two)) _ hc,
      up, one_mul, val_lit, onChannels, H.tok, hX.1, hX.2.2, fo, fd, x, pl, u, mid _ hc, en _ hc, o2 _ hc, (output_val F H (.head _) att).1, (dense_val F H hid).2.1]
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
end KL.Broad
