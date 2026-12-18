-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridLayers.lean: a layer's live kinds force its rows, at any shape. -/
import KL.HybridBody
import KL.HybridMambaTop
import KL.HybridAttend
import KL.HybridExperts
import KL.SuperLayers
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron (Has In row tok cell laid_at)
open Super.Mamba (last)
variable [Shape] {W : World} {B : Batch} {i j a s n : ℕ} {e : Env} {Y old : Source} {r : ℕ → Row} {L : Starts} {w : Tensors} {C : Cut} {p : String} {code out : Nm}
theorem mamba_congr {m w t} {ρ ρ' : ℕ → Row} (h : ∀ j ≤ t, ρ j = ρ' j) : Mamba.update m w ρ t = Mamba.update m w ρ' t := by
  have cv (key l j) (hj : j ≤ t) : Mamba.conv w ρ key l j = Mamba.conv w ρ' key l j := congrArg (· + _) (sum_congr rfl fun k hk => by rw [h _ (by have := mem_range.1 hk; omega)])
  have ex (g d j) (hj : j ≤ t) : Mamba.choice w ρ j g d = Mamba.choice w ρ' j g d := by simp only [Mamba.choice, Mamba.long, cv _ _ j hj]
  have tk (g k j) (hj : j ≤ t) : Mamba.token w ρ g k j = Mamba.token w ρ' g k j := by simp only [Mamba.token, Mamba.log, h j hj, ex _ _ j hj]
  have wd (g k j) (hj : j ≤ t) : Mamba.words w ρ g k j = Mamba.words w ρ' g k j := walk_congr fun i hi => tk g k i (by omega)
  have sc (g k c) : Mamba.scanned m w ρ t g k c = Mamba.scanned m w ρ' t g k c := sum_congr rfl fun j hj => by
    have hj := Nat.le_of_lt_succ (mem_range.1 hj)
    simp only [Mamba.bc, Mamba.long, Mamba.x, wd _ _ j hj, wd _ _ t le_rfl, cv _ _ j hj, cv _ _ t le_rfl, ex _ _ j hj, ex _ _ t le_rfl]
  have gn : Mamba.gain w ρ t = Mamba.gain w ρ' t := by funext g k; simp only [Mamba.gain, wd _ _ t le_rfl, tk _ _ t le_rfl]
  have gt : Mamba.gated m w ρ t = Mamba.gated m w ρ' t := by funext g k c; simp only [Mamba.gated, Mamba.y, Mamba.x, sc, gn, cv _ _ t le_rfl, h t le_rfl]
  funext k; unfold Mamba.update Mamba.out; rw [gn, gt]
theorem attention_congr {w t} {ρ ρ' : ℕ → Row} (h : ∀ j ≤ t, ρ j = ρ' j) : Attention.update w ρ t = Attention.update w ρ' t := by
  have sc (g k j) (m : j ∈ range (t + 1)) : Attention.score w ρ t g k j = Attention.score w ρ' t g k j := by
    simp only [Attention.score, Attention.query, Attention.key, h t le_rfl, h j (Nat.lt_succ_iff.1 (mem_range.1 m))]
  have wt (g k j) (m : j ∈ range (t + 1)) : Attention.weight w ρ t g k j = Attention.weight w ρ' t g k j := by
    rw [Attention.weight, sup'_congr _ rfl (sc g k), sc g k j m]; rfl
  have o : Attention.out w ρ t = Attention.out w ρ' t := by
    funext g k c
    rw [Attention.out, Attention.out, sum_congr rfl (wt g k), sum_congr (f := fun j => _ * Attention.value w ρ j g c) rfl fun j m => by
      rw [wt g k j m, Attention.value, h j (Nat.lt_succ_iff.1 (mem_range.1 m)), ← Attention.value]]
  funext k; rw [Attention.update, o, Attention.update]
theorem mixed_congr {t} {ρ ρ' : ℕ → Row} (h : ∀ j ≤ t, ρ j = ρ' j) : mixed w i ρ t = mixed w i ρ' t := by simp only [mixed, h t le_rfl, mamba_congr h]
theorem closed_congr {t} {ρ ρ' : ℕ → Row} (h : ∀ j ≤ t, ρ j = ρ' j) : closed w i ρ t = closed w i ρ' t := by simp only [closed, h t le_rfl, attention_congr h]
/-- The model's words. -/
structure Whole (w : Tensors) : Prop where
  (family : w 0 (key "family") [0] = 1) (count : w 0 "model/super/start_count" [0] = width) (least : w 0 "model/super/group_epsilon" [0] = Shape.least) (first : 0 ≤ firstLeast w ∧ firstLeast w ≤ 2 ^ 69)
/-- A live layer's switches, and the weights of its live kinds. -/
structure Fit [Bytes] (w : Tensors) (i : ℕ) : Prop where
  bit : ∀ k ∈ ["state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"], w i (key k) [0] = if lit w i k then 1 else 0
  kinds : lit w i "layer" ∧ lit w i "state_space" = !lit w i "through" ∧ lit w i "narrow" = (!lit w i "through" && !lit w i "wide") ∧ (lit w i "through" → lit w i "wide" = false) ∧ lit w i "experts" = !lit w i "attention"
  mamba : ¬lit w i "through" → (Kept MambaRules.weights (w (256 + i)) ∧ MambaRules.Extra (w (256 + i))) ∧ Kept (MambaRules.lastWeights (lit w i "wide")) (w (256 + i))
  attention : lit w i "attention" → Kept attentionWeights (w (256 + i))
  experts : ¬lit w i "attention" → Kept (expertWeights (lit w i "three_bytes")) (w (256 + i)) ∧ ExpertRules.Extra (w (256 + i)) ∧ Experts.Few ∧
    piece.top + 1 = Experts.bytes (lit w i "three_bytes") ∧ lit w i "two_bytes" = !lit w i "three_bytes"
theorem Fit.val [Bytes] (F : Fit W.weights i) (k) (m : k ∈ ["state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] := by simp) (e) :
  (switch i k).val W e = if lit W.weights i k then 1 else 0 := F.bit k m
theorem Fit.coding [Bytes] (F : Fit W.weights i) (c : ¬lit W.weights i "attention") : ExpertRules.Coding W B (256 + i) (lit W.weights i "three_bytes") (latentForms B i) := ⟨(F.experts c).2.2.2.1, fun e => by
  simp only [latentForms, Ex.val_add, Ex.val_mul, F.val "two_bytes", F.val "three_bytes", (F.experts c).2.2.2.2]; cases lit W.weights i "three_bytes" <;> simp⟩
theorem last_words {f y} (h : Kept (MambaRules.lastWeights f) y) : Kept (cutWords (last f) (if f then 4096 else 256)) y := fun q m => h q (by revert m; cases f <;> exact .tail _)
omit [Shape] in
theorem mixer_main (f) : (mixer f).main := by unfold mixer; split; exacts [mains.1, mains.2.1]
theorem site_ok (hC : C.main) : (site j p C code out).ok ∧ (site j p C code out).boxed 131072 46 ∧ C.cap = 18 ∧ C.point ≤ 54 := by
  have := fits.1
  simp only [Cut.main, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;> simp [Site.ok, Site.boxed, site, across, Cut.ok, Cut.room, afterWide, afterNarrow, afterExperts, streamBox, width, -Nat.reducePow, Nat.clog_pow] <;> omega
theorem Whole.grain (G : Whole W.weights) (e) : (site j p C code out).grain.val W e = (site j p C code out).C.grain * (site j p C code out).C.width := congrArg ((C.grain : ℤ) * ·) G.count
omit [Shape] in
theorem Kept.words {key K y} (h : Kept (cutWords key K) y) : |y (key ++ "_keep") [0]| ≤ K ∧ ∀ p ≤ 54, let ε := 2 ^ p * ∑ k ∈ range 8, y (key ++ "_least") [k]; 0 ≤ ε ∧ ε ≤ 2 ^ p * 2 ^ 25 ∧ ε ≤ 2 ^ 100 :=
  (Super.Kept.words (List.forall_mem_cons.2 ⟨⟨(h _ (.head _)).1, fun _ _ => trivial⟩, List.forall_mem_singleton.2 ⟨(h _ (.tail _ (.head _))).1, fun _ _ => trivial⟩⟩)).imp_left fun k => k 0 (by omega)
omit [Shape] in
theorem least_val (key) : (least C i key).val W e = 2 ^ C.point * ∑ k ∈ range 8, W.weights i (key ++ "_least") [k] := by simp [least]
theorem added_val {key u} (h : Carries old B W a s n r) (he : In B a s n e) : let x := (r (row B e)).step * (r (row B e)).x (e d)
    (added B i key old u).val W e = W.weights i (key ++ "_keep") [0] * x + u.val W e ∧ |x| ≤ 2 ^ 19 * 2 ^ 14 :=
  have x := h.x _ he.row _ (he.ok d); have c := h.step e he; ⟨by simp [added, Source.x, c.1, he.card, he.slot, x.1], abs_mul_le c.2 x.2⟩
/-- x and the features are the forms of the code. -/
def Formed (code : Nm) (Y : Source) (B : Batch) (W : World) : Prop := ∀ e, Ok e → let t : Cell := ⟨code, tok B [d]⟩
  (Bits (t.bits W e) 14 ∧ (Y.x B).val W e = spell (t.bits W e) 0 14 - 8194) ∧ (Y.features B).val W e = (forms streamCode t (byte 3)).val W e
variable (has : Has B a s n)
include has in
theorem carries_of (hC : C.main) {ε} {V : ℕ → ℕ → ℤ} (f : Formed code Y B W) (h : ∀ e, In B a s n e → (site j p C code out).Pins B W e ((across C).row streamBox ε (V (row B e))))
    (step : ∀ e, Y.step.val W e = ((site j p C code out).step B).val W e) : Carries Y B W a s n fun t => (across C).row streamBox ε (V t) := by
  refine ⟨has.index1 _ fun e he => ?_, fun {t} ht {c k} hc hk => has.index2 (P := fun t k c => W _ [a, s, t, c, k] = Row.feature (Cut.row _ _ ε (V t)) _ c k) d (byte 3) (fun e he => ?_) (by simp) t ht k hk c hc,
    fun e he => ⟨(step e).trans (h e he).2.1, by simpa [site, across, (site_ok (j := j) (p := p) (code := code) (out := out) hC).2.2.1] using (h e he).2.2.1⟩⟩
  · have x := (f e he.ok).1; have := x.1.spell 0 14; have c : spell _ 0 14 = _ := (h e he).1
    have y : ((across C).row streamBox ε (V (row B e))).x (e d) = spell ((⟨code, tok B [d]⟩ : Cell).bits W e) 0 14 - 8194 := congrArg (· - 8194) c.symm
    exact ⟨by simpa [Source.x, he.card, he.slot, y] using x.2, by rw [y, abs_le]; omega⟩
  · simpa [Source.features, he.card, he.slot] using (f e he.ok).2.trans (forms_val (c := e d) streamCode_ok (f e he.ok).1.1 (h e he).1 (Nat.lt_succ_of_le (he.ok _)))
theorem ending_pins {u key K} {U : ℕ → ℕ → ℤ} (hC : C.main) (G : Whole W.weights) (f : Formed code Y B W) (small : ∀ n l, 2 * |W n l| < prime) (rest : ((site j p C code (Y.name "x")).rest B).own.Hold W)
    (hold : (ending B i (site j p C code (Y.name "x")) C key old u).Hold W) (h : Carries old B W a s n r) (F : Kept (cutWords key K) (W.weights (256 + i))) (hK : K ≤ 4096)
    (hu : ∀ e, In B a s n e → u.val W e = U (row B e) (e d) ∧ |U (row B e) (e d)| ≤ 2 ^ 55) : ∀ e, In B a s n e → (site j p C code (Y.name "x")).Pins B W e (add C (W.weights (256 + i)) key (r (row B e)) (U (row B e))) :=
  have o := site_ok hC; have ε := F.words.2 _ o.2.2.2
  cut_forces o.1 (V := fun t c => W.weights (256 + i) (key ++ "_keep") [0] * ((r t).step * (r t).x c) + U t c) G.grain (fun e he => (f e he.ok).1) small (.all (List.forall_mem_cons.2 ⟨rest, List.forall_mem_singleton.2 hold⟩))
    (fun _ => least_val key) ⟨ε.1, ε.2.2⟩ fun e he => have v := added_val h he
    ⟨v.1.trans (congrArg _ (hu e he).1), (abs_add_le' (abs_mul_le (F.words.1.trans hK) v.2) (hu e he).2).trans (by norm_num)⟩
/-- A mark of a cap. -/
def Marking (x : Ex) (W : World) (e : Env) (y : ℤ) : Prop := x.val W e = y ∧ 0 ≤ y ∧ y ≤ 1
variable [Menu.Depth] [Bytes] [Reach] [Fold] [Folds B] (hB : Seated B) (based : Based (tileData B ++ family.data B) W) (hL : Lays B L W) (G : Whole W.weights) (F : Fit W.weights (i + 1))
include has hB based hL G F
theorem middle_forced (hold : ∀ P ∈ (parts B (i + 1)).take 4, lit W.weights (i + 1) P.kind → P.rules.Hold W) (h : Carries (after B i) B W a s n r) : let m := own B L a s (mixed W.weights (i + 1)) r
    Carries (middle B i) B W a s n m ∧ ∀ e, In B a s n e → Marking (ofMiddle (i + 1) (·.marker B)) W e (if lit W.weights (i + 1) "through" then 0 else (m (row B e)).marker) := by
  obtain ⟨k0, k1, k2, k3, -⟩ := F.kinds
  have z (e) (he : Ok e) := ((hold _ (.head _) k0).of_all (.tail _ (.head _)) e he).zero
  have v (f : Site → Ex) (e) : (ofMiddle (i + 1) f).val W e = if lit W.weights (i + 1) "through" then 0 else (f (mixing (i + 1) (lit W.weights (i + 1) "wide"))).val W e := by
    simp only [ofMiddle, Ex.val_add, Ex.val_mul, F.val "narrow", F.val "wide", k2]; revert k3; cases lit W.weights (i + 1) "through" <;> cases lit W.weights (i + 1) "wide" <;> simp
  have st (e) : (middle B i).step.val W e = _ := congrArg₂ (· + ·) (v (·.step B) e) (congrArg (· * (after B i).step.val W e) (F.val "through" (e := e)))
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, F.val "state_space", F.val "through", k1] at z
  unfold own mixed Marking; simp only [request_self, v]
  by_cases c : lit W.weights (i + 1) "through" <;> simp only [c, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, zero_mul, one_mul, zero_add, add_zero] at z st k1 k2 ⊢
  · refine ⟨⟨has.index1 _ fun e he => ?_, fun {t} ht {c k} hc hk => has.index2 (P := fun t k c => W _ [a, s, t, c, k] = (r t).feature _ c k) d (byte 3) (fun e he => ?_) (by simp) t ht k hk c hc, fun e he => st e ▸ h.step e he⟩, by simp⟩
    · have x := h.x _ he.row _ (he.ok d)
      exact ⟨eq_of_small (by simpa [Source.x, he.card, he.slot, x.1] using (z e he.ok).1) (based.small ..) (by omega), x.2⟩
    · exact eq_of_small (by simpa [Source.features, he.card, he.slot, h.feature he.row (he.ok (byte 3)) (he.ok d)] using (z e he.ok).2.1) (based.small ..) ((feature_le streamCode_ok ..).trans (by norm_num))
  have h1 := hold _ (.tail _ (.head _)) k1
  have h2 : (mixerPart B i (lit W.weights (i + 1) "wide")).rules.Hold W := by
    cases y : lit W.weights (i + 1) "wide"; exacts [hold _ (.tail _ (.tail _ (.head _))) (k2.trans (by rw [y]; rfl)), hold _ (.tail _ (.tail _ (.tail _ (.head _)))) y]
  have f : Formed (cell (256 + (i + 1)) "middle/stream") (middle B i) B W := fun e he => by
    have b := (laid_at ((h1.of_all (.tail _ (.head _))).of_all (.head _) e he)).1; have := b.spell 0 14
    have y := forms_val (r := ⟨fun _ => _, 0, 0, 0⟩) (c := 0) (v := byte 3) streamCode_ok b rfl (Nat.lt_succ_of_le (he _))
    exact ⟨⟨b, eq_of_small (by simpa [mixing, site, Site.value] using (z e he).1) (based.small ..) (abs_le.2 ⟨by change _ ≤ spell (((mixing (i + 1) true).value B).bits W e) 0 14 - _; omega, by change spell (((mixing (i + 1) true).value B).bits W e) 0 14 - _ ≤ _; omega⟩)⟩,
      eq_of_small (z e he).2.1 (based.small ..) ((congrArg abs y).trans_le ((feature_le streamCode_ok ..).trans (by norm_num)))⟩
  have M := F.mamba c
  have q := ending_pins (U := fun t => Mamba.update _ _ (request B L a s r t) (t - B.start L a s t)) (mixer_main _) G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (last_words M.2) (by split <;> omega) fun e he =>
    ⟨MambaRules.forces hB.broad has (based.mono fun x m => by simp [family, m]) hL M.1.1 M.1.2 (.all (List.forall_mem_append.2 ⟨fun _ => (h1.of_all (.head _)).of_all, fun _ => ((h1.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))).of_all⟩))
      (.all (List.forall_mem_append.2 ⟨fun _ m => (h2.of_all (.head _)).of_all (.tail _ m), fun _ => ((h2.of_all (.tail _ (.head _))).of_all (.head _)).of_all⟩)) (fun _ => G.least) h he,
      (Mamba.update_le _ _ _ M.1.1 M.1.2 M.2 (he.ok d)).trans (by split <;> omega)⟩
  exact ⟨carries_of has (mixer_main _) f q st, fun e he => (q e he).2.2.2⟩
theorem stream_forced (hold : ∀ P ∈ parts B (i + 1), lit W.weights (i + 1) P.kind → P.rules.Hold W) (f : Formed (cell (i + 1) "stream") (after B (i + 1)) B W) (h : Carries (middle B i) B W a s n r) : let c := own B L a s (closed W.weights (i + 1)) r
    Carries (after B (i + 1)) B W a s n c ∧ ∀ e, In B a s n e → Marking (ofStream (·.marker B) (i + 1)) W e (c (row B e)).marker ∧ spell (((attended (i + 1)).value B).bits W e) 0 14 = (c (row B e)).code (e d) := by
  have k := F.kinds.2.2.2.2
  have v (f : Site → Ex) (e) : (ofStream f (i + 1)).val W e = (f (if lit W.weights (i + 1) "attention" then attended (i + 1) else gathered (i + 1))).val W e := by
    simp only [ofStream, Ex.val_add, Ex.val_mul, F.val "attention", F.val "experts", k]; cases lit W.weights (i + 1) "attention" <;> simp
  unfold own closed Marking; simp only [request_self, v]
  by_cases c : lit W.weights (i + 1) "attention" <;> simp only [c, Bool.not_false, Bool.false_eq_true, if_true, if_false] at k v ⊢
  · have h2 := hold _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) c; have M := F.attention c
    have q := ending_pins (U := fun t => Attention.update _ (request B L a s r t) (t - B.start L a s t)) mains.2.1 G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (List.forall_mem_append.1 M).2 (by omega) fun e he =>
      ⟨AttentionRules.forces hB has (based.mono (List.subset_append_left ..)) M (.all (List.forall_mem_cons.2 ⟨(h2.of_all (.tail _ (.head _))).of_all (.head _), fun _ m => (h2.of_all (.head _)).of_all (.tail _ m)⟩)) h hL he,
        (Attention.update_le M (he.ok d)).trans (by norm_num)⟩
    exact ⟨carries_of has mains.2.1 f q (v (·.step B)), fun e he => ⟨(q e he).2.2.2, (q e he).1⟩⟩
  have h2 := hold _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) k; have M := F.experts c
  have q := ending_pins (U := fun t => Experts.update _ _ (r t)) mains.2.2 G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (List.forall_mem_append.1 M.1).2 (by omega) fun e he =>
    ⟨ExpertRules.forces has (based.mono fun x m => by simp [family, m]) M.1 (.all (List.forall_mem_append.2 ⟨fun _ => ((h2.of_all (.tail _ (.head _))).of_all (.head _)).of_all, fun _ m => (h2.of_all (.head _)).of_all (.tail _ m)⟩)) h (F.coding c) he,
      (Experts.update_le M.1 M.2.1 (he.ok d)).trans (by norm_num)⟩
  exact ⟨carries_of has mains.2.2 f q (v (·.step B)), fun e he => ⟨(q e he).2.2.2, (q e he).1⟩⟩
end KL.Super.Hybrid
