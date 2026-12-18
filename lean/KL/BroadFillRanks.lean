-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadFillRanks.lean: honest values of the kind experts meet its rules (after WideFillRanks, IntsFillSteps and MenuIntsBlock). -/
import KL.BroadRanks
import KL.WideFits
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Layer Row cell line near
open Llama (shares member)
open Sized (channel group line swap swap_off swap_weights swap_planes)
open Wide (Hot Hot.pick Hot.holds hot_fill leader sigmoidAt fineSigmoid fineExp best choice ranks nears hot five)
variable [Z : Shape] [Reach] {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {m w : Layer} {L V : ℕ → ℤ}
theorem fired_fill {l g} {G U : ℤ} (hw : W.weights i = w) (hg : e group = g) (hl : vals e (tok B [chosen, group, member]) = l)
    (h : (∀ n, Bits (planes W ⟨.cell, i, "routed_neurons"⟩ l) n) ∧ Spells (planes W ⟨.cell, i, "routed_neurons"⟩ l) 0 (neuronFields w "routed_" g G U)) (hG : W ⟨.cell, i, "routed_gate_sums"⟩ l = G)
    (ha : W ⟨.cell, i, "routed_a"⟩ l = siluForm w "routed_" g (scaled w "routed_" g G) 0) (hb : W ⟨.cell, i, "routed_b"⟩ l = siluForm w "routed_" g (scaled w "routed_" g G) 1)
    (hs : W ⟨.cell, i, "routed_s"⟩ l = silu w "routed_" g (scaled w "routed_" g G)) (hu : W ⟨.cell, i, "routed_u"⟩ l = U) (hh : W ⟨.cell, i, "routed_h"⟩ l = neuron w "routed_" g G U)
    (divides : 1 + w "words/routed_times" [g] ∣ 96) (hx : |scaled w "routed_" g G| < 2 ^ 27) (hn : |neuron w "routed_" g G U| ≤ 2 ^ 94) : (routedTable B i).own.At W e := by
  obtain ⟨p, s, -⟩ := spells_singles h.2 (stepPlane_bits _ _)
  simp only [zero_add] at p s
  subst hl
  have st := steps_fill (t := cell i "routed_neurons" (tok B [chosen, group, member])) p hx
  have f (c : ℕ → ℤ) := sum_congr (s₁ := range 42) rfl fun k m => congrArg (c k * ·) (p k (mem_range.1 m))
  refine tab_of h.1 ?_ (whole_of (hh ▸ hn))
  simp only [zero_cons, st.1, st.2, and_true, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number, bits_cell,
    vals_cons, vals_nil, Ix.val_num, Ix.val_one, vals_each, List.map_cons, List.map_nil, onRouted, String.reduceAppend, one_mul, hw, hg, hG, ha, hb, hs, hu, hh, f, s (by omega) (by omega)]
  exact ⟨dvd_eq (Int.mul_ediv_cancel' (divides.mul_right G)).symm, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl,
    dvd_eq (by rw [show neuron w "routed_" g G U = (silu w "routed_" g (scaled w "routed_" g G) * U + 2 ^ 21) / 2 ^ 22 from rfl]; omega)⟩
section
variable (m w L V)
def stepOf (r : ℕ) : ℤ := keyOf w L (ranked w L r) - if r < 7 then keyOf w L (ranked w L (r + 1)) + 1 else -2 ^ 51
def routerTables : List (String × (List ℕ → List (ℕ × ℤ))) := [("share", fun _ => sigmoidAt.fields (largest L Z.e + sigmoidAt.offset) []), ("choice", fun _ => [(8, number (leading L))]),
  ("lines", fun l => let k := l.getD 0 0; fineSigmoid.fields (lifted w L k + fineSigmoid.offset) (fineExp.fields (gap L k + fineExp.offset) [(66, keyOf w L k - keyOf w L (ranked w L 7) + 2 ^ 65)])),
  ("ranks", fun l => let r := l.getD 0 0; [(66, stepOf w L r), (12, sigmoidOf w L (ranked w L r)), (31, level w L r + 2 ^ 30), (23, powerOf L (ranked w L r)), (24, mark w L r)]),
  ("shares", fun l => let r := l.getD 0 0; [(16, given w L r), (56, 2 ^ 32 * mark w L r % total w L r), (56, total w L r - 1 - 2 ^ 32 * mark w L r % total w L r)]),
  ("near", fun l => let x := level w L (l.getD 0 0); let y := level w L (l.getD 1 0); [(40, 2 ^ 39 + 50 * y - 49 * x), (40, 2 ^ 39 + 49 * y - 50 * x), (1, near w L (l.getD 0 0) (l.getD 1 0))]),
  ("picks", fun l => [(1, if l.getD 1 0 = ranked w L (l.getD 0 0) then 1 else 0)])]
def onRank {α} (f : ℕ → ℤ → ℤ → α) : List ℕ → α := five fun r g j _ _ => let code := inner.code w V
  let sum key := line codeFine (input m (shared w code)) fun k => w key (ranked w (logit w code) r :: g :: j :: k); f g (sum "routed_gate") (sum "routed_up")
/-- The kind's tables and stores on a row whose middle is V. -/
def routedTables : List (String × (List ℕ → List (ℕ × ℤ))) := let L := logit w (inner.code w V)
  ("routed/inner", fun l => inner.innerFields w V (sigmoid.value share (largest L Z.e)) (l.getD 0 0)) :: ("routed_neurons", onRank m w V (neuronFields w "routed_")) :: routerTables w L
def routedStores : List (String × (List ℕ → ℤ)) := let one (f : ℕ → ℤ) (l : List ℕ) := f (l.getD 0 0); let code := inner.code w V; [
  ("inner/x", one fun c => sixteenths (code c)), ("logits", one (logit w code)), ("powers", one (powerOf (logit w code))), ("given", one (given w (logit w code))),
  ("routed/features", five fun j c _ _ _ => codeFine.feature (input m (shared w code) c) j), ("routed_gate_sums", onRank m w V fun _ G _ => G), ("routed_u", onRank m w V fun _ _ U => U),
  ("routed_a", onRank m w V fun n G _ => siluForm w "routed_" n (scaled w "routed_" n G) 0), ("routed_b", onRank m w V fun n G _ => siluForm w "routed_" n (scaled w "routed_" n G) 1),
  ("routed_s", onRank m w V fun n G _ => silu w "routed_" n (scaled w "routed_" n G)), ("routed_h", onRank m w V (neuron w "routed_"))]
variable (W i a s t) in
def Routed : Prop := (∀ q ∈ routedTables m w V, ∀ l, Laid W ⟨.cell, i, q.1⟩ (a :: s :: t :: l) (q.2 l)) ∧ ∀ q ∈ routedStores m w V, ∀ l, Keeps W i q.1 (a :: s :: t :: l) (q.2 l)
end
def routedKeys : List String := ["routed/inner", "routed_neurons", "share", "choice", "lines", "ranks", "shares", "near", "picks"] ++
  ["inner/x", "logits", "powers", "given", "routed/features", "routed_gate_sums", "routed_u", "routed_a", "routed_b", "routed_s", "routed_h"]
theorem routed_made (i m w) (V : ℕ → ℕ → ℕ → ℕ → ℤ) : Fills (KeyedAt i routedKeys) fun W => ∀ a s t, Routed W a s t i m w (V a s t) := Wide.fills_rows (fun _ _ _ => ⟨rfl, rfl⟩) (by decide)
attribute [local irreducible] Curve.value Curve.gate first Curve.Gated Placed.rules
theorem router_fill (hW : Based (data B) W) (ze : Z.e < 256) (z7 : 7 ≤ Z.e) (zk : Z.k < 8) (R : Ranks w L) (hw : W.weights i = w) (H : Here B a s t e) (T : ∀ q ∈ routerTables w L, ∀ l, Laid W ⟨.cell, i, q.1⟩ (a :: s :: t :: l) (q.2 l))
    (hL : W ⟨.cell, i, "logits"⟩ [a, s, t, e expert] = L (e expert)) (hP : ∀ k < Z.e + 1, W ⟨.cell, i, "powers"⟩ [a, s, t, k] = powerOf L k)
    (hS : W ⟨.cell, i, "given"⟩ [a, s, t, e chosen] = given w L (e chosen))
    (hx : (Ex.sum channel (inner.innerX B i * weight i "router" (each [expert, channel]))).val W e + (w "words/bias" [e expert] - 2 ^ 41) = L (e expert)) :
    ((lines B i).own.At W e ∧ (ranking B i).At W e ∧ (sharing B i).At W e) ∧ (sigmoidAt.form (shares B i) share).val W e = sigmoid.value share (largest L Z.e) := by
  simp only [routerTables, List.forall_mem_cons] at T
  obtain ⟨t1, t2, t3, t4, t7, t5, t6, -⟩ := T
  obtain ⟨⟨fi, top⟩, gp, -⟩ := gap_is ze L; have nb := number_lt (fi.trans_le ze); replace top := abs_le.1 (top ▸ R.logits _ fi); replace fi := Nat.le_of_lt_succ fi
  have bound (k) (m : k < Z.e + 1) : -2 ^ 51 < keyOf w L k ∧ keyOf w L k ≤ 2 ^ 65 - 2 ^ 52 := by have := R.grade k m; have := (R.gaps ze k m).1; unfold keyOf; omega
  obtain ⟨c, ord, rk⟩ := ranked_order ze w L
  have sh := Placed.fill (W := W) (e := e) (t := shares B i) (c := sigmoidAt) (x := largest L Z.e) sigmoid_ok (by values [shares, H.tok]; exact (t1 []).1) (by values [shares, H.tok]; exact (t1 []).2) (sigmoid_range _).1
    (by show ((_ : ℤ) + 2147483648) / 2 ^ 32 ≤ 2 ^ 10; omega) (by show -2 ^ 10 ≤ ((_ : ℤ) + 2147483648) / 2 ^ 32; omega)
  have ln {e} (H : Here B a s t e) := by
    have m : e expert < Z.e + 1 := Nat.lt_succ_of_le (H.ok expert)
    obtain ⟨g, g0, y, -⟩ := R.gaps ze _ m
    have b : ∀ n, Bits ((cell i "lines" (tok B [expert])).bits W e) n := by values [H.tok]; exact (t3 [e expert]).1
    rw [abs_le] at y
    have p := Placed.fill (c := fineSigmoid) (x := lifted w L (e expert)) finer_sigmoid_ok b (by values [H.tok]; exact (t3 [e expert]).2) (finer_sigmoid _).1
      (by show ((_ : ℤ) + 2 ^ 39) / 2 ^ 40 ≤ 2 ^ 12; omega) (by show -2 ^ 12 ≤ ((_ : ℤ) + 2 ^ 39) / 2 ^ 40; omega)
    have q := Placed.fill (c := fineExp) (x := gap L (e expert)) finer_exp_ok b p.2.2 (by
      have := (exp_range (x := (gap L (e expert) + -1) / 2 ^ 18 + 1) (by omega)).1
      rw [add_neg_cancel_right] at this; rw [show fineExp.offset = -1 by decide]; exact this.finer)
      (by show ((_ : ℤ) + -1) / 2 ^ 40 ≤ 2 ^ 11; omega) (by show -2 ^ 0 ≤ ((_ : ℤ) + -1) / 2 ^ 40; omega)
    have := bound _ m; have := bound _ (rk 7 (by omega)).1
    have mg : spell _ 186 (65 + 1) = keyOf w L (e expert) - keyOf w L (ranked w L 7) + 2 ^ 65 := q.2.2.1 (by simp; omega) (by simp; omega)
    have lo : spell _ 114 40 = (gap L (e expert) + -1) % 2 ^ 40 := spell_mod p.2.2
    have be : (cell i "lines" (tok B [expert])).bits W e 155 = if (gap L (e expert) + -1) / 2 ^ 40 < 0 then 1 else 0 := (Placed.lays (c := fineExp) finer_exp_ok (b 252) (by decide) (by decide) q.1 (by rw [q.2.1]; rfl)).2.2 .below rfl
    have v : _ = sigmoidOf w L (e expert) := (Placed.value (c := fineSigmoid) finer_sigmoid_ok (b 252) (by decide) (by decide) p.1 (f := share.finer 8) (by decide +kernel)).trans (by rw [p.2.1]; rfl)
    have P : _ = powerOf L (e expert) := (congrArg₂ (· * ·) (Placed.value (c := fineExp) finer_exp_ok (b 252) (by decide) (by decide) q.1 (f := coarse.finer 18) (by decide +kernel))
      (Placed.value (c := fineExp) finer_exp_ok (b 252) (by decide) (by decide) q.1 (f := fine.finer 18) (by decide +kernel))).trans (by rw [q.2.1]; rfl)
    have e2 : (Cell.number (cell i "lines" (tok B [expert])) 0 (24 + 16) + pow2 40 * (Cell.plane _ 40 + Cell.number _ 42 12 - Cell.plane _ 41 - Cell.number _ 54 12) - .num (2 ^ 39)).val W e = _ := p.2.1
    have top : _ = _ + _ * Cell.bits _ W e 251 := spell_succ (b := (cell i "lines" (tok B [expert])).bits W e) (first := 186) 65
    have := (b 252).spell 186 65; have := (b 252).spell 0 24; have := b 252 251 (by omega)
    have := ord _ m _ (rk 7 (by omega)).1; have := (rk 7 (by omega)).2
    have top : (cell i "lines" (tok B [expert])).bits W e 251 = if c (e expert) < 8 then 1 else 0 := by omega
    have be' : (cell i "lines" (tok B [expert])).bits W e 155 = if e expert = leading L then 1 else 0 := by omega
    have nv : (cell i "lines" (tok B [expert])).bits W e 155 = 0 ∨ 2 ^ 40 - 1 - spell ((cell i "lines" (tok B [expert])).bits W e) 114 40 = 0 := by omega
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, val_pow2, Cell.val_number, Cell.val_plane, Ex.val_num, spell_add (first := 0) 24 16, zero_add] at e2
    have lv : _ = lifted w L (e expert) / 2 ^ 24 + 2 ^ 15 := (by omega : spell ((cell i "lines" (tok B [expert])).bits W e) 24 16 + 2 ^ 16 * ((cell i "lines" (tok B [expert])).bits W e 40 +
      spell ((cell i "lines" (tok B [expert])).bits W e) 42 12 - (cell i "lines" (tok B [expert])).bits W e 41 - spell ((cell i "lines" (tok B [expert])).bits W e) 54 12) = _)
    values [H.tok, Nat.reduceAdd] at mg v P top be' nv lv
    exact And.intro (And.intro b (And.intro (And.intro p.1 q.1) (And.intro p.2.1 q.2.1))) (And.intro mg (And.intro v (And.intro P (And.intro top (And.intro be' (And.intro nv lv))))))
  have rn (r) (m : r < 8) := by
    obtain ⟨s1, s2, s3, s4, s5, -⟩ := (t4 [r]).2; obtain ⟨s6, s7, s8, -⟩ := (t7 [r]).2
    obtain ⟨m1, m2, m3⟩ := R.shares r m
    have p := rk r (by omega); have p' (c : r < 7) := (rk (r + 1) (by omega)).2
    have := bound _ p.1; have := bound _ (ranked_lt w L (r + 1)); have := ord _ (ranked_lt w L (r + 1)) _ p.1
    obtain ⟨-, -, y, _⟩ := R.gaps ze _ p.1
    have := finer_share (lifted w L (ranked w L r))
    have := Int.emod_nonneg (2 ^ 32 * mark w L r) m2.1.ne'; have := Int.emod_lt_of_pos (2 ^ 32 * mark w L r) m2.1
    have lv : |level w L r| ≤ 2 ^ 27 := by rw [abs_le] at *; unfold level; omega
    simp only [List.getD_cons_zero, zero_add, Nat.reduceAdd, abs_le] at s1 s2 s3 s4 s5 s6 s7 s8 lv
    exact And.intro (s1 (by unfold stepOf; omega) (by unfold stepOf; omega)) (And.intro (s2 (by unfold sigmoidOf; omega) (by unfold sigmoidOf; omega)) (And.intro (s3 (by omega) (by omega))
      (And.intro (s4 (by omega) (by omega)) (And.intro (s5 m1.1 m1.2) (And.intro (s6 (Int.ediv_nonneg (by omega) m2.1.le) m3) (And.intro (s7 (by omega) (by omega)) (And.intro (s8 (by omega) (by omega)) lv)))))))
  have hr : e rank < 8 := Nat.lt_succ_of_le (H.ok rank)
  have hk : e expert < Z.e + 1 := Nat.lt_succ_of_le (H.ok expert)
  have pk (r) (m : r < 8) : Hot W i "picks" a s t r (Z.e + 1) (ranked w L r) := hot_fill (rk r (by omega)).1 fun l => t6 [r, l]
  have pe := Hot.holds (u := rank) (v := every) (hot_fill ((pk _ hr).1.trans_le ze) fun l => t6 [_, l]) H
  have bs : (best B i).val W e = largest L Z.e := sh.2.1
  have sb : ∀ n, Bits ((shares B i).bits W e) n := by values [shares, H.tok]; exact (t1 []).1
  refine ⟨?_, (Placed.val_form _).trans ((Placed.value (c := sigmoidAt) sigmoid_ok (sb 102) (by decide) (by decide) sh.1 (by decide)).trans (by rw [sh.2.1]; rfl))⟩
  obtain ⟨⟨b, z, a1, a2⟩, mg, v, P, top, -, nv, -⟩ := ln H
  refine ⟨tab_of b ?_, ⟨zero_cons.2 ⟨pe.zero _ (.head _), zero_cons.2 ⟨(Hot.holds (v := expert) (pk _ hr) H).zero _ (.head _), ?_⟩⟩, ?_, nofun⟩, ⟨show Zero _ W e from ?_, ?_, nofun⟩⟩
  · values [bs, a1, a2, z.1, z.2, val_number hW ze H.ok, choice, ranks, H.tok, H.token, hL, hw, mg, v, (rn 7 (by omega)).1, show spell _ 0 8 = number (leading L) from (t2 []).2.1 nb.1 nb.2]
    exact ⟨dvd_eq (gp _).symm, dvd_or nv, dvd_eq (by unfold lifted; ring), dvd_eq (by simp only [stepOf, lt_irrefl, if_false, keyOf]; ring)⟩
  · have H' := H.update expert (Nat.le_of_lt_succ (pk _ hr).1)
    obtain ⟨-, mg', v', -, -, -, -, lv'⟩ := ln H'
    have s1 := H.sum (W := W) expert (x := (lines B i).cell.plane 155) (f := fun k => if k = leading L then 1 else 0) (n := Z.e + 1) rfl fun k _ H => by
      have := (ln H).2.2.2.2.2.1; values [lines, tab, H.tok] at this ⊢; exact this
    have s2 := H.sum (W := W) rank (x := (hot B i "picks" rank expert).plane 0) (f := fun r => if r = c (e expert) then 1 else 0) (n := 8) rfl fun r m H => by
      values [hot, H.tok, update_other (u := expert) (v := rank) (by simp), (pk r m).2 _ hk]
      have p := rk r (by omega); have := ord _ hk _ p.1; have := ord _ p.1 _ hk
      refine if_congr ⟨fun q => by rw [q, p.2], fun q => ?_⟩ rfl rfl
      exact key_inj (w := w) (L := L) ze _ hk _ p.1 (by omega)
    have s3 : ∑ o ∈ range 7, (if e rank ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0) = keyOf w L (ranked w L (e rank)) - keyOf w L (ranked w L 7) := by
      rw [sum_congr rfl fun o m => by rw [(rn o (by have := mem_range.1 m; omega)).1, stepOf, if_pos (mem_range.1 m)]]
      generalize e rank = r at hr; interval_cases r <;> simp [sum_range_succ] <;> ring
    rw [update_self] at mg' v' lv'
    values [picks, s1, s2, (pk _ hr).pick (v := expert) H, sh.1, hw, hx]
    values [lines, tab, ranks, H.tok, H'.tok, H.token, hL, hP _ hk, hP _ (pk _ hr).1, P, top, mg', v', lv', sum_ite_eq, sum_ite_eq', mem_range, Nat.lt_succ_iff, ite_mul, one_mul, zero_mul, s3,
      (rn _ hr).2.1, (rn _ hr).2.2.1, (rn _ hr).2.2.2.1, fi, if_true]
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq (by unfold level; ring), dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
  · simp only [ranking, List.forall_mem_cons]
    exact ⟨by values [ranks, H.token]; exact (t4 _).1 _, sb _, by values [choice, H.tok]; exact (t2 _).1 _, pe.bits _ (.head _), nofun⟩
  · have hl : e leader < 2 := Nat.lt_succ_of_le (H.ok leader)
    have ho : e other < 8 := Nat.lt_succ_of_le (H.ok other)
    have nr (l o) : planes W ⟨.cell, i, "near"⟩ [a, s, t, l, o] 80 = near w L l o := spell_one.symm.trans ((t5 [l, o]).2.2.2.1 (by simp [near]; omega) (by simp [near]; omega))
    obtain ⟨n, n1, n2, -⟩ := t5 [e leader, e other]
    have := (rn _ ho).2.2.2.2.2.2.2.2; have := (rn (e leader) (by omega)).2.2.2.2.2.2.2.2
    simp only [List.getD_cons_zero, List.getD_cons_succ, zero_add] at n1 n2
    replace n1 := n1 (by omega) (by omega); replace n2 := n2 (by omega) (by omega)
    have up := (H.sum (W := W) rank (x := .tie (var rank) (var leader) * ((ranks B i (.on [rank])).number 78 31 - pow2 30)) (n := 8) rfl
      (f := fun r => (if r = e leader then 1 else 0) * level w L r) fun r m H => by values [ranks, H.token, (rn r m).2.2.1]; simp).trans (sum_hot (by omega) (fun _ _ => rfl) _)
    have s1 := H.sum (W := W) expert (x := held i "powers" (tok B [expert])) (n := Z.e + 1) rfl fun k m H => by values [H.tok]; exact hP k m
    have s2 := H.sum (W := W) rank (x := (ranks B i (.on [rank])).number 132 24) (n := 8) rfl fun k m H => by values [ranks, H.token]; exact (rn k m).2.2.2.2.1
    have s3 : (if e rank < 2 then ∑ k ∈ range (8 - e rank), near w L (e rank) (e rank + k) * spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, e rank + k]) 109 23 else 0) = if e rank < 2 then _ else 0 :=
      if_congr .rfl (sum_congr rfl fun k hk => by have := mem_range.1 hk; rw [(rn _ (by omega)).2.2.2.1]) rfl
    obtain ⟨-, r2, -, r4, r5, r6, r7, r8, -⟩ := rn _ hr
    values [sharing, up, s1, s2]
    values [nears, ranks, parts, (rn _ ((H.ok chosen).trans_lt zk)).2.2.2.2.2.1, H.token, H.tok, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, nr, s3, hw, hS, n1, n2, r2, r4, r5, r6, r7, r8, (rn _ ho).2.2.1]
    rw [spell_succ 39] at n1 n2
    have := (n 81).spell 0 39; have := (n 81).spell 40 39; have := n 81 39 (by omega); have := n 81 79 (by omega)
    refine ⟨dvd_eq (by ring), dvd_eq (by ring), dvd_or (by simp only [Nat.reduceAdd, near] at *; omega), dvd_eq rfl, dvd_eq (by rw [← total]; ring), ?_, dvd_eq rfl⟩
    exact (dvd_zero _).trans (dvd_of_eq (by rw [given]; linear_combination -Int.mul_ediv_add_emod (2 ^ 32 * mark w L (e rank)) (total w L (e rank))))
  · simp only [sharing, List.forall_mem_cons]
    exact ⟨by values [nears, H.token]; exact (t5 _).1 _, by values [parts, H.tok]; exact (t7 _).1 _, nofun⟩
theorem Routed.x (M : Routed W a s t i m w V) (c) : W ⟨.cell, i, "inner/x"⟩ [a, s, t, c] = sixteenths (inner.code w V c) :=
  M.2 _ (.head _) [c] (by have := Norm.code_range (w := w) (V := V) (roomy 0).2 c; show |sixteenths (inner.code w V c)| ≤ _; simp only [sixteenths, abs_le]; omega)
theorem Routed.coded (M : Routed W a s t i m w V) (H : Here B a s t e) : spell (planes W ⟨.cell, i, "routed/inner"⟩ [a, s, t, e channel]) inner.shift 14 = inner.code w V (e channel) ∧
    (Sized.coded B i "routed/inner" (inner.shift + 3)).val W e = codeFine.feature (inner.code w V (e channel) / 8) (e two) :=
  have r := Norm.code_range (w := w) (V := V) (roomy 0).2 (e channel); have T := M.1 _ (.head _) [e channel]; have c : spell _ inner.shift 14 = inner.code w V (e channel) := Nat.zero_add inner.shift ▸ T.2.2.1 r.1 r.2
  ⟨c, c ▸ val_coded H fun _ hk => Llama.code_bits (f := inner.shift) (T.1 (inner.shift + 14)) hk⟩
attribute [local irreducible] neuron line ranked
/-- **The kind experts is filled.** -/
theorem routed_fill (hW : Based (data B) W) (F : Facts (W.weights 0) (W.weights i)) (up : lit (W.weights i) "experts" = 1) (H : Here B a s t e) (M : Routed W a s t i (W.weights 0) (W.weights i) V) (f : inner.Fits (W.weights i) V)
    (k : Ranks (W.weights i) (logit (W.weights i) (inner.code (W.weights i) V)) ∧ ∀ x < Z.e + 1, Fires (W.weights 0) (W.weights i) "routed_" [x] (shared (W.weights i) (inner.code (W.weights i) V)) Z.r)
    (sc : Laid W ⟨.cell, i, "inner/scale"⟩ [a, s, t] (inner.scaleFields (W.weights i) V)) (v : W ⟨.cell, i, "middle"⟩ [a, s, t, e channel] = V (e channel)) :
    ((routing B i).At W e ∧ (promisedPart B i).At W e) ∧ (routedOf B i).val W e = routed (W.weights 0) (W.weights i) (inner.code (W.weights i) V) (e channel) := by
  have x := M.x; have cd := (M.coded H).1; have R := F.routes; obtain ⟨z0, -, z1, -, z2, z3⟩ := id F.ok; obtain ⟨K, fire⟩ := k
  simp only [Routed, routedTables, routedStores, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T⟩, -, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, -⟩ := M
  have hk := Nat.lt_succ_of_le (H.ok expert)
  have g (r) (hr : r < Z.k + 1) : W ⟨.cell, i, "given"⟩ [a, s, t, r] = given _ _ r := U3 [r] (by
    have q := K.shares r (by omega); have : 0 ≤ given _ _ r := Int.ediv_nonneg (mul_nonneg (by norm_num) q.1.1) q.2.1.1.le
    exact abs_le.2 ⟨le_trans (by norm_num) this, q.2.2.le.trans (by norm_num)⟩)
  obtain ⟨⟨p1, p2, p3⟩, sv⟩ := router_fill hW z2 (F.routed up).2.1 z3 K rfl H T (U1 [_] ((K.logits _ hk).trans (by norm_num)))
    (fun j m => U2 [j] (have := power_le z2 _ m; abs_le.2 ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩)) (g _ (Nat.lt_succ_of_le (H.ok chosen))) (by rw [router_val H fun c _ => x c]; rfl)
  replace sv : (sigmoidAt.form (shares B i) share).val (W ∘ swap i) e = _ := Eq.trans (by values [shares, swap_planes.2]) sv
  have sg := (sigmoid_range (largest (logit (W.weights i) (inner.code (W.weights i) V)) Z.e)).2
  have off (key) (k : key ≠ "inner" ∧ key ≠ "routed/inner" := by decide) : (W ∘ swap i) ⟨.cell, i, key⟩ = W ⟨.cell, i, key⟩ := congrArg W (swap_off k)
  have own := Norm.inner_fill (W := W ∘ swap i) (roomy 0).2 f H (by unfold Laid planes; exact off "inner/scale" ▸ sc) (share := some _) (fun _ m => Option.some.inj m ▸ sv) sg (off "middle" ▸ v)
    (by unfold Laid; rw [swap_planes.1]; exact T1 [_]) (off "inner/x" ▸ x _)
  have hot (r) (_ : r < 8) : Hot W i "picks" a s t r 256 _ := hot_fill ((ranked_lt _ _ r).trans_le z2) fun l => T _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) [r, l]
  have f2 (j) (hj : j < codeFine.length) (c) (_ : c < Z.c + 1) : W ⟨.cell, i, "routed/features"⟩ [a, s, t, j, c] = codeFine.feature (input _ (shared _ _) c) j := U4 [j, c] ((Code.abs_feature fine_ok _ hj).trans (by norm_num))
  have b (r u) (hu : u < Z.r + 1) := fire _ (ranked_lt (W.weights i) (logit (W.weights i) (inner.code (W.weights i) V)) r) u (Nat.le_of_lt_succ hu)
  have h (r u hu j hj) : W ⟨.cell, i, "routed_h"⟩ [a, s, t, r, u, j] = hidden _ _ "routed_" [ranked _ _ r] _ u j := U10 [r, u, j] (((b r u hu).2 j hj).2.trans (by norm_num))
  refine ⟨?_, val_routedOf H F hot up fun r hr => ⟨g r hr, h r⟩⟩
  have hu := Nat.lt_succ_of_le (H.ok group); have hj := Nat.lt_succ_of_le (H.ok member); have c := b (e chosen) _ hu; have c' := c.2 _ hj
  have q := (R.groups _ hu).2.2 _ (ranked_lt (W.weights i) (logit (W.weights i) (inner.code (W.weights i) V)) (e chosen)) _ hj
  have G := U5 [e chosen, e group, e member] ((abs_fine z0 _ fun f m c m' => ((q c m').2 f m).1).trans (by norm_num))
  have U := U6 [e chosen, e group, e member] ((abs_fine z0 _ fun f m c m' => ((q c m').2 f m).2).trans (by norm_num))
  have y := silu_le ((F.routed up).1 _ (H.ok group))
  have bits := (inner.routed_forced (W := W ∘ swap i) (D := []) ⟨fun _ => hW.small _, nofun⟩ H own (by rw [sv, abs_le]; omega) (swap_planes.1 ▸ cd.symm)).2
  rw [sv, swap_planes.1] at bits
  refine ⟨.all ?_, nofun, nofun, List.forall_mem_singleton.2 (abs_le.1 (show |W _ (vals e (tok B _))| ≤ 2 ^ 23 by rw [H.tok]; exact (congrArg _ (h _ _ hu _ hj)).trans_le c'.2))⟩
  simp only [List.forall_mem_cons]
  refine ⟨Rules.at_as.2 own, p1, fired_fill rfl rfl (H.tok _) (T2 _) G (U7 _ (y _).1) (U8 _ (y _).2.1) (U9 _ (y _).2.2) U (h _ _ hu _ hj) c.1 c'.1 (c'.2.trans (by norm_num)), p2, p3, ⟨show Zero _ W e from ?_, nofun, nofun⟩, nofun⟩
  values [val_routedSum H F hot f2, onRouted, String.reduceAppend, H.tok, val_features F H (n := shared (W.weights i) (inner.code (W.weights i) V)) (val_coded H (first := inner.shift + 14 + inner.excess + 1 + 15) bits)]
  exact ⟨dvd_eq (f2 _ (Nat.lt_succ_of_le (H.ok two)) _ (Nat.lt_succ_of_le (H.ok channel))), dvd_eq G, dvd_eq U⟩
end KL.Broad
