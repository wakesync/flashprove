-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseValues.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseCurves
import KL.AllowClassKind
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
variable {U : World} {e : Env} {i : ℕ} {D : Data}
theorem single_word {w : Layer} {n b} (h : IsSingle w n b) : word w ("words/" ++ n) = w ("words/" ++ n) [0] := by
  rw [word, sum_range_succ', sum_eq_zero fun k m => h.2.1 (k + 1) (by have := mem_range.1 m; simp; omega), zero_add]
theorem told_iff (hW : Based D U) {q : String × ℕ} (hq : q.2 ≤ 96) : (told i q).Hold U ↔ IsSingle (U.weights i) q.1 q.2 := by
  have big : (2 : ℤ) ^ q.2 ≤ 2 ^ 96 := pow_le_pow_right₀ (by omega) hq
  have at0 (e : Env) (he : Ok e) : e ⟨0, 90⟩ = 0 := Nat.le_zero.1 (he _)
  have vr (k e) : (raw i k).val U e = U.weights i ("ints/" ++ k) [0] := rfl
  have wt (k l) : U ⟨.weight, i, k⟩ l = U.weights i k l := rfl
  constructor
  · intro h
    have rest : ∀ k ∈ Icc 1 7, U.weights i ("words/" ++ q.1) [k] = 0 := fun k m => @told_rest .short .plain ⟨.plain⟩ _ _ _ _ _ hW h (mem_Icc.1 m).2 (by have := (mem_Icc.1 m).1; omega)
    have z := (h _ ok_zero).zero; have r := (h _ ok_zero).within
    unfold IsSingle; unfold told at z r; dsimp only at z r ⊢
    split_ifs at z r ⊢ with c <;> simp only [List.forall_mem_cons] at z r <;> values [vr, wt, if_true, one_mul] at z r
    · have := eq_of_small z.1 (hW.small ..) (by rw [abs_le]; omega)
      exact ⟨by omega, rest, this.symm⟩
    · have p : (2 : ℤ) ^ q.2 = 2 ^ 48 * 2 ^ (q.2 - 48) := by rw [← pow_add]; congr 1; omega
      have := eq_of_small z.1 (hW.small ..) (by rw [abs_le]; omega)
      exact ⟨by omega, rest, by omega⟩
  · rintro ⟨a, b, c⟩ e he
    have x : U.weights i ("words/" ++ q.1) [e eight] = (if e eight = 0 then 1 else 0) * U.weights i ("words/" ++ q.1) [0] := by
      split_ifs with k; · rw [k, one_mul]
      rw [zero_mul]; exact b _ (mem_Icc.2 ⟨by omega, he eight⟩)
    unfold told; dsimp only at a c ⊢
    by_cases k : q.2 ≤ 48 <;> simp only [k, if_true, if_false] at c ⊢ <;> refine ⟨List.forall_mem_singleton.2 ?_, nofun, ?_⟩
    · values [vr, c]; rw [x, sub_self]; exact dvd_zero _
    · simp only [List.forall_mem_singleton]; values [wt, at0 e he]; omega
    · values [vr, c.1, c.2, Int.emod_add_mul_ediv]; rw [x, sub_self]; exact dvd_zero _
    · have p : (2 : ℤ) ^ q.2 = 2 ^ 48 * 2 ^ (q.2 - 48) := by rw [← pow_add]; congr 1; omega
      refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩ <;> values [wt, at0 e he] <;> omega
variable [Z : Shape]
theorem keeps {vs : List Var} {v : Var} (h : ∀ u ∈ vs, u.name ≠ v.name) (e : Env) (x) : vs.map (update e v x) = vs.map e := List.map_congr_left fun u m => update_other (h u m)
def innerG (G : List (List ℤ)) (w : List ℕ → ℤ) (u v : List ℕ) : ℤ := ∑ a ∈ range G.length, ∑ c ∈ range (Z.c + 1), gauged G (fun k => w (u ++ k)) a c * gauged G (fun k => w (v ++ k)) a c
theorem finest_eq : innerOver .finest (Z.c + 1) = innerG gaugeFinest := rfl
theorem fine_eq : innerOver .fine (Z.c + 1) = innerG gaugeFine := rfl
theorem inner_nonneg (G w u) : 0 ≤ innerG G w u u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
/-- The stored line l is γ times the gauged one. -/
def Gauged (U : World) (i : ℕ) (key : String) (G : List (List ℤ)) (γ : ℤ) (l : List ℕ) : Prop :=
  ∀ a < G.length, ∀ c ≤ Z.c, U ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = γ * gauged G (fun k => U.weights i key (l ++ k)) a c
def stored (i : ℕ) (key : String) (n : ℕ) (lines : List Var) : Ex := held i (key ++ "/ints_gauge") (each (lines ++ [gaugeAxis n, Sized.channel]))
def Apart (vs : List Var) : Prop := ∀ u ∈ vs, u.name ≠ 34 ∧ u.name ≠ 6
theorem val_gram {key G γ us vs} (n : 0 < G.length) (hu : Apart us) (hv : Apart vs) (a : Gauged U i key G γ (us.map e)) (b : Gauged U i key G γ (vs.map e)) :
    ((stored i key G.length us * stored i key G.length vs).sums [gaugeAxis G.length, Sized.channel]).val U e = γ ^ 2 * innerG G (U.weights i key) (us.map e) (vs.map e) := by
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, gaugeAxis_top, Nat.sub_add_cancel n, Sized.channel_top, innerG, mul_sum]
  refine sum_congr rfl fun x m => sum_congr rfl fun c m' => ?_
  have k {vs} (h : Apart vs) (a : Gauged U i key G γ (vs.map e)) : (stored i key G.length vs).val U (update (update e (gaugeAxis G.length) x) Sized.channel c) = γ * gauged G (fun k => U.weights i key (vs.map e ++ k)) x c := by
    rw [← a x (mem_range.1 m) c (Nat.le_of_lt_succ (mem_range.1 m')), stored, val_held, vals_each, List.map_append, keeps fun u m => (h u m).2, keeps fun u m => (h u m).1]; simp
  rw [Ex.val_mul, k hu a, k hv b]; ring
def gaugeRule (i : ℕ) (g : Ex) (G : List (List ℤ)) (lines : List Var) (key : String) : Ex := (capped i g "" G lines key).zero.headD 0
def capRoom (i : ℕ) (cap : String) (G : List (List ℤ)) (lines : List Var) (key : String) : Room :=
  ⟨key ++ "/limbs0", lines, 7, wordOf i cap - (stored i key G.length lines * stored i key G.length lines).sums [gaugeAxis G.length, Sized.channel]⟩
theorem gauge_exact {g G lines key} (hW : Based D U) (hG : G = gaugeFinest ∨ G = gaugeFine) (ap : Apart lines) (h : ∀ e, Ok e → prime ∣ (gaugeRule i g G lines key).val U e) (he : Ok e)
    (fg : g.free ⊆ lines) (γ : g.val U e = 0 ∨ g.val U e = 1) {f : Var} (hf : G.length = f.top + 1) (r : Range.Holds ⟨key, lines ++ [f, Sized.channel], -128, 127, 0⟩ (U.weights i)) :
    Gauged U i key G (g.val U e) (lines.map e) := fun a ha c hc => by
  have z := h _ ((he.update (v := gaugeAxis G.length) (i := a) (by simp; omega)).update (v := Sized.channel) hc)
  have k : lines.map (update (update e (gaugeAxis G.length) a) Sized.channel c) = lines.map e := by rw [keeps fun u m => (ap u m).2, keeps fun u m => (ap u m).1]
  have kg : g.val U (update (update e (gaugeAxis G.length) a) Sized.channel c) = g.val U e := g.val_free fun v m => List.map_inj_left.1 k v (fg m)
  have ka : update (update e (gaugeAxis G.length) a) Sized.channel c (gaugeAxis G.length) = a := by simp
  values [gaugeRule, capped, List.headD_cons, k, kg, ka, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, ha, if_true] at z
  refine eq_of_small z (hW.small ..) ?_
  have b (j) (m : j < G.length) := r (lines.map e ++ [j, c]) (by rw [tops, List.map_append]; exact List.rel_append (Ok.tops he lines) (.cons (by omega) (.cons hc .nil)))
  dsimp only at b
  rcases γ with γ | γ <;> rw [γ]; · simp
  rw [one_mul, abs_le]; clear z h r k kg ka
  rcases hG with rfl | rfl
  · have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have ha : a < 3 := ha
    interval_cases a <;> simp [gauged, gaugeFinest, sum_range_succ] <;> omega
  · have b0 := b 0 (by decide); have b1 := b 1 (by decide); have ha : a < 2 := ha
    interval_cases a <;> simp [gauged, gaugeFine, sum_range_succ] <;> omega
theorem cap_to {cap G lines key γ} (n : 0 < G.length) (ap : Apart lines) (g : Gauged U i key G γ (lines.map e)) (r : 0 ≤ word (U.weights i) cap ∧ word (U.weights i) cap < 2 ^ 44)
    (h : γ = 0 ∨ γ = 1 ∧ innerG G (U.weights i key) (lines.map e) (lines.map e) ≤ word (U.weights i) cap) : FitAt U e (capRoom i cap G lines key) := by
  have := inner_nonneg G (U.weights i key) (lines.map e)
  simp only [FitAt, capRoom, Ex.val_sub, val_wordOf, val_gram n ap ap g g]
  rcases h with rfl | ⟨rfl, h⟩ <;> constructor <;> linarith [r.1, r.2]
def rootOf (U : World) (i : ℕ) (key : String) (head : List ℕ) (x y : ℕ × ℕ) : ℤ := ∑ j ∈ range 6, 128 ^ j * U ⟨.cell, i, key ++ "/root"⟩ (j :: (head ++ [x.1, x.2, y.1, y.2])) - 2 ^ 40
def headMatrix (w : Layer) (key : String) (head : List ℕ) (f : List ℕ → ℤ) (x y : ℕ × ℕ) : ℤ := w ("words/" ++ key) (head ++ [x.2]) * w ("words/" ++ key) (head ++ [y.2]) *
  (w "words/often" [0] * innerOver .finest (Z.c + 1) (w key) (head ++ [x.1, x.2]) (head ++ [y.1, y.2]) + f (head ++ [x.1, x.2]) * f (head ++ [y.1, y.2]))
theorem val_rest {key hs first} (ap : ∀ u ∈ hs, u.name = 11 ∨ u.name = 12) (o : word (U.weights i) "words/often" = U.weights i "words/often" [0]) (hW : Based boundData U) (he : Ok e)
    (g : ∀ p < 2, ∀ c < 64, Gauged U i key gaugeFinest 1 (hs.map e ++ [p, c])) :
    (rest i ⟨key, hs, pA, cA, Sized.channel, first, 1, 1⟩).val U e = let x := (e pA, e cA); let y := (e pB, e cB); let r := U.weights i ("words/" ++ key ++ "_reach") (hs.map e)
      (if x = y then r ^ 2 - 2048 * r else 0) - headMatrix (U.weights i) key (hs.map e) (if first then U.weights i ("first_" ++ key) else 0) x y -
        ∑ z ∈ range 2 ×ˢ range 64, rootOf U i key (hs.map e) x z * rootOf U i key (hs.map e) y z := by
  have A (p c : Var) (hp : p.name ≠ 34 ∧ p.name ≠ 6) (hc : c.name ≠ 34 ∧ c.name ≠ 6) : Apart (hs ++ [p, c]) :=
    List.forall_mem_append.2 ⟨fun u m => by have := ap u m; omega, by simp [*]⟩
  have gram := val_gram (U := U) (i := i) (e := e) (key := key) (G := gaugeFinest) (γ := 1) (by decide) (A pA cA (by simp) (by simp)) (A pB cB (by simp) (by simp))
    (by simpa using g _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA))) (by simpa using g _ (Nat.lt_succ_of_le (he pB)) _ (Nat.lt_succ_of_le (he cB)))
  simp only [stored, List.append_assoc, List.cons_append, List.nil_append, show gaugeFinest.length = 3 from rfl, List.map_append, List.map_cons, List.map_nil] at gram
  have eye := hW.datum (key := "head/eye") (vs := [pA, cA, pB, cB]) he (.tail _ (.head _))
  have roots : ((Heads.root i ⟨key, hs, pA, cA, Sized.channel, first, 1, 1⟩ pA cA pI cI * Heads.root i ⟨key, hs, pA, cA, Sized.channel, first, 1, 1⟩ pB cB pI cI).sums [pI, cI]).val U e =
      ∑ z ∈ range 2 ×ˢ range 64, rootOf U i key (hs.map e) (e pA, e cA) z * rootOf U i key (hs.map e) (e pB, e cB) z := by
    simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have k : hs.map (update (update e pI a) cI b) = hs.map e := by rw [keeps fun u m => by have := ap u m; simp; omega, keeps fun u m => by have := ap u m; simp; omega]
    values [Heads.root, k, rootOf]; simp
  simp only [rest, Heads.rest, Heads.reach, Ex.val_sub, Ex.val_add, Ex.val_mul, gram, eye, roots, headMatrix, finest_eq, val_wordOf, o]
  cases first <;> simp <;> split_ifs <;> ring
/-- The plain conditions (KL/CondDense) on a layer's numbers, at the implementation's sizes. -/
structure Plain [Reach] (w : Tensors) (i : ℕ) (spare top : ℤ) (R : ℕ) : Prop where
  cap : w i "words/cap" [0] * ((w 0 "model/half_root" [0] + 13826) ^ 2 + 9770 * (Z.c + 1 : ℕ)) ≤ (1024 * 7900000) ^ 2
  innerCap : w i "words/inner_cap" [0] * ((w 0 "model/half_root" [0] + 15362) ^ 2 + 225 * (Z.c + 1 : ℕ)) ≤ (1024 * 7900000) ^ 2
  often : 7900000 ^ 2 ≤ w i "words/often" [0] * w i "words/cap" [0]
  root : (if w i "words/turns" [0] = 1 then w 0 "model/turn" [0] else 1) ≤ w i "words/root" [0]
  peak : w i "words/peak" [0] < 2 ^ 15
  scale : ∀ q ≤ Z.g, ∀ h ≤ Z.h, ∀ k ≤ 63, w i "words/q" [q, h, k] * (11172288 * w i "words/root" [0] + 1) < 32638 * 2 ^ 24 ∧ w i "words/k" [h, k] * (11172288 * w i "words/root" [0] + 1) < 32638 * 2 ^ 24
  heads : ∀ q ≤ Z.g, ∀ h ≤ Z.h, w i "words/q_reach" [q, h] * w i "words/root" [0] < 2 ^ 24 * (w i "words/q_length" [q, h] - 10) ∧ w i "words/k_reach" [h] * w i "words/root" [0] < 2 ^ 24 * (w i "words/k_length" [h] - 10) ∧
    w i "words/boost" [0] * w i "words/q_length" [q, h] * w i "words/k_length" [h] ≤ 2 ^ 34 - 256 ∧ w i "words/o" [q, h] + spare < 2 ^ (26 + Reach.more) * w i "words/peak" [0] ∧
    (Reach.long → 18 * 8192 * top ≤ w i "words/o" [q, h])
  lengths : LengthsFit w i (range (Z.n + 1)) (range R)
structure Sizes (w : Tensors) (R : ℕ) : Prop where
  c : Conditions.live (w 0 "mask/d0*") 8192 = Z.c + 1
  g : Conditions.live (w 0 "mask/query*") 16 = Z.g + 1
  h : Conditions.live (w 0 "mask/head0*") 32 = Z.h + 1
  r : ∀ f : ℕ → ℤ, ∑ g ∈ range 128, w 0 "mask/routed0*" [g] * f g = ∑ g ∈ range R, f g
def Singles (w : Layer) (i : ℕ) : Prop := ∀ q ∈ Sized.singles i, IsSingle w q.1 q.2
variable [ρ : Reach] [d : Dial] [Menu.Depth]
theorem val_model (key) : (model key).val U e = U.weights 0 ("model/" ++ key) [0] := rfl
/-- The rooms on a layer's numbers, but for the floor of a long class. -/
def middleRooms (j : ℕ) : List Room := let i := j + 1; let w key := wordOf i ("words/" ++ key); let at' key us := Ints.weight i ("words/" ++ key) (each us)
  let cap (key : String) (length strays : ℤ) := let l := model "half_root" + .num length; atMost key [] (w key * (l * l + .num strays * .sum Sized.channel 1)) (.num ((7900000 * 1024) ^ 2)) 66
  let count := Ex.sums [gA, hA] 128
  [cap "cap" 13826 9770, cap "inner_cap" 15362 225, atMost "often" [] (.num (7900000 ^ 2)) (w "often" * w "cap") 60,
  atMost "peak/room" [] ((pow2 39 * (w "keep" + 1) + pow2 24 * count * (w "keep" * w "weight" + w "weight")) * pow2 22 + .num (2 ^ 16 * ((2 ^ 29 + 2 ^ 26) * 7900000 + 2 ^ 22)) * overBoth (onGroup i · · "counts")) (pow2 79) 80,
  atMost "root" [] (w "turns" * model "turn" + (1 - w "turns")) (w "root") 14] ++ Sized.heads.flatMap (fun Q => [
    atMost (Q.key ++ "/scale") (Q.hs ++ [cA]) (at' Q.key (Q.hs ++ [cA]) * (w "root" * 11172288 + 1) + 1) (.num (32638 * 2 ^ turnBits)) (15 + turnBits),
    atMost (Q.key ++ "/length") Q.hs (Q.reach i * w "root" + 1) ((at' (Q.key ++ "_length") Q.hs - 11 + 1) * pow2 turnBits) (22 + turnBits)]) ++ [
  atMost "score" [gA, hA] (w "boost" * at' "q_length" [gA, hA] * at' "k_length" [hA]) (.num (2 ^ 34 - 256)) 34, atMost "output" [gA, hA] (at' "o" [gA, hA] + .num Llama.spare + 1) (w "peak" * pow2 (26 + Reach.more)) (41 + Reach.more),
  atMost "peak" [] (w "peak") 32767 15, atMost "middle" [] (pow2 24 * (221184 + 2 * model "wide") + 512 * model "wide" * count * w "weight" * w "peak") (w "middle") 56,
  atMost "end" [] (w "keep" * w "middle" * pow2 22 + pow2 16 * model "wide" * overBoth fun name g => onGroup i name g "counts" * (onGroup i name g "curve" * 7900000 + pow2 22)) (w "end" * pow2 22) 78] ++
  Sized.inner.rooms i (w "middle") ++ (outer i).rooms i (w "end")
abbrev floorRooms (i : ℕ) : List Room := floors i "words/o" [gA, hA] crest
theorem bounds_eq : bounds (i + 1) = Sized.siluRoom (i + 1) "" dense :: ((middleRooms i).take 5 ++ floorRooms (i + 1) ++ (middleRooms i).drop 5) ++ halfRooms (i + 1) "" dense := by
  obtain ⟨_ | _⟩ := ρ <;> computes
theorem all_bounds {P : Room → Prop} : (∀ q ∈ bounds (i + 1), P q) ↔ P (Sized.siluRoom (i + 1) "" dense) ∧ (∀ q ∈ middleRooms i, P q) ∧ (∀ q ∈ floorRooms (i + 1), P q) ∧ ∀ q ∈ halfRooms (i + 1) "" dense, P q := by
  rw [bounds_eq]; nth_rw 3 [← List.take_append_drop 5 (middleRooms i)]
  simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append]; tauto
theorem floor_of (L : ∀ q ∈ floorRooms i, ∀ e, Ok e → 0 ≤ q.a.val U e) (long : Reach.long) : ∀ q ≤ Z.g, ∀ h ≤ Z.h, 18 * 8192 * crest ≤ U.weights i "words/o" [q, h] := fun q hq h hh => by
  have x := le_of_atMost (L _ (by rw [floorRooms, floors, if_pos long]; exact .head _) _ ((ok_zero.update (v := gA) hq).update (v := hA) hh))
  values [] at x; simp (disch := simp) only [update_self, update_other] at x; exact x
theorem floor_to (top : 0 ≤ crest) (he : Ok e) (a : Reach.long → 18 * 8192 * crest ≤ U.weights i "words/o" [e gA, e hA]) (b : U.weights i "words/o" [e gA, e hA] < 2 ^ 44) : ∀ q ∈ floorRooms i, FitAt U e q := by
  unfold floorRooms floors; split
  · replace a := a ‹_›
    refine List.forall_mem_singleton.2 (fit_atMost ?_ ?_) <;> values [Nat.reduceAdd, Nat.reduceDiv] <;> linarith only [a, b, top]
  · nofun
theorem outer_rooms (x) : (outer (i + 1)).rooms (i + 1) x = (⟨"outer", 221184 * 2 ^ 36, 0, 0, 0, 0, 53, 36, 36, false, 0⟩ : Ints.Norm).rooms (i + 1) x := by computes
theorem start_rooms (x) : (outer 0).rooms 0 x = (⟨"outer", 442368 * 2 ^ 22, 0, 0, 0, 0, 29, 22, 17, false, 0⟩ : Ints.Norm).rooms 0 x := by computes
theorem inner_rooms (x) : Sized.inner.rooms i x = (⟨"inner", 245760 * 2 ^ 28, 0, 0, 0, 0, 44, 28, 0, false, 0⟩ : Ints.Norm).rooms i x := by computes
macro "listed" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [middleRooms, bounds, outer_rooms, start_rooms, inner_rooms, Nat.add_one_ne_zero, if_false, if_true] $[$loc]?
  simp only [Norm.rooms, Sized.heads, String.reduceEq, if_false, if_true, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.forall_mem_cons, String.reduceAppend] $[$loc]?))
macro "numbers" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  values [val_model, overBoth, overGroups, val_onGroup, Heads.reach, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, String.reduceAppend, sum_const, card_range, nsmul_eq_mul, Sized.channel_top, gA_top, hA_top, dense_top, groups_top,
    mul_one, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Int.mul_ediv_cancel _ (pow_ne_zero _ (two_ne_zero (α := ℤ))), Nat.cast_add, Nat.cast_one, $l,*] $[$loc]?)
theorem plain_of (tb : turnBits = 24) {R} (S : Singles (U.weights (i + 1)) (i + 1)) (z : Sizes U.weights R) (L : ∀ q ∈ middleRooms i, ∀ e, Ok e → 0 ≤ q.a.val U e)
    (F : ∀ q ∈ floorRooms (i + 1), ∀ e, Ok e → 0 ≤ q.a.val U e) : Plain U.weights (i + 1) Llama.spare crest R := by
  have wd q m := single_word (S q m); have turns := (S ("turns", 1) (by simp [Sized.singles])).1
  simp only [Sized.singles, Nat.add_one_ne_zero, if_false, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend] at wd turns
  listed at L
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, a6, a7, a8, a9, a10, a11, a12, a13, a14, -⟩ := L
  have one {key axes a b bits} (h : ∀ e, Ok e → 0 ≤ (atMost key axes a b bits).a.val U e) := le_of_atMost (h _ ok_zero)
  replace a1 := one a1; replace a2 := one a2; replace a3 := one a3; replace a4 := one a4; replace a5 := one a5; replace a6 := one a6; replace a7 := one a7
  replace a8 := one a8; replace a9 := one a9; replace a10 := one a10; replace a11 := one a11; replace a12 := one a12; replace a13 := one a13; replace a14 := one a14
  numbers [wd, z.r] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  refine ⟨by push_cast; linarith only [a1], by push_cast; linarith only [a2], a3, ?_, by omega, fun q hq h hh k hk => ?_, fun q hq h hh => ?_, ?_⟩
  · rcases (by omega : U.weights (i + 1) "words/turns" [0] = 0 ∨ U.weights (i + 1) "words/turns" [0] = 1) with t | t <;> simpa [t] using a5
  · have E := ((ok_zero.update (v := gA) hq).update (v := hA) hh).update (v := cA) hk
    have x := le_of_atMost (b1 _ E); have y := le_of_atMost (b3 _ E)
    numbers [wd, tb] at x y; simp (disch := simp) only [update_self, update_other] at x y
    exact ⟨by linarith only [x], by linarith only [y]⟩
  · have E := (ok_zero.update (v := gA) hq).update (v := hA) hh
    have x := le_of_atMost (b2 _ E); have y := le_of_atMost (b4 _ E); have u := le_of_atMost (b5 _ E); have v := le_of_atMost (b6 _ E)
    numbers [wd, tb] at x y u v; simp (disch := simp) only [update_self, update_other] at x y u v
    exact ⟨by linarith only [x], by linarith only [y], u, by linarith only [v], fun l => floor_of F l q hq h hh⟩
  · simp only [LengthsFit, NormTakes, z.g, z.h, productBound, mul_one, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith only [a4], by linarith only [a7], by linarith only [a8], ⟨a9, by linarith only [a10]⟩, a11, by linarith only [a14], by linarith only [a12], by linarith only [a13]⟩
theorem plain_to (tb : turnBits = 24) (sp : 0 ≤ Llama.spare) {R} (S : Singles (U.weights (i + 1)) (i + 1)) (z : Sizes U.weights R) (ok : Z.ok) (hR : R ≤ 128) {top} (P : Plain U.weights (i + 1) Llama.spare top R)
    (r : LayerInRange (U.weights (i + 1))) (r1 : NeuronsInRange (U.weights (i + 1)) "" [] 256) (r2 : NeuronsInRange (U.weights (i + 1)) "routed_" [512] 128)
    (m1 : 0 ≤ U.weights 0 "model/wide" [0]) (m2 : 0 ≤ U.weights 0 "model/half_root" [0]) (m3 : 0 ≤ U.weights 0 "model/turn" [0]) (he : Ok e) : ∀ q ∈ middleRooms i, FitAt U e q := by
  have wd q m := single_word (S q m); have rg q m := (S q m).1
  simp only [Sized.singles, Nat.add_one_ne_zero, if_false, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend] at wd rg
  obtain ⟨⟨_, s1⟩, ⟨_, -⟩, ⟨l0, -⟩, turns, ⟨_, -⟩, ⟨_, -⟩, ⟨_, -⟩, ⟨_, s2⟩, ⟨_, s3⟩, ⟨_, -⟩, ⟨_, s4⟩, ⟨_, s5⟩, ⟨c0, s6⟩, ⟨_, -⟩, ⟨o0, s7⟩, -⟩ := rg
  have hg : e gA < 16 := Nat.lt_of_le_of_lt (he gA) ok.2.1; have hh : e hA < 32 := Nat.lt_of_le_of_lt (he hA) ok.2.2.1; have hc : e cA < 64 := Nat.lt_succ_of_le (he cA)
  have u := r.2.2; simp only [List.forall_mem_cons, String.reduceAppend] at u
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, -⟩ := u
  obtain ⟨_, -⟩ := u1 _ (.cons hg (.cons hh (.cons hc .nil))); obtain ⟨_, -⟩ := u2 _ (.cons hh (.cons hc .nil)); obtain ⟨_, -⟩ := u3 _ (.cons hg (.cons hh .nil))
  obtain ⟨_, -⟩ := u4 _ (.cons hg (.cons hh .nil)); obtain ⟨_, -⟩ := u5 _ (.cons hh .nil); obtain ⟨_, s8⟩ := u6 _ (.cons hg (.cons hh .nil)); obtain ⟨_, s9⟩ := u7 _ (.cons hh .nil)
  have sums {half front n N} (r : NeuronsInRange (U.weights (i + 1)) half front n) (le : N ≤ n) : 0 ≤ ∑ g ∈ range N, U.weights (i + 1) ("words/" ++ half ++ "counts") [g] ∧
      0 ≤ ∑ g ∈ range N, U.weights (i + 1) ("words/" ++ half ++ "counts") [g] * (U.weights (i + 1) ("words/" ++ half ++ "curve") [g] * 7900000 + 2 ^ 22) := by
    have k x m g (p : g ∈ range N) := (r.2.2.2.2 x m [g] (.cons ((mem_range.1 p).trans_le le) .nil)).1
    exact ⟨sum_nonneg (k ("counts", 22) (by simp)), sum_nonneg fun g p => mul_nonneg (k ("counts", 22) (by simp) g p) (by have := k ("curve", 24) (by simp) g p; dsimp only at this; omega)⟩
  have t1 := sums r1 (Nat.succ_le_of_lt ok.2.2.2.1); have t2 := sums r2 hR
  simp only [String.reduceAppend, Nat.succ_eq_add_one] at t1 t2; obtain ⟨_, _⟩ := t1; obtain ⟨_, _⟩ := t2
  obtain ⟨a1, a2, a3, a5, a6, sc, hd, ln⟩ := P
  obtain ⟨b1, b3⟩ := sc _ (he gA) _ (he hA) _ (he cA); obtain ⟨b2, b4, b5, b6, -⟩ := hd _ (he gA) _ (he hA)
  simp only [LengthsFit, NormTakes, z.g, z.h, productBound, mul_one, Nat.cast_add, Nat.cast_one] at ln a1 a2
  obtain ⟨a4, a7, a8, ⟨a9, a10⟩, a11, a14, a12, a13⟩ := ln
  have fit {key axes a b bits} (h : Ex.val U a e ≤ Ex.val U b e ∧ Ex.val U b e < 128 ^ ((bits + 6) / 7)) (p : 0 ≤ Ex.val U a e) : FitAt U e (atMost key axes a b bits) := fit_atMost h.1 (by linarith only [h.2, p])
  have tt : U.weights (i + 1) "words/turns" [0] = 0 ∨ U.weights (i + 1) "words/turns" [0] = 1 := by clear * - turns; omega
  clear sums sc hd u1 u2 u3 u4 u5 u6 u7
  listed
  refine ⟨fit ?a1 ?_, fit ?a2 ?_, fit ?a3 ?_, fit ?a4 ?_, fit ?a5 ?p5, fit ?b1 ?_, fit ?b2 ?_, fit ?b3 ?_, fit ?b4 ?_, fit ?b5 ?_, fit ?b6 ?_, fit ?a6 ?_, fit ?a7 ?_, fit ?a8 ?_,
    fit ?a9 ?_, fit ?a10 ?_, fit ?a11 ?_, fit ?a12 ?_, fit ?a13 ?_, fit ?a14 ?_, nofun⟩
  all_goals numbers [wd, z.r, tb]
  case a1 => constructor <;> linarith only [a1]
  case a2 => constructor <;> linarith only [a2]
  case a3 => exact ⟨a3, by nlinarith only [c0, o0, s6, s7]⟩
  case a4 => constructor <;> linarith only [a4]
  case a5 => exact ⟨by rcases tt with t | t <;> simpa [t] using a5, by linarith only [s3]⟩
  case p5 => rcases tt with t | t <;> simp [t, m3]
  case b1 => constructor <;> linarith only [b1]
  case b2 => constructor <;> linarith only [b2, s8]
  case b3 => constructor <;> linarith only [b3]
  case b4 => constructor <;> linarith only [b4, s9]
  case b5 => constructor <;> linarith only [b5]
  case b6 => exact ⟨by linarith only [b6], by rcases Reach.is with ⟨-, -, k⟩ | ⟨-, -, k⟩ <;> rw [k] <;> norm_num <;> linarith only [a6]⟩
  case a6 => constructor <;> linarith only [a6]
  case a7 => constructor <;> linarith only [a7, s4]
  case a8 => constructor <;> linarith only [a8, s5]
  case a9 => constructor <;> linarith only [a9, s2]
  case a10 => constructor <;> linarith only [a10]
  case a11 => constructor <;> linarith only [a11, s1]
  case a12 => constructor <;> linarith only [a12]
  case a13 => constructor <;> linarith only [a13]
  case a14 => exact ⟨by linarith only [a14], by nlinarith only [a12, l0]⟩
  all_goals positivity
def Start (w : Tensors) : Prop := (∀ t < Conditions.hiddenPositions Reach.long, ∀ k < 64, w 0 "words/cos" [t, k] ^ 2 + w 0 "words/sin" [t, k] ^ 2 ≤ w 0 "model/turn" [0] ^ 2) ∧ NormTakes (w 0) 442368 29 17 ((2 ^ 22 + 32896) * w 0 "model/wide" [0])
theorem most_is : (Menu.most : ℤ) = 2 ^ 22 + 32896 := by norm_num [Menu.most]
theorem start_of (S : Singles (U.weights 0) 0) (L : ∀ q ∈ bounds 0, ∀ e, Ok e → 0 ≤ q.a.val U e) : Start U.weights := by
  have wd q m := single_word (S q m)
  simp only [Sized.singles, if_true, List.append_nil, List.forall_mem_cons, String.reduceAppend] at wd
  listed at L
  obtain ⟨b, a1, a2, a3, a4, -⟩ := L
  replace a1 := le_of_atMost (a1 _ ok_zero); replace a2 := le_of_atMost (a2 _ ok_zero); replace a3 := le_of_atMost (a3 _ ok_zero); replace a4 := le_of_atMost (a4 _ ok_zero)
  numbers [wd, most_is] at a1 a2 a3 a4
  refine ⟨fun t ht k hk => ?_, a1, by linarith only [a4], by linarith only [a2], by linarith only [a3]⟩
  have x := le_of_atMost (b _ ((ok_zero.update (v := position) (i := t) (Nat.le_sub_one_of_lt (Allow.ClassKind.positions_eq ▸ ht))).update (v := cA) (Nat.le_of_lt_succ hk)))
  numbers [wd] at x; simp (disch := simp) only [update_self, update_other] at x; linarith only [x]
theorem start_to (S : Singles (U.weights 0) 0) (P : Start U.weights) (m : 0 ≤ U.weights 0 "model/turn" [0] ∧ U.weights 0 "model/turn" [0] < 2 ^ 14) (he : Ok e) : ∀ q ∈ bounds 0, FitAt U e q := by
  have wd q m := single_word (S q m); have rg q m := (S q m).1
  simp only [Sized.singles, if_true, List.append_nil, List.forall_mem_cons, String.reduceAppend] at wd rg
  obtain ⟨⟨e0, s1⟩, ⟨g0, -⟩, ⟨l0, -⟩, -⟩ := rg
  obtain ⟨b, a1, a4, a2, a3⟩ := P
  replace b := b (e position) (by have : e position ≤ 32 * Reach.spans - 1 := he position; have := Reach.is; rw [Allow.ClassKind.positions_eq]; omega) _ (Nat.lt_succ_of_le (he cA))
  listed
  refine ⟨fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, nofun⟩
  all_goals numbers [wd, most_is]
  · linarith only [b]
  · nlinarith only [m.1, m.2, mul_self_nonneg (U.weights 0 "words/cos" [e position, e cA]), mul_self_nonneg (U.weights 0 "words/sin" [e position, e cA])]
  · exact a1
  · linarith only [s1]
  · linarith only [a2]
  · linarith only [l0]
  · linarith only [a3]
  · linarith only [mul_nonneg g0 l0]
  · linarith only [a4]
  · nlinarith only [a2, l0, e0, mul_self_nonneg (U.weights 0 "model/wide" [0])]
end Allow.DenseEq
