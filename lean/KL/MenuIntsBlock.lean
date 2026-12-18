-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsBlock.lean: the honest values of an integer layer's block meet its rules, at a model's sizes (after LlamaTotal). -/
import KL.MenuIntsFill
import KL.MenuIntsBody
set_option linter.unusedSectionVars false
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron (tok row each update_other)
open Llama (Dial member sigmoidAt shares code_bits Tables Stores entry_le)
variable [Z : Shape] [Reach] [Dial] [Llama.Dial.Sound]
section
variable (w₀ w : Layer) (V n : ℕ → ℕ → ℕ → ℕ → ℤ) (name : String) (under : ℕ → ℕ → ℕ → List ℕ)
def best (V : ℕ → ℤ) : ℕ := first (logit w₀ w (inner.code w V)) 511
def topLogit (V : ℕ → ℤ) : ℤ := largest (logit w₀ w (inner.code w V)) 511
def innerTables : Tables := let f | [a, s, t, c] => inner.innerFields w (V a s t) (sigmoid.value share (topLogit w₀ w (V a s t))) c | _ => []
  [("inner/length", fun | [a, s, t] => inner.rootFields w (V a s t) | _ => []), ("inner/scale", fun | [a, s, t] => inner.scaleFields w (V a s t) | _ => []), ("inner", f), ("routed/inner", f),
  ("share", fun | [a, s, t] => sigmoidAt.fields (topLogit w₀ w (V a s t) + 2147483648) [] | _ => []),
  ("choice", fun | [a, s, t, E] => [(50, w₀ "live/experts" [E] * (512 * (topLogit w₀ w (V a s t) - logit w₀ w (inner.code w (V a s t)) E) + E - best w₀ w (V a s t))), (1, if E = best w₀ w (V a s t) then 1 else 0)] | _ => [])]
def innerStores : Stores := [("middle", fun | [a, s, t, c] => V a s t c | _ => 0), ("inner/x", fun | [a, s, t, c] => sixteenths (inner.code w (V a s t) c) | _ => 0),
  ("inner/features", fun | [a, s, t, j, c] => codeFine.feature (inner.code w (V a s t) c / 8) j | _ => 0), ("routed/features", fun | [a, s, t, j, c] => codeFine.feature (shared w₀ w (inner.code w (V a s t)) c) j | _ => 0),
  ("end", fun | [a, s, t, c] => ending w₀ w (V a s t) c | _ => 0)]
def sumAt (key : String) (a s t g j : ℕ) : ℤ := line codeFine (n a s t) fun k => w (name ++ key) (under a s t ++ g :: j :: k)
def halfTables : Tables := [(name ++ "neurons", fun | [a, s, t, g, j] => neuronFields w name g (sumAt w n name under "gate" a s t g j) (sumAt w n name under "up" a s t g j) | _ => [])]
def halfStores : Stores := let G := sumAt w n name under "gate"; let U := sumAt w n name under "up"
  [(name ++ "gate_sums", fun | [a, s, t, g, j] => G a s t g j | _ => 0), (name ++ "u", fun | [a, s, t, g, j] => U a s t g j | _ => 0),
   (name ++ "a", fun | [a, s, t, g, j] => siluForm w name g (scaled w name g (G a s t g j)) 0 | _ => 0), (name ++ "b", fun | [a, s, t, g, j] => siluForm w name g (scaled w name g (G a s t g j)) 1 | _ => 0),
   (name ++ "s", fun | [a, s, t, g, j] => silu w name g (scaled w name g (G a s t g j)) | _ => 0), (name ++ "h", fun | [a, s, t, g, j] => neuron w name g (G a s t g j) (U a s t g j) | _ => 0)]
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {w₀ w : Layer} {V n : ℕ → ℕ → ℕ → ℕ → ℤ} (H : Here B a s t e)
include H
theorem val_coded {table first n} (hb : ∀ k < 11, planes W ⟨.cell, i, table⟩ [a, s, t, e channel] (first + k) = bit n k) : (coded B i table first).val W e = codeFine.feature n (e two) :=
  Code.val_rule fine_ok (Nat.lt_succ_of_le (H.ok two)) (by values [H.tok]; exact hb)
variable (S : Sound w₀ w) (hw : W.weights i = w)
include S hw
theorem half_fill {name under} {v : Var} (M : Llama.Made W i (halfTables w n name under) (halfStores w n name under)) (P : Part w₀ w name (under a s t) v.top) (hn : Input (Z.c + 1) (long w₀ 15362) (n a s t)) :
    let at' key := (held i (name ++ key) (tok B [v, member])).val W e
    (∀ gate : Ex, gate.val W e = sumAt w n name under "gate" a s t (e v) (e member) → (neurons B i name (.on [v]) (.on [member]) gate).own.At W e) ∧
    at' "gate_sums" = sumAt w n name under "gate" a s t (e v) (e member) ∧ at' "u" = sumAt w n name under "up" a s t (e v) (e member) ∧ |at' "h"| ≤ 2 ^ 23 ∧
    ∀ us, us.map e = under a s t → (∀ v ∈ us, v.name < 16) → ∀ v' : Var, (v'.name = 16 ∨ v'.name = 39) ∧ v.top ≤ v'.top →
      ∑ g ∈ range (v.top + 1), (down B i name us v').val W (update e v' g) = half w name (v.top + 1) (under a s t) (n a s t) (e channel) := by
  simp only [Llama.Made, halfTables, halfStores, List.forall_mem_cons] at M
  obtain ⟨⟨T, -⟩, U1, U2, U3, U4, U5, U6, -⟩ := M
  have b (g) (hg : g ≤ v.top) (j) (hj : j < 128) := S.neuron P hn hg hj (G := sumAt w n name under "gate" a s t g j) (U := sumAt w n name under "up" a s t g j) rfl rfl
  have h (g hg j hj) : W ⟨.cell, i, name ++ "h"⟩ [a, s, t, g, j] = neuron w name g _ _ := U6 _ ((b g hg j hj).2.2.2.2.trans (by norm_num))
  have hj : e member < 128 := Nat.lt_succ_of_le (H.ok _)
  have c := b _ (H.ok _) _ hj; have f := silu_le ((S.part P).short _ (H.ok _)) (scaled w name (e v) (sumAt w n name under "gate" a s t (e v) (e member)))
  have u := U2 [a, s, t, e v, e member] (c.2.1.trans (by norm_num))
  refine ⟨fun gate hG => neurons_fill (l := [a, s, t, e v, e member]) hw (Ix.val_one _) (by values [H.token]) (T _) hG (U3 _ f.1) (U4 _ f.2.1) (U5 _ f.2.2) u (h _ (H.ok _) _ hj) (S.parts P _ (H.ok _)).1.1 c.2.2.1 (c.2.2.2.2.trans (by norm_num)),
    by values [H.tok]; exact U1 _ (c.1.trans (by norm_num)), by values [H.tok]; exact u, by values [H.tok, h _ (H.ok _) _ hj]; exact c.2.2.2.2,
    fun us h1 h2 v' hv => sum_congr rfl fun g hg => (H.update v' (i := g) (by have := mem_range.1 hg; omega) (by omega)).sum member rfl fun j hj H => ?_⟩
  have u : update (update e v' g) member j v' = g := by rw [update_other (by simp; omega), update_self]
  have u' : update (update e v' g) member j channel = e channel := by rw [update_other (by simp), update_other (by simp; omega)]
  values [H.tok, u, u', h g (Nat.le_of_lt_succ (mem_range.1 hg)) j hj, hw]
  rw [map_update fun v m => by have := h2 v m; simp; omega, map_update fun v m => by have := h2 v m; omega, h1]; rfl
theorem block_fill [Halved B] (hw₀ : W.weights 0 = w₀) (hW : Based numbers W) (M : Llama.Made W i (innerTables w₀ w V) (innerStores w₀ w V))
    (M1 : Llama.Made W i (halfTables w (fun a s t c => inner.code w (V a s t) c / 8) "" fun _ _ _ => []) (halfStores w (fun a s t c => inner.code w (V a s t) c / 8) "" fun _ _ _ => []))
    (M2 : Llama.Made W i (halfTables w (fun a s t => shared w₀ w (inner.code w (V a s t))) "routed_" fun a s t => [best w₀ w (V a s t)]) (halfStores w (fun a s t => shared w₀ w (inner.code w (V a s t))) "routed_" fun a s t => [best w₀ w (V a s t)]))
    (hV : 0 ≤ word w "words/middle" ∧ ∑ c ∈ range (Z.c + 1), V a s t c ^ 2 ≤ word w "words/middle" ^ 2) :
    ((inner.words B i "middle" 0).At W e ∧ (plainTable B i).own.At W e ∧ (prime ∣ (output B i).val W e → (block B i).At W e)) ∧
      (∀ c < Z.c + 1, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V a s t c ∧ W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending w₀ w (V a s t) c) ∧ |(held i "h" (tok B [dense, member])).val W e| ≤ 2 ^ 23 ∧
      (inner.inner B i none).own.At W e ∧ (w "mask/ints/experts" [0] = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e) := by
  simp only [Llama.Made, innerTables, innerStores, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T3, T3', T4, T5, -⟩, U1, U2, U3, U4, U5, -⟩ := M
  have ok := (roomy 0).2
  have f : inner.Fits w (V a s t) := S.inner.fits ok S.facts.inner.1.1 ⟨le_rfl, (two_pow_pos 45).le⟩ hV.2
  have v (c) (hc : c < Z.c + 1) : W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V a s t c ∧ W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending w₀ w (V a s t) c :=
    ⟨U1 _ (entry_le f (show 44 ≤ 126 by decide) hc), U5 _ (entry_le (S.outer.fits S.roots (S.ending hV)).1 (show 53 ≤ 126 by decide) hc)⟩
  have hc : e channel < Z.c + 1 := Nat.lt_succ_of_le (H.ok _); have h2 : e two < codeFine.length := Nat.lt_succ_of_le (H.ok _)
  have r (c) := Norm.code_range (w := w) (V := V a s t) ok c
  have x (c) : W ⟨.cell, i, "inner/x"⟩ [a, s, t, c] = sixteenths (inner.code w (V a s t) c) := U2 _ (by have := r c; simp only [sixteenths, abs_le]; omega)
  have f1 (j) (hj : j < codeFine.length) (c) (_ : c < Z.c + 1) : W ⟨.cell, i, "inner/features"⟩ [a, s, t, j, c] = codeFine.feature (inner.code w (V a s t) c / 8) j := U3 _ ((Code.abs_feature fine_ok _ hj).trans (by norm_num))
  have f2 (j) (hj : j < codeFine.length) (c) (_ : c < Z.c + 1) : W ⟨.cell, i, "routed/features"⟩ [a, s, t, j, c] = codeFine.feature (shared w₀ w (inner.code w (V a s t)) c) j := U4 _ ((Code.abs_feature fine_ok _ hj).trans (by norm_num))
  have cd : spell _ 29 14 = inner.code w (V a s t) (e channel) := (T3 [a, s, t, e channel]).2.2.1 (r _).1 (r _).2
  have cd' : spell _ 29 14 = inner.code w (V a s t) (e channel) := (T3' [a, s, t, e channel]).2.2.1 (r _).1 (r _).2
  have sg := sigmoid_range (topLogit w₀ w (V a s t))
  have pl (key) : (plainSum B i key).val W e = _ := val_line H (f := two) (us := [dense, member]) (by decide) (by simp) f1
  rw [hw] at pl
  obtain ⟨p1, -, p2, p3, p4⟩ := half_fill H S hw (v := dense) M1 (.inl ⟨rfl, rfl, rfl⟩) (S.input _).1
  suffices k : w "mask/ints/experts" [0] = 1 → ((routing B i).At W e ∧ _) ∧ (picked B i (overGroups (down B i "routed_" [expert] groups))).val W e =
      half w "routed_" (Z.r + 1) [best w₀ w (V a s t)] (shared w₀ w (inner.code w (V a s t))) (e channel) by
    refine ⟨⟨(Norm.words_fill ok f hw H (fun c m => (v c m).1) (T1 _) (T2 _) 0).1, p1 _ (pl _), fun o => ⟨zero_cons.2 ⟨o, zero_cons.2 ⟨?_, zero_cons.2 ⟨by rw [Ex.val_sub, pl]; exact dvd_eq p2, ?_⟩⟩⟩, nofun, nofun⟩⟩, v, p3,
      Norm.inner_fill ok f H (T2 _) nofun sg.2 (v _ hc).1 (T3 _) (x _), fun u => (k u).1⟩
    · values [H.tok, f1 _ h2 _ hc, switch, String.reduceAppend, hw, val_coded H (first := 32) fun k hk => code_bits (f := 29) ((T3 _).1 43) hk, val_coded H (first := 32) fun k hk => code_bits (f := 29) ((T3' _).1 43) hk, cd, cd']
      rcases S.facts.kind with k | k <;> simp [k]
    values [H.tok, v _ hc, Ex.val_sum, p4 [] rfl nofun dense ⟨.inl rfl, le_rfl⟩, switch, String.reduceAppend, hw, ending]
    rcases S.facts.kind with ⟨-, u⟩ | ⟨-, u⟩; exacts [by simp [u], dvd_eq (by rw [(k u).2]; rfl)]
  intro hr
  have fi : best w₀ w (V a s t) ≤ 511 ∧ (∀ k ≤ 511, _ ≤ topLogit w₀ w (V a s t)) ∧ ∀ k < best w₀ w (V a s t), _ < topLogit w₀ w (V a s t) := first_is (logit w₀ w (inner.code w (V a s t))) 511
  have hj := Nat.lt_succ_of_le fi.1
  have P : Part w₀ w "routed_" [best w₀ w (V a s t)] group.top := S.chosen hr _
  have al : w₀ "live/experts" [best w₀ w (V a s t)] = 1 := by rcases P with ⟨-, p, -⟩ | ⟨-, -, -, _, -, p, q⟩; exacts [(nomatch p), q ▸ p]
  have top : |topLogit w₀ w (V a s t)| ≤ _ := (S.logit (V := V a s t) hr hj al :)
  have b4 : ∀ k, Bits ((shares B i).bits W e) k := by values [shares, H.tok]; exact (T4 _).1
  obtain ⟨z, ar, -⟩ := Placed.fill (c := sigmoidAt) (x := topLogit w₀ w (V a s t)) sigmoid_ok b4 (by values [shares, H.tok]; exact (T4 _).2) sg.1
    (show (_ + 2147483648) / 2 ^ 32 ≤ (2 : ℤ) ^ 8 by rw [abs_le] at top; omega) (show -(2 : ℤ) ^ 8 ≤ (_ + 2147483648) / 2 ^ 32 by rw [abs_le] at top; omega)
  have sv : (sigmoidAt.form (shares B i) share).val (W ∘ swap i) e = sigmoid.value share (topLogit w₀ w (V a s t)) := by
    have := ar ▸ Placed.value (c := sigmoidAt) sigmoid_ok (b4 _) le_rfl (by decide) z (f := share) (by decide)
    values [shares, swap_planes.2] at this ⊢; exact this
  have off (key) (k : key ≠ "inner" ∧ key ≠ "routed/inner" := by decide) : (W ∘ swap i) ⟨.cell, i, key⟩ = W ⟨.cell, i, key⟩ := congrArg W (swap_off k)
  have own := Norm.inner_fill (W := W ∘ swap i) ok f H (by unfold Laid planes; exact off "inner/scale" ▸ T2 _) (share := some _) (fun _ m => Option.some.inj m ▸ sv) sg.2 (off "middle" ▸ (v _ hc).1)
    (by unfold Laid; rw [swap_planes.1]; exact T3' _) (off "inner/x" ▸ x _)
  have one (k) : planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] 50 = if k = best w₀ w (V a s t) then 1 else 0 := spell_one.symm.trans ((T5 [a, s, t, k]).2.2.1 (by dsimp only; omega) (by dsimp only; omega))
  have ht (k) (_ : k < 512) : hot W i a s t k = if k = best w₀ w (V a s t) then 1 else 0 := by rw [hot, one, hw₀]; split_ifs with q <;> simp [q, al]
  have rs (key) : (routedSum B i key).val W e = _ := (pick H hj ht _).trans (val_line (H.update expert fi.1) (f := two) (us := [expert, group, member]) (by decide) (by simp) f2)
  obtain ⟨q1, q2, q3, q4, -⟩ := half_fill H S hw M2 P (S.input _).2
  have idle : prime ∣ (chosenPlanes B i - chosenPlanes B i * live).val W e := by
    values [chosenPlanes, choice, live, Ex.val_leaf, H.tok, hw₀]
    obtain u | u : w₀ "live/experts" [e expert] = 0 ∨ w₀ "live/experts" [e expert] = 1 := S.facts.live _ (Nat.lt_succ_of_le (H.ok expert)); swap; · simp [u]
    rw [u]
    have t5 := T5 [a, s, t, e expert]; have z : spell _ 0 50 = _ * _ := t5.2.1 (by simp [u]) (by simp [u]); rw [u, zero_mul] at z
    refine dvd_eq (.trans ?_ (mul_zero _).symm)
    rcases (H.ok ⟨50, 94⟩).lt_or_eq with c | c; exacts [by simpa [planes, Ints.cell] using (t5.1 50).zero z c le_rfl, c ▸ (one _).trans (if_neg fun q => by rw [← q] at al; omega)]
  refine ⟨⟨.all ?_, List.forall_mem_singleton.2 idle, nofun, List.forall_mem_singleton.2 (abs_le.1 q4)⟩, (pick H hj ht _).trans (Eq.trans ?_ (((half_fill (H.update expert fi.1) S hw M2 P (S.input _).2).2.2.2.2 [expert] (by simp) (by simp) groups ⟨.inr rfl, Nat.le_of_lt_succ S.facts.ok.2.2.2.2⟩).trans (by simp)))⟩
  swap
  · rw [overGroups, Ex.val_sum, sum_congr rfl fun g m => by values [hw₀, S.facts.runs hr g (mem_range.1 m), ite_mul, one_mul, zero_mul]; rfl, ← sum_filter]
    exact sum_congr (by have := S.facts.ok.2.2.2.2; ext; simp; omega) fun _ _ => rfl
  simp only [List.forall_mem_cons]
  refine ⟨Rules.at_as.2 own, q1 _ ((one_mul _).trans q2), .all (List.forall_mem_cons.2 ⟨⟨zero_cons.2 ⟨?_, zero_cons.2 ⟨by simp [pick H hj ht], zero_cons.2 ⟨?_, zero_cons.2 ⟨?_, z⟩⟩⟩⟩, List.forall_mem_cons.2 ⟨b4 _, List.forall_mem_singleton.2 (by values [choice, H.tok]; exact (T5 _).1 _)⟩, nofun⟩,
    List.forall_mem_singleton.2 ⟨zero_cons.2 ⟨by rw [Ex.val_sub, rs]; exact dvd_eq (q2.trans (by simp [sumAt, hw])), zero_cons.2 ⟨by rw [Ex.val_sub, rs]; exact dvd_eq (q3.trans (by simp [sumAt, hw])), zero_nil⟩⟩, nofun, nofun⟩⟩), nofun⟩
  on_goal 3 =>
    have := (inner.routed_forced (W := W ∘ swap i) (D := []) ⟨fun _ => hW.small _, nofun⟩ H own (by rw [sv, abs_le]; omega) (swap_planes.1 ▸ cd'.symm)).2
    rw [sv, swap_planes.1] at this
    values [H.tok, f2 _ h2 _ hc, val_coded H (first := 67) this]; exact dvd_eq rfl
  all_goals
    have he : e expert < 512 := Nat.lt_succ_of_le (H.ok _)
    obtain u | u : w₀ "live/experts" [e expert] = 0 ∨ w₀ "live/experts" [e expert] = 1 := S.facts.live _ he; · exact dvd_or (.inl (by values [live, hw₀, u]))
    refine Dvd.dvd.mul_left ?_ _
    have l := abs_le.1 (S.logit (V := V a s t) hr he u); have := fi.2.1 _ (H.ok expert); have := fi.2.2 (e expert); rw [abs_le] at top
    have g : spell _ 0 50 = _ * _ := (T5 [a, s, t, e expert]).2.1 (by simp only [u]; omega) (by simp only [u]; omega)
    rw [u, one_mul] at g
  · values [choice, H.tok, one, g]
    split_ifs with q
    exacts [dvd_or (.inr (by rw [q, topLogit, largest, best]; ring)), dvd_or (.inl rfl)]
  · have nu {e} (he : Ok e) : (datum "number" [expert]).val W e = e expert := hW.datum he (.head _)
    have s1 : _ = logit w₀ w (inner.code w (V a s t)) (e expert) := (H.sum (W := W) channel (x := inner.innerX B i * weight i "router" (each [expert, channel])) (n := Z.c + 1) rfl
      fun c _ H => by values [Norm.innerX, show inner.channel = channel from rfl, H.tok, x c, hw]; simp).trans (if_pos u).symm
    values [s1, (pick H hj ht _).trans (nu (H.ok.update fi.1)), ar, nu H.ok]
    values [choice, H.tok, g]
    exact dvd_eq rfl
end KL.Sized
