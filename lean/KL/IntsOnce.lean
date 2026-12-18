-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsOnce.lean: the caps on lines follow from the one-time rules, and weights that keep them have advice. -/
import KL.LlamaBounds
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W : World} {w : Layer} {i : ℕ} {q : Cap} {e : Env}
set_option synthInstance.maxSize 1000 in
def Cap.ok (q : Cap) : Bool := q.lines.Nodup ∧ (∀ v ∈ q.lines, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34) ∧ q.channel.name = 6 ∧ q.channel.top < 8192 ∧ 0 < q.gauge.length ∧ q.gauge.length ≤ 3 ∧
  (∀ a ∈ List.range 3, ∀ j ∈ List.range 3, |(q.gauge.getD a []).getD j 0| ≤ 320) ∧ 0 ≤ q.cap ∧ q.cap < 128 ^ 6
def Cap.Bytes (q : Cap) (w : Layer) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) → ∀ j < q.gauge.length, ∀ c ≤ q.channel.top, |w q.key (l ++ [j, c])| ≤ 128
/-- The matrix is among these ranges, as bytes. -/
def Cap.among (q : Cap) (rs : List Range) : Bool := ∃ r ∈ rs, r.key = q.key ∧ tops r.axes = tops q.lines ++ [q.gauge.length - 1, q.channel.top] ∧ -128 ≤ r.least ∧ r.most ≤ 128
theorem Cap.bytes {rs} (m : q.among rs) (h : ∀ r ∈ rs, r.Holds w) : q.Bytes w := fun l hl j _ c _ => by
  obtain ⟨r, m, k, a, b⟩ := of_decide_eq_true m
  exact k ▸ (h r m).abs (a ▸ List.rel_append hl (by simp; omega)) b
theorem Cap.parts (ok : q.ok) (hw : q.Bytes (W.weights i)) (he : Ok e) : let n := q.gauge.length; let g := gauged q.gauge fun k => W.weights i q.key (q.lines.map e ++ k)
    (Ex.upTo n fun a => is (gaugeAxis n) a * .upTo n fun j => .num ((q.gauge.getD a []).getD j 0) * weight i q.key (each q.lines ++ [.num j, .on [q.channel]])).val W e = g (e (gaugeAxis n)) (e q.channel) ∧
    (∀ a < n, ∀ c < q.channel.top + 1, |g a c| ≤ 960 * 128) ∧ ((∀ a < n, ∀ c < q.channel.top + 1, W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.lines.map e ++ [a, c]) = g a c) →
    ∀ y, y = held i (q.key ++ "/ints_gauge") (each (q.lines ++ [gaugeAxis n, q.channel])) → ((y * y).sums [gaugeAxis n, q.channel]).val W e = ∑ a ∈ range n, ∑ c ∈ range (q.channel.top + 1), g a c ^ 2) := by
  have ok := of_decide_eq_true ok
  have : e (gaugeAxis q.gauge.length) < q.gauge.length := by have := he (gaugeAxis q.gauge.length); simp at this; omega
  refine ⟨by simp [gauged, this], fun a _ c _ => (abs_sum_le fun j m => abs_mul_le (ok.2.2.2.2.2.2.1 a (by simp; omega) j (by simp; omega)) (hw _ (Ok.tops he _) j m c (by omega))).trans (by omega), ?_⟩
  rintro h _ rfl
  values [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, update_other (u := gaugeAxis _) (v := q.channel) (by simp [ok.2.2.1]), gaugeAxis_top, Nat.sub_add_cancel ok.2.2.2.2.1,
    map_update (v := q.channel) fun v m => ok.2.2.1 ▸ (ok.2.1 v m).2.1, map_update (v := gaugeAxis _) fun v m => (ok.2.1 v m).2.2]
  exact sum_congr rfl fun a m => sum_congr rfl fun c m' => by rw [h a (mem_range.1 m) c (mem_range.1 m'), sq]
theorem Cap.holds {D} (ok : q.ok) (hW : Based D W) (h : (q.rules i).Hold W) (hw : q.Bytes (W.weights i)) : q.Holds (W.weights i) := fun l hl => by
  have o := of_decide_eq_true ok
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  obtain ⟨-, b, s⟩ := parts ok hw he
  have s := s (fun a m c m' => by
    have he := (he.update (v := gaugeAxis q.gauge.length) (i := a) (by simp; omega)).update (Nat.le_of_lt_succ m')
    have z := (h.of_all (.head _) _ he).zero _ (.head _)
    rw [Ex.val_sub, (parts ok hw he).1] at z
    values [update_other (u := gaugeAxis _) (v := q.channel) (by simp [o.2.2.1]), map_update (v := q.channel) fun v m => o.2.2.1 ▸ (o.2.1 v m).2.1, map_update (v := gaugeAxis _) fun v m => (o.2.1 v m).2.2] at z
    exact eq_of_small z (hW.small ..) ((b a m c m').trans (by norm_num))) _ rfl
  have b := abs_le.1 (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (b a m c m') (b a m c m')).trans (by omega))
  have := room_nonneg (h.of_all (.tail _ (.head _))) (fun v m => (o.2.1 v m).1) (by omega) he
  simp only [Ex.val_sub, s, Ex.val_num, Capped, sq, abs_le] at this ⊢
  omega
def Cap.keys (q : Cap) : List String := [q.key ++ "/ints_gauge", q.key ++ "/limbs0"]
theorem Cap.fill (ok : q.ok) (h : q.Holds w) (hw : q.Bytes w) : Fills (KeyedAt i q.keys) fun W => W.weights i = w → (q.rules i).Hold W := by
  have o := of_decide_eq_true ok
  refine ((Fills.tensor (q.key ++ "/ints_gauge") fun l => gauged q.gauge (fun k => w q.key (l.take q.lines.length ++ k)) ((l.drop q.lines.length).getD 0 0) ((l.drop q.lines.length).getD 1 0)).appendAt
    (fill_room _ q.lines 6 (fun e => q.cap - ∑ a ∈ range q.gauge.length, ∑ c ∈ range (q.channel.top + 1), gauged q.gauge (fun k => w q.key (q.lines.map e ++ k)) a c ^ 2)
      (fun e e' u => by rw [List.map_congr_left u]) fun e he => ⟨sub_nonneg.2 (h _ (Ok.tops he _)), (sub_le_self _ (by positivity)).trans_lt o.2.2.2.2.2.2.2.2⟩) (by simp)).imp fun W a u => .all ?_
  subst u
  have y (e) (he : Ok e) (x) (m : x < q.gauge.length) (c) (m' : c < q.channel.top + 1) : W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.lines.map e ++ [x, c]) = gauged q.gauge (fun k => W.weights i q.key (q.lines.map e ++ k)) x c := by
    have := a.1 (q.lines.map e ++ [x, c])
    rw [List.take_left' (by simp), List.drop_left' (by simp)] at this
    exact this (((parts ok hw he).2.1 x m c m').trans (by norm_num))
  simp only [List.forall_mem_cons]
  refine ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, a.2 _ fun e he => by rw [Ex.val_sub, (parts ok hw he).2.2 (y e he) _ rfl]; rfl, nofun⟩
  rw [Ex.val_sub, (parts ok hw he).1]
  simp [y e he _ (show e (gaugeAxis q.gauge.length) < _ by have := he (gaugeAxis q.gauge.length); simp at this; omega) _ (Nat.lt_succ_of_le (he _))]
/-- The committed room is what the coefficients leave. -/
def Roomed (w : Layer) (name : String) (top : ℕ) : Prop := ∀ g ≤ top, (1 + w ("words/" ++ name ++ "times") [g] ∣ 96) ∧ ∀ f < 3,
  w ("words/" ++ name ++ "silu_room") [g, f] = ([2 ^ 19, 2 ^ 10, 2 ^ 26].getD f 0) ^ 2 - 43 * ∑ k ∈ range 43, w ("words/" ++ name ++ "silu") [g, f, k] ^ 2
end KL.Ints
namespace KL.Llama
open Finset Spec Ints
/-- The weights that pass the one-time proof. -/
def Once [Reach] (w : Tensors) : Prop := Format w ∧ ∀ i < 49, (∀ q ∈ caps i, q.Holds (w i)) ∧ (∀ name ∈ halves i, Roomed (w i) name (group i).top) ∧
  (i ≠ 0 → word (w i) "words/peak_room" = 182292895897297371 * 2 ^ 22 - ((2 ^ 39 * (word (w i) "words/keep" + 1) + 5120 * 2 ^ 24 * (word (w i) "words/keep" * word (w i) "words/weight" + word (w i) "words/weight")) * 2 ^ 22 +
    ((halves i).map fun name => 2 ^ 16 * ((2 ^ 29 + 2 ^ 26) * 7900000 + 2 ^ 22) * ∑ g ∈ range ((group i).top + 1), w i ("words/" ++ name ++ "counts") [g]).sum))
end KL.Llama
