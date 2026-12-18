-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenSpread.lean: what short columns and a group's spread say, and the lengths that they bound. -/
import KL.TenFront
import KL.TenLine
import KL.IntsBoundsOk
namespace KL.Ten
open Finset Function Spec
open Ints hiding Input
open Nemotron (each)
open Llama (member)
variable {W : World} {e : Env} {i : ℕ} {A C x : ℤ} {f g : ℕ → ℤ} {D : Data}
/-- A row is no longer than this. -/
def Within [Dims] (A : ℤ) (f : ℕ → ℤ) : Prop := 0 ≤ A ∧ ∑ c ∈ range Dims.width, f c ^ 2 ≤ A ^ 2
theorem Within.mono [Dims] (h : Within A f) (a : A ≤ C) : Within C f := ⟨h.1.trans a, h.2.trans (pow_le_pow_left₀ h.1 a 2)⟩
theorem Within.add [Dims] (h : Within A f) (k : Within C g) : Within (A + C) fun c => f c + g c := ⟨add_nonneg h.1 k.1, minkowski h.1 k.1 h.2 k.2⟩
theorem Within.times [Dims] (a : |x| ≤ C) (h : Within A f) : Within (C * A) fun c => x * f c := ⟨mul_nonneg ((abs_nonneg _).trans a) h.1, by
  simp only [mul_pow, ← mul_sum]; exact mul_le_mul (sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2) h.2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)⟩
theorem Within.sum [Dims] {A : ℕ → ℤ} {f : ℕ → ℕ → ℤ} : ∀ {n}, (∀ j < n, Within (A j) (f j)) → Within (∑ j ∈ range n, A j) fun c => ∑ j ∈ range n, f j c
  | 0, _ => by simp [Within]
  | n + 1, h => by simpa only [sum_range_succ _ n] using (sum fun j m => h j (by omega)).add (h n (by omega))
def longest [Dims] (column bits : ℕ) : ℤ := if column = 0 then Dims.root * 2 ^ (bits - 1) else column

namespace Column
variable {q : Column}
def ok [Dims] (q : Column) : Bool := ((q.under ++ q.lines).Nodup ∧ ∀ v ∈ q.under ++ q.lines, v.name ≠ 26 ∧ v.name ≠ 6) ∧ (q.room 0).limbs ≤ 17 ∧ (q.most : ℤ) ^ 2 < 128 ^ (q.room 0).limbs
theorem val [Dims] (ok : q.ok) : (q.room i).a.val W e = q.most ^ 2 - ∑ c ∈ range Dims.width, W.weights i q.key (q.under.map e ++ c :: q.lines.map e) ^ 2 := by
  have o := List.forall_mem_append.1 (of_decide_eq_true ok).1.2
  values [room, Ex.val_sum, map_update (v := channel) fun v m => (o.1 v m).2, map_update (v := channel) fun v m => (o.2 v m).2, sq, channel_size]
theorem holds [Dims] (h : q.most ≠ 0 → q.ok ∧ ((q.room i).rules i).Hold W) {l k bits} (hl : List.Forall₂ (· ≤ ·) l (tops q.under)) (hk : List.Forall₂ (· ≤ ·) k (tops q.lines)) (hb : bits ≤ 16)
    (y : ∀ c < Dims.width, |W.weights i q.key (l ++ c :: k)| ≤ 2 ^ (bits - 1)) : Within (longest q.most bits) fun c => W.weights i q.key (l ++ c :: k) := by
  unfold longest; split; · exact ⟨mul_nonneg Dims.root_nonneg (two_pow_pos _).le, entries_short y Dims.roots.1⟩
  obtain ⟨ok, h⟩ := h ‹_›; obtain ⟨o, n, c⟩ := of_decide_eq_true ok
  obtain ⟨e, he, u⟩ := exists_env (l := l ++ k) o.1 (by rw [tops, List.map_append]; exact List.rel_append hl hk)
  obtain ⟨rfl, rfl⟩ := List.append_inj (List.map_append ▸ u) (by simpa [tops] using hl.length_eq.symm)
  replace y (c m) := (y c m).trans (two_pow_le (m := 15) (by omega))
  have b := abs_le.1 (abs_sum_le fun c m => abs_mul_le (y c m) (y c m)); have := pow_le_pow_right₀ (a := (128 : ℤ)) (by omega) n; have := sq_nonneg (q.most : ℤ); have := Dims.sizes.1
  have := room_nonneg h (fun v m => (o.2 v m).1) n he
  simp only [val ok, Within, sq, abs_le] at *
  omega
end Column

def gramOf [Dims] (K : Coding) (y : ℕ → List ℕ → ℤ) (j k : ℕ) : ℤ := ∑ a ∈ range K.features, ∑ c ∈ range K.columns, gauged K.gauge (y j) a c * gauged K.gauge (y k) a c
/-- The lines' products with one another are small. -/
def Apart [Dims] (K : Coding) (F : ℤ) (y : ℕ → List ℕ → ℤ) : Prop := ∑ j ∈ range 128, ∑ k ∈ range 128, (if j = k then 0 else gramOf K y j k) ^ 2 ≤ F ^ 2
/-- **The sums of a group can't all be large.** -/
theorem Input.group [Dims] {K L n y} {cap σ : ℤ} (hn : Input K L n) (hw : ∀ j < 128, Capped K.gauge K.columns cap (y j)) (ha : Apart K (σ * cap / 16) y) (h0 : 0 ≤ σ ∧ 0 ≤ cap)
    (h : (L ^ 2 + K.columns * K.off) * cap ≤ (A * 2 ^ (K.bits - 1)) ^ 2) : 16 * ∑ j ∈ range 128, Ten.line K n (y j) ^ 2 ≤ (16 + σ) * A ^ 2 := by
  obtain ⟨m, u, s⟩ := hn.gauges
  have hF := Int.ediv_mul_le (σ * cap) (show 16 ≠ 0 by omega); have F0 := Int.ediv_nonneg (mul_nonneg h0.1 h0.2) (show 0 ≤ 16 by omega)
  replace u (j) := u (y j)
  simp only [Capped, Apart, gramOf, K.sizes.1, ← sum_product' (range K.features)] at u s hw ha
  generalize σ * cap / 16 = F at *; generalize range _ ×ˢ range K.columns = T at *; generalize hH : (2 : ℤ) ^ _ = H at *
  set Y := fun j (q : ℕ × ℕ) => gauged K.gauge (y j) q.1 q.2; set a := fun j => Ten.line K n (y j); set Q := ∑ j ∈ range 128, a j ^ 2
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have c := sum_mul_sq_le_sq_mul_sq T (fun q => m q.1 q.2) fun q => ∑ j ∈ range 128, a j * Y j q
  have e1 : ∑ q ∈ T, m q.1 q.2 * ∑ j ∈ range 128, a j * Y j q = 64 * H * Q := by
    simp only [mul_sum, Q]; rw [sum_comm]; exact sum_congr rfl fun j _ => by simp only [mul_left_comm _ (a j), ← mul_sum]; rw [← u]; ring
  have off : ∑ j ∈ range 128, ∑ k ∈ range 128, a j * a k * (if j = k then 0 else ∑ q ∈ T, Y j q * Y k q) ≤ Q * F := by
    rw [← sum_product'] at ha ⊢
    refine (abs_le.1 (abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans ?_) (mul_nonneg Q0 F0))).2
    rw [mul_pow]; refine mul_le_mul (le_of_eq ?_) ha (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    simp only [sum_product, mul_pow, ← mul_sum, ← sum_mul]; ring
  have e2 : ∑ q ∈ T, (∑ j ∈ range 128, a j * Y j q) ^ 2 ≤ Q * cap + Q * F := by
    refine le_trans ?_ (add_le_add_right off _)
    simp only [sq (∑ j ∈ _, _), sum_mul_sum, Q]; rw [sum_comm, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [sum_comm, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, if_pos rfl, mul_zero, zero_add]
    refine add_le_add ?_ (le_of_eq (sum_congr rfl fun k v => by rw [if_neg (ne_of_mem_erase v).symm, mul_sum]; exact sum_congr rfl fun _ _ => by ring))
    simp only [← sq, mul_pow, ← mul_sum]; exact mul_le_mul_of_nonneg_left (hw j (mem_range.1 hj)) (sq_nonneg _)
  have M0 := (sum_nonneg fun _ _ => sq_nonneg _).trans s
  replace c := c.trans (mul_le_mul s e2 (sum_nonneg fun _ _ => sq_nonneg _) M0)
  rcases Q0.eq_or_lt with z | z; · rw [← z]; exact mul_nonneg (by omega) (sq_nonneg _)
  generalize L ^ 2 + _ = M at *
  have := mul_le_mul_of_nonneg_left hF M0; have := mul_le_mul_of_nonneg_left h (show 0 ≤ 16 + σ by omega)
  have : H ^ 2 * Q ≤ M * (cap + F) := le_of_mul_le_mul_left (by rw [e1] at c; linarith) z
  exact le_of_mul_le_mul_left (a := H ^ 2) (by linarith) (by subst hH; positivity)

namespace Spread
variable {q : Spread}
def ok [Dims] (q : Spread) : Bool := (q.under = [] ∨ q.under = [expert]) ∧ q.limbs ≤ 17 ∧ ∀ g ≤ q.half.axis.top, q.most g ^ 2 < 128 ^ q.limbs
theorem vals [Dims] (ok : q.ok) (hW : Based (q.data i) W) (he : Ok e) : let a := gaugeAxis q.code.features; let y j := held i (q.key ++ "/ints_gauge") (each (q.under ++ [q.half.axis, j, a, q.code.column]))
    let Y j a c := W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.under.map e ++ [e q.half.axis, j] ++ [a, c]); let G j k := W ⟨.cell, i, q.key ++ "/ints_gram"⟩ (q.under.map e ++ [e q.half.axis, j, k])
    (q.gram i - (y member * y fellow).sums [a, q.code.column]).val W e = G (e member) (e fellow) - ∑ a ∈ range q.code.features, ∑ c ∈ range q.code.columns, Y (e member) a c * Y (e fellow) a c ∧
    (given i (q.key ++ "/spread") (each [q.half.axis]) - (given i (q.key ++ "/off") (each [member, fellow]) * q.gram i * q.gram i).sums [member, fellow]).val W e =
      q.most (e q.half.axis) ^ 2 - ∑ j ∈ range 128, ∑ k ∈ range 128, (if j = k then 0 else G j k) ^ 2 := by
  have z1 : q.code.features - 1 + 1 = q.code.features := q.code.axes.1; have z2 : q.code.columns - 1 + 1 = q.code.columns := q.code.axes.2.1
  have d1 : W _ _ = q.most (e q.half.axis) ^ 2 := hW.data _ (.head _) [e q.half.axis] (.cons (he _) .nil)
  have d2 (j) (_ : j < 128) (k) (_ : k < 128) : W _ _ = if j = k then 0 else 1 := hW.data _ (.tail _ (.head _)) [j, k] (by simp; omega)
  rcases (of_decide_eq_true ok).1 with u | u <;> simp [u, gram, z1, z2, d1, sq] <;> exact sum_congr rfl fun j m => sum_congr rfl fun k m' => by rw [d2 j (mem_range.1 m) k (mem_range.1 m')]; simp
theorem holds [Dims] (ok : q.ok) (hW : Based (q.data i) W) (h : (q.rules i).Hold W) {l g} (hl : List.Forall₂ (· ≤ ·) l (tops q.under)) (hg : g ≤ q.half.axis.top) (y : ∀ j < 128, ∀ a < q.code.features, ∀ c < q.code.columns,
    let x := W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [g, j] ++ [a, c]); x = gauged q.code.gauge (fun k => W.weights i q.key (l ++ [g, j] ++ k)) a c ∧ |x| ≤ 960 * 128) :
    Apart q.code (q.most g) fun j k => W.weights i q.key (l ++ [g, j] ++ k) := by
  obtain ⟨u, n, c⟩ := of_decide_eq_true ok; have z := q.code.axes; have wide := Dims.sizes.1
  have env (j) (_ : j < 128) (k) (_ : k < 128) : ∃ e, Ok e ∧ q.under.map e = l ∧ [q.half.axis, member, fellow].map e = [g, j, k] :=
    (exists_env (vs := q.under ++ [q.half.axis, member, fellow]) (l := l ++ [g, j, k]) (.of_map (·.name) (by rcases u with u | u <;> simp [u])) (by rw [tops, List.map_append]; exact List.rel_append hl (.cons hg (by simp; omega)))).imp
      fun e v => ⟨v.1, List.append_inj' (List.map_append ▸ v.2) rfl⟩
  have G (j) (hj : j < 128) (k) (hk : k < 128) : let x := gramOf q.code (fun j k => W.weights i q.key (l ++ [g, j] ++ k)) j k; W ⟨.cell, i, q.key ++ "/ints_gram"⟩ (l ++ [g, j, k]) = x ∧ |if j = k then 0 else x| ≤ 2 ^ 49 := by
    obtain ⟨e, he, rfl, ⟨⟩⟩ := env j hj k hk
    have r := (vals ok hW he).1 ▸ (h.of_all (.head _) e he).zero _ (.head _)
    have b := (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (y _ hj a m c m').2 (y _ hk a m c m').2).trans (by omega)).trans (show _ ≤ 2 ^ 49 by omega)
    rw [sum_congr rfl fun a m => sum_congr rfl fun c m' => congrArg₂ _ (y _ hj a (mem_range.1 m) c (mem_range.1 m')).1 (y _ hk a (mem_range.1 m) c (mem_range.1 m')).1] at r b
    exact ⟨eq_of_small r (hW.small ..) (b.trans (by norm_num)), by split_ifs; exacts [by simp, b]⟩
  obtain ⟨e, he, rfl, v⟩ := env 0 (by omega) 0 (by omega); obtain rfl := (List.cons.inj v).1
  have b := abs_le.1 (abs_sum_le fun j m => abs_sum_le fun k m' => abs_mul_le (G j m k m').2 (G j m k m').2)
  have := pow_le_pow_right₀ (a := (128 : ℤ)) (by omega) n; have := c _ hg; have := sq_nonneg (q.most (e q.half.axis))
  have := room_nonneg (h.of_all (.tail _ (.head _))) (by rcases u with u | u <;> simp [u]) n he
  rw [(vals ok hW he).2, sum_congr rfl fun j m => sum_congr rfl fun k m' => congrArg (ite _ _ · ^ 2) (G j (mem_range.1 m) k (mem_range.1 m')).1] at this
  simp only [Apart, sq, abs_le] at *
  omega
end Spread
/-- The columns' lengths and the groups' spreads. -/
def Narrow (S : Settings) (L : Block) (w : Layer) : Prop := (∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ k < 64, Within (longest L.column L.bits) (w "o" [·, g, h, p, k])) ∧ ∀ q ∈ L.halves, ∀ l, List.Forall₂ (· ≤ ·) l (tops q.2.2) → ∀ g < q.1.groups.size,
  (∀ j < 128, Within (longest q.1.column q.1.bits) fun c => w (q.2.1 ++ "down") (l ++ [c, g, j])) ∧ (q.1.spreads → ∀ x ∈ [("gate", 0), ("up", 1)],
    Apart L.code ((q.1.group g).spread.getD x.2 0 * L.code.cap L.inner (q.1.limit (S.bound q.1) x.1) / 16) fun j k => w (q.2.1 ++ x.1) (l ++ g :: j :: k))
end KL.Ten
