-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelAlone.lean: a request's spans in a shared slot keep the rules of a slot that has these spans alone. -/
import KL.ModelPackKit
namespace KL.Ends.Model
open Finset Function Spec
def rowTables : List String := ["token0", "token1", "token2", "token3", "next0", "next1", "next2", "next3", "safeguard/marks", "safeguard/judged", "safeguard/states", "safeguard/anew",
  "safeguard/after", "safeguard/sums", "safeguard/hits", "safeguard/clear", "safeguard/answer", "safeguard/named", "safeguard/verdict", "safeguard/limits", "safeguard/acted", "safeguard/earlier", "safeguard/logit"]
/-- The tensors that the body hands over aren't called as those of the ends. -/
def apart (S : Model) : Prop := ∀ n ∈ S.body.outName :: (List.range S.body.probes).map S.body.probedName,
  n.kind = .cell ∧ n.key ∉ ["score", "noise", "margins", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] ∧ n.key ∉ ["noise#stored", "race/counts"] ∧ n.key ≠ "safeguard/words" ∧ n.key ≠ "ends/capped" ∧ n.key ∉ rowTables ∧ n.key ∉ ["embedded", "own_line", "safeguard/steps", "caps", "head/chosen/table", "head/clear/table",
    "caps/slope", "caps/lever", "head/chosen/slope", "head/chosen/lever", "head/clear/slope", "head/clear/lever"]
instance (S : Model) : Decidable S.apart := by unfold apart; infer_instance
section
variable (S : Model) (W V : World) (c s f k j : ℕ)
def spot (t : ℕ) : Env := update (update (update (update (fun _ => 0) S.card c) S.slot s) S.toBatch.span (t / 32)) pos (t % 32)
def shifted (d : ℕ) (l : List ℕ) : List ℕ := l.take d ++ c :: s :: (32 * f + l.getD (d + 2) 0) :: l.drop (d + 3)
/-- The world as seen from span f of slot s on card c, whose turn is j. -/
def moved : World := fun n l =>
  if n.kind = .cell then
    if n.key ∈ ["score", "noise", "margins", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] then W (cell n.key j) (shifted c (s - S.first j) f 1 l) else if n.key ∈ ["noise#stored", "race/counts"] then W (cell n.key j) (shifted c (s - S.first j) f 0 l)
    else if n.key = "safeguard/words" then W n l else if n.key = "ends/capped" then ((S.adds n.layer).val W (S.spot c s (32 * f + l.getD 2 0))).bmod prime.toNat
    else W n (shifted c s f (if n.key ∈ rowTables then 1 else 0) l)
  else if n.kind = .own then if n.key = "number" then (if l.headD 0 = c then 1 else 0) else if n.key = "reveal" then 0 else W n (l.modifyHead (32 * f + ·)) else W n l
def lift (e : Env) : Env := fun v => if v.name ∈ [0, 1, 43, 40, 41, 42] then
  if v = S.card then c else if v = S.slot then s else if v = S.its j then s - S.first j else if v.name ∈ [40, 41, 42] ∧ v.top = S.rows - 1 then 32 * f + e ⟨32 * k - 1, v.name⟩ else 0 else e v
/-- The tensor a of the lone slot is the tensor b of the shared one. -/
def Same (a b : Ex) : Prop := ∀ e, Ok e → a.val V e = b.val W (S.lift c s f k j e)
/-- V is that world on the rows of k spans, but for own numbers. -/
structure Sees : Prop where
  small : ∀ n l, 2 * |V n l| < prime
  fixed : ∀ i key l, V ⟨.weight, i, key⟩ l = W ⟨.weight, i, key⟩ l ∧ V ⟨.guard, i, key⟩ l = W ⟨.guard, i, key⟩ l ∧ V ⟨.data, i, key⟩ l = W ⟨.data, i, key⟩ l
  tables : ∀ key ∈ rowTables, ∀ i x y t l, t < 32 * k → planes V (cell key i) (x :: y :: t :: l) = planes W (cell key i) (c :: s :: (32 * f + t) :: l)
  scores : ∀ key ∈ ["score", "noise", "margins", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"], ∀ i x y t l, t < 32 * k → planes V (cell key i) (x :: y :: t :: l) = planes W (cell key j) (c :: (s - S.first j) :: (32 * f + t) :: l)
  words : ∀ l, planes V (cell "safeguard/words") l = planes W (cell "safeguard/words") l
  noise : ∀ i x y t l, t < 32 * k → V (cell "noise#stored" i) (x :: y :: t :: l) = W (cell "noise#stored" j) (c :: (s - S.first j) :: (32 * f + t) :: l)
  stores : ∀ key ∈ ["embedded", "own_line", "safeguard/steps"], ∀ x y t l, t < 32 * k → V (cell key) (x :: y :: t :: l) = W (cell key) (c :: s :: (32 * f + t) :: l)
  handed : ∀ n ∈ S.body.outName :: (List.range S.body.probes).map S.body.probedName, ∀ x y t d, V n [x, y, t, d] = W n [c, s, 32 * f + t, d]
  capped : ∀ i x y t, V (cell "ends/capped" i) [x, y, t] = ((S.adds i).val W (S.spot c s (32 * f + t))).bmod prime.toNat
  counts : ∀ i x y t l, t < 32 * k → V (cell "race/counts" i) (x :: y :: t :: l) = W (cell "race/counts" j) (c :: (s - S.first j) :: (32 * f + t) :: l)
/-- The client is the run's. -/
def Asked : Prop := (∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = S.spans * (S.cards * s + c) + f then 1 else 0) ∧ ∀ key, V ⟨.own, 0, key⟩ = S.moved W c s f j ⟨.own, 0, key⟩
/-- The axes that a rule on slots or on a turn's slots (z) reads. -/
def Live (z v : Var) : Prop := v.name ∉ [0, 1, 43, 40, 41, 42] ∨ v = S.card ∨ v = z ∨ v = S.row
end
def Only : Ex → (Var → Prop) → Prop
  | .num _, _ => True | .leaf _ ixs, P => ∀ vs, .on vs ∈ ixs → ∀ v ∈ vs, P v | .tie a b, P => ∀ v ∈ a.vars ++ b.vars, P v
  | .add a b, P | .mul a b, P => Only a P ∧ Only b P | .sum v a, P => Only a fun u => u = v ∨ P u
theorem radix_vars : ∀ vs, (radix vs).vars = vs | [] => rfl | v :: vs => congrArg (v :: ·) (radix_vars vs)
theorem Only.val {W} : ∀ {a P e e'}, Only a P → (∀ v, P v → e v = e' v) → a.val W e = a.val W e'
  | .num _, _, _, _, _, _ => rfl
  | .leaf n _, _, _, _, h, k => congrArg (W n) (List.map_congr_left fun | .num _, _ => rfl | .on vs, m => Aff.congr _ fun v p => k v (h vs m v (radix_vars vs ▸ p)))
  | .tie a b, _, _, _, h, k => by simp only [Ex.val, a.congr fun v m => k v (h v (List.mem_append_left _ m)), b.congr fun v m => k v (h v (List.mem_append_right _ m))]
  | .add .., _, _, _, h, k => congrArg₂ (· + ·) (h.1.val k) (h.2.val k)
  | .mul .., _, _, _, h, k => congrArg₂ (· * ·) (h.1.val k) (h.2.val k)
  | .sum v a, _, _, _, h, k => sum_congr rfl fun _ _ => Only.val (a := a) h fun u p => by by_cases g : u = v; exacts [by simp [g], by simp [g, k u (p.resolve_left g)]]
@[simp] theorem only_ring {a b : Ex} {P} : (Only (a + b) P ↔ Only a P ∧ Only b P) ∧ (Only (a * b) P ↔ Only a P ∧ Only b P) ∧ (Only (a - b) P ↔ Only a P ∧ Only b P) := ⟨.rfl, .rfl, and_congr_right' (and_iff_right trivial)⟩
@[simp] theorem only_ite {a b P c} [Decidable c] : Only (if c then a else b) P ↔ if c then Only a P else Only b P := by split <;> rfl
@[simp] theorem only_total {l P} : Only (.total l) P ↔ ∀ a ∈ l, Only a P := by induction l <;> simp_all [Ex.total, Only]
@[simp] theorem only_form {t : Cell} {P f l} (h : Only (t.plane 0) P) : Only (t.form f l) P := by
  induction l generalizing f with | nil => trivial | cons _ _ ih => exact ⟨⟨trivial, by simpa [Only, Cell.plane] using h⟩, ih⟩
@[simp] theorem only_number {t : Cell} {P f n} (h : Only (t.plane 0) P) : Only (t.number f n) P := only_form h
@[simp] theorem only_ones {t : Cell} {P f n} (h : Only (t.plane 0) P) : Only (ones t f n) P := only_form h
@[simp] theorem only_climb {t : Cell} {P m s l} (h : Only (t.plane 0) P) : Only (climb t m s l) P := by induction l generalizing m s <;> simp [climb, Only, *]
@[simp] theorem only_caps {S : Model} {P l i} (h : Only (.leaf embedded l) P) : Only (S.caps l i) P := by cases i; exacts [trivial, only_number (by simpa [Only, Cell.plane] using h)]
@[simp] theorem only_gathered {P l i} (h : Only (.leaf embedded l) P) : Only (gathered l i) P := by cases i; exacts [trivial, only_number (by simpa [Only, Cell.plane] using h)]
@[simp] theorem only_levels {S : Model} {P i} (h : Only (S.stored embedded [.on [S.which]]) P) : Only (S.levels i) P := by cases i; exacts [trivial, only_number (by simpa [Only, Cell.plane] using h)]
@[simp] theorem only_among {S : Model} {P Q l} (h : P S.which) : Only (S.among Q l) P := by unfold among; split; exacts [trivial, by simp +contextual [Only, Aff.vars, var, num, h, ← eq_comm (b := is _ _)]]
/-- Spans f to f + k are those that name f. -/
structure Run (S : Model) (L : Starts) (W V : World) (c s f k j : ℕ) : Prop extends Shared S L W, Sees S W V c s f k j where
  card : c < S.cards
  turn : j < S.turns ∧ S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots
  room : (0 < k ∧ k ≤ S.toBatch.longest) ∧ f + k ≤ S.spans
  run : ∀ v < S.spans, S.toBatch.first L c s v = f ↔ f ≤ v ∧ v < f + k
variable {S : Model} {L : Starts} {W V : World} {e : Env} {c s f k j : ℕ} {a a' b b' : Ex}
local notation "T" => alone S k
local notation "up" => lift S c s f k j
local notation:50 a " ≃ " b:51 => Same S W V c s f k j a b
theorem sees (ap : S.apart) (small : ∀ n l, 2 * |W n l| < prime) : Sees S W (moved S W c s f j) c s f k j := by
  refine ⟨fun n l => ?_, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun key h _ _ _ _ _ _ => funext fun _ => ?_, fun _ h _ _ _ _ _ _ => funext fun _ => by simp only [planes, moved, h, if_true]; rfl, fun _ => funext fun _ => by simp [planes, moved],
    by simp [moved, shifted], by simp [moved, shifted, rowTables], fun n h _ _ _ _ => by simp only [moved, ap n h, if_true, if_false]; rfl, by simp [moved], by simp [moved, shifted]⟩
  · have (x : ℤ) : 2 * |x.bmod prime.toNat| < prime := by
      have a := Int.le_bmod (x := x) (m := prime.toNat) (by decide); have b := Int.bmod_le (x := x) (m := prime.toNat) (by decide)
      rw [show (prime.toNat : ℤ) = prime from rfl, prime_val] at a b; rw [prime_val, Int.abs_eq_natAbs]; omega
    unfold moved; split_ifs <;> first | with_reducible exact small .. | with_reducible exact this _ | decide
  · have : key ∉ ["score", "noise", "margins", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] ∧ key ∉ ["noise#stored", "race/counts"] ∧ key ≠ "safeguard/words" ∧ key ≠ "ends/capped" := by revert key; decide
    simp only [planes, moved, this, h, if_true, if_false]; rfl
theorem lift_other {v : Var} {i} (h : v.name ∉ [40, 41, 42]) (u) : up (update e v i) u = if u.name ∈ [0, 1, 43, 40, 41, 42] then up e u else update e v i u := by
  unfold lift; split_ifs with _ _ _ _ g <;> first | rfl | rw [update_of_ne fun x => h (by rw [← x]; exact g.1)]
theorem lift_update {v : Var} {i} : (v.name ∉ [0, 1, 43, 40, 41, 42] → up (update e v i) = update (up e) v i) ∧ (v.name ∈ [0, 1, 43] → up (update e v i) = up e) := by
  refine ⟨fun h => funext fun u => ?_, fun h => funext fun u => ?_⟩ <;> rw [lift_other (by simp at h ⊢; omega)] <;> split_ifs with g
  exacts [(update_of_ne (fun x => h (by rw [← x]; exact g)) ..).symm, by simp only [update_apply, lift, g, if_false], rfl, by rw [lift, if_neg g, update_of_ne fun x => g (by subst x; simp at h ⊢; omega)]]
theorem lift_row (n i) (h : n ∈ [40, 41, 42] := by simp) : up (update e ((T).row n) i) = update (up e) (S.row n) (32 * f + i) := funext fun ⟨x, y⟩ => by
  by_cases g : y = n
  · subst g; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> simp [lift, update_apply] <;> split_ifs <;> rfl
  · simp [lift, g]
theorem Same.add (h : a ≃ b) (h' : a' ≃ b') : a + a' ≃ b + b' := fun e o => congrArg₂ (· + ·) (h e o) (h' e o)
theorem Same.mul (h : a ≃ b) (h' : a' ≃ b') : a * a' ≃ b * b' := fun e o => congrArg₂ (· * ·) (h e o) (h' e o)
theorem Same.sub (h : a ≃ b) (h' : a' ≃ b') : a - a' ≃ b - b' := h.add (Same.mul (fun _ _ => rfl) h')
theorem Same.sum {v : Var} (h : a ≃ b) (hv : v.name ∉ [0, 1, 43, 40, 41, 42] := by simp) : .sum v a ≃ .sum v b := fun e o => sum_congr rfl fun i m =>
  lift_update.1 hv ▸ h _ (o.update (Nat.le_of_lt_succ (mem_range.1 m)))
namespace Run
variable (A : Run S L W V c s f k j)
include A
theorem lift_ok (he : Ok e) : Ok (up e) := fun v => by
  have := A.sizes; have := A.card; have := A.turn; have := A.room; have := he v; have := he ⟨32 * k - 1, v.name⟩
  unfold lift; split_ifs with _ h h h h <;> first | (subst h; simp only; omega) | (simp only at *; omega)
theorem inside (he : Ok e) (n) : S.toBatch.first L c s ((32 * f + e ((T).row n)) / 32) = f := (A.run _ (by have := he ((T).row n); have := A.room; simp only at *; omega)).2 (by have := he ((T).row n); have := A.room; simp only at *; omega)
theorem fine : (T).ok := let ⟨⟨a, b, _, _, _, o, _⟩, _, g⟩ := A.ok; ⟨⟨a, b, one_pos, A.room.1.1, (Nat.le_add_left _ f).trans (A.room.2.trans (A.sizes.2.2.2.1.trans (by omega))), o, fun h => absurd (A.whole ▸ h :) Bool.false_ne_true⟩, rfl, g⟩
theorem near (he : Ok e) (n) : e ⟨32 * k - 1, n⟩ < 32 * k := by have := he ⟨32 * k - 1, n⟩; have := A.room; simp only at *; omega
theorem lies {z} (he : Ok e) (h : e S.card = c ∧ up e z = e z ∧ S.toBatch.first L c s (e S.row / 32) = f) (hz : z.name = 1 ∨ z.name = 43 := by simp) : ∃ e', Ok e' ∧ e' (T).card = c ∧ ∀ v, S.Live z v → up e' v = e v := by
  have := he S.row; have := A.sizes; have := (A.run _ (by simp only at *; omega)).1 h.2.2
  refine ⟨_, he.update (v := (T).row) (i := e S.row - 32 * f) (by simp only; omega), by simpa using h.1, fun v m => ?_⟩
  rw [lift_row 40 _]; rcases m with m | rfl | rfl | rfl
  exacts [(update_of_ne (by rintro rfl; simp at m) ..).trans (if_neg m), by simp [lift, h], (update_of_ne (by rintro rfl; simp at hz) ..).trans h.2.1, by simp; omega]
theorem based : Based (T).data V := by
  refine ⟨A.small, fun q m l hl => ?_⟩
  have := A.sizes; have := A.room
  have hd : S.held = S.rows := by simp [held, A.whole]
  simp only [Model.data, crossing, held, A.whole, Bool.false_eq_true, if_false, List.mem_append, List.mem_flatMap, List.mem_cons (b := (_, _)), List.not_mem_nil, or_false] at m
  rcases m with m | ⟨lag, g, rfl | rfl⟩ | m | ⟨n, z, m⟩; rotate_right 2
  · refine .trans ?_ (A.data.2 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))) l hl)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (A.fixed ..).2.2
  · have m' (q) (h : q ∈ S.crossing) := A.data.data q (List.mem_append_right _ (List.mem_append_right _ h))
    simp only [crossing, A.whole, Bool.false_eq_true, if_false, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons] at m'; replace m' := m'.2 n z
    rcases m with rfl | rfl <;> obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := hl
    exacts [(A.fixed ..).2.2.trans (m'.1 _ (.cons (x.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_right n (by omega)) 1)) (.cons (by omega) .nil))), (A.fixed ..).2.2.trans (m'.2.1 _ (.cons (by omega) (.cons y .nil)))]
  · refine .trans ?_ (A.data.2 q (List.mem_append_left _ (by simp only [List.mem_append, List.mem_cons (b := (_, _)), List.not_mem_nil, or_false]; exact m)) l hl)
    rcases m with m | rfl | rfl | rfl | rfl; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    all_goals exact (A.fixed ..).2.2
  · obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := hl
    exact (A.fixed ..).2.2.trans <| A.data.2 (_, [S.held - 1, S.held - 1], _) (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨lag, g, .head _⟩))) _ (.cons (by omega) (.cons (by omega) .nil))
  · obtain _ | ⟨x, _ | _⟩ := hl
    exact (A.fixed ..).2.2.trans <| A.data.2 (_, [S.held - 1], _) (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨lag, g, .tail _ (.head _)⟩))) _ (.cons (by omega) .nil)
theorem back {lag p} {a b : ℕ → Ex} (h : a 41 ≃ b 41) (hl : lag = 1 ∨ lag = 2 := by simp) (hp : p = 40 ∨ p = 42 := by simp) : (T).back lag a p ≃ S.back lag b p := fun e o => by
  have := o ((T).row p); have := A.room
  have r : up e (S.row p) = 32 * f + e ((T).row p) := by rcases hp with rfl | rfl <;> simp [lift]
  rw [back_val A.based A.fine hl (by omega) (by simp only at *; omega), A.toShared.back (A.lift_ok o) hl hp, r, h _ (o.update (v := (T).row 41) ((Nat.sub_le ..).trans (o ((T).row p)))), lift_row 41 _]
  simp only [lift, Batch.start, A.inside o, List.mem_cons, true_or, or_true, if_true, Var.mk.injEq, one_ne_zero, and_false, if_false, Nat.add_sub_cancel_left]
  split_ifs with g; exacts [by rw [Nat.add_sub_assoc g], rfl]
theorem windowed {n} {a b : ℕ → Ex} (x : S.Wide n) (h : ∀ p ∈ [40, 41, 42], a p ≃ b p) : (T).windowed n a ≃ S.windowed n b := fun e o => by
  have r : up e S.row = 32 * f + e (T).row := by simp [lift]
  rw [(placed_flat rfl).windowed A.based x o, A.placed.windowed A.data x (A.lift_ok o), r, show 32 * f + _ - _ = e (T).row by simp [lift, Batch.start, A.inside o]]; split; exact h _ (by simp) e o
  exact sum_congr rfl fun i m => by
    rw [mem_range] at m; rw [h _ (by simp) _ ((o.update (v := lagOf n) (by simp at m ⊢; omega)).update (v := (T).row 41) ((Nat.sub_le ..).trans (o (T).row))), lift_row 41 _, lift_update.1 (by simp), Nat.add_sub_assoc (by omega)]
theorem byKind {α} [DecidableEq α] {kind : ℕ → α} {u v : α → Ex} {l} (h : ∀ i < S.many, u (kind i) ≃ v (kind i)) : (T).byKind kind u l ≃ S.byKind kind v l := fun e o =>
  (byKind_val o).trans ((h _ (which_lt o) e o).trans (byKind_val (A.lift_ok o)).symm)
omit A in
theorem total {n} {u v : ℕ → Ex} (h : ∀ i, u i ≃ v i) : .total ((List.range n).map u) ≃ .total ((List.range n).map v) := fun e o => by simp only [Ex.val_total, List.map_map, comp_def, h _ e o]
omit A in
theorem led {n} {u v : (ℕ → Ex) → Ex} {a b : ℕ → Ex} (ad : ∀ {a b : ℕ → Ex}, (∀ p ∈ [40, 41, 42], a p ≃ b p) → u a ≃ v b) (h : ∀ p ∈ [40, 41, 42], a p ≃ b p) (y : a' ≃ b') : led n u a a' ≃ led n v b b' := by
  unfold Model.led; split; exacts [(ad h).sub y, ad fun p m => by split; exacts [(h p m).sub y, y.sub (h p m)]]
theorem whole {a b : ℕ → Ex} (h : a 42 ≃ b 42) : (T).overRows a ≃ S.overRows b := fun e o => by
  have := A.room; have r := A.sizes
  rw [overRows_flat A.fine, overRows, if_pos A.packed, Ex.val_sum, Ex.val_sum, show ((T).row 42).top + 1 = 32 * k by simp only; omega, show (S.row 42).top + 1 = 32 * S.spans by simp only; omega,
    sum_congr rfl fun t m => (h _ (o.update (by have := mem_range.1 m; simp only; omega))).trans (by rw [lift_row 42 _]), ← sum_run A.room.2 A.run fun t => (b 42).val W (update (up e) (S.row 42) t)]
  exact sum_congr rfl fun t m => by simp [A.together ((A.lift_ok o).update (v := S.row 42) (i := t) (by have := mem_range.1 m; simp only; omega)), lift, A.inside o]
theorem picked {i} (hi : i < (T).turns) (h : a ≃ b) : (T).picked i a ≃ S.picked j b := fun e o => by
  have := A.turn; have := o ((T).its i); have p := A.ok.2.2.2.1.2.2
  have z : (T).first i + e ((T).its i) = 0 := Nat.lt_one_iff.1 (turn_lt (S := T) one_pos p hi o).2
  rw [picked_any (by rw [z]; exact one_pos), z, h _ (o.update (Nat.zero_le _)), lift_update.2 (by simp), picked_val ⟨A.lift_ok o, rfl, rfl, rfl⟩ (by simp [lift]; omega) (by simp [lift]; omega)]
/-- The client's rules, both ways. -/
theorem told (N : Asked S W V c s f j) {i key} (hi : i < (T).turns) (h : a ≃ b) (o : Only b (S.Live (S.its j))) (hk : key ≠ "number" ∧ key ≠ "reveal" := by simp) :
    (∀ x : List Var, (x = [] ∨ x = [S.entrant]) ∨ x = [S.word] → let P := ∀ e, Ok e → prime ∣ (S.told j key (.on [S.row] :: x.map (.on [·])) b).val W e; let Q := ∀ e, Ok e → prime ∣ ((T).told i key (.on [(T).row] :: x.map (.on [·])) a).val V e
      (P → Q) ∧ ((∀ t l, t < 32 * f ∨ 32 * (f + k) ≤ t → prime ∣ W ⟨.own, 0, key⟩ (t :: l)) → Q → P)) ∧
    ((∀ e, Ok e → prime ∣ (S.told j key [] b (.sum S.row)).val W e) ↔ ∀ e, Ok e → prime ∣ ((T).told i key [] a (.sum (T).row)).val V e) := by
  have := A.room; have := A.turn; have := A.sizes
  have w {e ixs} (o : Ok e) := A.toShared.told (key := key) (ixs := ixs) (a := b) (A.lift_ok o) A.card (by omega) A.turn.1 N.1 (by simp [lift]) (by simp [lift]; omega)
  have one {e x} (hx : (x = [] ∨ x = [S.entrant]) ∨ x = [S.word]) (o : Ok e) : (id a - own key (.on [(T).row] :: x.map (.on [·]))).val V e = b.val W (up e) - W ⟨.own, 0, key⟩ (vals (up e) (.on [S.row] :: x.map (.on [·]))) := by
    rcases hx with (rfl | rfl) | rfl <;> simp [h e o, lift, N.2, moved, hk]
  have all {e} (o : Ok e) : (.sum (T).row a - own key []).val V e = ∑ t ∈ range (32 * k), b.val W (update (up e) S.row (32 * f + t)) - W ⟨.own, 0, key⟩ [] := by
    rw [Ex.val_sub, Ex.val_sum, show (T).row.top + 1 = 32 * k by simp only; omega, sum_congr rfl fun t m => (h _ (o.update (by have := mem_range.1 m; simp only; omega))).trans (by rw [lift_row 40 _])]
    simp [N.2, moved, hk]
  have v {e ixs wrap} (o : Ok e) (g : e (T).card = c) : ((T).told i key ixs a wrap).val V e = (wrap a - own key ixs).val V e := have z := turn_lt one_pos A.fine.2.2.2.1.2.2 hi o
    (told_val (s := 0) (W := V) A.fine ⟨o, g, Nat.le_zero.1 (o _), rfl⟩ A.card (Nat.lt_one_iff.1 z.2) ⟨by omega, first_le hi⟩ (by simp [N.2, moved])).trans (by rw [Ex.val_sub]; rfl)
  have ok {e u v x y} (o : Ok e) (m : x ∈ range (Var.top u + 1)) (m' : y ∈ range (Var.top v + 1)) := (o.update (Nat.le_of_lt_succ (mem_range.1 m))).update (Nat.le_of_lt_succ (mem_range.1 m'))
  refine ⟨fun x hx => ⟨fun H e p => ?_, fun out H e p => ?_⟩, fun H e p => ?_, fun H e p => ?_⟩ <;> first | rw [told_flat A.fine] | rw [Model.told, if_pos A.packed]
  all_goals refine dvd_sum fun u m => dvd_sum fun u' m' => ?_; have p := ok p m m'; generalize update (update e _ u) _ u' = e at p
  · refine Dvd.dvd.mul_left ?_ _; have g := H _ (A.lift_ok p)
    rwa [(w p).1, if_pos (by simpa [lift] using A.inside p 40), ← one hx p] at g
  · refine Dvd.dvd.trans ?_ (dvd_of_eq (A.term (f := f) p A.card (by omega) A.turn.1 N.1).1.symm); split_ifs with g g' <;> simp only [zero_mul, dvd_zero, one_mul, zero_sub, dvd_neg]
    · obtain ⟨e', p', q, r⟩ := A.lies (z := S.its j) p ⟨g.1, by simp [lift]; omega, g'⟩
      have := H e' p'; rw [v p' q, one hx p', o.val r] at this
      rcases hx with (rfl | rfl) | rfl <;> simpa [r, Live] using this
    · have := p S.row; have := (A.run (e S.row / 32) (by simp only at *; omega)).not.1 g'
      exact out _ _ (by simp; omega)
  · refine Dvd.dvd.mul_left ?_ _; have g := H _ (A.lift_ok p)
    rwa [(w p).2, sum_run A.room.2 A.run fun t => b.val W (update (up e) S.row t), vals_nil, ← all p] at g
  · refine Dvd.dvd.trans ?_ (dvd_of_eq (A.term (f := f) p A.card (by omega) A.turn.1 N.1).2.symm); rw [sum_run A.room.2 A.run fun t => b.val W (update e S.row t)]; split_ifs with g <;> simp only [zero_mul, dvd_zero, one_mul]
    have := H e p; rw [v p g.1, all p] at this
    refine this.trans (dvd_of_eq (congrArg (· - _) (sum_congr rfl fun t _ => o.val fun v m => ?_)))
    by_cases z : v = S.row; · simp [z]
    rw [update_of_ne z, update_of_ne z]; rcases m with m | rfl | rfl | m
    exacts [if_neg m, by simp [lift, g], by simp [lift]; omega, absurd m z]
theorem spot (he : Ok e) : let t := 32 * f + (radix [(T).span, pos]).val e; Ok (S.spot c s t) ∧ vals (S.spot c s t) S.toBatch.token = [c, s, t] := by
  have := he (T).span; have := he pos; have := A.room; have := A.card; have := A.turn
  exact ⟨(((ok_zero.update (by simp only; omega)).update (by simp only; omega)).update (by simp [Batch.span, pos] at *; omega)).update (by simp only [pos]; omega),
    by simp [Model.spot, Batch.token, Batch.card, Batch.slot, Batch.span, pos, Ix.val_on]; omega⟩
end Run
end KL.Ends.Model
