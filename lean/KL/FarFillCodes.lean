-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFillCodes.lean: the stores q and k, their codes and the link's tensors can be filled. -/
import KL.FarWeights
import KL.Bf16FillNorm
import KL.FarNarrow
namespace KL.Far
open Finset Function Spec Nemotron Bf16
variable {P : Setting} {Z : Frame} {B : Seats} {i : ℕ}

/-- Tensors whose values depend on the first n indices and on the others. -/
theorem cells_fill {α} (key : α → String) (g : α → List ℕ → List ℕ → ℤ) (n : ℕ) : ∀ l : List α, (∀ x ∈ l, ∀ a b, 2 * |g x a b| < prime) →
    FillAt i (l.map fun x => (.cell, key x)) fun L => ∀ x ∈ l, ∀ a b, a.length = n → L ⟨.cell, i, key x⟩ (a ++ b) = g x a b
  | [], _ => fun _ => (Fills.none fun _ => nofun).fill
  | x :: l, h => (FillAt.and (k := [(.cell, key x)]) (Q := fun L => ∀ a b, a.length = n → L ⟨.cell, i, key x⟩ (a ++ b) = g x a b)
      (fun _ => ⟨fun _ c => g x (c.take n) (c.drop n), fun _ _ _ => h x (.head _) _ _, fun L a u v e => by rw [a ⟨.cell, i, key x⟩ ⟨rfl, .head _⟩]; simp [← e]⟩)
      (cells_fill key g n l fun y m => h y (.tail _ m))).imp fun _ a => List.forall_mem_cons.2 a
theorem small_of {x : ℤ} (h : |x| ≤ 2 ^ 12) : 2 * |x| < prime := by rw [prime_val]; omega
/-- The states that name a store's size and level. -/
structure States.Names (x : States) (P : Setting) (size : ℤ) (level : ℕ) : Prop where
  tops : x.h ≤ 16 ∧ x.l ≤ 15 ∧ x.p ≤ 12 ∧ x.r ≤ 65
  ends : (x.h = 0 → x.l = 0 ∧ x.p = 0) ∧ (x.p = 0 → x.h = 0 ∧ x.r = 0) ∧ (x.r = 65 → x.p % 4 ≤ 1)
  size : P.sign x.h * (128 + (16 * P.upper x.h + x.l : ℕ)) * (if x.p = 0 then 0 else 2 ^ (x.p - 1)) = 64 * size
  level : x.r = level + x.p / 4
theorem names_of (t : P.total = true) {s : ℤ} {n f q : ℕ} (hn : n ≤ 63) (hf : f < 4) (hq : q < 257) (is : s.natAbs = 2 * 2 ^ f * q) (zero : q = 0 → n = 0) (top : n = 63 → 2 * 2 ^ f * q ≤ 1020) : ∃ x : States, x.Names P s n := by
  by_cases z : q = 0
  · exact ⟨⟨0, 0, 0, 0⟩, by simp, by simp, by subst z; simp; omega, by have := zero z; simp; omega⟩
  obtain ⟨p, hp, a⟩ := (show ∀ f < 4, ∀ q < 257, q = 0 ∨ ∃ p < 12, 128 * 2 ^ f * q / 2 ^ p < 256 ∧ 128 ≤ 128 * 2 ^ f * q / 2 ^ p ∧ 128 * 2 ^ f * q / 2 ^ p * 2 ^ p = 64 * (2 * 2 ^ f * q) ∧ (1020 < 2 * 2 ^ f * q ∨ p ≤ 8) by decide +kernel) f hf q hq |>.resolve_left z
  generalize 128 * 2 ^ f * q / 2 ^ p = m at a
  obtain ⟨hm, lo, e, few⟩ := a
  rw [← is] at e top few
  have s0 : s ≠ 0 := by rintro rfl; simp at e; omega
  refine ⟨⟨1 + (m - 128) / 16 + if s < 0 then 8 else 0, m % 16, p + 1, n + (p + 1) / 4⟩, by dsimp only; split_ifs <;> omega, ⟨fun a => absurd a (by dsimp only; omega), fun a => absurd a p.succ_ne_zero, by clear * - top few hn hp; dsimp only; omega⟩, ?_, rfl⟩
  have := congrArg (Nat.cast : ℕ → ℤ) e
  simp only [Setting.sign, Setting.upper, t, if_true, Nat.add_sub_cancel, if_neg p.succ_ne_zero]
  rw [show (128 + (16 * ((1 + (m - 128) / 16 + (if s < 0 then 8 else 0) - 1) % 8) + m % 16 : ℕ) : ℤ) = m by split_ifs <;> omega, mul_assoc, show (m : ℤ) * 2 ^ p = 64 * s.natAbs by exact_mod_cast e, if_neg (by omega)]
  by_cases g : s < 0
  · rw [if_pos g, if_neg (by omega)]; omega
  · rw [if_neg g, if_pos (by omega)]; omega
theorem exists_states (t : P.total = true) {b} (c : Bits b 44 ∧ ∀ r ∈ Store.reading.rules, r.val b = 0) : ∃ (x : States) (level : ℕ), Store.level.val b = level ∧ x.Names P (Store.reading.size.val b) level := by
  obtain ⟨j, i, hj, hi, cut⟩ := Store.cut c.1 c.2
  have := hj.1; have := hi.1; have side := c.1 1 (by decide)
  obtain ⟨f, hf, q, hq, is, zero, top⟩ : ∃ f < 4, ∃ q < 257, (Store.reading.size.val b).natAbs = 2 * 2 ^ f * q ∧ (q = 0 → j = 0 ∧ i = 0) ∧ (j = 7 ∧ i = 7 → 2 * 2 ^ f * q ≤ 1020) := by
    rcases cut with ⟨-, -, -, -, v⟩ | ⟨-, f, hf, d⟩
    · exact ⟨1, by omega, 255, by omega, by omega, by omega, by omega⟩
    · generalize Store.reading.size.val b = s at *; generalize Store.reading.edge.val b - b 1 = c at *
      unfold Store.Cut at d
      refine ⟨f, by omega, s.natAbs / (2 * 2 ^ f), ?_⟩
      interval_cases f <;> omega
  obtain ⟨x, a⟩ := names_of t (n := 8 * j + i) (by omega) hf hq is (by omega) (by omega)
  exact ⟨x, _, by simp [Store.level, State.state hj, State.state hi], a⟩
def States.bits (x : States) (k : ℕ) : ℤ := truth (if k < 16 then k + 1 = x.h else if k < 31 then k = 15 + x.l else if k < 35 then 9 ≤ x.h ∧ x.l.testBit (k - 31) else if k < 47 then k = 34 + x.p else k < 112 ∧ k = 46 + x.r)
theorem States.allBits (x : States) : AllBits x.bits := fun _ _ _ => by unfold bits truth; exact (em' _).imp (if_neg ·) (if_pos ·)
theorem States.Names.coded (t : P.total = true) {x : States} {size level} (n : x.Names P size level) : (∀ r ∈ P.code.rules, r.val x.bits = 0) ∧ Coded P x.bits x.h x.l x.p x.r := by
  obtain ⟨⟨a1, a2, a3, a4⟩, e1, e2, e3⟩ := And.intro n.tops n.ends
  have sh : Lin.State x.bits 0 16 x.h := ⟨a1, fun k m => by simp [States.bits, truth, m]⟩
  have sl : Lin.State x.bits 16 15 x.l := ⟨a2, fun k m => by simp only [States.bits, truth, if_neg (show ¬ 16 + k < 16 by omega), if_pos (show 16 + k < 31 by omega)]; split_ifs <;> omega⟩
  have sp : Lin.State x.bits 35 12 x.p := ⟨a3, fun k m => by simp only [States.bits, truth, if_neg (show ¬ 35 + k < 16 by omega), if_neg (show ¬ 35 + k < 31 by omega), if_neg (show ¬ 35 + k < 35 by omega), if_pos (show 35 + k < 47 by omega)]; split_ifs <;> omega⟩
  have sr : Lin.State x.bits 47 65 x.r := ⟨a4, fun k m => by simp only [States.bits, truth, if_neg (show ¬ 47 + k < 16 by omega), if_neg (show ¬ 47 + k < 31 by omega), if_neg (show ¬ 47 + k < 35 by omega), if_neg (show ¬ 47 + k < 47 by omega)]; split_ifs <;> omega⟩
  have s : (Lin.weighed 8 8 1).val x.bits = if x.h < 9 then 0 else 1 := by
    have (k) (m : k < 8) : x.bits (8 + k) = if 8 + k + 1 = x.h then 1 else 0 := by simpa using sh.2 (8 + k) (by omega)
    rw [Lin.val_weighed, sum_congr rfl fun k m => by rw [this k (mem_range.1 m)]]; generalize x.h = h at *; interval_cases h <;> simp +decide
  have top : x.bits 111 = if x.r = 65 then 1 else 0 := by simpa [eq_comm] using sr.2 64 (by omega)
  have rules : ∀ r ∈ P.code.rules, r.val x.bits = 0 := by
    simp only [Setting.code, t, if_true, Total.code, List.forall_mem_append, List.forall_mem_cons, State.hot sh, State.hot sl, State.hot sp, State.hot sr, val_never, State.among sh, State.among sl, State.among sp, Lin.val_sub,
      State.among sr, Lin.val_ofNat, Lin.val_plane, top, decide_eq_true_eq, mul_eq_zero, true_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun r m => ?_, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    have : k < 4 := by simpa [spelled, show Nat.size 15 = 4 from rfl] using hk
    simp only [spelled, List.getElem_map, List.getElem_range, val_bitRule, Lin.val_sub, Lin.val_add, Lin.val_mul, Lin.val_plane, State.among sl, s, States.bits, truth, if_neg (show ¬ 31 + k < 16 by omega),
      if_neg (show ¬ 31 + k < 31 by omega), if_pos (show 31 + k < 35 by omega), Nat.add_sub_cancel_left]
    cases x.l.testBit k <;> split_ifs <;> simp_all <;> omega
  obtain ⟨h, l, p, r, c⟩ := Far.coded (x.allBits _) rules
  have same {f n j j'} (a : Lin.State x.bits f n j) (b : Lin.State x.bits f n j') : j = j' := by exact_mod_cast (State.state a).symm.trans (State.state b)
  have b1 := c.high; have b2 := c.low; have b3 := c.power; have b4 := c.rank
  simp only [Setting.code, t, if_true, Total.code] at b1 b2 b3 b4
  cases same sh b1; cases same sl b2; cases same sp b3; cases same sr b4
  exact ⟨rules, c⟩
/-- The same in the first program, with the slack under rank 0 and the shift e of exponents. -/
structure States.Firsts (x : States) (slack : ℕ) (P : Setting) (size : ℤ) (level : ℕ) (e : ℤ) : Prop where
  tops : x.h ≤ 15 ∧ x.l ≤ 15 ∧ x.p ≤ 6 ∧ x.r ≤ 27 ∧ slack < 256
  ends : (x.p = 0 → x.h < 8) ∧ (x.p = 1 → 8 ≤ x.h) ∧ (x.p < 2 → x.r = 0) ∧ (0 < x.r → slack = 0)
  size : P.sign x.h * (128 + (16 * P.upper x.h + x.l : ℕ)) * 2 ^ (max x.p 2 - 1) - [256, -256].getD x.p 0 = size
  level : 4 * level + ((x.p - 1 : ℕ) - x.r + slack) - 127 + e = 0
def Lifts (v : ℚ) (e : ℤ) : Prop := (-128 ≤ e ∧ e ≤ 127) ∧ |v * 2 ^ e| < 2 ^ 28
theorem firsts_of (t : P.total = false) {s e : ℤ} {n p m : ℕ} (hm : 128 ≤ m ∧ m < 256) (is : s.natAbs + 256 = 2 * m ∧ n = 0 ∨ s.natAbs = m * 2 ^ (p + 1) ∧ p < 5) (h : Lifts (s * 2 ^ (4 * n - 134 : ℤ)) e) :
    ∃ x : States, ∃ slack, x.Firsts slack P s n e := by
  have := h.1
  have sg : P.sign ((m - 128) / 16 + if s < 0 then 8 else 0) * (128 + (16 * P.upper ((m - 128) / 16 + if s < 0 then 8 else 0) + m % 16 : ℕ)) = if s < 0 then -(m : ℤ) else m := by
    simp only [Setting.sign, Setting.upper, t, Bool.false_eq_true, if_false]; split_ifs <;> omega
  obtain ⟨is, rfl⟩ | ⟨is, hp⟩ := is
  · refine ⟨⟨_, _, if s < 0 then 1 else 0, 0⟩, (127 - e).toNat, ?_, ?_, by rw [sg]; split_ifs <;> simp <;> omega, ?_⟩ <;> dsimp only <;> split_ifs <;> (try simp) <;> omega
  have top : 4 * n + p + 1 - 127 + e ≤ 27 := by_contra fun c => h.2.not_ge (by
    rw [mul_assoc, abs_mul, ← zpow_add₀ two_ne_zero, abs_of_pos (a := (2 : ℚ) ^ _) (zpow_pos two_pos _), ← Int.cast_abs, ← Int.natCast_natAbs, is]; push_cast
    rw [mul_assoc, ← zpow_natCast _ (p + 1), ← zpow_add₀ two_ne_zero, show (2 : ℚ) ^ 28 = 128 * 2 ^ (21 : ℤ) by norm_num]
    exact mul_le_mul (by exact_mod_cast hm.1) (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity) (by positivity))
  refine ⟨⟨_, _, p + 2, (4 * n + p + 1 - 127 + e).toNat⟩, (-(4 * n + p + 1 - 127 + e)).toNat, ?_, ?_, by
    have := congrArg (Nat.cast : ℕ → ℤ) is; push_cast at this
    rw [sg, max_eq_left (by simp), List.getD_eq_default _ _ (by simp), sub_zero, show p + 2 - 1 = p + 1 from rfl]
    split_ifs with c; exacts [by rw [neg_mul, ← this, abs_of_neg c, neg_neg], by rw [← this, abs_of_nonneg (not_lt.1 c)]], by dsimp only; omega⟩ <;> dsimp only <;> split_ifs <;> (try simp) <;> omega
def States.lifted (x : States) (slack k : ℕ) : ℤ := if 67 ≤ k then bit slack (k - 67) else
  truth (if k < 15 then k + 1 = x.h else if k < 30 then k = 14 + x.l else if k < 34 then 8 ≤ x.h ∧ x.l.testBit (k - 30) else if k < 40 then k = 33 + x.p else k = 39 + x.r)
/-- Bits that obey the code's rules and have these states. -/
def Codes (P : Setting) (b : ℕ → ℤ) (x : States) : Prop := AllBits b ∧ (∀ r ∈ P.code.rules, r.val b = 0) ∧ Coded P b x.h x.l x.p x.r
def Ties (P : Setting) (b : ℕ → ℤ) (size level e : ℤ) : Prop := let m := P.code.mantissa.val b * P.code.raised.val b
  if P.total then m = 64 * size ∧ Total.level.val b = level else m - First.lacking.val b = size ∧ 4 * level + First.exponent.val b - 127 + e = 0
theorem States.Firsts.coded (t : P.total = false) {x : States} {slack size level e} (n : x.Firsts slack P size level e) : Codes P (x.lifted slack) x ∧ Ties P (x.lifted slack) size level e := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, e1, e2, e3, e4⟩ := And.intro n.tops n.ends
  have all : AllBits (x.lifted slack) := fun _ k _ => by unfold lifted; split; exacts [bit_bits _ _ _ (Nat.lt_succ_self _), truth_bit _]
  have st {f w j} (a : j ≤ w) (b : ∀ k < w, x.lifted slack (f + k) = truth (k + 1 = j)) : Lin.State (x.lifted slack) f w j := ⟨a, b⟩
  have sh := st (f := 0) a1 fun k m => by simp only [lifted, truth]; split_ifs <;> omega
  have sl := st (f := 15) a2 fun k m => by simp only [lifted, truth]; split_ifs <;> omega
  have sp := st (f := 34) a3 fun k m => by simp only [lifted, truth]; split_ifs <;> omega
  have sr := st (f := 40) a4 fun k m => by simp only [lifted, truth]; split_ifs <;> omega
  have sk : spell (x.lifted slack) 67 8 = slack := (spell_congr (b' := bit slack) (first' := 0) fun k _ => by simp [lifted]).trans ((spell_bit ..).trans (by omega))
  have s : First.sign.val (x.lifted slack) = if x.h < 8 then 0 else 1 := by rw [First.sign, State.among sh]; simp only [decide_eq_true_eq]; split_ifs <;> omega
  have rules : ∀ r ∈ P.code.rules, r.val (x.lifted slack) = 0 := by
    simp only [Setting.code, t, Bool.false_eq_true, if_false, First.code, List.forall_mem_append, List.forall_mem_cons, State.hot sh, State.hot sl, State.hot sp, State.hot sr, val_never, State.among sp, Lin.val_sub,
      State.among sr, Lin.val_one, Lin.val_number, s, sk, decide_eq_true_eq, mul_eq_zero, true_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun r m => ?_, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    have : k < 4 := by simpa [spelled, show Nat.size 15 = 4 from rfl] using hk
    simp only [spelled, List.getElem_map, List.getElem_range, val_bitRule, Lin.val_sub, Lin.val_add, Lin.val_mul, Lin.val_plane, State.among sl, s, lifted, truth, if_neg (show ¬ 67 ≤ 30 + k by omega), if_neg (show ¬ 30 + k < 15 by omega),
      if_neg (show ¬ 30 + k < 30 by omega), if_pos (show 30 + k < 34 by omega), Nat.add_sub_cancel_left]
    cases x.l.testBit k <;> split_ifs <;> simp_all <;> omega
  obtain ⟨h, l, p, r, c⟩ := Far.coded (all _) rules
  have same {f n j j'} (a : Lin.State (x.lifted slack) f n j) (b : Lin.State (x.lifted slack) f n j') : j = j' := by exact_mod_cast (State.state a).symm.trans (State.state b)
  have b1 := c.high; have b2 := c.low; have b3 := c.power; have b4 := c.rank
  simp only [Setting.code, t, Bool.false_eq_true, if_false, First.code] at b1 b2 b3 b4
  cases same sh b1; cases same sl b2; cases same sp b3; cases same sr b4
  refine ⟨⟨all, rules, c⟩, (if_neg (by simp [t])).mpr ⟨?_, ?_⟩⟩
  · rw [c.mantissa, ← n.size, Setting.code, t]; exact congrArg₂ (_ * · - ·) (sp.pick _) (sp.pick _)
  · rw [First.exponent, Lin.val_add, Lin.val_sub, Lin.val_number, sp.pick, State.state sr, sk, n.level]
/-- Each store has a code. -/
theorem exists_code (P : Setting) {b} (c : Bits b 44 ∧ ∀ r ∈ Store.reading.rules, r.val b = 0) (e : ℤ) : let s := Store.reading.size.val b; let n := Store.level.val b
    ∃ β x, Codes P β x ∧ ((P.total = false → Lifts (s * 2 ^ (4 * n - 134)) e) → Ties P β s n e) := by
  intro s n; cases t : P.total; swap
  · obtain ⟨x, level, lv, nm⟩ := exists_states t c; have k := nm.coded t; have q := k.2.power; have r := k.2.rank
    refine ⟨_, x, ⟨x.allBits, k⟩, fun _ => (if_pos t).mpr ⟨?_, ?_⟩⟩ <;> simp only [Setting.code, t, if_true, Total.code] at q r
    · rw [k.2.mantissa, ← nm.size, Setting.code, t]; exact congrArg _ (q.weighed _)
    · rw [Total.level, Lin.val_sub, State.state r, q.pick, nm.level]; simp [n, lv]
  by_cases h : Lifts (s * 2 ^ (4 * n - 134)) e; swap
  · obtain ⟨x, _, k⟩ := firsts_of t (s := 0) (e := 0) (n := 0) (p := 0) (m := 128) (by omega) (.inl ⟨rfl, rfl⟩) ⟨by omega, by simp⟩
    exact ⟨_, x, (k.coded t).1, fun a => absurd (a rfl) h⟩
  obtain ⟨j, i, hj, hi, cut⟩ := Store.cut c.1 c.2
  have side := c.1 1 (by decide); have lv : n = (8 * j + i : ℕ) := by simp [n, Store.level, State.state hj, State.state hi]
  obtain ⟨p, m, hm, is⟩ : ∃ p m, (128 ≤ m ∧ m < 256) ∧ (s.natAbs + 256 = 2 * m ∧ 8 * j + i = 0 ∨ s.natAbs = m * 2 ^ (p + 1) ∧ p < 5) := by
    rcases cut with ⟨-, -, -, -, v⟩ | ⟨-, f, hf, d⟩
    · exact ⟨1, 255, by omega, .inr (by omega)⟩
    change Store.Cut _ s _ _ _ at d; generalize Store.reading.edge.val b - b 1 = c at *; clear_value s
    unfold Store.Cut at d
    by_cases a : s.natAbs < 256; · exact ⟨0, s.natAbs / 2 + 128, by omega, .inl (by interval_cases f <;> omega)⟩
    by_cases a' : s.natAbs = 512 * 2 ^ f; · exact ⟨f + 1, 128, by omega, .inr (by interval_cases f <;> omega)⟩
    exact ⟨f, s.natAbs / 2 ^ (f + 1), by interval_cases f <;> omega⟩
  obtain ⟨x, _, k⟩ := firsts_of t hm is (lv ▸ h)
  exact ⟨_, x, (k.coded t).1, fun _ => lv ▸ (k.coded t).2⟩
def codeTags (name : String) : Tags := [(.cell, name ++ "_codes"), (.cell, name ++ "_codes" ++ "/codes")] ++
  ["high_states", "low_states", "rank_states", "signed", "mantissa_states", "power_states", "below", "mantissa", "power", "scale", "top"].map fun role => (.cell, name ++ "_codes/" ++ role)
def sideTags (name : String) : Tags := (plateTags name ++ siteTags turnedEntry name "turned") ++ codeTags name
def hotParts (P : Setting) (floor : ℕ) : List (String × (States → (ℕ → ℤ) → List ℕ → ℤ)) := let at' (j : ℕ) (_ : ℕ → ℤ) (m : List ℕ) : ℤ := if m.headD 0 = j then 1 else 0
  [("high_states", (at' ·.h)), ("low_states", (at' ·.l)), ("rank_states", (at' ·.r)), ("signed", fun x _ m => if m.headD 0 = P.upper x.h then P.sign x.h else 0),
   ("mantissa_states", fun x _ m => if m.headD 0 = P.upper x.h ∧ m.getD 1 0 = x.l then P.sign x.h else 0), ("power_states", (at' ·.p)), ("below", fun x => at' (x.p % 4)),
   ("mantissa", fun _ b _ => P.code.mantissa.val b), ("power", fun _ b _ => P.code.raised.val b), ("scale", fun _ b _ => (First.scale floor).val b), ("top", fun _ b _ => First.top.val b)]
/-- Tables for any codes. -/
theorem code_by (name : String) {v : Var} (hv : v.name = 7 ∨ v.name = 13) {key} (hk : key = 0 ∨ key = 10) {floor} (hf : floor = 12 ∨ floor = 18) (E kind first width) {β : List ℕ → ℕ → ℤ} {Q : List ℕ → States} (c' : ∀ l, Codes P (β l) (Q l)) :
    let s := site i E name kind (tok B.toBatch [] ++ channel v) first width
    FillAt i (codeTags name) fun L => ∀ Y, Known P B Y L → (hots P i s key).Hold L ∧
      (∀ (a b : Ex) least (lift : Ex), (∀ e, Ok e → Ties P (β (vals e s.table.ixs)) (a.val L e) (b.val L e) (least + lift.val L e)) → (tiesBy P i s a b least lift).Hold L) ∧ (P.code.coded (codes i s)).own.Hold L ∧ Reads P L i s Q ∧
      ∀ e, ∀ x ∈ squares i s floor, x.val L e = 0 := by
  intro s
  have c l := (c' l).2
  have lo : Low s.table.ixs := low_channel (by omega)
  have few (l) {f} (m : f ∈ 0 :: P.code.mantissa :: P.code.raised :: First.scale floor :: First.top :: P.code.hashed) : |f.val (β l)| ≤ 2 ^ 126 := by
    have : (∀ q ∈ f.ks, q.1 < 200) ∧ f.size ≤ 2 ^ 40 := by revert f; unfold Setting.code; rcases hf with rfl | rfl <;> split <;> decide +kernel
    exact (Lin.abs_val _ ((c' l).1 _) this.1).trans (by omega)
  have small (l k) : |(P.code.hashed.getD k 0).val (β l)| ≤ 2 ^ 126 := few l (by rw [List.getD_eq_getElem?_getD]; cases g : P.code.hashed[k]?; exacts [.head _, by simp [List.mem_of_getElem? g]])
  refine FillAt.imp (k := codeTags name) (((FillAt.table (name ++ "_codes") (AllBits.small fun l => (c' l).1)).and (.table _ small)).and
    (cells_fill (i := i) (fun q : String × (States → (ℕ → ℤ) → List ℕ → ℤ) => name ++ "_codes/" ++ q.1) (fun q a u => q.2 (Q a) (β a) u) s.table.ixs.length (hotParts P floor) ?_)) ?_
  · simp only [hotParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have sg a := abs_sign P (Q a).h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 7 exact fun a _ => small_of (by have := sg a; split_ifs <;> simp <;> omega)
    all_goals exact fun a _ => (mul_le_mul_of_nonneg_left (few a (by simp)) zero_le_two).trans_lt (by rw [prime_val]; omega)
  rintro L ⟨⟨t3, t4⟩, parts⟩ Y K
  simp only [hotParts, List.forall_mem_cons] at parts
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, -⟩ := parts
  have len e : (vals e s.table.ixs).length = s.table.ixs.length := List.length_map _
  replace p1 e k : L ⟨.cell, i, name ++ "_codes/" ++ "high_states"⟩ (vals e s.table.ixs ++ [k]) = if k = (Q (vals e s.table.ixs)).h then 1 else 0 := p1 _ _ (len e)
  replace p2 e k : L ⟨.cell, i, name ++ "_codes/" ++ "low_states"⟩ (vals e s.table.ixs ++ [k]) = if k = (Q (vals e s.table.ixs)).l then 1 else 0 := p2 _ _ (len e)
  replace p3 e k : L ⟨.cell, i, name ++ "_codes/" ++ "rank_states"⟩ (vals e s.table.ixs ++ [k]) = if k = (Q (vals e s.table.ixs)).r then 1 else 0 := p3 _ _ (len e)
  replace p4 e k : L ⟨.cell, i, name ++ "_codes/" ++ "signed"⟩ (vals e s.table.ixs ++ [k]) = if k = P.upper (Q (vals e s.table.ixs)).h then P.sign (Q (vals e s.table.ixs)).h else 0 := p4 _ _ (len e)
  replace p5 e k k' : L ⟨.cell, i, name ++ "_codes/" ++ "mantissa_states"⟩ (vals e s.table.ixs ++ [k, k']) = if k = P.upper (Q (vals e s.table.ixs)).h ∧ k' = (Q (vals e s.table.ixs)).l then P.sign (Q (vals e s.table.ixs)).h else 0 := p5 _ _ (len e)
  replace p6 e k : L ⟨.cell, i, name ++ "_codes/" ++ "power_states"⟩ (vals e s.table.ixs ++ [k]) = if k = (Q (vals e s.table.ixs)).p then 1 else 0 := p6 _ _ (len e)
  replace p7 e k : L ⟨.cell, i, name ++ "_codes/" ++ "below"⟩ (vals e s.table.ixs ++ [k]) = if k = (Q (vals e s.table.ixs)).p % 4 then 1 else 0 := p7 _ _ (len e)
  replace p8 e m := p8 _ m (len e); replace p9 e m := p9 _ m (len e); replace p10 e m := p10 _ m (len e); replace p11 e m := p11 _ m (len e)
  have hc e : (codes i s).bits L e = β (vals e s.table.ixs) := t3 _ e
  have form (f : Lin) e : (f.ex (codes i s) 0).val L e = f.val (β (vals e s.table.ixs)) := by simp [hc]
  have laid e : (P.code.laid (codes i s)).At L e := ⟨List.forall_mem_map.2 fun r a => by rw [Never.val_ex]; simp only [zero_add, hc]; exact ((c _).1 r a).symm ▸ dvd_zero _, List.forall_mem_singleton.2 (hc e ▸ (c' _).1 _), nofun⟩
  have key' : s.table.table.key = name := rfl
  have zero {x : ℤ} (e : x = 0) : prime ∣ x := e ▸ dvd_zero _
  refine ⟨fun e he => ?_, fun a b least lift hb e he => ?_, fun e he => ?_, fun e he => ?_, fun e => by simp only [squares, List.forall_mem_cons, Ex.val_sub, val_part, key', form, p10, p11]; simp⟩
  · have x := (c (vals e s.table.ixs)).2; have th := x.high.1; have tp := x.power.1
    have n : P.code.highs ≤ P.code.width ∧ 0 < P.code.highs ∧ P.code.low + 15 ≤ P.code.width ∧ P.code.rank + P.code.ranks ≤ P.code.width ∧ 0 < P.code.ranks := by unfold Setting.code; split_ifs <;> decide
    have st {first w j} (a : Lin.State (β (vals e s.table.ixs)) first w j) (hw : first + w ≤ P.code.width) (w0 : 0 < w) := val_stateAt (W := L) (e := e) (t := codes i s) lo (hc e ▸ a) hw w0
    have rd (u) : (readAt (states P.code.highs) (shift u (high key)) (part i s "high_states" [states P.code.highs])).val L e = if u + e (high key) = (Q (vals e s.table.ixs)).h then 1 else 0 := by
      rw [val_readAt (f := fun k => if k = (Q (vals e s.table.ixs)).h then 1 else 0) (by simp [show 74 + key ≠ 88 by omega]) fun k _ => by simp [key', lo _ (states _), p1]]
      simp only [val_shift, states_top]; split_ifs <;> omega
    have hh := he (high key); have hd := he (down key)
    refine ⟨List.forall_mem_append.2 ⟨(laid e).zero, ?_⟩, List.forall_mem_append.2 ⟨(laid e).bits, nofun⟩, nofun⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, Ex.val_sub, Ex.val_mul, val_part, key', rd, p1, p2, p3, p4, p5, st x.high (by omega) n.2.1, st x.low (by omega) (by decide), st x.rank (by omega) n.2.2.2.2,
      List.map_cons, List.map_nil, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, sub_self, dvd_zero, true_and]
    refine ⟨⟨zero ?_, zero (by split_ifs <;> simp_all), nofun⟩, ?_⟩
    · cases t : P.total <;> simp only [Setting.code, First.code, Total.code, Setting.sign, Setting.upper, t, if_true, Bool.false_eq_true, if_false, high_top] at hh th ⊢ <;> split_ifs <;> omega
    split_ifs with t; swap; · nofun
    have n : P.code = Total.code := by rw [Setting.code, t]; rfl
    simp only [List.forall_mem_cons, Ex.val_sub, val_part, key', p6, p7, st (first := P.code.power) (w := 12) ((show P.code.powers = 12 by rw [n]; rfl) ▸ x.power) (by rw [n]; decide) (by decide), List.map_cons, List.map_nil, sub_self, dvd_zero, true_and]
    refine ⟨zero ?_, nofun⟩
    · rw [Ex.val_sum, sum_congr rfl (g := fun k => if k = (Q (vals e s.table.ixs)).p then truth (e (down key) = k % 4) else 0) fun k m' => by
        simp [datum, key', lo _ (states _), show 77 + key ≠ 88 by omega, p6, K.quarter t k (Nat.le_of_lt_succ (mem_range.1 m')) _ (Nat.lt_succ_of_le hd)]]
      rw [n] at tp; simp [truth, Nat.lt_succ_of_le (show _ ≤ 12 from tp)]
  · have y := hb e he
    refine ⟨⟨?_, nofun, nofun⟩, nofun, nofun, nofun⟩
    unfold Ties at y; unfold tiesBy plain; dsimp only at y ⊢; split_ifs at y ⊢ <;>
      simp only [List.cons_append, List.nil_append, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, val_part, key', form, p8, p9, sub_self, dvd_zero, true_and] <;> exact ⟨zero (by simp [y.1]), zero (by (try simp); omega), nofun⟩
  · refine ⟨List.forall_mem_append.2 ⟨(laid e).zero, fun x y => ?_⟩, List.forall_mem_append.2 ⟨(laid e).bits, nofun⟩, nofun⟩
    obtain ⟨k, q, rfl⟩ := List.mem_mapIdx.1 y
    rw [Ex.val_sub, form, Cell.val_plane, ← List.getD_eq_getElem _ 0 q]; exact zero (sub_eq_zero.2 (congrFun (t4 _ e) k).symm)
  · exact ⟨(congrArg (Coded P · _ _ _ _) (hc e)).mpr (c _).2, fun x _ y _ => p5 e _ _, fun x _ => p3 e _, fun _ x _ => p7 e _⟩
theorem side_fill (name : String) {v : Var} (hv : v.name = 7 ∨ v.name = 13) {key} (hk : key = 0 ∨ key = 10) {floor} (hf : floor = 12 ∨ floor = 18) (X : List ℕ → ℚ) (fit : ∀ l, turnedEntry.Fits (X l) ∧ Grid 680 (X l)) (E : List ℕ → ℤ) :
    let s := site i turnedEntry name "turned" (tok B.toBatch [] ++ channel v)
    ∃ Q : List ℕ → States, FillAt i (sideTags name) fun L => ∀ Y, Known P B Y L → (∀ e S, S.val L e = X (vals e s.table.ixs) → s.Done 0 turnedEntry.second.width S false L e) ∧ (hots P i s key).Hold L ∧
      (∀ least (lift : Ex), (P.total = false → ∀ e, Ok e → let l := vals e s.table.ixs; least + lift.val L e = E l ∧ Lifts (nearest (X l)) (E l)) → (ties P i s least lift).Hold L) ∧ (P.code.coded (codes i s)).own.Hold L ∧ Reads P L i s Q ∧
      ∀ e, ∀ x ∈ squares i s floor, x.val L e = 0 := by
  intro s
  have m : turnedEntry ∈ Bf16.entries := .head _
  choose b z bits h using fun l => exists_set m (X l) false (t := 0) (t' := 0) (fun _ _ _ => .inl rfl) fun _ _ _ => .inl rfl
  replace h l := (h l (fit l).1 (fit l).2).1
  choose β Q c tie using fun l => exists_code P (h l).1.laid.cell (E l)
  refine ⟨Q, ((((FillAt.table _ (AllBits.small (bits · |>.1))).and (.table _ (AllBits.small (bits · |>.2)))).and (s.fills m le_rfl 0 turnedEntry.second.width b z X)).and
    (code_by (B := B) (i := i) name hv hk hf turnedEntry "turned" 0 (0 + turnedEntry.width) c)).imp fun L ⟨⟨⟨t1, t2⟩, done⟩, c⟩ Y K => ?_⟩
  have hb e : s.bits L e = b (vals e s.table.ixs) := funext fun k => (congrFun (t1 ..) _).trans (by simp [s, site])
  refine ⟨fun e S hS => done e S _ (hb e) (funext fun k => (congrFun (t2 ..) _).trans (by simp [s, site, Site.second])) ⟨t1 _ e ▸ (bits _).1, t2 _ e ▸ (bits _).2⟩ hS (h _), (c Y K).1,
    fun least lift a => (c Y K).2.1 _ _ _ _ fun e he => ?_, (c Y K).2.2⟩
  have := tie (vals e s.table.ixs) fun t => by
    obtain ⟨_, -, lv, -, k⟩ := store_value rfl (h (vals e s.table.ixs)).1.laid
    rw [lv, ← k, Entry.Loose.store rfl (entries_ok _ m).1 (h _).1.toLoose]; exact (a t e he).2
  simp only [Site.val_form, hb]
  cases t : P.total; exacts [(a t e he).1 ▸ this, by simpa only [Ties, t, if_true] using this]
def linkTags : Tags := [("k", "looked"), ("q", "stepped"), ("q", "coarse"), ("q", "fine"), ("k", "ranks")].map fun x => (.cell, x.1 ++ "_codes/" ++ x.2)
theorem links_total (t : P.total = true) (Q R : List ℕ → States) : FillAt i linkTags fun L => ∀ Y, Known P B Y L → Reads P L i (queries Z B i) Q → Reads P L i (keys Z B i) R → Rules.Hold { zero := links P Z B i } L := by
  let at' (m : List ℕ) (k : ℕ) := m.getD k 0
  let parts : List ((String × String) × (List ℕ → List ℕ → ℤ)) := [
    (("k", "looked"), fun l m => (P.sign (R l).h * product (16 * at' m 2 + at' m 3) (16 * P.upper (R l).h + (R l).l) ((4 * at' m 0 + at' m 1 : ℕ) + P.order (R l).p (R l).r - 277)).bmod prime.toNat),
    (("q", "stepped"), fun l m => truth (at' m 0 + at' m 1 = (Q l).r)), (("q", "coarse"), fun l m => truth (at' m 0 + at' m 1 = (Q l).r ∧ at' m 2 = (Q l).p % 4)),
    (("q", "fine"), fun l m => truth (4 * at' m 0 + at' m 1 = 4 * (Q l).r + (Q l).p % 4 + 7)), (("k", "ranks"), fun l m => truth (at' m 0 = (R l).r ∧ at' m 1 = (R l).p % 4))]
  refine FillAt.imp (k := linkTags) (cells_fill (fun q => q.1.1 ++ "_codes/" ++ q.1.2) (·.2) (keys Z B i).table.ixs.length parts ?_) fun L a Y K hQ hR e he => ⟨?_, nofun, nofun⟩
  · simp only [parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun l m => ?_, ?_⟩
    · generalize _ * product .. = y
      have := Int.le_bmod (x := y) (m := prime.toNat) (by decide +kernel); have := Int.bmod_lt (x := y) (m := prime.toNat) (by decide +kernel)
      generalize y.bmod _ = w at *; rw [prime_val] at *; simp only [Int.toNat] at *; rcases abs_cases w with a | a <;> omega
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => small_of (by unfold truth; split <;> simp)
  simp only [parts, List.forall_mem_cons] at a
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := a
  have lq : Low (queries Z B i).table.ixs := low_channel (by simp)
  have lk : Low (keys Z B i).table.ixs := low_channel (by simp)
  have nq : (vals e (queries Z B i).table.ixs).length = (keys Z B i).table.ixs.length := List.length_map _
  have nk : (vals e (keys Z B i).table.ixs).length = (keys Z B i).table.ixs.length := List.length_map _
  replace p1 := fun m => p1 _ m nk; replace p2 := fun m => p2 _ m nq; replace p3 := fun m => p3 _ m nq; replace p4 := fun m => p4 _ m nq; replace p5 := fun m => p5 _ m nk
  have q := hQ e he; have k := hR e he; have sq := q.sizes; have sk := k.sizes; have n : P.code.ranks = 65 := by simp [Setting.code, t, Total.code]
  dsimp only at q k
  have kq : (queries Z B i).table.table.key = "q" := rfl
  have kk : (keys Z B i).table.table.key = "k" := rfl
  have zero {x : ℤ} (e : x = 0) : prime ∣ x := e ▸ dvd_zero _
  have d0 := he (down 0); have d1 := he (down 10); have u1 := he (up P 10)
  simp only [down_top, up_top, t, if_true, OfNat.ofNat_ne_zero, if_false] at d0 d1 u1
  have rk (k) (m : k ≤ P.code.ranks) : (part i (queries Z B i) "rank_states" [states P.code.ranks]).val L (update e (states P.code.ranks) k) = if k = (Q (vals e (queries Z B i).table.ixs)).r then 1 else 0 := by
    simpa [lq _ (states _)] using q.ranks k m
  have u (z : ℕ) : (Ex.sum (states P.code.ranks) (.tie (shift z (states P.code.ranks)) (var (up P 0)) * part i (queries Z B i) "rank_states" [states P.code.ranks])).val L e = if z + (Q (vals e (queries Z B i).table.ixs)).r = e (up P 0) then 1 else 0 := by
    rw [Ex.val_sum, sum_congr rfl (g := fun k => if k = (Q (vals e (queries Z B i).table.ixs)).r then if z + k = e (up P 0) then 1 else 0 else 0) fun k m => by rw [Ex.val_mul, rk k (Nat.le_of_lt_succ (mem_range.1 m))]; simp]
    simp; omega
  simp only [links, t, if_true, List.forall_mem_cons]
  refine ⟨?_, zero ?_, zero ?_, zero ?_, zero ?_, nofun⟩
  · rw [Ex.val_sub, ← residue_eq, val_part, kk, p1, sum_linked]
    simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, high_top, low_top]
    push_cast
    rw [sum_three sk.1 sk.2.1 (F := fun b => if b = P.order (R (vals e (keys Z B i).table.ixs)).p (R (vals e (keys Z B i).table.ixs)).r then
        ((P.sign (R (vals e (keys Z B i).table.ixs)).h * product (16 * e (high 0) + e (low 0)) (16 * P.upper (R (vals e (keys Z B i).table.ixs)).h + (R (vals e (keys Z B i).table.ixs)).l) (rankOf P 0 e + b - 277) : ℤ) : Residue) else 0) fun b m x mx y my => by
      have o := ((put_ok he m).update (v := high 10) (i := x) (by simp; omega)).update (v := low 10) (i := y) (by simp; omega)
      rw [val_linkTable K.toFixed o, val_part, val_part, map_linked o]
      have := k.mantissas x mx y my
      rw [kk] at this
      simp only [lk _ (low 10) _ (by simp), lk _ (high 10) _ (by simp), lk.put, kk, p5, List.map_cons, List.map_nil, update_self, update_other (show (high 10).name ≠ (low 10).name by simp), this]
      have same : (b / 4 = (R (vals e (keys Z B i).table.ixs)).r ∧ b % 4 = (R (vals e (keys Z B i).table.ixs)).p % 4) ↔ b = P.order (R (vals e (keys Z B i).table.ixs)).p (R (vals e (keys Z B i).table.ixs)).r := by simp only [Setting.order, t, if_true]; omega
      simp [spot, t, at', truth, same]; split_ifs <;> simp [*, mul_comm]]
    rw [sum_ite_eq', if_pos (mem_range.2 (by simp only [Setting.reach, t, if_true, OfNat.ofNat_ne_zero, if_false] at sk ⊢; omega))]
    refine (residue_eq.2 Int.dvd_bmod_sub_self).trans ?_
    simp [at', linked, rankOf, t]
  · rw [Ex.val_sub, val_part, kq, p2, val_readAt (f := fun k => if k = (Q (vals e (queries Z B i).table.ixs)).r then 1 else 0) (by simp) rk]
    simp [at', truth]; split_ifs <;> omega
  · have := q.below t _ (Nat.lt_succ_of_le d0); rw [kq] at this
    simp only [Ex.val_sub, Ex.val_mul, val_part, kq, p2, p3, this, List.map_cons, List.map_nil]; simp [at', truth, ite_and]; split_ifs <;> rfl
  · have b := q.below t
    rw [Ex.val_sub, val_part, kq, p4, Ex.val_add, Ex.val_mul, Ex.val_mul, Ex.val_mul, u, u, val_readAt (f := fun k => if k = (Q (vals e (queries Z B i).table.ixs)).p % 4 then 1 else 0) (by simp) fun k m => by simpa [lq _ another] using b k (Nat.lt_succ_of_le m)]
    simp [b 0, at', truth]; split_ifs <;> omega
  · have b := k.below t _ (Nat.lt_succ_of_le d1); have r := k.ranks (e (up P 10)) (by omega); rw [kk] at b r
    simp only [Ex.val_sub, Ex.val_mul, val_part, kk, p5, b, r, List.map_cons, List.map_nil]; simp [at', truth, ite_and]; split_ifs <;> rfl
theorem links_fill (Q R : List ℕ → States) : FillAt i linkTags fun L => ∀ Y, Known P B Y L → Reads P L i (queries Z B i) Q → Reads P L i (keys Z B i) R → Rules.Hold { zero := links P Z B i } L := by
  cases t : P.total; swap; · exact links_total t Q R
  let parts : List ((String × String) × (List ℕ → List ℕ → ℤ)) := [
    (("k", "looked"), fun l m => (P.sign (R l).h * product (16 * m.getD 1 0 + m.getD 2 0) (16 * P.upper (R l).h + (R l).l) (m.headD 0 + (R l).r - 43)).bmod prime.toNat),
    (("q", "stepped"), 0), (("q", "coarse"), fun l m => truth (8 + m.headD 0 = (Q l).r)), (("q", "fine"), fun l m => truth (1 + m.headD 0 = (Q l).r)), (("k", "ranks"), fun l m => truth (1 + m.headD 0 = (R l).r))]
  refine FillAt.imp (k := linkTags) (cells_fill (fun q => q.1.1 ++ "_codes/" ++ q.1.2) (·.2) (keys Z B i).table.ixs.length parts ?_) fun L a Y K hQ hR e he => ⟨?_, nofun, nofun⟩
  · simp only [parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun l m => ?_, fun _ _ => small_of (by simp), ?_⟩
    · generalize _ * product .. = y
      have := Int.le_bmod (x := y) (m := prime.toNat) (by decide +kernel); have := Int.bmod_lt (x := y) (m := prime.toNat) (by decide +kernel)
      generalize y.bmod _ = w at *; rw [prime_val] at *; simp only [Int.toNat] at *; rcases abs_cases w with a | a <;> omega
    · refine ⟨?_, ?_, ?_⟩ <;> exact fun _ _ => small_of (by unfold truth; split <;> simp)
  simp only [parts, List.forall_mem_cons] at a
  obtain ⟨p1, -, p3, p4, p5, -⟩ := a
  have lq : Low (queries Z B i).table.ixs := low_channel (by simp)
  have lk : Low (keys Z B i).table.ixs := low_channel (by simp)
  have nq : (vals e (queries Z B i).table.ixs).length = (keys Z B i).table.ixs.length := List.length_map _
  have nk : (vals e (keys Z B i).table.ixs).length = (keys Z B i).table.ixs.length := List.length_map _
  replace p1 := fun m => p1 _ m nk; replace p3 := fun m => p3 _ m nq; replace p4 := fun m => p4 _ m nq; replace p5 := fun m => p5 _ m nk
  have q := hQ e he; have k := hR e he; have sk := k.sizes
  dsimp only at q k
  have kq : (queries Z B i).table.table.key = "q" := rfl
  have kk : (keys Z B i).table.table.key = "k" := rfl
  have rd {s : Site} {x : States} (c : Hots P L i s.table.table.key (vals e s.table.ixs) x.h x.l x.p x.r) (lo : Low s.table.ixs) (u key) (m : key = 0 ∨ key = 10) :
      (readAt (states P.code.ranks) (shift u (up P key)) (part i s "rank_states" [states P.code.ranks])).val L e = truth (u + e (up P key) = x.r) := by
    have := c.sizes.2.2.2
    rw [val_readAt (f := fun k => if k = x.r then 1 else 0) (by simp [show 76 + key ≠ 88 by omega]) fun k m => by simpa [lo _ (states _)] using c.ranks k m]
    simp only [val_shift, states_top, truth]; split_ifs <;> omega
  simp only [links, t, Bool.false_eq_true, if_false, List.forall_mem_cons, Ex.val_sub, rd q lq _ _ (.inl rfl), rd k lk _ _ (.inr rfl), val_part, kq, kk, p1, p3, p4, p5]
  refine ⟨?_, by simp⟩
  rw [← residue_eq, sum_linked]
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, high_top, low_top]
  push_cast
  generalize R _ = x at k sk p5 ⊢
  rw [sum_three sk.1 sk.2.1 (F := fun b => if b + 1 = x.r then ((P.sign x.h * product (16 * e (high 0) + e (low 0)) (16 * P.upper x.h + x.l) (e (up P 0) + b - 42) : ℤ) : Residue) else 0) fun b m u mu y my => by
    have o := ((put_ok he m).update (v := high 10) (i := u) (by simp; omega)).update (v := low 10) (i := y) (by simp; omega)
    rw [val_linkTable K.toFixed o, val_part, val_part, map_linked o]
    have := k.mantissas u mu y my
    rw [kk] at this
    simp only [lk _ (low 10) _ (by simp), lk _ (high 10) _ (by simp), lk.put, kk, p5, List.map_cons, List.map_nil, update_self, update_other (show (high 10).name ≠ (low 10).name by simp), this]
    simp [spot, t, truth, add_comm 1]; split_ifs <;> simp [*, mul_comm, rankOf]]
  refine (residue_eq.2 Int.dvd_bmod_sub_self).trans ?_
  have := he (up P 0); have := he (high 0); have := he (low 0)
  simp only [Setting.order, Setting.reach, linked, t, Bool.false_eq_true, if_false, up_top, high_top, low_top] at *
  generalize x.r = o at *
  rcases o with _ | o
  · rw [product_small (by simp; omega) (by omega) (by simp; omega)]; simp
  · simp [show o < 27 by omega, show ∀ a : ℤ, a + (o + 1) - 43 = a + o - 42 by omega]
end KL.Far
