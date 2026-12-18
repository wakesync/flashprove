-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanCurve.lean: a curve's fields spell its value, and can always be laid; where a step's argument lies. -/
import KL.MixScanBits
import KL.Bf16Fill
import KL.NemFillKit
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Spec Lin Nemotron
variable {b : ℕ → ℤ} {w p f n j : ℕ} {c : Laid} {r : ℤ}

def hotWord (j : ℕ) : ℤ := 2 ^ j / 2
theorem hot_fits (h : j ≤ n) : 0 ≤ hotWord j ∧ hotWord j < 2 ^ n := by have := two_pow_le h; have := two_pow_pos j; unfold hotWord; omega
theorem state_of (a : AllBits b) (h : j ≤ n) (s : 0 ≤ hotWord j → hotWord j < 2 ^ n → spell b f n = hotWord j) : State b f n j := ⟨h, fun k m => by
  rw [(a _).bit_spell m le_rfl, s (hot_fits h).1 (hot_fits h).2, hotWord, ← pow_one 2, ← pow_mul, bit_div, one_mul, bit, add_comm]
  rcases lt_trichotomy (k + 1) j with c | rfl | c
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt c; rw [if_neg (by omega), add_assoc (k + 1), pow_add _ (k + 1), Int.mul_ediv_cancel_left _ (two_pow_pos _).ne', pow_succ, Int.mul_emod_left]
  · simp
  · rw [if_neg c.ne', Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two c)]; rfl⟩
theorem state_eq {j'} (h : State b f n j) (h' : State b f n j') : j = j' := Nat.cast_injective (R := ℤ) ((State.state h).symm.trans (State.state h'))
/-- What a field holds. -/
def Turn.field (s : Turn) (places p : ℕ) (r q : ℤ) : ℤ := q * (r / 2 ^ (places - s.read)) + (s.coefs.getD p 0 * 2 ^ s.read + (2 * s.raised + 1) * 2 ^ (s.cut - 1))
theorem Turn.next_eq (s : Turn) (h : 0 < s.cut) (n p r q) : s.field n p r q / 2 ^ s.cut - s.raised = s.next n p r q := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_lt h
  rw [next, field, sub_eq_iff_eq_add, ← Int.add_mul_ediv_right _ _ (two_pow_pos s.cut).ne', e]; congr 1; simp only [zero_add, Nat.add_sub_cancel]; ring
namespace Laid
def fits (c : Laid) (w : ℕ) : List Turn → ℕ → Bool | [], _ => c.r + c.curve.places ≤ w | s :: l, f => (f + s.width ≤ w ∧ 0 < s.cut ∧ s.cut ≤ s.width ∧ s.read ≤ c.curve.places) ∧ c.fits w l (f + s.width)
def ok (c : Laid) (w : ℕ) : Bool := c.fits w c.curve.turns c.first
theorem fits_r : ∀ {l f}, c.fits w l f → c.r + c.curve.places ≤ w | [], _, h => of_decide_eq_true h | _ :: _, _, h => fits_r (of_decide_eq_true h).2
def fields (c : Curve) (p : ℕ) (r : ℤ) : List Turn → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ) | [], _, t => t | s :: l, q, t => (s.width, s.field c.places p r q) :: fields c p r l (s.next c.places p r q) t
/-- The least and most result in piece p, if all fields keep to their widths. -/
def span (p : ℕ) : List Turn → ℤ × ℤ → Option (ℤ × ℤ)
  | [], x => x
  | s :: l, x => let at' (y : ℤ) := y * 2 ^ s.read + (s.coefs.getD p 0 * 2 ^ s.read + (2 * s.raised + 1) * 2 ^ (s.cut - 1)); let lo := at' (min x.1 0); let hi := at' (max x.2 0)
    if 0 ≤ lo ∧ hi < 2 ^ s.width then span p l (lo / 2 ^ s.cut - s.raised, hi / 2 ^ s.cut - s.raised) else none
def keeps (c : Curve) (p : ℕ) (lo hi : ℤ) : Bool := ∃ x ∈ span p c.turns (c.first.getD p 0, c.first.getD p 0), lo ≤ x.1 ∧ x.2 ≤ hi
def ends : List Turn → ℕ → ℕ | [], f => f | s :: l, f => ends l (f + s.width)
variable (h : Bits b w) (hp : State b c.piece c.count p) (hr : spell b c.r c.curve.places = r)
include h hp hr
theorem step_val {s : Turn} {l q} (k : c.fits w (s :: l) f) : ((c.steps (s :: l) f q).1.headD []).val b = spell b f s.width - s.field c.curve.places p r (q.val b) ∧
    (Lin.number (f + s.cut) (s.width - s.cut) - ⟨s.raised, []⟩ : Lin).val b = spell b f s.width / 2 ^ s.cut - s.raised := by
  have z := fits_r k; replace k := (of_decide_eq_true k).1
  have u := (spell_cut h c.r c.curve.places (c.curve.places - s.read)).1
  rw [hr, Nat.sub_sub_self k.2.2.2] at u
  simp [steps, Never.val, hp.pick, Turn.field, u, (spell_cut h f s.width s.cut).1, -List.getD_eq_getElem?_getD]; ring
theorem steps_val : ∀ {l f q}, c.fits w l f → (∀ x ∈ (c.steps l f q).1, x.val b = 0) → (c.steps l f q).2.val b = l.foldl (fun q s => s.next c.curve.places p r q) (q.val b)
  | [], _, _, _, _ => rfl
  | s :: l, f, q, k, z => by
    have u := step_val h hp hr (q := q) k; have k := of_decide_eq_true k
    rw [List.foldl_cons, ← s.next_eq k.1.2.1, ← sub_eq_zero.1 (u.1.symm.trans (z _ (.head _))), ← u.2]; exact steps_val k.2 fun x m => z x (.tail _ m)
theorem out_val (k : c.ok w) (z : ∀ x ∈ c.rules, x.val b = 0) : c.out.val b = c.curve.run p r := (steps_val h hp hr k z).trans (by rw [of, hp.pick]; rfl)
omit h hp hr
theorem span_is {C : Curve} (r0 : 0 ≤ r ∧ r < 2 ^ C.places) {t} : ∀ {l x y q}, (∀ s ∈ l, 0 < s.cut ∧ s.read ≤ C.places) → span p l x = some y → x.1 ≤ q → q ≤ x.2 →
    (let v := l.foldl (fun q s => s.next C.places p r q) q; y.1 ≤ v ∧ v ≤ y.2) ∧ ∀ u ∈ fields C p r l q t, u ∈ t ∨ 0 ≤ u.2 ∧ u.2 < 2 ^ u.1
  | [], _, _, _, _, e, a, c => by cases e; exact ⟨⟨a, c⟩, fun _ => .inl⟩
  | s :: l, x, y, q, k, e, a, c => by
    rw [List.forall_mem_cons] at k; simp only [span] at e; split_ifs at e with g
    have t0 : 0 ≤ r / 2 ^ (C.places - s.read) ∧ r / 2 ^ (C.places - s.read) ≤ 2 ^ s.read :=
      ⟨Int.ediv_nonneg r0.1 (two_pow_pos _).le, Int.ediv_le_of_le_mul (two_pow_pos _) (by rw [← pow_add, Nat.add_sub_cancel' k.1.2]; exact r0.2.le)⟩
    have lo : min x.1 0 * 2 ^ s.read ≤ q * (r / 2 ^ (C.places - s.read)) := by nlinarith [min_le_left x.1 0, min_le_right x.1 0]
    have hi : q * (r / 2 ^ (C.places - s.read)) ≤ max x.2 0 * 2 ^ s.read := by nlinarith [le_max_left x.2 0, le_max_right x.2 0]
    have z := span_is r0 (t := t) (q := s.next C.places p r q) k.2 e (by rw [← s.next_eq k.1.1]; exact sub_le_sub_right (Int.ediv_le_ediv (two_pow_pos _) (by unfold Turn.field; omega)) _)
      (by rw [← s.next_eq k.1.1]; exact sub_le_sub_right (Int.ediv_le_ediv (two_pow_pos _) (by unfold Turn.field; omega)) _)
    exact ⟨z.1, List.forall_mem_cons.2 ⟨.inr (by simp only [Turn.field]; omega), z.2⟩⟩
theorem fits_all : ∀ {l f}, c.fits w l f → ∀ s ∈ l, 0 < s.cut ∧ s.read ≤ c.curve.places
  | [], _, _ => nofun | _ :: _, _, k => have k := of_decide_eq_true k; List.forall_mem_cons.2 ⟨⟨k.1.2.1, k.1.2.2.2⟩, fits_all k.2⟩
theorem run_le {lo hi} (k : c.ok w) (g : keeps c.curve p lo hi) (r0 : 0 ≤ r ∧ r < 2 ^ c.curve.places) : lo ≤ c.curve.run p r ∧ c.curve.run p r ≤ hi :=
  let ⟨_, e, a⟩ := of_decide_eq_true g; have := (span_is r0 (t := []) (fits_all k) e le_rfl le_rfl).1; ⟨a.1.trans this.1, this.2.trans a.2⟩
theorem spells_after {C : Curve} {t} : ∀ {l q f}, Spells b f (fields C p r l q t) → Spells b (ends l f) t | [], _, _, s => s | _ :: l, _, _, s => spells_after (l := l) s.2
include h hp hr
theorem steps_of {t} : ∀ {l f q}, c.fits w l f → Spells b f (fields c.curve p r l (q.val b) t) → (∀ u ∈ fields c.curve p r l (q.val b) [], 0 ≤ u.2 ∧ u.2 < 2 ^ u.1) → ∀ x ∈ (c.steps l f q).1, x.val b = 0
  | [], _, _, _, _, _ => nofun
  | s :: l, f, q, k, z, g => by
    have u := step_val h hp hr (q := q) k; have k := of_decide_eq_true k; have y := g _ (.head _)
    rw [show spell b f s.width = _ from z.1 y.1 y.2, sub_self, s.next_eq k.1.2.1] at u
    exact List.forall_mem_cons.2 ⟨u.1, steps_of k.2 (u.2 ▸ z.2) fun x m => g x (.tail _ (u.2 ▸ m))⟩
theorem rules_of {lo hi t} (k : c.ok w) (g : keeps c.curve p lo hi) (s : Spells b c.first (fields c.curve p r c.curve.turns (c.curve.first.getD p 0) t)) : ∀ x ∈ c.rules, x.val b = 0 := by
  obtain ⟨_, e, -⟩ := of_decide_eq_true g
  have v : (c.of c.curve.first).val b = c.curve.first.getD p 0 := hp.pick _
  exact steps_of h hp hr k (v ▸ s) fun u m => ((span_is (hr ▸ h.spell _ _ (fits_r k)) (fits_all k) e le_rfl le_rfl).2 u (v ▸ m)).resolve_left List.not_mem_nil
omit h
theorem spelled_val (o : Lin) : (c.spelled o).val b = 2 ^ 20 * o.val b + 2 ^ c.curve.places * p + r := by simp [spelled, State.state hp, hr]
end Laid

namespace Scan
/-- Where the rules put t. -/
def Lies (t : ℚ) (p e : ℕ) (r : ℤ) : Prop := let within := t - (2 ^ 22 * bases.getD p 0 + r) * 2 ^ e / 2 ^ 22
  (p ≤ 30 ∧ e ≤ 12 ∧ suits p e ∧ (0 ≤ r ∧ r < 2 ^ 22) ∧ (p = 0 ∨ p = 30 → r = 0)) ∧ 0 ≤ within + (if p = 0 then 2 ^ 273 else 0) ∧ within < (if p = 0 then 0 else 2 ^ e / 2 ^ 22) + if p = 30 then 2 ^ 273 else 0
/-- The two margins. -/
def margin (t : ℚ) (p e : ℕ) (r : ℤ) (side : ℕ) : ℚ := let within := t - (2 ^ 22 * bases.getD p 0 + r) * 2 ^ e / 2 ^ 22
  if side = 0 then within + if p = 0 then 2 ^ 273 else 0 else (if p = 0 then 0 else 2 ^ e / 2 ^ 22) + (if p = 30 then 2 ^ 273 else 0) - within
set_option synthInstance.maxSize 1000 in
theorem cells_are : (∀ p ≤ 30, ∀ e ≤ 12, suits p e → (p, e) = (0, 3) ∨ (p, e) = (30, 12) ∨ (p, e) ∈ cells) ∧ (∀ q ∈ cells, (0 < q.1 ∧ q.1 < 30 ∧ q.2 ≤ 12 ∧ suits q.1 q.2) ∧ -40 ≤ start q ∧ start q + 2 ^ q.2 ≤ 2 ^ 15) ∧
    (∀ q ∈ cells, ∀ q' ∈ cells, q = q' ∨ start q + 2 ^ q.2 ≤ start q' ∨ start q' + 2 ^ q'.2 ≤ start q) ∧ ∀ q ∈ cells, start q + 2 ^ q.2 = 2 ^ 15 ∨ ∃ q' ∈ cells, start q' = start q + 2 ^ q.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem Lies.located {t p e r} (h : Lies t p e r) : located t = ((p, e), r) := by
  obtain ⟨⟨a, b, c, d, z⟩, lo, hi⟩ := h
  rcases cells_are.1 p a e b c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | m
  · rw [z (.inl rfl)] at hi ⊢; exact if_pos (by norm_num [bases] at hi; linarith)
  · rw [z (.inr rfl)] at lo ⊢; norm_num [bases] at lo; exact (if_neg (by linarith)).trans (if_pos (by linarith))
  obtain ⟨⟨p0, p1, -⟩, u, v⟩ := cells_are.2.1 _ m
  rw [if_neg p0.ne'] at lo hi; rw [if_neg p1.ne] at hi
  have g : (0 : ℚ) < 2 ^ e := by positivity
  have s : ((start (p, e) : ℤ) : ℚ) = bases.getD p 0 * 2 ^ e := by simp [start]
  have d' : (0 : ℚ) ≤ r * 2 ^ e ∧ (r + 1 : ℚ) * 2 ^ e ≤ 2 ^ 22 * 2 ^ e := ⟨mul_nonneg (by exact_mod_cast d.1) g.le, mul_le_mul_of_nonneg_right (by exact_mod_cast d.2) g.le⟩
  have l : start (p, e) ≤ ⌊t⌋ ∧ ⌊t⌋ < start (p, e) + 2 ^ e := ⟨Int.le_floor.2 (by linarith), Int.floor_lt.2 (by push_cast; linarith)⟩
  have t0 : -40 ≤ t ∧ t < 2 ^ 15 := ⟨by exact_mod_cast Int.le_floor.1 (u.trans l.1), by exact_mod_cast Int.floor_lt.1 (l.2.trans_le v)⟩
  obtain ⟨q, k⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun q => start q ≤ ⌊t⌋ ∧ ⌊t⌋ < start q + 2 ^ q.2)).2 ⟨_, m, decide_eq_true l⟩)
  obtain rfl : q = (p, e) := (cells_are.2.2.1 _ (List.mem_of_find?_eq_some k) _ m).resolve_right (by have := List.find?_some k; simp only [decide_eq_true_eq] at this ⊢; omega)
  rw [Scan.located, if_neg (not_lt.2 t0.1), if_neg (not_le.2 t0.2), k]
  exact congrArg (_, ·) (Int.floor_eq_iff.2 ⟨(le_div_iff₀ g).2 (by simp only [Option.getD_some]; linarith), (div_lt_iff₀ g).2 (by simp only [Option.getD_some]; linarith)⟩)
theorem lies {t : ℚ} (h : |t| ≤ 2 ^ 272) : ∃ p e r, Lies t p e r := by
  rw [abs_le] at h
  by_cases a : t < -40; · exact ⟨0, 3, 0, by decide, by norm_num [bases]; linarith, by norm_num [bases]; linarith⟩
  by_cases c : 2 ^ 15 ≤ t; · exact ⟨30, 12, 0, by decide, by norm_num [bases]; linarith, by norm_num [bases]; linarith⟩
  have all (n : ℤ) (h : -40 ≤ n) : n < 2 ^ 15 → ∃ q ∈ cells, start q ≤ n ∧ n < start q + 2 ^ q.2 := by
    induction n, h using Int.le_induction with
    | base => exact fun _ => ⟨(1, 3), by decide⟩
    | succ n _ ih =>
      intro l; obtain ⟨q, m, k⟩ := ih (by omega)
      by_cases z : n + 1 < start q + 2 ^ q.2; · exact ⟨q, m, by omega⟩
      obtain ⟨q', m', k'⟩ := (cells_are.2.2.2 q m).resolve_left (by omega); have := two_pow_pos q'.2
      exact ⟨q', m', by omega⟩
  obtain ⟨⟨p, e⟩, m, lo, hi⟩ := all ⌊t⌋ (Int.le_floor.2 (by push_cast; linarith)) (Int.floor_lt.2 (by push_cast; linarith))
  obtain ⟨⟨p0, p1, u, v⟩, -⟩ := cells_are.2.1 _ m
  have g : (0 : ℚ) < 2 ^ e := by positivity
  rw [Int.le_floor] at lo; rw [Int.floor_lt] at hi; simp only [start] at lo hi p0 p1; push_cast at lo hi
  have x := (le_div_iff₀ g).1 (Int.floor_le ((t - bases.getD p 0 * 2 ^ e) * 2 ^ 22 / 2 ^ e)); have y := (div_lt_iff₀ g).1 (Int.lt_floor_add_one ((t - bases.getD p 0 * 2 ^ e) * 2 ^ 22 / 2 ^ e))
  exact ⟨p, e, ⌊(t - bases.getD p 0 * 2 ^ e) * 2 ^ 22 / 2 ^ e⌋, ⟨p1.le, u, v, ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) g.le), Int.floor_lt.2 ((div_lt_iff₀ g).2 (by push_cast; linarith))⟩, by omega⟩, by rw [if_neg p0.ne']; linarith, by rw [if_neg p0.ne', if_neg p1.ne]; linarith⟩
end Scan
end KL.Bf16.Mix
