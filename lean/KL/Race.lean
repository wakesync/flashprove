-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Race.lean: tokens drawn in two races, first of heats and then of a heat's members. -/
import KL.Request
import KL.SpecKit
namespace KL.Ends
open Finset FlashProve Spec

/-- Runs of equal steps, which double from 2^s on; each run is full before the next begins. -/
def stairSteps (b s : ℕ) (x : ℤ) : ℤ := min (x / 2 ^ s) (2 ^ b - 1)
def stairMark : List ℕ → ℕ → ℤ → ℕ → ℤ
  | [], _, _, _ => 0
  | b :: l, s, x, k => if k < b then bit (stairSteps b s x) k else stairMark l (s + 1) (x - 2 ^ s * stairSteps b s x) (k - b)
def logs : List ℤ := [5, 8, 16, 30, 6, 12, 23, 44, 9, 16, 31, 60, 10, 19, 38, 73, 11, 22, 42, 81, 12, 23, 45, 87, 12, 24, 47, 89, 12, 24, 47, 91, 12, 24, 48, 91, 13, 25, 48, 92]
def falls : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0], [11, 13, 0, 0, 0, 0, 0], [47, 55, 0, 0, 0, 0, 0], [85, 101, 0, 0, 0, 0, 0], [123, 147, 0, 0, 0, 0, 0], [160, 192, 0, 0, 0, 0, 0],
  [195, 236, 0, 0, 0, 0, 0], [228, 282, 0, 0, 0, 0, 0], [259, 328, 0, 0, 0, 0, 0], [288, 375, 0, 0, 0, 0, 0], [314, 423, 0, 0, 0, 0, 0], [338, 472, 0, 0, 0, 0, 0],
  [360, 522, 0, 0, 0, 0, 0], [381, 571, 0, 0, 0, 0, 0], [400, 621, 0, 0, 0, 0, 0], [418, 671, 0, 0, 0, 0, 0], [436, 720, 0, 0, 0, 0, 0], [453, 769, 0, 0, 0, 0, 0],
  [469, 817, 0, 0, 0, 0, 0], [486, 863, 0, 0, 0, 0, 0], [502, 909, 0, 0, 0, 0, 0], [518, 954, 0, 0, 0, 0, 0], [534, 997, 0, 0, 0, 0, 0], [550, 1039, 0, 0, 0, 0, 0],
  [566, 1080, 0, 0, 0, 0, 0], [583, 1120, 0, 0, 0, 0, 0], [599, 1158, 0, 0, 0, 0, 0], [616, 1195, 0, 0, 0, 0, 0], [633, 1231, 0, 0, 0, 0, 0], [649, 1266, 0, 0, 0, 0, 0],
  [666, 1299, 0, 0, 0, 0, 0], [683, 1332, 0, 0, 0, 0, 0], [700, 1363, 0, 0, 0, 0, 0], [717, 1393, 0, 0, 0, 0, 0], [733, 1421, 0, 1, 0, 0, 0], [744, 1444, 0, 9, 0, 0, 0],
  [756, 1466, 0, 16, 0, 0, 0], [765, 1486, 3, 23, 0, 0, 0], [775, 1504, 7, 31, 0, 0, 0], [784, 1521, 10, 38, 0, 0, 0], [792, 1537, 14, 46, 0, 0, 0], [801, 1553, 18, 54, 0, 0, 0],
  [809, 1567, 22, 62, 0, 0, 0], [816, 1580, 26, 70, 0, 0, 0], [824, 1592, 29, 79, 0, 0, 0], [831, 1604, 33, 88, 0, 0, 0], [838, 1615, 38, 97, 0, 0, 0], [844, 1624, 42, 106, 0, 0, 0],
  [850, 1633, 46, 115, 0, 0, 0], [856, 1642, 51, 125, 0, 0, 0], [861, 1649, 56, 134, 0, 0, 0], [866, 1656, 60, 144, 0, 0, 0], [871, 1662, 65, 154, 0, 0, 0], [875, 1668, 70, 164, 0, 0, 0],
  [880, 1673, 75, 175, 0, 0, 0], [884, 1677, 80, 185, 0, 0, 0], [887, 1681, 85, 196, 0, 0, 0], [890, 1685, 90, 206, 0, 0, 0], [893, 1687, 96, 217, 0, 0, 0], [896, 1690, 101, 227, 0, 0, 0],
  [899, 1692, 106, 238, 0, 1, 0], [901, 1694, 111, 248, 0, 1, 0], [903, 1695, 116, 259, 0, 1, 0], [905, 1696, 121, 269, 0, 2, 0], [907, 1696, 126, 280, 0, 2, 0], [909, 1696, 132, 291, 0, 3, 0],
  [910, 1696, 137, 301, 1, 4, 0], [911, 1695, 142, 312, 1, 4, 0], [912, 1695, 148, 322, 1, 5, 0], [913, 1693, 153, 333, 1, 6, 0], [913, 1692, 158, 343, 2, 6, 0], [914, 1690, 163, 353, 2, 7, 0],
  [914, 1688, 169, 364, 2, 8, 0], [914, 1686, 174, 374, 3, 9, 0], [914, 1684, 179, 384, 3, 10, 0], [913, 1681, 185, 394, 3, 11, 0], [913, 1678, 190, 405, 4, 12, 0], [912, 1675, 195, 415, 4, 13, 0],
  [912, 1672, 201, 425, 4, 14, 0], [911, 1669, 206, 435, 5, 15, 0], [910, 1665, 211, 444, 5, 17, 0], [909, 1662, 217, 454, 6, 18, 0], [908, 1658, 222, 464, 6, 19, 0], [906, 1654, 227, 473, 7, 21, 0],
  [905, 1650, 232, 483, 7, 22, 0], [904, 1646, 237, 492, 8, 23, 0], [902, 1641, 243, 502, 8, 25, 0], [900, 1637, 248, 511, 9, 27, 0], [899, 1632, 253, 520, 9, 28, 0], [897, 1628, 258, 529, 10, 30, 0],
  [895, 1623, 263, 538, 11, 31, 0], [893, 1618, 268, 547, 11, 33, 0], [891, 1613, 273, 556, 12, 35, 0], [889, 1608, 278, 564, 13, 37, 0], [886, 1603, 283, 573, 13, 39, 0], [884, 1598, 288, 581, 14, 41, 0],
  [882, 1593, 293, 590, 15, 43, 0], [879, 1587, 297, 598, 16, 45, 0], [877, 1582, 302, 606, 16, 47, 0], [875, 1577, 307, 614, 17, 49, 0], [872, 1571, 312, 622, 18, 51, 0], [869, 1566, 316, 630, 19, 53, 0],
  [867, 1560, 321, 638, 20, 55, 0], [864, 1555, 326, 645, 20, 58, 0], [861, 1549, 330, 653, 21, 60, 0], [859, 1543, 335, 660, 22, 62, 0], [856, 1538, 339, 668, 23, 65, 0], [853, 1532, 343, 675, 24, 67, 1],
  [850, 1527, 348, 682, 25, 70, 1], [847, 1521, 352, 689, 26, 72, 1], [844, 1515, 356, 696, 27, 75, 1], [842, 1509, 361, 703, 28, 77, 1], [839, 1504, 365, 710, 29, 80, 1], [836, 1498, 369, 716, 30, 82, 1],
  [833, 1492, 373, 723, 31, 85, 1], [830, 1486, 377, 729, 32, 88, 2], [827, 1481, 381, 736, 33, 90, 2], [824, 1475, 385, 742, 34, 93, 2], [821, 1469, 389, 748, 35, 96, 2], [818, 1463, 393, 754, 37, 99, 2],
  [815, 1458, 397, 760, 38, 101, 3], [811, 1452, 400, 766, 39, 104, 3], [808, 1446, 404, 771, 40, 107, 3], [805, 1440, 408, 777, 41, 110, 3], [802, 1435, 411, 783, 42, 113, 4], [799, 1429, 415, 788, 44, 116, 4],
  [796, 1423, 418, 794, 45, 119, 4], [793, 1418, 422, 799, 46, 122, 4], [790, 1412, 425, 804, 47, 125, 5], [787, 1406, 429, 809, 49, 128, 5], [784, 1401, 432, 814, 50, 131, 5], [781, 1395, 435, 819, 51, 134, 6],
  [777, 1389, 439, 824, 52, 137, 6], [774, 1384, 442, 829, 54, 140, 6], [771, 1378, 445, 833, 55, 143, 7], [768, 1373, 448, 838, 56, 146, 7], [765, 1367, 451, 843, 58, 149, 8], [762, 1361, 454, 847, 59, 152, 8],
  [759, 1356, 457, 851, 60, 156, 8], [756, 1350, 460, 856, 62, 159, 9], [753, 1345, 463, 860, 63, 162, 9], [750, 1340, 466, 864, 65, 165, 10], [747, 1334, 469, 868, 66, 168, 10], [744, 1329, 471, 872, 67, 172, 11],
  [741, 1323, 474, 876, 69, 175, 11], [738, 1318, 477, 880, 70, 178, 12], [735, 1313, 479, 883, 72, 181, 12], [732, 1307, 482, 887, 73, 184, 13], [729, 1302, 484, 890, 75, 188, 14], [726, 1297, 487, 894, 76, 191, 14],
  [723, 1292, 489, 897, 77, 194, 15], [720, 1286, 492, 901, 79, 198, 15], [717, 1281, 494, 904, 80, 201, 16], [714, 1276, 496, 907, 82, 204, 17], [711, 1271, 499, 910, 83, 207, 17], [708, 1266, 501, 914, 85, 211, 18],
  [705, 1261, 503, 917, 86, 214, 19], [702, 1256, 505, 920, 88, 217, 20], [699, 1251, 507, 922, 89, 221, 20], [696, 1246, 509, 925, 91, 224, 21], [694, 1241, 511, 928, 92, 227, 22]]
/-- What a clear mark adds to the mass. All eight add 4,096. -/
def fall (i k : ℕ) : ℤ := let l := falls.getD i []; if k = 7 then 4096 - l.sum else l.getD k 0
abbrev depthRuns : List ℕ := [2, 2, 2, 1]
abbrev massRuns : List ℕ := .replicate 10 4
/-- How far a runner is from the first largest. -/
def trail (n : ℕ) (x : Row) (own : ℕ) : ℤ := largest n fun u => x u - x own + if u < own then 1 else 0

namespace Manner
variable (M : Manner) (low : ℕ) (row : Row) (T : ℕ) (N : ℕ → ℕ)
/-- Sums count 2^-(10 + low) nats. The last mark says that a member is under the top. -/
def depthMark (d : ℤ) (k : ℕ) : ℤ := if d = 0 then 0 else if k = 7 then 1 else stairMark depthRuns (low + 8) (d - 1) k
def top (h : ℕ) : ℤ := largest M.members fun m => row (M.heats * m + h)
def unmarked (h k : ℕ) : ℤ := ∑ m ∈ range M.members, (1 - depthMark low (M.top row h - row (M.heats * m + h)) k)
def mass (h : ℕ) : ℤ := ∑ k ∈ range 8, fall (T / 2) k * M.unmarked low row h k
/-- In 2^-16 nats. -/
def runner (h : ℕ) : ℤ := M.top row h / 2 ^ (low - 6) * 2 ^ (6 - low) + T * weigh (stairMark massRuns 6 (M.mass low row T h - 4096)) 0 logs
def heatRow : Row := fun h => M.runner low row T h / 2 ^ 6 + N h
def memberRow (h : ℕ) : Row := fun m => row (M.heats * m + h) / 2 ^ low + N (M.heats + m)
/-- **The token that is drawn**, and the gap of a token: the second race counts eight times. -/
def drawn : ℕ := let h := firstMaximum M.heats (M.heatRow low row T N); M.heats * firstMaximum M.members (M.memberRow low row N h) + h
def gap (y : ℕ) : ℤ := trail M.heats (M.heatRow low row T N) (y % M.heats) + 8 * trail M.members (M.memberRow low row N (y % M.heats)) (y / M.heats)
end Manner
/-- How a function draws a token from its tokens, temperature and noise, and how far a token is from that. -/
structure Sampler where
  draw : List ℕ → ℕ → (ℕ → ℕ) → ℕ
  gap : List ℕ → ℕ → (ℕ → ℕ) → ℕ → ℤ
def Sampler.plain (vocabulary : ℕ) (logits : List ℕ → Row) : Sampler :=
  ⟨fun l _ N => firstMaximum vocabulary fun v => logits l v + N v, fun l _ N y => largest vocabulary fun v => logits l v - logits l y + ((N v : ℤ) - N y + if v < y then 1 else 0)⟩
def Sampler.raced (M : Manner) (low : ℕ) (sums : List ℕ → Row) (more : ℕ → ℕ) : Sampler := ⟨fun l => M.drawn low (sums l), fun l T N y => M.gap low (sums l) T N y + more y⟩
def Request.gaps (r : Request) (D : Sampler) (t : ℕ) : ℤ := D.gap (r.text.take (t + 1)) r.temperature (r.noise t) (r.token (t + 1))
def Sampler.Exact (D : Sampler) (n : ℕ) : Prop := ∀ l T N, ∀ y < n, 0 ≤ D.gap l T N y ∧ (D.gap l T N y = 0 → y = D.draw l T N)

theorem trail_nonneg {n x y} (h : y < n) : 0 ≤ trail n x y := le_trans (by simp) (le_largest _ h)
theorem trail_zero {n x y} (h : y < n) (g : trail n x y = 0) : y = firstMaximum n x := by
  obtain ⟨a, b⟩ := first_spec n x
  have c := (le_largest _ (a (by omega))).trans_eq g; have := b _ h
  simp only [largest] at c this; split_ifs at c this <;> omega
theorem Manner.gap_zero {M : Manner} {low row T N y} (h : y < M.heats * M.members) : 0 ≤ M.gap low row T N y ∧ (M.gap low row T N y = 0 → y = M.drawn low row T N) := by
  have a : y % M.heats < M.heats := Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)); have b : y / M.heats < M.members := Nat.div_lt_of_lt_mul h
  have c := trail_nonneg (x := M.heatRow low row T N) a; have d := trail_nonneg (x := M.memberRow low row N (y % M.heats)) b
  refine ⟨add_nonneg c (by omega), fun g => ?_⟩
  unfold gap at g
  simp only [drawn, ← trail_zero a (c.antisymm' (by omega)), ← trail_zero b (d.antisymm' (by omega)), Nat.div_add_mod]
theorem Sampler.raced_congr {M M' : Manner} (h : M.heats = M'.heats ∧ M.members = M'.members) : raced M = raced M' := by cases M; cases M'; obtain ⟨rfl, rfl⟩ := h; rfl
theorem Sampler.plain_exact {n L} : (plain n L).Exact n := fun l T N y h => by
  have : (plain n L).gap l T N y = trail n (fun v => L l v + N v) y := by unfold plain trail; dsimp only; congr 1; funext v; ring
  exact this ▸ ⟨trail_nonneg h, trail_zero h⟩
/-- **G = 0** says that the reply is the function's own. -/
theorem Sampler.Exact.own {D : Sampler} {Z} {r : Request} (x : D.Exact Z.vocabulary) (h : r.Valid Z) (h0 : r.G = 0) (hS : r.ScoredBy (r.gaps D)) (t) (ht : t ∈ r.judged) :
    r.token (t + 1) = D.draw (r.text.take (t + 1)) r.temperature (r.noise t) := by
  have hv : 0 < Z.vocabulary := by have := h.2.2.2.1 _ (List.getElem_mem (show 0 < r.text.length from h.1.trans h.2.1)); omega
  have g (t) := x (r.text.take (t + 1)) r.temperature (r.noise t) _ (Request.token_lt hv h.2.2.2.1 (t + 1))
  have := (single_le_sum (fun t _ => le_min (g t).1 (by omega)) ht).trans hS.1
  exact (g t).2 (by have := (g t).1; simp only [Request.clip] at *; omega)
end KL.Ends
