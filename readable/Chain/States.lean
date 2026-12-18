-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first and the last states, and the sizes of u and e. -/
import Chain.Rounds
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset KL Model
open KL.Far (phiOf)
local notation "𝔽" => Direct.F
variable [M : Far]
/-- The cells have all pairs. -/
structure Tiling.Covers (T : Tiling) : Prop where
  inside : ∀ c ∈ T.cells, ∀ m < g, ∀ x ∈ T.pair c.1 c.2.1 c.2.2.1 c.2.2.2 m, x.Inside ∧ x.Tiled
  onto : ∀ x : Pair, x.Inside → x.Tiled → ∃ c ∈ T.cells, ∃ m < g, x ∈ T.pair c.1 c.2.1 c.2.2.1 c.2.2.2 m
theorem pushes_le : 0 < pushes ∧ pushes ≤ 66 := by unfold pushes KL.Far.Setting.pushes; split <;> omega
theorem mem_serving {i j} (h : j ∈ M.setting.serving i) : i < j ∧ j < 66 := by
  unfold KL.Far.Setting.serving at h; split_ifs at h <;> simp at h <;> omega
theorem sum_serving {R : Type} [AddCommMonoid R] (f : ℕ → R) {i} (h : i < pushes) :
    ((M.setting.serving i).map f).sum = ∑ j ∈ range pushes, if j ≠ 0 ∧ served j = i then f j else 0 := by
  rw [← List.sum_toFinset _ (by unfold KL.Far.Setting.serving; split_ifs <;> simp), ← sum_filter]
  refine sum_congr (ext fun j => ?_) fun _ _ => rfl
  simp only [pushes, KL.Far.Setting.pushes, KL.Far.Setting.serving, served] at *; split_ifs at * <;> simp <;> split_ifs <;> omega
theorem liftedBy_fuel (d) : ∀ f f' i, 66 ≤ f + i → 66 ≤ f' + i → i < 66 → liftedBy d f i = liftedBy d f' i
  | f + 1, f' + 1, i, a, b, _ => by
    rw [liftedBy, liftedBy, List.map_congr_left fun j m => ?_]
    have := mem_serving m; simp only [phiOf, liftedBy_fuel d f f' j (by omega) (by omega) this.2]
  | 0, _, _, _, _, _ | _ + 1, 0, _, _, _, _ => by omega
theorem phi_range (o i) : 0 ≤ phiOf M.setting o i ∧ (Sane → phiOf M.setting o i ≤ 2 ^ 16) := by
  unfold phiOf Sane; rcases o i with _ | n; · simp
  rcases i with _ | _ | i <;> simp only [Option.elim, KL.Far.Setting.push, KL.Far.utmost] <;> split_ifs <;> simp <;> omega
/-- The halves of t and t', on (m, push, t or t', half). -/
structure Logs.Halved (L : Logs) (t : Direct.Values) : Prop where
  is : ∀ m < g, ∀ i < pushes, ∀ a < 2, a = 0 ∨ i = 0 → L.t (pushes * m + i) a = ∑ k ∈ range 2, (t [m, i, a, k]).val * (2 : ZMod ell) ^ (64 * k)
  small : ∀ m < g, ∀ i < pushes, ∀ a < 2, ∀ k < 2, (t [m, i, a, k]).val < 2 ^ 64
namespace Pairs
variable (P : Pairs) (T : Tiling) (c : Spot) (x : Pair) (i : ℕ)
def far : ℕ := P.lifted x i + ((M.setting.serving i).map (P.phi x)).sum
/-- e as an integer. -/
def whole (k : ℕ) (t : Direct.Values) : ℕ := ∑ m ∈ range g, (P.active T c m).elim 0 fun x =>
  ∑ i ∈ range pushes, (t [m, i, 0, k]).val * P.far x i + if x.Later then (t [m, 0, 1, k]).val else 0
theorem label_eq : P.label x i = if (pushOf i).lift ≤ P.lifted x i then some (P.lifted x i - (pushOf i).lift) else none := by
  rw [label, labelIn, ZMod.val_cast_of_lt (a := P.lifted x i) (ZMod.val_lt _)]
theorem phi_cast : (P.phi x i : ℤ) = phiOf M.setting (P.label x) i := Int.toNat_of_nonneg (phi_range ..).1
variable {P T c x i} {L : Logs} {t : Direct.Values} {k : ℕ}
theorem far_cast (h : i < pushes) : (P.far x i : 𝔽) = P.d x i + (pushOf i).lift := by
  have := pushes_le
  rw [far, lifted, Nat.cast_add, ZMod.natCast_zmod_val, show 66 - i = 65 - i + 1 by omega, liftedBy, List.map_congr_left 
    (g := fun j => (P.phi x j : ℤ)) fun j m => ?_]; · simp [Function.comp_def]
  have := mem_serving m
  simp only [phi_cast, phiOf, label, lifted, ZMod.natCast_zmod_val, liftedBy_fuel _ (65 - i) (66 - j) j (by omega) (by omega) this.2]
theorem listed_iff : (∃ e < (lengths i).sum, spotOf i e = P.key x i) ↔ P.InTable x i := by
  simp only [InTable, label_eq, key, spotOf, lengths, pushOf, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨?_, rfl⟩, ?_⟩, fun ⟨n, a, b⟩ => ⟨n + if i = 0 ∧ x.Later then (pushOf i).labels else 0, ?_⟩⟩
  all_goals (try unfold pushOf); split_ifs at * <;> simp_all <;> omega
/-- **The last state.** -/
theorem logAt_end (h : L.Halved t) : P.logAt T L rounds c = ∑ k ∈ range 2, P.whole T c k t * (2 : ZMod ell) ^ (64 * k) := by
  have p := pushes_le.1
  simp only [logAt, u, whole, Nat.cast_sum, sum_mul]
  rw [rounds, mul_comm, KL.sum_range_mul, sum_comm, sum_comm (s := range 2), ← sum_add_distrib]
  refine sum_congr rfl fun m a => ?_
  rw [sum_congr (s₁ := range pushes) rfl (g := fun i => (P.active T c m).elim 0 fun x => L.factor (pushes * m + i) (P.key x i)) fun i b => by
    rw [keyAt, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt (mem_range.1 b), Nat.mod_eq_of_lt (mem_range.1 b)]
    exact Option.elim_map ..]
  unfold active; rcases T.pair .. with _ | x; · simp
  by_cases on : P.On x; swap; · simp [on, low, Option.filter]
  have e i (b : i ∈ range pushes) : L.factor (pushes * m + i) (P.key x i) = (if i = 0 then (if x.Later then L.t (pushes * m + 0) 1 else 0) -
      ∑ k ∈ range 3, (∑ j ∈ range curves.flatten.length, (L.limbs [m, j, k]).val * P.low x j : ℕ) * L.base k else 0) +
      (P.lifted x i * L.t (pushes * m + i) 0 + ∑ j ∈ range pushes, if i ≠ 0 ∧ served i = j then P.phi x i * L.t (pushes * m + j) 0 else 0) := by
    rw [mem_range] at b
    simp only [Logs.factor, Logs.undoAt, Logs.undo, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, key]
    by_cases z : i = 0
    · subst z; simp only [low, label_eq]; generalize KL.Far.curve = curve; generalize curves.flatten.length = J
      by_cases l : x.Later <;> simp [l, on, add_comm]
      split <;> simp [mul_comm, mul_assoc]
    · have : served i < pushes := by unfold served; split <;> omega
      rw [← Int.cast_natCast (P.phi x i), phi_cast]; simp [z, this, phiOf, label_eq, add_comm]
      split <;> simp [mul_comm]
  simp only [Option.filter, on, decide_true, if_true, Option.elim]
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 p), sum_comm (s := range pushes), ← sum_add_distrib,
    sum_congr (s₁ := range pushes) rfl (g := fun i => ∑ k ∈ range 2, ((t [m, i, 0, k]).val * P.far x i : ℕ) * (2 : ZMod ell) ^ (64 * k))
    fun i b => ?_, h.is m (mem_range.1 a) 0 p 1 one_lt_two (.inr rfl), sum_comm (s := range pushes)]
  · split <;> simp only [Nat.cast_add, Nat.cast_sum, add_zero, add_mul, sum_add_distrib, sum_mul] <;> abel
  simp only [← ite_zero_mul, ← sum_mul, ← add_mul]
  rw [h.is m (mem_range.1 a) i (mem_range.1 b) 0 two_pos (.inl rfl), far, sum_serving _ (mem_range.1 b), mul_sum]
  exact sum_congr rfl fun _ _ => by push_cast; ring
theorem u_lt {card unit page place limbs} (s : Sane) (small : ∀ l, (limbs l).val < 2 ^ 42) : P.u T card unit k page place limbs ≤ 2 ^ 71 := by
  have J : curves.flatten.length ≤ 2 ^ 8 := by unfold curves; split <;> simp
  refine (sum_le_card_nsmul _ _ (2 ^ 8 * (2 ^ 42 * 2 ^ 12)) fun m _ => ?_).trans (by have := s.1; simp; omega)
  rcases T.pair .. with _ | x; · simp
  refine (sum_le_card_nsmul _ _ _ fun j _ => Nat.mul_le_mul (small _).le ?_).trans (Nat.mul_le_mul_right _ (by simpa using J))
  unfold low; split; swap; · simp
  rcases P.label .. with _ | n <;> simp only [Option.elim]; · simp
  split; swap; · simp
  exact (by decide +kernel : ∀ n < 256, KL.Far.curve.getD n 0 ≤ 2 ^ 12) _ (Nat.mod_lt _ (by decide))
variable (cov : T.Covers)
include cov
theorem tabled_iff : P.Tabled ↔ ∀ c ∈ T.cells, ∀ r < rounds, P.Listed T r c := by
  have p := pushes_le.1
  refine ⟨fun h c m r lt _ e => ?_, fun h x a on i lt => ?_⟩
  · obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.1 e; rw [active, Option.filter_eq_some_iff] at u
    exact listed_iff.2 (h x (cov.inside c m _ (Nat.div_lt_of_lt_mul lt) x u.1).1 (by simpa using u.2) _ (Nat.mod_lt _ p))
  obtain ⟨c, m, n, b, e⟩ := cov.onto x a on.1
  have := h c m (pushes * n + i) (by unfold rounds; nlinarith)
  rw [Listed, keyAt, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, active, add_zero, e] at this
  exact listed_iff.1 (this _ (by simp [Option.filter, on]))
variable (tame : P.Tame) (m : c ∈ T.cells)
include tame
theorem Tame.range (m : c ∈ T.cells) {n} (lt : n < g) (u : x ∈ P.active T c n) : ∀ i < pushes, 1 ≤ P.lifted x i ∧ P.lifted x i ≤ (pushOf i).count := by
  rw [active, Option.mem_def, Option.filter_eq_some_iff] at u; have on : P.On x := by simpa using u.2
  exact ((tame x (cov.inside c m _ lt x u.1).1 on.1).resolve_left (by simp [on.2])).2
theorem Tame.keyed : P.Keyed T := fun r lt c m _ e => by
  obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.1 e
  exact tame.range cov m (Nat.div_lt_of_lt_mul lt) u _ (Nat.mod_lt _ pushes_le.1)
include m
theorem Tame.whole_cast : (P.whole T c k t : 𝔽) = P.e T c.1 c.2.1 k c.2.2.1 c.2.2.2 t := by
  rw [whole, Nat.cast_sum]; refine sum_congr rfl fun n a => ?_
  have := cov.inside c m n (mem_range.1 a); revert this
  unfold active; rcases T.pair .. with _ | x <;> intro this; · simp
  obtain ⟨a, b⟩ := this x rfl
  obtain z | ⟨z, -⟩ := tame x a b <;> simp [Option.filter, On, z, b]
  exact sum_congr rfl fun i h => by rw [far_cast (mem_range.1 h)]
theorem Tame.whole_le (s : Sane) (h : L.Halved t) (two : k < 2) : P.whole T c k t ≤ 2 ^ 101 := by
  have p := pushes_le
  refine (sum_le_card_nsmul _ _ (66 * (2 ^ 64 * 2 ^ 21) + 2 ^ 64) fun n a => ?_).trans (by have := s.1; simp; omega)
  rw [mem_range] at a; cases u : P.active T c n; · simp
  refine add_le_add ((sum_le_card_nsmul _ _ _ fun i b => Nat.mul_le_mul (h.small n a i (mem_range.1 b) 0 two_pos k two).le ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using p.2))) (by split; exacts [(h.small n a 0 p.1 1 one_lt_two k two).le, zero_le])
  have f j := phi_cast P ‹_› j ▸ (phi_range _ j).2 s
  have := (tame.range cov m a u i (mem_range.1 b)).2; have := f 1; have := f 2; have := f (i + 1); obtain ⟨-, _, _, _⟩ := s
  rcases i with _ | _ | i <;> simp only [far, pushOf, KL.Far.Setting.push, KL.Far.Setting.serving] at * <;> split_ifs at * <;>
    simp only [List.map, List.sum_cons, List.sum_nil] at * <;> omega
end Pairs
end Readable.Chain
