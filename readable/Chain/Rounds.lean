-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of the cells, and what a round does to them (spec/LONG.md, section 6). -/
import Chain.Sieve
import Protocol.Chain.Run
import KL.ThirdLaw
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset KL Model
theorem sum_fibres {ι κ : Type} [DecidableEq κ] {s : Finset ι} {B : Finset κ} {key : ι → Option κ} (h : ∀ c ∈ s, ∀ k ∈ key c, k ∈ B)
    (f : ι → κ → Gf) : ∑ k ∈ B, ∑ c ∈ s, (if key c = some k then f c k else 0) = ∑ c ∈ s, (key c).elim 0 (f c) :=
  sum_comm.trans (sum_congr rfl fun c m => by have := h c m; cases e : key c <;> simp_all)
/-- The claim after a round is a polynomial in z. If it is 0, the claim held before. -/
theorem round_core {ι κ : Type} [DecidableEq κ] {s : Finset ι} {B : Finset κ} {key : ι → Option κ} {o : κ} {N} {spot : ℕ → κ} {u : κ → Gf}
    (keys : ∀ c ∈ s, ∀ k ∈ key c, k ∈ B.erase o) (spots : ∀ e < N, spot e ∈ B.erase o) (inj : Set.InjOn spot (range N)) (zero : o ∈ B)
    (unit : ∀ k, u k ≠ 0) (R) (w : ι → Gf) (h : ℕ → Gf) : ∃ D : κ → Gf,
    ((∀ k ∈ B, D k = 0) → R + ∑ c ∈ s, (if ∀ k ∈ key c, ∃ e < N, spot e = k then w c else 0) = 0) ∧ ∀ z : κ → Gf, z o = 1 →
      ∑ k ∈ B, D k * z k = R + ∑ c ∈ s, w c * (key c).elim 1 (u * z) + ∑ e ∈ range N, h e * (1 + u (spot e) * z (spot e)) := by
  refine ⟨fun k => (if k = o then R + ∑ c ∈ s, (key c).elim (w c) 0 + ∑ e ∈ range N, h e else 0) +
    u k * (∑ c ∈ s, (if key c = some k then w c else 0) + ∑ e ∈ range N, if spot e = k then h e else 0), fun all => ?_, fun z one => ?_⟩
  · dsimp only at all
    have each e (m : e ∈ range N) : h e = ∑ c ∈ s, if key c = some (spot e) then w c else 0 := by
      have p := mem_erase.1 (spots e (mem_range.1 m)); have := all _ p.2
      rw [if_neg p.1, zero_add, mul_eq_zero, sum_eq_single_of_mem e m fun _ a n => if_neg (mt (inj a m) n), if_pos rfl] at this
      exact (CharTwo.add_eq_zero.1 (this.resolve_left (unit _))).symm
    have := all o zero
    rw [if_pos rfl, sum_eq_zero (f := fun c => ite (key c = some o) _ _) fun c m => if_neg fun e => (mem_erase.1 (keys c m _ e)).1 rfl,
      sum_eq_zero (f := fun e => ite (spot e = o) _ _) fun e m => if_neg (mem_erase.1 (spots e (mem_range.1 m))).1,
      add_zero, mul_zero, add_zero, sum_congr rfl each, sum_comm, add_assoc, ← sum_add_distrib] at this
    refine (congrArg _ (sum_congr rfl fun c _ => ?_)).trans this
    rcases key c with _ | k; · simp
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.elim, Pi.zero_apply, zero_add]; split
    · obtain ⟨e, m, rfl⟩ := ‹_›; rw [← mem_range] at m
      rw [sum_eq_single_of_mem e m fun _ a n => if_neg (mt (inj a m ·.symm) n), if_pos rfl]
    · rename_i n; exact (sum_eq_zero fun e m => if_neg fun q => n ⟨e, mem_range.1 m, q.symm⟩).symm
  · have a := sum_fibres (B := B) (fun c m k e => mem_of_mem_erase (keys c m k e)) fun c k => u k * w c * z k
    have b := sum_fibres (B := B) (s := range N) (key := fun e => some (spot e))
      (fun e m k q => mem_of_mem_erase (Option.some.inj q ▸ spots e (mem_range.1 m))) fun e k => u k * h e * z k
    simp only [Option.some.injEq, Option.elim] at b
    simp only [add_mul, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, a, b, sum_ite_eq', zero, if_true, one,
      mul_one]
    rw [show ∑ c ∈ s, w c * (key c).elim 1 (u * z) = ∑ c ∈ s, (key c).elim (w c) 0 + ∑ c ∈ s, (key c).elim 0 fun k => u k * w c * z k from
      (sum_congr rfl fun c _ => by cases key c <;> simp [mul_left_comm, mul_assoc]).trans sum_add_distrib]
    simp only [mul_left_comm (h _), mul_assoc]; ring

variable [M : Far]
/-- The logarithms of the bases, the limbs, and t and t' by the round pushes x m + i. -/
structure Logs where (base : ℕ → ZMod ell) (limbs : Direct.Values) (t : ℕ → ℕ → ZMod ell)
def Sane : Prop := g ≤ 512 ∧ M.setting.first ≤ 2 ^ 18 ∧ M.setting.second ≤ 2 ^ 17 ∧ M.setting.offset ≤ 2 ^ 18
abbrev rounds : ℕ := pushes * g
/-- Class, and label plus lift, of entry e of a table. -/
def spotOf (i e : ℕ) : ℕ × ℕ := let x := pushOf i; if e < x.labels then (0, x.lift + e) else (1, x.lift + (e - x.labels))
namespace Logs
variable (L L' : Logs) (r : ℕ)
def undo (n : ℕ) : ZMod ell := let i := r % pushes
  if i = 0 then -∑ k ∈ range 3, if n / 256 < curves.flatten.length then
    L.base k * (L.limbs [r / pushes, n / 256, k]).val * KL.Far.curve.getD (n % 256) 0 else 0
  else L.t (r - i + served i) 0 * if n < (pushOf i).labels then (pushOf i).phi n else 0
def undoAt (k : ℕ × ℕ) : ZMod ell := let lift := (pushOf (r % pushes)).lift; if k.1 = 0 ∧ lift ≤ k.2 then L.undo r (k.2 - lift) else 0
/-- The logarithm of a round's factor. -/
def factor (k : ℕ × ℕ) : ZMod ell := L.undoAt r k + (k.2 * L.t r 0 + k.1 * L.t r 1)
/-- What the table h of round r adds. -/
def adds (h : ℕ → Gf) : Gf := ∑ e ∈ range (lengths (r % pushes)).sum, h e * (1 + .exp (L.factor r (spotOf (r % pushes) e)))
def Upto : Prop := L'.base = L.base ∧ L'.limbs = L.limbs ∧ ∀ ρ < r, L'.t ρ = L.t ρ
variable {L L' r}
theorem Upto.undoAt (h : L.Upto L' r) {ρ} (le : ρ ≤ r) : L'.undoAt ρ = L.undoAt ρ := by
  unfold Logs.undoAt undo; rw [h.1, h.2.1]; by_cases z : ρ % pushes = 0; · simp only [z, if_true]
  have := Nat.mod_le ρ pushes
  dsimp only; rw [h.2.2 _ (by unfold served; split <;> omega)]
theorem Upto.factor (h : L.Upto L' r) {ρ} (lt : ρ < r) : L'.factor ρ = L.factor ρ := by unfold Logs.factor; rw [h.undoAt lt.le, h.2.2 ρ lt]
theorem Upto.adds (h : L.Upto L' r) {ρ} (lt : ρ < r) : L'.adds ρ = L.adds ρ := by unfold Logs.adds; rw [h.factor lt]
end Logs
def Tiling.cells (T : Tiling) : Finset Spot := range M.cards ×ˢ range units ×ˢ range T.pages ×ˢ range page
namespace Pairs
variable (P : Pairs) (T : Tiling) (L : Logs) (r : ℕ) (c : Spot)
def key (x : Pair) (i : ℕ) : ℕ × ℕ := (if i = 0 ∧ x.Later then 1 else 0, P.lifted x i)
def active (m : ℕ) : Option Pair := (T.pair c.1 c.2.1 c.2.2.1 c.2.2.2 m).filter (P.On ·)
def keyAt : Option (ℕ × ℕ) := (P.active T c (r / pushes)).map (P.key · (r % pushes))
def Listed : Prop := ∀ k ∈ P.keyAt T r c, ∃ e < (lengths (r % pushes)).sum, spotOf (r % pushes) e = k
def logAt : ZMod ell := ∑ k ∈ range 3, P.u T c.1 c.2.1 k c.2.2.1 c.2.2.2 L.limbs * L.base k + ∑ ρ ∈ range r, (P.keyAt T ρ c).elim 0 (L.factor ρ)
/-- **The state ahead of round r.** It is 0 while a label outside its table is to come. -/
def state : Gf := if ∀ ρ ∈ Ico r rounds, P.Listed T ρ c then .exp (P.logAt T L r c) else 0
variable (β : Spot → Gf)
def states : Gf := ∑ c ∈ T.cells, β c * P.state T L r c
/-- The honest table. -/
def table (e : ℕ) : Gf := ∑ c ∈ T.cells, if P.keyAt T r c = some (spotOf (r % pushes) e) then β c * P.state T L r c else 0
/-- All keys lie in their ranges. -/
def Keyed : Prop := ∀ r < rounds, ∀ c ∈ T.cells, ∀ k ∈ P.keyAt T r c, 1 ≤ k.2 ∧ k.2 ≤ (pushOf (r % pushes)).count
variable {P T L r c β} {L' : Logs}
theorem logAt_upto (h : L.Upto L' r) : P.logAt T L' r c = P.logAt T L r c := by
  rw [logAt, h.1, h.2.1, sum_congr (s₁ := range r) rfl fun ρ m => by rw [h.factor (mem_range.1 m)], logAt]
theorem state_upto (h : L.Upto L' r) : P.state T L' r = P.state T L r := funext fun _ => by rw [state, logAt_upto h, state]
theorem table_upto (h : L.Upto L' r) : P.table T L' r = P.table T L r := by unfold table; rw [state_upto h]
theorem logAt_succ : Gf.exp (P.logAt T L (r + 1) c) = .exp (P.logAt T L r c) * (P.keyAt T r c).elim 1 fun k => .exp (L.factor r k) := by
  rw [logAt, sum_range_succ _ r, ← add_assoc, Gf.exp_add, logAt]; cases P.keyAt T r c <;> simp
theorem state_now (lt : r < rounds) : P.state T L r c = if P.Listed T r c then
    if ∀ ρ ∈ Ico (r + 1) rounds, P.Listed T ρ c then .exp (P.logAt T L r c) else 0 else 0 := by
  rw [state, ← ite_and, ← Finset.insert_Ico_add_one_left_eq_Ico lt]; simp only [forall_mem_insert]; congr
theorem spot_inj (i) : Function.Injective (spotOf i) := fun a b => by unfold spotOf; dsimp only; split_ifs <;> simp <;> omega
theorem spot_le (s : Sane) {i e} (h : e < (lengths i).sum) : (spotOf i e).1 < (lengths i).length ∧ 1 ≤ (spotOf i e).2 ∧ (spotOf i e).2 ≤ (pushOf i).count := by
  obtain ⟨-, _, _, _⟩ := s; revert h
  rcases i with _ | _ | i <;> simp only [spotOf, lengths, pushOf, KL.Far.Setting.push] <;> split_ifs <;> simp at * <;> omega
/-- **A round is sound.** -/
theorem round_sound (s : Sane) (keyed : P.Keyed T) (lt : r < rounds) (R h) : let i := r % pushes; ∃ D : ℕ → ℕ → Gf,
    ((∀ a < (lengths i).length, ∀ n ≤ (pushOf i).count, D a n = 0) → R + P.states T L r β = 0) ∧ ∀ L', L.Upto L' r →
      ∑ a ∈ range (lengths i).length, ∑ n ∈ range ((pushOf i).count + 1), D a n * (Gf.exp (L'.t r 0) ^ n * Gf.exp (L'.t r 1) ^ a) =
        R + P.states T L' (r + 1) β + L'.adds r h := by
  intro i
  obtain ⟨D, a, b⟩ := round_core (s := T.cells) (B := range (lengths i).length ×ˢ range ((pushOf i).count + 1)) (key := P.keyAt T r) (o := 0)
    (N := (lengths i).sum) (spot := spotOf i) (u := fun k => .exp (L.undoAt r k)) (fun c m k e => by
      have := keyed r lt c m k e; obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
      simp only [key, lengths, i, mem_erase, mem_product, mem_range, Prod.ext_iff, ne_eq] at *; split_ifs <;> simp <;> omega)
    (fun e m => by have := spot_le s m; simp [Prod.ext_iff]; omega) (spot_inj i).injOn (by simp only [lengths]; split <;> simp)
    (fun _ => Gf.exp_ne _) R (fun c => β c * if ∀ ρ ∈ Ico (r + 1) rounds, P.Listed T ρ c then .exp (P.logAt T L r c) else 0) h
  refine ⟨fun x y => D (x, y), fun z => (congrArg _ (sum_congr rfl fun c _ => ?_)).trans (a fun k m => by simp at m; exact z _ m.1 _ (by omega)),
    fun L' u => (sum_product' ..).symm.trans ((b (fun k => Gf.exp (L'.t r 0) ^ k.2 * Gf.exp (L'.t r 1) ^ k.1) (by simp)).trans ?_)⟩
  · rw [state_now lt, mul_ite, mul_zero]; exact if_congr .rfl rfl rfl
  simp only [states, state, Logs.adds, logAt_succ, Logs.factor, Gf.exp_add, Gf.exp_mul, u.undoAt le_rfl, logAt_upto u, mul_assoc, ite_mul, zero_mul]
  rfl
/-- **A round is complete.** -/
theorem round_honest (lt : r < rounds) (all : ∀ c ∈ T.cells, P.Listed T r c) :
    P.states T L r β = P.states T L (r + 1) β + L.adds r (P.table T L r β) := by
  simp only [Logs.adds, table, sum_mul, states]; rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun c m => ?_
  have e : P.state T L (r + 1) c = P.state T L r c * (P.keyAt T r c).elim 1 fun k => .exp (L.factor r k) := by
    rw [state_now lt, if_pos (all c m), state, logAt_succ, ite_mul, zero_mul]; congr
  rw [e]; cases q : P.keyAt T r c; · simp
  obtain ⟨e, m, rfl⟩ := all c m _ q
  simp only [Option.some.injEq, (spot_inj _).eq_iff, ite_mul, zero_mul, sum_ite_eq, mem_range, m, if_true, Option.elim]
  rw [mul_add, ← mul_assoc, add_left_comm, CharTwo.add_self_eq_zero, add_zero, mul_one]
end Pairs
end Readable.Chain
