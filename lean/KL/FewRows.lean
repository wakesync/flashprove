-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FewRows.lean: sums of terms on a given word with few rows, at all indices. -/
import KL.Sums
namespace KL
open Finset Function
def Aff.put (v : Var) (i : ℕ) (a : Aff) : Aff := ⟨a.c + a.weight v * i, a.ms.filter (·.2 ≠ v)⟩
theorem Aff.val_put (e : Env) (v i) (a : Aff) : (a.put v i).val e + a.weight v * e v = a.val e + a.weight v * i := by
  obtain ⟨c, ms⟩ := a
  simp only [put, val, weight]
  induction ms with
  | nil => simp
  | cons m ms ih => by_cases h : m.2 = v <;> simp [h, add_mul] at ih ⊢ <;> omega
/-- A row, with so many words each at the start of every stride. -/
structure FewRows where
  (first width : ℕ) (all : Array ℤ) (stride each : ℕ := width)
namespace FewRows
variable (w : FewRows)
def last : ℕ := w.first + 1
def entry (l : List ℕ) : ℤ := let r := l.getD 1 0; let c := l.getD 0 0
  if l.length = 2 ∧ w.first ≤ r ∧ r ≤ w.last ∧ l.getD 0 0 < w.width then if r = w.first ∧ c % w.stride < w.each then w.all.getD (w.each * (c / w.stride) + c % w.stride) 0 else 0 else 0
/-- The factor's value, if it is the same at all indices. -/
def fixed : Factor → Option ℤ
  | (.tie 0, [a, b]) => if a.most < b.c ∨ b.most < a.c then some 0 else if a.ms = [] ∧ b.ms = [] then some 1 else none
  | (.leaf _, [a, b]) => if b.most < w.first ∨ w.last < b.c then some 0 else if a.ms = [] ∧ b.ms = [] then some (w.entry [a.c, b.c]) else none
  | _ => none
def settle : List Factor → ℤ → ℤ × List Factor
  | [], c => (c, [])
  | f :: fs, c => match w.fixed f with | some x => if x = 0 then (0, []) else settle fs (c * x) | none => let r := settle fs c; (r.1, f :: r.2)
def narrow (v : Var) (a b : Aff) (r : ℕ × ℕ) : ℕ × ℕ := let k := a.weight v; let x := a.put v 0
  if k = 0 then r else (max r.1 ((b.c - x.most + k - 1) / k), min r.2 ((b.most + k - x.c) / k))
/-- The values of v that the ties leave, from the first to below the second. -/
def window (v : Var) : List Factor → ℕ × ℕ
  | [] => (0, v.top + 1) | (.tie 0, [a, b]) :: fs => narrow v a b (narrow v b a (window v fs)) | _ :: fs => window v fs
/-- Untrusted: first what is pinned, then a bit that a leaf alone depends on, then what most leaves and ties read, and last the wider side of a tie. -/
def next (vs : List Var) (fs : List Factor) : Option Var := (vs.foldl (fun (b : Option (ℕ × Var)) v => let r := window v fs; let n := r.2 - r.1
  let s := if n ≤ 1 then n else fs.foldl (fun s f => let us := varsOf [f]; if s = 2 ∨ v ∉ us then s else match f with
    | (.tie _, [x, y]) => if v ∈ (if x.most + y.c < y.most + x.c then x else y).vars then s - 2 ^ 30 else s + 2 ^ 36
    | _ => if n = 2 ∧ us = [v] then 2 else s - 2 ^ 30) (2 ^ 40 + n)
  if b.all (s < ·.1) then some (s, v) else b) none).map (·.2)
abbrev Found := List (List ℕ × ℤ)
def go : ℕ → List Var → ℤ → List Factor → List Aff → Found → Option Found
  | n, vs, c, fs, key, l => let (c, fs) := w.settle fs c
    if c = 0 then l else match n, next vs fs with
      | n + 1, some v => let r := window v fs
        if v ∈ vs then (List.range' r.1 (r.2 - r.1)).foldlM (fun l i => go n (vs.erase v) c (fs.map fun f => (f.1, f.2.map (.put v i))) (key.map (.put v i)) l) l else none
      | _, _ => if vs = [] ∧ fs = [] ∧ ∀ a ∈ key, a.ms = [] then some ((key.map (·.c), c) :: l) else none
def sums (l : Found) : Std.HashMap (List ℕ) ℤ := l.foldr (fun q h => let x := h.getD q.1 0; h.insert q.1 (q.2 + x)) {}
/-- The terms add up to a number of this range. -/
def keeps (m : ℕ) (ts : List Term) (lo hi : ℤ) : Bool := let free := (ts.flatMap (·.free)).eraseDups
  (lo ≤ 0 ∧ 0 ≤ hi ∧ ∀ t ∈ ts, (free ++ t.bound).Nodup) ∧ (ts.foldlM (fun l t => w.go 99 (free ++ t.bound) t.coef t.fs (free.map var) l) []).any fun l => let h := sums l
    l.all fun q => let x := (h.getD q.1 0).bmod m; lo ≤ x ∧ x ≤ hi

variable {w} {F : Type} [CommRing F] {e : Env}
local notation "σ" => fun (_ : ℕ) l => ((entry w l : ℤ) : F)
theorem fixed_val (he : Ok e) {f x} (h : w.fixed f = some x) : f.1.val σ 0 (f.2.map (Aff.val e)) = x := by
  unfold fixed at h; split at h <;> try cases h
  all_goals rename_i a b; have := a.val_le he; have := b.val_le he; have := a.c_le e; have := b.c_le e; split_ifs at h with p q <;> cases h
  · simp [Head.val]; omega
  · simp [Head.val, Aff.val, Aff.most, q] at p ⊢; omega
  · simp [Head.val, entry]; omega
  · simp [Head.val, Aff.val, q]
theorem settle_val (he : Ok e) : ∀ fs (c : ℤ), ((w.settle fs c).1 : F) * prodF σ 0 (w.settle fs c).2 e = c * prodF σ 0 fs e
  | [], _ => rfl
  | f :: fs, c => by
    rw [settle]; split
    · rw [prodF_cons, fixed_val he ‹_›]; split_ifs with z; exacts [by simp [z], by rw [settle_val he]; push_cast; ring]
    · simp only [prodF_cons]; rw [mul_left_comm, settle_val he]; ring
theorem narrow_has (he : Ok e) {v a b} {r : ℕ × ℕ} (h : Aff.val e a = b.val e) (m : r.1 ≤ e v ∧ e v < r.2) : (narrow v a b r).1 ≤ e v ∧ e v < (narrow v a b r).2 := by
  have := a.val_put e v 0; have := (a.put v 0).val_le he; have := (a.put v 0).c_le e; have := b.val_le he; have := b.c_le e
  unfold narrow; dsimp only; split_ifs with k; · exact m
  replace k := Nat.pos_of_ne_zero k
  exact ⟨max_le m.1 (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))), lt_min m.2 ((Nat.le_div_iff_mul_le k).2 (by rw [Nat.succ_mul, mul_comm]; omega))⟩
theorem window_has (he : Ok e) (v) (fs) (h : prodF σ 0 fs e ≠ 0) : (window v fs).1 ≤ e v ∧ e v < (window v fs).2 := by
  fun_induction window v fs with
  | case1 => exact ⟨Nat.zero_le _, Nat.lt_succ_of_le (he v)⟩
  | case2 a b fs ih =>
    rw [prodF_cons] at h
    have q : a.val e = b.val e := by by_contra q; simp [Head.val, q] at h
    exact narrow_has he q (narrow_has he q.symm (ih (right_ne_zero_of_mul h)))
  | case3 f fs _ ih => rw [prodF_cons] at h; exact ih (right_ne_zero_of_mul h)
theorem window_le (v fs) : (window v fs).2 ≤ v.top + 1 := by
  have n (a b r) : (narrow v a b r).2 ≤ r.2 := by unfold narrow; dsimp only; split_ifs <;> simp
  fun_induction window v fs <;> first | rfl | assumption | exact (n ..).trans ((n ..).trans ‹_›)
def Found.at (l : Found) (k : List ℕ) : ℤ := (l.map fun q => if q.1 = k then q.2 else 0).sum
theorem fold_at {α} {g : Found → α → Option Found} {x : α → F} {k} : ∀ (as : List α) {l l'}, as.foldlM g l = some l' → (∀ a ∈ as, ∀ l l', g l a = some l' → (l'.at k : F) = x a + l.at k) → (l'.at k : F) = (as.map x).sum + l.at k
  | [], _, _, h, _ => by cases h; simp
  | a :: as, _, _, h, s => by
    obtain ⟨u, p, h⟩ := Option.bind_eq_some_iff.1 h
    rw [fold_at as h fun a m => s a (.tail _ m), s a (.head _) _ _ p]; simp; ring
theorem go_val (k) (n) : ∀ {vs c fs key l l' e}, Ok e → vs.Nodup → w.go n vs c fs key l = some l' →
    (l'.at k : F) = sumOver vs (fun e => if key.map (Aff.val e) = k then c * prodF σ 0 fs e else 0) e + l.at k := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro vs c fs key l l' e he hn h
  rw [sumOver_congr vs he fun x hx _ => by rw [← settle_val hx fs c]]
  rw [go] at h; generalize w.settle fs c = r at h ⊢; obtain ⟨c, fs⟩ := r
  dsimp only at h ⊢; split at h; · cases h; simp [*]
  split at h <;> split_ifs at h with m
  · rename_i n v _
    have out := hn.not_mem_erase (a := v); have le := window_le v fs
    rw [fold_at _ h (fun i a _ _ u => ih n n.lt_succ_self (he.update (v := v) (i := i) (by have := List.mem_range'_1.1 a; omega)) (hn.erase v) u), sumOver_perm _ (List.perm_cons_erase m), sumOver_cons,
      ← sum_subset (s₁ := Ico (window v fs).1 (window v fs).2) (fun i a => by simp at a ⊢; omega) fun i a b => sumOver_eq_zero _ (he.update (Nat.le_of_lt_succ (mem_range.1 a))) fun x hx s => by
        rw [show prodF σ 0 fs x = 0 from by_contra fun q => b (by simpa [s v out] using window_has hx v fs q)]; simp]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun i _ => sumOver_ext _ _ fun x s => ?_))
    have p (a : Aff) : (a.put v i).val x = a.val x := by simpa [s v out] using a.val_put x v i
    simp only [prodF, List.map_map, comp_def, p]
  · obtain ⟨rfl, rfl, m⟩ := m; cases h
    simp [Found.at, List.map_congr_left fun a (u : a ∈ key) => show a.val e = a.c by simp [Aff.val, m a u]]
theorem sums_at (k) : ∀ l : Found, (sums l).getD k 0 = l.at k
  | [] => by simp [sums, Found.at]
  | q :: l => by
    refine (Std.HashMap.getD_insert (m := sums l)).trans ?_
    change (if _ then q.2 + (sums l).getD _ 0 else _) = _; by_cases h : q.1 = k <;> simp [Found.at, h, sums_at]
theorem keeps_ok {p ts lo hi} (h : w.keeps p ts lo hi) (he : Ok e) : ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ sumT (fun _ l => (w.entry l : ZMod p)) e ts 0 = n := by
  obtain ⟨⟨a, b, c⟩, h⟩ := of_decide_eq_true h
  generalize (ts.flatMap (·.free)).eraseDups = free at *
  obtain ⟨l, g, h⟩ := (Option.any_eq_true ..).mp h
  have s : sumT (fun _ l => (w.entry l : ZMod p)) e ts 0 = Found.at l (free.map e) := by
    rw [fold_at ts g fun t m _ _ u => go_val _ _ he (c t m) u, show Found.at [] _ = 0 from rfl, Int.cast_zero, add_zero]
    refine congrArg List.sum (List.map_congr_left fun t m => ?_)
    have d (v) (u : v ∈ free) : v ∉ t.bound := List.disjoint_of_nodup_append (c t m) u
    rw [sumOver_append, sumOver_single (c t m).of_append_left he fun x hx _ ⟨v, u, ne⟩ => sumOver_eq_zero _ hx fun y _ s => if_neg fun q => ne (by simpa [s v (d v u)] using List.map_inj_left.1 (List.map_map.symm.trans q) v u),
      Term.val, ← sumOver_mul]
    exact sumOver_ext _ _ fun y s => (if_pos (List.map_map.trans (List.map_congr_left fun v u => by simpa using s v (d v u)))).symm
  by_cases q : ∃ x ∈ l, x.1 = free.map e
  · obtain ⟨x, m, q⟩ := q; have := of_decide_eq_true (List.all_eq_true.1 h x m)
    rw [q, sums_at] at this
    exact ⟨_, this.1, this.2, s.trans ((ZMod.intCast_eq_intCast_iff ..).2 (Int.bmod_emod ..).symm)⟩
  exact ⟨0, a, b, s.trans (congrArg _ (List.sum_eq_zero (List.forall_mem_map.2 fun x m => if_neg fun u => q ⟨x, m, u⟩)))⟩
end FewRows
end KL
