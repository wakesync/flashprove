-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Sparse.lean: laws on public data, whose sums run over a map's rows or columns. -/
import KL.SceneOk
namespace KL.Even
open Finset Function RulesKit
/-- The values of these variables at which their number is j. -/
def solve : List Var → ℕ → Env → Option Env
  | [], j, e => if j = 0 then some e else none
  | v :: vs, j, e => let n := volume (tops vs); if j / n ≤ v.top then solve vs (j % n) (update e v (j / n)) else none
def tally (a : Array ℕ) (m : ℕ) (k : ℕ) : Array ℕ := k.fold (fun i _ h => h.modify (a.getD i 0) (· + 1)) (.replicate (m + 1) 0)
def hotOf (pub : Public) (id : ℕ) : Option (ℕ × ℕ × Array ℕ) := pub[id]?.bind (·.hot.map (·.1))
def mapAt (pub : Public) (bound : List Var) : Factor → Option (Aff × Array ℕ)
  | (.leaf id, [a, b]) => if b = radix bound ∧ ∀ v ∈ bound, v ∉ a.vars then (hotOf pub id).map fun h => (a, h.2.2) else none
  | _ => none
def termS (pub : Public) (t : Term) : Option (Env → ℤ) := match t.fs.findSome? (mapAt pub t.bound), t with
  | some q, _ => if t.bound.Nodup then (termZ pub { t with bound := [] }).map fun g e => (solve t.bound (q.2.getD (q.1.val e) 0) e).elim 0 g else none
  | none, ⟨c, [v], [(.leaf id, [a, b])]⟩ => (hotOf pub id).bind fun h => if a = var v ∧ v ∉ b.vars ∧ v.top ≤ h.1 then
      let n := tally h.2.2 h.2.1 (v.top + 1); some fun e => c * n.getD (b.val e) 0 else none
  | none, _ => termZ pub t
def sparse (pub : Public) (m : ℕ) (c : Claim) : Bool := let vs := (c.terms.flatMap Term.free).eraseDups
  (c.pending = [] ∧ names c.terms = []) ∧ (∃ t ∈ c.terms, t.bound ≠ []) ∧ volume (tops vs) ≤ 2 ^ 24 ∧ (c.terms.mapM (termS pub)).any fun l => allEnv vs (fun e => (l.map (· e)).sum % (m : ℤ) = 0) fun _ => 0
/-- **The check**: claims with sums. -/
def dataLaw (pub : Public) (m : ℕ) (L : Law) : Bool := L.gives.debts = [] ∧ L.gives.claims.all (sparse pub m)
/-- A map has bits. -/
def mapWithin (pub : Public) (a : ℕ) (s : List ℕ) (lo hi : ℤ) : Bool := (hotOf pub a).isSome ∧ s.length = 2 ∧ lo ≤ 0 ∧ 1 ≤ hi

theorem sum_solve {R : Type} [AddCommMonoid R] {vs : List Var} (nd : vs.Nodup) (g : Env → R) : ∀ j e, Ok e →
    sumOver vs (fun e => if (radix vs).val e = j then g e else 0) e = (solve vs j e).elim 0 g := by
  induction vs with
  | nil => intro j e _; by_cases h : j = 0 <;> simp [solve, radix, h, eq_comm]
  | cons v vs ih =>
    intro j e he
    have pos : 0 < volume (tops vs) := (Nat.zero_le _).trans_lt (flat_lt (In.env he vs))
    have one i (hi : i ≤ v.top) : sumOver vs (fun e => if (radix (v :: vs)).val e = j then g e else 0) (update e v i) =
        if i = j / volume (tops vs) then (solve vs (j % volume (tops vs)) (update e v i)).elim 0 g else 0 := by
      rw [← ih nd.of_cons _ _ (he.update hi)]
      have key e' (o : Ok e') (same : ∀ u ∉ vs, e' u = update e v i u) : (radix (v :: vs)).val e' = j ↔ i = j / volume (tops vs) ∧ (radix vs).val e' = j % volume (tops vs) := by
        have lt : (radix vs).val e' < volume (tops vs) := val_radix e' vs ▸ flat_lt (In.env o vs)
        have : (radix (v :: vs)).val e' = volume (tops vs) * i + (radix vs).val e' := by
          rw [val_radix, val_radix, List.map_cons, same v (List.nodup_cons.1 nd).1, update_self, tops_cons, flat, mul_comm]
        rw [this]
        exact ⟨fun h => by rw [← h, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; exact ⟨rfl, rfl⟩, fun h => by rw [h.1, h.2, Nat.div_add_mod]⟩
      split
      · exact sumOver_congr _ (he.update hi) fun e' o s => if_congr ((key e' o s).trans (and_iff_right ‹_›)) rfl rfl
      · exact sumOver_eq_zero _ (he.update hi) fun e' o s => if_neg fun h => ‹¬ _› ((key e' o s).1 h).1
    rw [sumOver, sum_congr rfl fun i hi => one i (mem_range_succ_iff.1 hi), sum_ite_eq', solve]
    simp only [mem_range_succ_iff]; split <;> rfl
theorem tally_get (a : Array ℕ) (m j : ℕ) : ∀ k, (tally a m k).size = m + 1 ∧ (tally a m k).getD j 0 = ∑ i ∈ range k, if j ≤ m ∧ j = a.getD i 0 then 1 else 0
  | 0 => ⟨by simp [tally], by simp [tally, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl⟩
  | k + 1 => by
    obtain ⟨s, h⟩ := tally_get a m j k
    rw [tally, Nat.fold_succ, ← tally, sum_range_succ, ← h]
    refine ⟨by simpa using s, ?_⟩
    clear h
    generalize a.getD k 0 = x, tally a m k = b at s ⊢
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases le : j ≤ m
    · rw [Array.getElem?_eq_getElem (by omega)]; split <;> rename_i c <;> simp [le, c, eq_comm (a := j)]
    · rw [Array.getElem?_eq_none (by omega)]; simp [le]
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {pub : Public} {e : Env}
theorem hot_at (hp : Pub σ pub) {id h} (k : hotOf pub id = some h) (x y) : σ id [x, y] = if (x ≤ h.1 ∧ y ≤ h.2.1) ∧ y = h.2.2.getD x 0 then 1 else 0 := by
  obtain ⟨f, a, b⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 b
  simp only [hp _ _ a, u.2]; split <;> simp
theorem termS_val (hp : Pub σ pub) {t g} (h : termS pub t = some g) (he : Ok e) : t.val σ 0 e = g e := by
  unfold termS at h; split at h
  · rename_i t _ _ q found
    obtain ⟨nd, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨f, m, found⟩ := List.exists_of_findSome?_eq_some found
    unfold mapAt at found; split at found; swap; · cases found
    obtain ⟨⟨rfl, free⟩, got⟩ := Option.ite_none_right_eq_some.1 found
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 got
    have all e' : (t.coef : ZMod p) * prodF σ 0 t.fs e' = u e' := termZ_val (e := e') hp hu
    beta_reduce
    rw [Term.val, ← sumOver_mul, show ∀ o : Option Env, ((o.elim 0 u : ℤ) : ZMod p) = o.elim 0 fun e => (u e : ZMod p) from fun o => by cases o <;> simp, ← sum_solve nd _ _ _ he]
    refine sumOver_congr _ he fun e' _ same => ?_
    split; · exact all e'
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.2 ⟨_, m, ?_⟩))
    rw [Head.val_leaf, List.map_cons, List.map_singleton, hot_at hp hx, if_neg fun c => ‹¬ _› (c.2.trans (by rw [Aff.congr _ fun v y => same v fun z => free v z y]))]
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨rfl, free, le⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    beta_reduce
    rw [val_bound, (tally_get ..).2]
    push_cast
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    simp [hot_at hp hx, Aff.val_update _ free, (mem_range_succ_iff.1 hi).trans le]
  · exact termZ_val hp h
theorem dataLaw_ok (hp : Pub σ pub) {L} (h : dataLaw pub p L) {G : Ground p} : L.gives.Holds G σ 0 0 := by
  simp only [dataLaw, sparse, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
  refine ⟨fun c m e he r _ => ?_, by simp [h.1]⟩
  obtain ⟨⟨flat, plain⟩, -, -, l, a, b⟩ := h.2 c m
  obtain ⟨y, o, zero, d⟩ := allEnv_ok he _ _ ok_zero b
  have rel := mapM_rel a
  rw [flat, cube, sumT_congr (e' := y) (ρ' := 0) _ (fun _ _ => rfl) (by simp [plain]) fun t ht v hv => (d v (.inl (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, ht, hv⟩)))).symm,
    show sumT σ y c.terms 0 = ((l.map (· y)).sum : ℤ) by
      generalize c.terms = ts at rel; clear * - rel hp o
      induction rel with
      | nil => simp
      | cons h _ ih => simp [ih, termS_val hp h o]]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero (of_decide_eq_true zero))
theorem mapWithin_ok (hp : Pub σ pub) {a s lo hi} (h : mapWithin pub a s lo hi) : withinF (σ a) s lo hi := fun l hl => by
  obtain ⟨x, two, low, high⟩ := of_decide_eq_true h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 x
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 (hl.length_eq.trans two)
  rw [hot_at hp hx]; split
  exacts [⟨1, by omega, high, by simp⟩, ⟨0, low, by omega, by simp⟩]
end KL.Even
