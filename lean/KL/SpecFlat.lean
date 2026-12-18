-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecFlat.lean: one declaration, based. -/
import KL.SpecPass
namespace KL.Spec
open Finset
/-- A number, but where the list has one for the last index. -/
abbrev Level := ℤ × List ℤ
def Level.at (x : Level) (l : List ℕ) : ℤ := x.2.getD (l.getLastD 0) x.1
variable (K : Nm → Option (List ℕ × Level)) (A : Nm → Level) (v : Var) (n : ℕ)
/-! The variable v has the value n. -/
def Level.seen (x : Level) (ixs : List Ix) : Option ℤ := if x.2 = [] then x.1 else match ixs.getLast? with 
  | some (.on [u]) => if u = v then x.2.getD n x.1 else none | some (.num k) => x.2.getD k x.1
  | some (.on [u, f]) => let l := x.2.drop ((f.top + 1) * n); if u = v ∧ ∀ j ≤ f.top, l.getD j x.1 = l.getD 0 x.1 then l.getD 0 x.1
    else if f = v ∧ ∀ j ≤ u.top, x.2.getD ((f.top + 1) * j + n) x.1 = x.2.getD n x.1 then x.2.getD n x.1 else none
  | _ => none
def flatLeaf (m : Nm) (ixs : List Ix) : Option ℤ := if m.kind = .cell then ((A m).seen v n ixs).bind fun x => if x = 0 then some 0 else match ixs with | .num k :: _ => some (x / 128 ^ k % 128) | _ => none
  else (K m).bind fun q => if List.Forall₂ (· ≤ ·) (ixs.map Ix.top) q.1 then q.2.seen v n ixs else none
/-- The sum of a listed tensor. -/
def counted (u : Var) : Ex → Option ℤ
  | .leaf m [.on [y]] | .mul (.leaf m [.on [y]]) (.num 1) => (K m).bind fun q => if m.kind ≠ .cell ∧ y = u ∧ q.1 = [u.top] ∧ q.2.1 = 0 ∧ q.2.2.length ≤ u.top + 1 then some q.2.2.sum else none
  | _ => none
def Ex.flat : Var → ℕ → Ex → Option ℤ
  | _, _, .num c => c | v, n, .leaf m ixs => flatLeaf K A v n m ixs
  | v, n, .tie a b => if ∀ u ∈ a.vars ++ b.vars, u = v then some (if a.val (fun _ => n) = b.val fun _ => n then 1 else 0) else none
  | v, n, .add a b => (a.flat v n).bind fun x => (b.flat v n).map (x + ·)
  | v, n, .mul a b => let x := a.flat v n; if x = some 0 then some 0 else let y := b.flat v n; if y = some 0 then some 0 else x.bind fun x => y.map (x * ·)
  | v, n, .sum u (.mul (.tie p q) a) => if u ≠ v ∧ p = var u ∧ u ∉ q.vars ∧ q.most ≤ u.top then (a.flat v n).elim (if ∀ y ∈ q.vars, y = v then a.flat u (q.val fun _ => n) else none) some else none
  | v, n, .sum u a => if u = v then none else (a.flat v n).elim (if u.top < 512 ∧ ∀ k ≤ u.top, (a.flat u k).isSome then some (∑ k ∈ range (u.top + 1), (a.flat u k).getD 0) else counted K u a) fun x => some ((u.top + 1 : ℕ) * x)
/-- The rule that a listed tensor has bits. -/
def bitty : Ex → Bool
  | .add (.leaf m [.on [u]]) (.mul (.num (-1)) (.mul (.leaf x [.on [y]]) (.leaf x' [.on [y']]))) => (x = m ∧ y = u ∧ x' = m ∧ y' = u) ∧ m.kind ≠ .cell ∧ ∃ q ∈ K m, q.1 = [u.top] ∧ q.2.1 = 0 ∧ ∀ y ∈ q.2.2, y = 0 ∨ y = 1 | _ => false
/-- A short axis may be gone through. -/
def Ex.always (a : Ex) (lo hi : ℤ) : Bool := (lo ≤ 0 ∧ 0 ≤ hi) ∧ bitty K a ∨ ∃ v ∈ (⟨0, 99⟩ : Var) :: a.free, v.top < 512 ∧ ∀ n ≤ v.top, ∃ x ∈ a.flat K A v n, lo ≤ x ∧ x ≤ hi
def Rules.flat (R : Rules) : Bool := R.zero.all (·.always K A 0 0) ∧ R.bits = [] ∧ R.within.all fun q => if q.1.kind = .cell then q.2.2.1 ≤ 0 ∧ (127 ≤ q.2.2.2 ∨ A q.1 = (0, []) ∧ 0 ≤ q.2.2.2) else (Ex.leaf q.1 q.2.1).always K A q.2.2.1 q.2.2.2
def inLimbs (W : World) : World := fun m l => if m.kind = .cell then (A m).at l / 128 ^ l.headD 0 % 128 else W m l
variable {K A v} {W : World}
theorem Level.seen_eq {x : Level} {ixs y} {e : Env} (he : Ok e) (s : x.seen v (e v) ixs = some y) : x.at (vals e ixs) = y := by
  unfold seen at s; split at s
  · cases s; simp [Level.at, *]
  split at s <;> (try dsimp only at s) <;> (try split_ifs at s) <;> cases s <;> obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 ‹_›
  iterate 2 simp [Level.at, vals, *]
  all_goals rename_i c _; rw [← c.2 _ (he _)]; simp [Level.at, vals, c.1]
variable (h : ∀ m q, K m = some q → ∀ l, List.Forall₂ (· ≤ ·) l q.1 → W m l = q.2.at l)
include h
theorem counted_eq {u a x e} (s : counted K u a = some x) : (Ex.sum u a).val (inLimbs A W) e = x := by
  unfold counted at s; split at s <;> try cases s
  all_goals
    obtain ⟨⟨_, _, l⟩, k, s⟩ := Option.bind_eq_some_iff.1 s; split_ifs at s with c; cases s; obtain ⟨c, rfl, rfl, rfl, n⟩ := c
    refine (sum_congr rfl (g := (l.getD · 0)) fun i m => by simpa [Ex.val, inLimbs, c, Level.at] using h _ _ k [i] (by simpa [Nat.lt_succ_iff] using m)).trans ?_
    rw [← sum_subset (range_subset_range.2 n) fun i _ m => List.getD_eq_default _ _ (by simpa using m), sum_range]; simp
theorem Ex.flat_eq : ∀ (a : Ex) {v x} {e : Env}, a.flat K A v (e v) = some x → Ok e → a.val (inLimbs A W) e = x
  | .num _, v, _, _, s, _ => Option.some.inj s
  | .leaf m ixs, v, _, e, s, he => by
    simp only [flat, flatLeaf] at s; simp only [val, inLimbs]; split_ifs at s ⊢ <;> obtain ⟨q, a, s⟩ := Option.bind_eq_some_iff.1 s
    · rw [Level.seen_eq he a]; split at s; exacts [by cases s; simp [*], by split at s <;> cases s; rfl]
    · split_ifs at s with c; exact (h m q a _ (vals_le he c)).trans (Level.seen_eq he s)
  | .tie a b, v, _, e, s, _ => by
    rw [flat] at s; split at s <;> cases s
    rename_i c; rw [val, a.congr (e' := fun _ => e v) fun u m => congrArg e (c u (List.mem_append_left _ m)), b.congr (e' := fun _ => e v) fun u m => congrArg e (c u (List.mem_append_right _ m))]
  | .add a b, v, _, _, s, he => by
    obtain ⟨_, p, s⟩ := Option.bind_eq_some_iff.1 s; obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 s
    simp only [val, a.flat_eq p he, b.flat_eq q he]
  | .mul a b, v, _, _, s, he => by
    simp only [flat] at s; split_ifs at s with c d
    · cases s; exact mul_eq_zero_of_left (a.flat_eq c he) _
    · cases s; exact mul_eq_zero_of_right _ (b.flat_eq d he)
    obtain ⟨_, p, s⟩ := Option.bind_eq_some_iff.1 s; obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 s
    simp only [val, a.flat_eq p he, b.flat_eq q he]
  | .sum u a, v, x, e, s, he => by
    by_cases t : ∃ p q b, a = .mul (.tie p q) b
    · obtain ⟨p, q, b, rfl⟩ := t
      rw [flat] at s; split at s <;> rename_i c; swap; · cases s
      refine (sum_congr rfl (g := fun i => if i = q.val e then x else 0) fun i m => ?_).trans (by simp [Nat.lt_succ_of_le ((q.val_le he).trans c.2.2.2)])
      have k := he.update (Nat.le_of_lt_succ (mem_range.1 m))
      rw [val, val, c.2.1, q.congr (e' := e) fun y m => Function.update_of_ne (ne_of_mem_of_not_mem m c.2.2.1) .., val_var, Function.update_self]; split_ifs with z; swap; · simp
      cases r : b.flat K A v (e v) <;> simp only [r, Option.elim] at s
      · split_ifs at s with y; rw [one_mul, b.flat_eq (v := u) (by rwa [Function.update_self, z, q.congr (e' := fun _ => e v) fun u m => congrArg e (y u m)]) k]
      rw [one_mul, b.flat_eq (x := x) (by rwa [Function.update_of_ne c.1.symm, r]) k]
    rw [flat.eq_7 _ _ _ _ _ _ fun p q b z => t ⟨p, q, b, z⟩] at s; split at s; · cases s
    cases p : a.flat K A v (e v) <;> simp only [p, Option.elim] at s
    · split at s; swap; · exact counted_eq h s
      cases s; rename_i c; exact sum_congr rfl fun i m => have m := Nat.le_of_lt_succ (mem_range.1 m); a.flat_eq (v := u) (by rw [Function.update_self]; exact (Option.some_get (c.2 i m)).symm.trans (congrArg _ (Option.get_eq_getD _))) (he.update m)
    cases s
    exact (sum_congr rfl fun i m => a.flat_eq (by rwa [Function.update_of_ne (Ne.symm ‹_›)]) (he.update (Nat.le_of_lt_succ (mem_range.1 m)))).trans (by simp)
theorem Ex.always_le {a : Ex} {lo hi e} (c : a.always K A lo hi) (he : Ok e) : lo ≤ a.val (inLimbs A W) e ∧ a.val (inLimbs A W) e ≤ hi := by
  obtain ⟨r, c⟩ | ⟨v, _, _, c⟩ := of_decide_eq_true c; swap; · exact let ⟨_, s, r⟩ := c _ (he v); a.flat_eq h s he ▸ r
  unfold bitty at c; split at c <;> try cases c
  rename_i u _; obtain ⟨⟨rfl, rfl, rfl, rfl⟩, n, ⟨_, _, l⟩, k, rfl, rfl, b⟩ := of_decide_eq_true c
  have := h _ _ k [e u] (.cons (he u) .nil)
  have z : l.getD (e u) 0 = 0 ∨ l.getD (e u) 0 = 1 := by rw [List.getD_eq_getElem?_getD]; cases g : l[e u]?; exacts [.inl rfl, b _ (List.mem_of_getElem? g)]
  rcases z with z | z <;> simpa [Ex.val, inLimbs, n, this.trans z] using r
theorem Rules.flat_passes {R : Rules} {D} (b : Based D W) (hD : ∀ q ∈ D, q.1.kind ≠ .cell) (c : R.flat K A) : R.Passes D W.weights := by
  obtain ⟨z, t, w⟩ := of_decide_eq_true c
  refine ⟨inLimbs A W, ⟨fun n l => ?_, fun q m l hl => (if_neg (hD q m)).trans (b.data q m l hl)⟩, rfl, fun e he => ⟨fun a m => ?_, t ▸ nofun, fun q m => ?_⟩⟩
  · unfold inLimbs; split_ifs; exacts [by rw [prime_val, abs_of_nonneg] <;> omega, b.small ..]
  · exact have := Ex.always_le h (List.all_eq_true.1 z a m) he; this.1.antisymm this.2 ▸ dvd_zero _
  have := List.all_eq_true.1 w q m
  split_ifs at this with k
  exacts [by obtain ⟨a, b | b⟩ := of_decide_eq_true this <;> rw [inLimbs, if_pos k]; exacts [by omega, by simp [Level.at, a, b]], Ex.always_le h this he]
omit h
theorem based {D : Data} (small : ∀ n l, 2 * |W n l| < prime) (hD : ∀ q ∈ D, q.1.kind = .data) (one : (D.map (·.1)).Nodup) (le : ∀ q ∈ D, ∀ l, |q.2.2 l| ≤ 2 ^ 126) : ∃ V, Based D V ∧ V.weights = W.weights := by
  refine ⟨fun n l => if n.kind = .data then ((D.find? (·.1 = n)).map (·.2.2 l)).getD 0 else W n l, ⟨fun n l => ?_, fun q m l hl => ?_⟩, rfl⟩
  · split_ifs; swap; · exact small ..
    cases f : D.find? (·.1 = n) <;> simp only [Option.map, Option.getD, prime_val]
    exacts [by decide, by have := le _ (List.mem_of_find?_eq_some f) l; omega]
  · obtain ⟨q', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = q.1).2 ⟨q, m, by simp⟩)
    obtain rfl : q' = q := List.inj_on_of_nodup_map one (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)
    simp [hD _ m, f]
end KL.Spec
