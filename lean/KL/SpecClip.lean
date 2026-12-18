-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecClip.lean: honest values are cut to 0 where they are dead, and so meet the rules on the rooms. -/
import KL.SpecMask
namespace KL.Spec
open Finset Function
variable {N : Nm → Prop} {W W' : World} {e : Env}

theorem Fills.clip (alive : Nm → List ℕ → Prop) {P Q : World → Prop} (h : Fills N P)
    (k : ∀ W W', (∀ m l, (N m → alive m l) → W' m l = W m l) → (∀ m l, N m → ¬ alive m l → W' m l = 0) → ((∀ m l, 2 * |W' m l| < prime) → ∀ m l, 2 * |W m l| < prime) → P W → Q W') : Fills N Q := by
  classical
  obtain ⟨V, small, h⟩ := h
  refine ⟨fun m l => if alive m l then V m l else 0, fun m l => by dsimp only; split_ifs; exacts [small m l, by simp [prime]], fun W' same => k (fun m => if N m then V m else W' m) W' (fun m l a => ?_)
    (fun m l a b => by rw [same m a]; exact if_neg b) (fun s m l => by split_ifs; exacts [small m l, s m l]) (h _ fun m a => if_pos a)⟩
  by_cases c : N m; exacts [by rw [same m c, if_pos c]; exact if_pos (a c), by rw [if_neg c]]
/-- For a cut tensor: the tensor of its switch, and from the last index back the mask of each index that has one. Masks and switches are read in w. -/
abbrev Marks := Nm → Option (Nm × List (Option Nm))
def Marks.alive (M : Marks) (w : Nm → List ℕ → ℤ) (m : Nm) (l : List ℕ) : Prop := ∀ q ∈ M m, w q.1 [0] ≠ 0 ∧ ∀ x ∈ q.2.zip l.reverse, ∀ k ∈ x.1, w k [x.2] ≠ 0
/-- Each cut tensor is read under factors that are 0 where it is dead. -/
def Marks.covers (M : Marks) : List (Nm × Option Var) → Ex → Bool
  | up, .leaf m ixs => (M m).all fun q => (q.1, none) ∈ up ∧ (q.2.zip ixs.reverse).all fun x => x.1.all fun k => match x.2 with | .on [v] => (k, some v) ∈ up | _ => false
  | up, .add a b => covers M up a ∧ covers M up b
  | up, .mul a b => covers M up a ∧ covers M (match a with | .leaf k [.num 0] => (k, none) :: up | .leaf k [.on [v]] => (k, some v) :: up | _ => up) b
  | up, .sum v a => covers M (up.filter (·.2 ≠ some v)) a
  | _, _ => true
variable {M : Marks} (same : ∀ m l, M.alive W m l → W' m l = W m l)
include same
theorem Marks.val_covered : ∀ (a : Ex) {up e}, M.covers up a → (∀ x ∈ up, W x.1 [x.2.elim 0 e] ≠ 0) → a.val W' e = a.val W e
  | .num _, _, _, _, _ | .tie .., _, _, _, _ => rfl
  | .add a b, _, _, c, h => by simp only [Ex.val, val_covered a (of_decide_eq_true c).1 h, val_covered b (of_decide_eq_true c).2 h]
  | .sum v a, _, _, c, h => sum_congr rfl fun i _ => val_covered a c fun x m => by
    obtain ⟨m, k⟩ := List.mem_filter.1 m; have := h x m
    obtain ⟨_, _ | u⟩ := x; exacts [this, by rwa [Option.elim, update_of_ne (by simpa using k)]]
  | .mul a b, up, e, c, h => by
    obtain ⟨c, d⟩ := of_decide_eq_true c
    rw [Ex.val, Ex.val, val_covered a c h]
    by_cases z : a.val W e = 0; · simp [z]
    rw [val_covered b d ?_]
    split <;> first | exact h | exact List.forall_mem_cons.2 ⟨by simpa using z, h⟩
  | .leaf m ixs, up, e, c, h => same _ _ fun q k => by
    obtain ⟨a, b⟩ := of_decide_eq_true ((Option.all_eq_true ..).1 c q k)
    refine ⟨h _ a, fun x y j z => ?_⟩
    rw [vals, ← List.map_reverse, List.zip_map_right] at y
    obtain ⟨x, y', rfl⟩ := List.mem_map.1 y
    have := (Option.all_eq_true ..).1 (List.all_eq_true.1 b x y') j z
    split at this; swap; · cases this
    rename_i v u; simpa [u] using h _ (of_decide_eq_true this)
omit same
namespace Masks
variable (K : Masks) (M : Marks) (g : Nm)
/-- The tensor is cut by the switch g and by the masks of its axes. -/
def marked (m : Nm) (ixs : List Ix) : Bool := (M m).any fun q => q.1 = g ∧ ∀ v ∈ (Ex.leaf m ixs).free, ∀ x ∈ K.find v, (q.2.zip ixs.reverse).any fun | (k, .on [u]) => k = some x.2 ∧ u = v | _ => false
/-- Where g is on, so are the switches also. -/
def cuts (also : List Nm) (ts : List Tab) (R : Rules) : Bool := K.takes R ∧ (∀ q ∈ K.axes, M q.2 = none) ∧ M g = none ∧ (R.zero.all fun a => M.covers (also.map (·, none)) (K.live a.free (K.sums a)) ∧ (match a with | .add b _ => (K.head b).all fun q => K.marked M g q.1 q.2 | _ => true : Bool)) ∧
  ((R.bits.map (·.1) ++ ts.map (·.cell)).all fun t => K.first t.ixs ∧ K.marked M g t.table t.ixs) ∧ R.within.all fun q => (q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2) ∧ K.marked M g q.1 q.2.1
variable {K M g}
/-- **Cut values meet the rules on the rooms**, and tables are 0 where they are dead. -/
theorem hold_clip {also ts R} (c : K.cuts M g also ts R) (sw : K.switch = .leaf g [.num 0]) (same : ∀ m l, M.alive W m l → W' m l = W m l) (zero : ∀ m l, ¬ M.alive W m l → W' m l = 0)
    (h : W g [0] = 0 ∨ (W g [0] = 1 ∧ ∀ k ∈ also, W k [0] ≠ 0) ∧ ∃ n, K.Lives n W ∧ (R.to (K.sized n)).Hold W) : (Rules.all [K.rules R, {zero := ts.flatMap K.zeros}]).Hold W' := by
  simp only [cuts, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append, List.forall_mem_map] at c
  obtain ⟨tk, ax, gn, zs, ⟨bs, tb⟩, ws⟩ := c
  have free {m} (k : M m = none) (l) : W' m l = W m l := same m l (by simp [Marks.alive, k])
  have hd a b (m : .add a b ∈ R.zero) q (k : q ∈ K.head a) : K.marked M g q.1 q.2 := (Option.all_eq_true ..).1 (zs (.add a b) m).2 q k
  have sw' (e) : K.switch.val W' e = W g [0] := by rw [sw]; exact free gn _
  suffices (K.rules R).Hold W' ∧ ∀ t ∈ ts, ∀ e, Ok e → ∀ a ∈ K.zeros t, a.val W' e = 0 from .all (List.forall_mem_cons.2 ⟨this.1,
    List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_flatMap.2 fun t m a k => this.2 t m e he a k ▸ dvd_zero _, nofun, nofun⟩⟩)
  obtain off | ⟨⟨up, more⟩, n, h, k⟩ := h
  · have nil {m ixs} (k : K.marked M g m ixs) : W' m = 0 := funext fun l => zero m l fun a => let ⟨q, x, y⟩ := (Option.any_eq_true ..).1 k; (a q x).1 ((of_decide_eq_true y).1 ▸ off)
    exact ⟨hold_off (fun e _ => (sw' e).trans off) (fun a b m q k => nil (hd a b m q k)) (fun q m => nil (bs q m).2) fun q m => (ws q m).imp_right nil,
      fun t m e _ => List.forall_mem_cons.2 ⟨by simp [nil (tb t m).2], List.forall_mem_filterMap.2 fun v _ a x => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 x; simp [nil (tb t m).2]⟩⟩
  have h' : K.Lives n W' := fun q m => (h q m).imp_right fun a i hi => (free (ax q m) _).trans (a i hi)
  have dead {m ixs} (f : K.first ixs) (k : K.marked M g m ixs) (pre : List ℕ) : Dead (K.sized n) W' m (pre.map .num ++ ixs) := fun e he ⟨v, u, d⟩ => zero _ _ fun a => by
    obtain ⟨q, x, y⟩ := (Option.any_eq_true ..).1 k
    replace u : v ∈ (Ex.leaf m ixs).free := by simpa [Ex.free] using u
    cases z : K.find v; · exact absurd (he v) (not_le.2 (by rwa [(Masks.same z).1] at d))
    obtain ⟨⟨j, p⟩, b, r⟩ := List.any_eq_true.1 ((of_decide_eq_true y).2 v u _ z)
    split at r; swap; · cases r
    rename_i x' _ _ _ eq; cases eq; obtain ⟨rfl, rfl⟩ := of_decide_eq_true r
    obtain ⟨mem, rfl⟩ := found (free_known (.leaf m ixs) f _ u) z
    refine (a q x).2 (some x'.2, e x'.1) ?_ _ rfl (((h _ mem).2 _ (he _)).trans (if_neg (by simpa [sized, z] using d)))
    obtain ⟨i, b⟩ := List.getElem?_of_mem b
    rw [List.getElem?_zip_eq_some] at b
    exact List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨b.1, by
      rw [vals_append, List.reverse_append, List.getElem?_append_left (by simpa [vals] using (List.getElem?_eq_some_iff.1 b.2).1), vals, ← List.map_reverse, List.getElem?_map, b.2]; simp⟩)
  have either (m l) : W' m l = W m l ∨ W' m l = 0 := (em _).imp (same m l) (zero m l)
  have tk' := tk; simp only [takes, decide_eq_true_eq, List.all_eq_true] at tk'
  refine ⟨hold_back h' (fun e _ => (sw' e).trans up) tk (fun e he => ⟨List.forall_mem_map.2 fun a m => ?_, fun q m j hj => (either ..).elim (fun x => ((k e he).bits q m j hj).imp x.trans x.trans) .inl, List.forall_mem_map.2 fun q m =>
    (either ..).elim (fun x => x ▸ (k e he).within _ (List.mem_map_of_mem m)) fun x => x ▸ (ws q m).1⟩) (fun a b m q x => dead ?_ (hd a b m q x) []) (fun q m j => dead (bs q m).1 (bs q m).2 [j]) fun q m => ⟨(ws q m).1, dead (tk'.2.2 q m) (ws q m).2 []⟩, fun t m e he =>
      List.forall_mem_cons.2 ⟨by simp [sw', up], List.forall_mem_filterMap.2 fun v u a x => ?_⟩⟩
  · have l {W} (h : K.Lives n W) (u : K.switch.val W (K.lift n e) = 1) : (a.to (K.sized n)).val W e = (K.live a.free (K.sums a)).val W (K.lift n e) := by
      have kn := free_known a (tk'.1 a m)
      rw [live, Ex.val_mul, u, one_mul, val_live h (h.ok he) _ kn, val_sums h a (tk'.1 a m) he]; exact (if_pos fun v m => (if_pos (kn v m)).trans_le (he _)).symm
    rw [l h' ((sw' _).trans up), Marks.val_covered same _ (zs a m).1 (List.forall_mem_map.2 more), ← l h (sw ▸ up)]; exact (k e he).zero _ (List.mem_map_of_mem m)
  · have := (of_decide_eq_true (tk'.1 _ m)).1
    unfold head at x; split at x <;> simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at x <;> obtain ⟨-, rfl⟩ := x
    exacts [this, (of_decide_eq_true this).2]
  · obtain ⟨q, z, rfl⟩ := Option.map_eq_some_iff.1 x
    obtain ⟨mem, rfl⟩ := found (free_known (t.cell.plane 0) (tb t m).1 _ u) z
    simp only [Ex.val_sub, Ex.val_mul, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, (h' q mem).2 _ (he _)]
    split_ifs with l; · simp
    simpa using dead (tb t m).1 (tb t m).2 [e ⟨t.width - 1, 94⟩] e he ⟨_, u, by simpa [sized, z] using l⟩
end Masks
end KL.Spec
