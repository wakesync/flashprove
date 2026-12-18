-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecMask.lean: rules on rooms, under masks and a switch, say the same as the rules at the live sizes (section 1). -/
import KL.SpecPass
namespace KL.Spec
open Finset Function

/-- The axes with a room and their masks, the switch of a kind, and the tensors whose rule is their definition. -/
structure Masks where
  axes : List (Var × Nm)
  switch : Ex
  stored : Nm → Bool
namespace Masks
variable (K : Masks)
/-- Axes are found by name. -/
def find (v : Var) : Option (Var × Nm) := K.axes.find? (·.1.name = v.name)
def known (v : Var) : Bool := (K.find v).all (·.1 = v)
def masked (v : Var) (a : Ex) : Ex := (K.find v).elim a fun m => .leaf m.2 [.on [v]] * a
def sums : Ex → Ex
  | .add a b => .add (sums a) (sums b) | .mul a b => .mul (sums a) (sums b) | .sum v a => .sum v (K.masked v (sums a)) | a => a
def live (vs : List Var) (a : Ex) : Ex := K.switch * vs.dedup.foldr K.masked a
def head : Ex → Option (Nm × List Ix) | .leaf n ixs | .mul (.num _) (.leaf n ixs) => if K.stored n then some (n, ixs) else none | _ => none
def rule : Ex → Ex
  | .add a b => if (K.head a).isSome ∧ b.free ⊆ a.free then K.sums a + K.live a.free (K.sums b) else K.live (a + b).free (K.sums (a + b))
  | a => K.live a.free (K.sums a)
/-- Masks are bits. -/
def squares : List Ex := K.axes.map fun q => let m := Ex.leaf q.2 [.on [q.1]]; m - m * m
def rules (R : Rules) : Rules := { R with zero := R.zero.map K.rule }
/-- A table is 0 where it is dead. -/
def dead (t : Cell) (width : ℕ) : List Ex := (List.range width).map fun k => t.plane k - K.live (t.plane k).free (t.plane k)
/-- The same, mask by mask. -/
def zeros (t : Tab) : List Ex := let x := Ex.leaf t.cell.table (.on [⟨t.width - 1, 94⟩] :: t.cell.ixs)
  (x - x * K.switch) :: (t.cell.plane 0).free.filterMap fun v => (K.find v).map fun m => x - x * .leaf m.2 [.on [v]]
def tab (t : Tab) : Tab := { t with own := K.rules t.own ++ { zero := K.dead t.cell t.width } }
/-- An axis with a room is the slowest of its run. -/
def first (ixs : List Ix) : Bool := ixs.all fun | .on (v :: vs) => K.known v ∧ vs.all (K.find · = none) | _ => true
def fine : Ex → Bool
  | .leaf _ ixs => K.first ixs | .add a b | .mul a b => fine a ∧ fine b | .sum v a => K.known v ∧ fine a | .tie a b => (a.vars ++ b.vars).all K.known | _ => true
def takes (R : Rules) : Bool := R.zero.all K.fine ∧ R.bits.all (K.first ·.1.ixs) ∧ R.within.all (K.first ·.2.1)
/-- A table's rules have no other axis with a room. -/
def under (t : Tab) : Bool := K.takes t.own ∧ K.first t.cell.ixs ∧
  ∀ a ∈ t.own.zero ++ (t.own.bits.map (·.1.plane 0) ++ t.own.within.map fun q => .leaf q.1 q.2.1), ∀ v ∈ a.free, K.find v = none ∨ v ∈ (t.cell.plane 0).free
end Masks

open Lean Elab Tactic Meta in
/-- Both sides are equal by computation, which is left to the kernel. -/
elab "computes" : tactic => liftMetaFinishingTactic fun g => do
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← mkEqRefl a)
/-! ## Other axes -/
section
variable (s : Var → Var)
def _root_.KL.Aff.to (a : Aff) : Aff := ⟨a.c, a.ms.map fun m => (m.1, s m.2)⟩
def Ix.to : Ix → Ix | .on vs => .on (vs.map s) | x => x
def Ex.to : Ex → Ex
  | .leaf n ixs => .leaf n (ixs.map (.to s)) | .tie a b => .tie (a.to s) (b.to s)
  | .add a b => .add a.to b.to | .mul a b => .mul a.to b.to | .sum v a => .sum (s v) a.to | a => a
def Cell.to (t : Cell) : Cell := ⟨t.table, t.ixs.map (.to s)⟩
def Rules.to (R : Rules) : Rules := ⟨R.zero.map (.to s), R.bits.map fun q => (q.1.to s, q.2), R.within.map fun q => (q.1, q.2.1.map (.to s), q.2.2)⟩
def Tab.to (t : Tab) : Tab := { t with cell := t.cell.to s, own := t.own.to s }
end
/-! ## Other names -/
section
variable (g : Nm → Nm)
def Ex.as : Ex → Ex | .leaf n ixs => .leaf (g n) ixs | .add a b => .add a.as b.as | .mul a b => .mul a.as b.as | .sum v a => .sum v a.as | a => a
def Rules.as (R : Rules) : Rules := ⟨R.zero.map (.as g), R.bits.map fun q => (⟨g q.1.table, q.1.ixs⟩, q.2), R.within.map fun q => (g q.1, q.2)⟩
def Tab.as (t : Tab) : Tab := ⟨⟨g t.cell.table, t.cell.ixs⟩, t.width, t.inner.map g, t.own.as g⟩
variable {g} {W : World}
theorem Ex.val_as : ∀ (a : Ex) (e), (a.as g).val W e = a.val (W ∘ g) e
  | .num _, _ | .tie .., _ | .leaf .., _ => rfl
  | .add a b, e | .mul a b, e => by simp only [Ex.as, val, val_as a, val_as b]
  | .sum _ a, _ => sum_congr rfl fun _ _ => val_as a _
theorem Rules.at_as {R : Rules} {e} : (R.as g).At W e ↔ R.At (W ∘ g) e :=
  ⟨fun h => ⟨fun a m => a.val_as e ▸ h.zero _ (List.mem_map_of_mem m), List.forall_mem_map.1 h.bits, List.forall_mem_map.1 h.within⟩,
    fun h => ⟨List.forall_mem_map.2 fun a m => a.val_as e ▸ h.zero a m, List.forall_mem_map.2 h.bits, List.forall_mem_map.2 h.within⟩⟩
theorem Ex.as_off : ∀ a : Ex, (∀ n ∈ a.names, g n = n) → a.as g = a
  | .num _, _ | .tie .., _ => rfl
  | .leaf .., h => by rw [Ex.as, h _ (.head _)]
  | .add a b, h | .mul a b, h => by rw [Ex.as, as_off a (List.forall_mem_append.1 h).1, as_off b (List.forall_mem_append.1 h).2]
  | .sum _ a, h => congrArg _ (as_off a h)
theorem Rules.as_off {R : Rules} (h : ∀ n ∈ R.names ++ R.bits.map (·.1.table), g n = n) : R.as g = R := by
  simp only [Rules.names, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map] at h
  exact congr (congr (congrArg _ (List.map_congr_left (fun a m => a.as_off (h.1.1 a m)) |>.trans (List.map_id _))) ((List.map_congr_left fun q m => by rw [h.2 q m]; rfl).trans (List.map_id _))) ((List.map_congr_left fun q m => by rw [h.1.2 q m]; rfl).trans (List.map_id _))
theorem Based.as {D} (h : Based D W) (k : ∀ q ∈ D, g q.1 = q.1) : Based D (W ∘ g) := ⟨fun _ => h.small _, fun q m l hl => by rw [comp, k q m]; exact h.2 q m l hl⟩
theorem Tab.One.as {t : Tab} {D F} (h : t.One [] fun _ => True) (inj : Injective g) : (t.as g).One D F := fun W W' e he B B' _ same k k' =>
  h (W ∘ g) (W' ∘ g) e he ⟨fun _ => B.small _, nofun⟩ ⟨fun _ => B'.small _, nofun⟩ trivial (fun n m => same _ fun c => m ((List.mem_map_of_injective inj (l := _ :: _)).1 c)) (Rules.at_as.1 k) (Rules.at_as.1 k')
end
namespace Masks
/-- The axes at the tops n, by name. -/
def sized (K : Masks) (n : ℕ → ℕ) (v : Var) : Var := if (K.find v).isSome then ⟨n v.name, v.name⟩ else v
/-- The masks end at these tops. -/
def Lives (K : Masks) (n : ℕ → ℕ) (W : World) : Prop := ∀ q ∈ K.axes, n q.1.name ≤ q.1.top ∧ ∀ i ≤ q.1.top, W q.2 [i] = if i ≤ n q.1.name then 1 else 0
def lift (K : Masks) (n : ℕ → ℕ) (e : Env) : Env := fun v => if K.known v then e (K.sized n v) else 0
variable {K : Masks} {n : ℕ → ℕ} {W : World} {e : Env} {v : Var}
local notation "s" => K.sized n
theorem found {q} (k : K.known v) (c : K.find v = some q) : q ∈ K.axes ∧ q.1 = v := ⟨List.mem_of_find?_eq_some c, by simpa [known, c] using k⟩
theorem same (c : K.find v = none) : s v = v ∧ K.known v := by simp [sized, known, c]
theorem back (k : K.known v) : ((K.find (s v)).elim (s v) (·.1)) = v := by
  rw [show K.find (s v) = K.find v by unfold sized; split <;> rfl]
  cases c : K.find v; exacts [(same c).1, (found k c).2]
theorem lift_update (k : K.known v) (i) : update (K.lift n e) v i = K.lift n (update e (s v) i) := funext fun u => by
  by_cases c : u = v; · simp [c, lift, k]
  rw [update_of_ne c, lift, lift]; split; swap; · rfl
  exact (update_of_ne (fun x => c (by rw [← back (n := n) k, ← x, back ‹_›])) ..).symm
theorem vals_to {ixs} (c : K.first ixs) : vals e (ixs.map (.to s)) = vals (K.lift n e) ixs := by
  rw [vals, List.map_map]
  refine List.map_congr_left fun x m => ?_
  have k : ∀ vs : List Var, vs.all (K.find · = none) → vs.map s = vs ∧ (radix vs).val e = (radix vs).val (K.lift n e) := fun vs a => by
    induction vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs ih => simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at a; simp [same (n := n) a.1, ih a.2, lift]
  have := List.all_eq_true.1 c x m
  obtain (_ | ⟨v, vs⟩) | _ := x <;> first | rfl | simp [Ix.to, Ix.val, k vs (of_decide_eq_true this).2, lift, (of_decide_eq_true this).1]
theorem free_known : ∀ a : Ex, K.fine a → ∀ v ∈ a.free, K.known v
  | .num _, _ => nofun
  | .tie .., c => List.all_eq_true.1 c
  | .add a b, c | .mul a b, c => List.forall_mem_append.2 ⟨free_known a (of_decide_eq_true c).1, free_known b (of_decide_eq_true c).2⟩
  | .sum _ a, c => fun v m => free_known a (of_decide_eq_true c).2 v (List.mem_of_mem_filter m)
  | .leaf _ ixs, c => List.forall_mem_flatMap.2 fun x m => by
    have := List.all_eq_true.1 c x m
    obtain (_ | ⟨v, vs⟩) | _ := x; exacts [nofun, List.forall_mem_cons.2 ⟨(of_decide_eq_true this).1, fun u k => (same (n := id) (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true this).2 u k))).2⟩, nofun]
variable (h : K.Lives n W)
include h
theorem Lives.short (k : K.known v) : (s v).top ≤ v.top := by
  unfold sized; cases c : K.find v; · exact le_rfl
  obtain ⟨m, rfl⟩ := found k c; exact (h _ m).1
theorem Lives.ok (he : Ok e) : Ok (K.lift n e) := fun v => by unfold lift; split; exacts [(he _).trans (h.short ‹_›), Nat.zero_le _]
theorem val_on (he : Ok e) (k : K.known v) (a) : (K.masked v a).val W e = if e v ≤ (s v).top then a.val W e else 0 := by
  unfold masked sized; cases c : K.find v
  · exact (if_pos (he v)).symm
  · obtain ⟨m, rfl⟩ := found k c; simp [(h _ m).2 _ (he _)]
theorem val_fold (he : Ok e) (a) : ∀ {vs : List Var}, (∀ v ∈ vs, K.known v) → (vs.foldr K.masked a).val W e = if ∀ v ∈ vs, e v ≤ (s v).top then a.val W e else 0
  | [], _ => by simp
  | v :: vs, k => by simp [val_on h he (k v (.head _)), val_fold he a fun u m => k u (.tail _ m), ite_and]
theorem val_live (he : Ok e) (a) {vs : List Var} (k : ∀ v ∈ vs, K.known v) : (vs.dedup.foldr K.masked a).val W e = if ∀ v ∈ vs, e v ≤ (s v).top then a.val W e else 0 := by
  simpa using val_fold h he a fun v m => k v (List.mem_dedup.1 m)
theorem val_sums : ∀ (a : Ex) {e}, K.fine a → Ok e → (K.sums a).val W (K.lift n e) = (a.to s).val W e
  | .num _, _, _, _ => rfl
  | .leaf n _, _, c, _ => congrArg (W n) (vals_to c).symm
  | .tie a b, e, c, _ => by
    have (x : Aff) (k : ∀ v ∈ x.vars, K.known v) : x.val (K.lift n e) = (x.to s).val e := (x.congr (e' := e ∘ s) fun v m => if_pos (k v m)).trans (by simp [Aff.val, Aff.to, comp_def])
    have k := List.forall_mem_append.1 (List.all_eq_true.1 c)
    simp only [sums, Ex.to, Ex.val, this a k.1, this b k.2]
  | .add a b, _, c, he | .mul a b, _, c, he => by simp only [sums, Ex.to, Ex.val, val_sums a (of_decide_eq_true c).1 he, val_sums b (of_decide_eq_true c).2 he]
  | .sum v a, e, c, he => by
    obtain ⟨k, c⟩ := of_decide_eq_true c
    simp only [sums, Ex.to, Ex.val]
    rw [sum_congr rfl fun i m => val_on h ((h.ok he).update (Nat.le_of_lt_succ (mem_range.1 m))) k _, ← sum_filter]
    refine sum_congr (by have := h.short k; ext; simp; omega) fun i m => ?_
    rw [← val_sums a c (he.update (Nat.le_of_lt_succ (mem_range.1 m))), lift_update k]
theorem val_rule (up : K.switch.val W (K.lift n e) = 1) (he : Ok e) {a} (c : K.fine a) : (K.rule a).val W (K.lift n e) = (a.to s).val W e := by
  have k := free_known a c
  have l {vs} (k : ∀ v ∈ vs, K.known v) (a) : (K.live vs a).val W (K.lift n e) = a.val W (K.lift n e) := by rw [live, Ex.val_mul, up, one_mul, val_live h (h.ok he) _ k]; exact if_pos fun v m => (if_pos (k v m)).trans_le (he _)
  rw [← val_sums h a c he]; unfold rule; split; swap; · exact l k _
  split_ifs; exacts [congrArg (_ + ·) (l (fun v m => k v (List.mem_append_left _ m)) _), l k _]
/-- **On live entries the rules are those of the live sizes.** -/
theorem at_iff (up : K.switch.val W (K.lift n e) = 1) (he : Ok e) {R} (c : K.takes R) : (K.rules R).At W (K.lift n e) ↔ (R.to s).At W e := by
  simp only [takes, decide_eq_true_eq, List.all_eq_true] at c
  refine ⟨fun k => ⟨List.forall_mem_map.2 fun a m => ?_, List.forall_mem_map.2 fun q m => ?_, List.forall_mem_map.2 fun q m => ?_⟩, fun k => ⟨List.forall_mem_map.2 fun a m => ?_, fun q m => ?_, fun q m => ?_⟩⟩
  · exact val_rule h up he (c.1 a m) ▸ k.zero _ (List.mem_map_of_mem m)
  · simpa only [Cell.bits, Cell.to, vals_to (c.2.1 q m)] using k.bits q m
  · simpa only [vals_to (c.2.2 q m)] using k.within q m
  · exact val_rule h up he (c.1 a m) ▸ k.zero _ (List.mem_map_of_mem m)
  · simpa only [Cell.bits, Cell.to, vals_to (c.2.1 q m)] using k.bits _ (List.mem_map_of_mem m)
  · simpa only [vals_to (c.2.2 q m)] using k.within _ (List.mem_map_of_mem m)
theorem hold (up : ∀ e, Ok e → K.switch.val W e = 1) {R} (c : K.takes R) (k : (K.rules R).Hold W) : (R.to s).Hold W := fun _ he => (at_iff h (up _ (h.ok he)) he c).1 (k _ (h.ok he))
omit h in
/-- A live place under the live axes. -/
theorem cut (e : Env) : ∃ e', Ok e' ∧ ∀ v, K.known v → e v ≤ (s v).top → K.lift n e' v = e v :=
  ⟨fun u => min (e ((K.find u).elim u (·.1))) u.top, fun _ => min_le_right .., fun v k a => by simp [lift, k, back k, a]⟩
omit h in
theorem free_sums : ∀ a : Ex, (K.sums a).free ⊆ a.free
  | .num _ | .leaf .. | .tie .. => List.Subset.refl _
  | .add a b | .mul a b => List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (free_sums a m), fun _ m => List.mem_append_right _ (free_sums b m)⟩
  | .sum v a => fun u m => by
    obtain ⟨x, y⟩ := List.mem_filter.1 m
    refine List.mem_filter.2 ⟨free_sums a ?_, y⟩
    unfold masked at x; cases c : K.find v <;> rw [c] at x; · exact x
    exact (List.mem_append.1 x).resolve_left fun z => by simp_all [Ex.free]
omit h in
theorem head_zero {a q} (x : K.head a = some q) : K.stored q.1 ∧ a.free = (Ex.leaf q.1 q.2).free ∧ (W q.1 (vals e q.2) = 0 → (K.sums a).val W e = 0) := by
  unfold head at x; split at x <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at x <;> obtain ⟨c, rfl⟩ := x <;> exact ⟨c, rfl, fun z => by simp [sums, Ex.val, z]⟩
/-- The tensor is 0 at dead entries. -/
def Dead (f : Var → Var) (W : World) (m : Nm) (ixs : List Ix) : Prop := ∀ e, Ok e → (∃ v ∈ (Ex.leaf m ixs).free, (f v).top < e v) → W m (vals e ixs) = 0
/-- **The way back**: what the rules speak of is 0 where it is dead. -/
theorem hold_back (up : ∀ e, Ok e → K.switch.val W e = 1) {R} (c : K.takes R) (k : (R.to s).Hold W)
    (stored : ∀ a b, .add a b ∈ R.zero → ∀ q ∈ K.head a, Dead s W q.1 q.2) (bits : ∀ q ∈ R.bits, ∀ j, Dead s W q.1.table (.num j :: q.1.ixs))
    (within : ∀ q ∈ R.within, (q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2) ∧ Dead s W q.1 q.2.1) : (K.rules R).Hold W := fun e he => by
  simp only [takes, decide_eq_true_eq, List.all_eq_true] at c
  obtain ⟨e', ok, is⟩ := cut (K := K) (n := n) e
  have key (a : Ex) (f : K.fine a) : (∃ v ∈ a.free, (s v).top < e v) ∧ (∀ b, (K.live a.free b).val W e = 0) ∨
      (R.to s).At W e' ∧ (∀ b, (K.live a.free b).val W e = b.val W e) ∧ ∀ b : Ex, K.fine b → b.free ⊆ a.free → (K.sums b).val W e = (b.to s).val W e' := by
    simp only [live, Ex.val_mul, val_live h he _ (free_known a f)]
    have z := up e he
    by_cases l : ∀ v ∈ a.free, e v ≤ (s v).top
    · exact .inr ⟨k _ ok, by simp [z, eq_true l], fun b g m => (Ex.val_free _ fun v u => (is v (free_known b g v (free_sums b u)) (l v (m (free_sums b u)))).symm).trans (val_sums h b g ok)⟩
    · exact .inl ⟨by simpa using l, by simp [eq_false l]⟩
  refine ⟨List.forall_mem_map.2 fun a m => ?_, fun q m j hj => ?_, fun q m => ?_⟩
  · have plain : prime ∣ (K.live a.free (K.sums a)).val W e := (key a (c.1 a m)).elim (fun z => z.2 _ ▸ dvd_zero _) fun z => by
      rw [z.2.1, z.2.2 a (c.1 a m) (.refl _)]; exact z.1.zero _ (List.mem_map_of_mem m)
    unfold rule; split; swap; · exact plain
    split_ifs with g; swap; · exact plain
    rcases key _ (of_decide_eq_true (c.1 _ m)).1 with z | z
    · obtain ⟨q, x⟩ := Option.isSome_iff_exists.1 g.1
      rw [Ex.val_add, z.2, (head_zero x).2.2 (stored _ _ m q x e he ((head_zero (W := W) (e := e) x).2.1 ▸ z.1))]; exact dvd_zero _
    · rw [Ex.val_add, z.2.1]
      exact (z.1.zero _ (List.mem_map_of_mem m)).trans (dvd_of_eq (z.2.2 _ (c.1 _ m) (List.append_subset.2 ⟨.refl _, g.2⟩)).symm)
  · rcases key (q.1.plane j) (c.2.1 q m) with z | z
    · exact .inl (bits q m j e he z.1)
    · have := z.1.bits _ (List.mem_map_of_mem m) j hj
      rwa [show (q.1.to s).bits W e' j = q.1.bits W e j from (z.2.2 (q.1.plane j) (c.2.1 q m) (.refl _)).symm] at this
  · rcases key (.leaf q.1 q.2.1) (c.2.2 q m) with z | z
    · exact (within q m).2 e he z.1 ▸ (within q m).1
    · have := z.1.within _ (List.mem_map_of_mem m)
      rwa [show W q.1 (vals e' (q.2.1.map (.to s))) = W q.1 (vals e q.2.1) from (z.2.2 (.leaf q.1 q.2.1) (c.2.2 q m) (.refl _)).symm] at this
theorem tab_at (he : Ok e) (up : K.switch.val W e = 1) {t} (c : K.under t) (k : (K.tab t).own.At W e) {e'} (ok : Ok e') (is : ∀ v, K.known v → e v ≤ (s v).top → K.lift n e' v = e v) :
    if ∀ v ∈ (t.cell.plane 0).free, e v ≤ (s v).top then (t.to s).own.At W e' ∧ (t.to s).cell.bits W e' = t.cell.bits W e else ∀ j < t.width, prime ∣ t.cell.bits W e j := by
  simp only [under, takes, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append, List.forall_mem_map] at c
  split_ifs with l; swap
  · intro j hj
    have := k.zero _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj)))
    rw [Ex.val_sub, live, Ex.val_mul, val_live h he _ (free_known (t.cell.plane j) c.2.1), if_neg (by exact l)] at this; simpa using this
  have alive {a : Ex} (m : ∀ v ∈ a.free, K.find v = none ∨ v ∈ (t.cell.plane 0).free) (v) (u : v ∈ a.free) : e v ≤ (s v).top := (m v u).elim (fun x => (same x).1.symm ▸ he v) (l v)
  have val {a : Ex} (f : K.fine a) (m) : (a.to s).val W e' = (K.sums a).val W e := ((Ex.val_free _ fun v u => (is v (free_known a f v (free_sums a u)) (alive m v (free_sums a u))).symm).trans (val_sums h a f ok)).symm
  have all {vs b} (m : ∀ v ∈ vs, K.known v ∧ e v ≤ (s v).top) : (K.live vs b).val W e = b.val W e := by rw [live, Ex.val_mul, up, one_mul, val_live h he _ (m · · |>.1), if_pos (m · · |>.2)]
  refine ⟨⟨List.forall_mem_map.2 fun a m => ?_, List.forall_mem_map.2 fun q m j hj => ?_, List.forall_mem_map.2 fun q m => ?_⟩, funext fun j => val (a := t.cell.plane j) c.2.1 fun _ => .inr⟩
  · have := k.zero _ (List.mem_append_left _ (List.mem_map_of_mem m)); have y v u := And.intro (free_known a (c.1.1 a m) v u) (alive (c.2.2.1 a m) v u)
    rw [val (c.1.1 a m) (c.2.2.1 a m)]
    unfold rule at this; split at this; swap; · rwa [all y] at this
    split_ifs at this; swap; · exact all y ▸ this
    rwa [Ex.val_add, all fun v u => y v (List.mem_append_left _ u)] at this
  · exact (show (q.1.to s).bits W e' j = q.1.bits W e j from val (a := q.1.plane j) (c.1.2.1 q m) (c.2.2.2.1 q m)) ▸ k.bits q (List.mem_append_left _ m) j hj
  · exact (show W q.1 (vals e' (q.2.1.map (.to s))) = W q.1 (vals e q.2.1) from val (a := .leaf q.1 q.2.1) (c.1.2.2 q m) (c.2.2.2.2 q m)) ▸ k.within q (List.mem_append_left _ m)
omit h
/-- A kind that is off has zeros. -/
theorem hold_off (off : ∀ e, Ok e → K.switch.val W e = 0) {R : Rules} (stored : ∀ a b, .add a b ∈ R.zero → ∀ q ∈ K.head a, W q.1 = 0) (bits : ∀ q ∈ R.bits, W q.1.table = 0)
    (within : ∀ q ∈ R.within, (q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2) ∧ W q.1 = 0) : (K.rules R).Hold W := fun e he => by
  refine ⟨List.forall_mem_map.2 fun a m => ?_, fun q m j _ => .inl (congrFun (bits q m) _), fun q m => (within q m).2 ▸ (within q m).1⟩
  unfold rule; split; swap; · simp [live, off e he]
  split_ifs with g; swap; · simp [live, off e he]
  obtain ⟨q, x⟩ := Option.isSome_iff_exists.1 g.1
  simp [live, off e he, (head_zero x).2.2 (congrFun (stored _ _ m q x) _)]
/-- **One setting** on the rooms, from that at the live sizes of each model. -/
theorem one {t : Tab} {D F} (c : K.under t) (cells : ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) (sizes : ∀ w, F w → (∀ W : World, W.weights = w → ∀ e, Ok e → K.switch.val W e = 0) ∨
    ∃ n, (∀ W : World, W.weights = w → K.Lives n W ∧ ∀ e, Ok e → K.switch.val W e = 1) ∧ (t.to (K.sized n)).One D (· = w)) : (K.tab t).One D F := fun W W' e he B B' f same k k' j hj => by
  have eq : W'.weights = W.weights := funext₂ fun _ _ => same _ fun m => nomatch cells _ m
  have zero {W} (B : Based D W) (a : prime ∣ t.cell.bits W e j) : t.cell.bits W e j = 0 :=
    Int.eq_zero_of_abs_lt_dvd a (by have := B.small t.cell.table (j :: vals e t.cell.ixs); have := abs_nonneg (t.cell.bits W e j); unfold Cell.bits at *; omega)
  obtain off | ⟨n, h, one⟩ := sizes _ f
  · have nil {W} (k : (K.tab t).own.At W e) (z : K.switch.val W e = 0) : prime ∣ t.cell.bits W e j := by
      simpa [live, z] using k.zero _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj)))
    exact (zero B' (nil k' (off _ eq e he))).trans (zero B (nil k (off _ rfl e he))).symm
  obtain ⟨e', ok, is⟩ := cut (K := K) (n := n) e
  have a := tab_at (h W rfl).1 he ((h W rfl).2 e he) c k ok is; have a' := tab_at (h W' eq).1 he ((h W' eq).2 e he) c k' ok is
  split_ifs at a a'
  · exact (congrFun a'.2 j).symm.trans ((one W W' e' ok B B' rfl same a.1 a'.1 j hj).trans (congrFun a.2 j))
  · exact (zero B' (a' j hj)).trans (zero B (a j hj)).symm

/-- A mask is a run of ones from 0 on. -/
def Run (m : List ℕ → ℤ) (top : ℕ) : Prop := m [0] = 1 ∧ ∀ i < top, m [i + 1] = 0 ∨ m [i + 1] = 1 ∧ m [i] = 1
/-- The last live entry. -/
def last (m : List ℕ → ℤ) (top : ℕ) : ℕ := Nat.findGreatest (m [·] = 1) top
end Masks
end KL.Spec
