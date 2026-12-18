-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Readings of one-hots. -/
import Chain.Spots
import Chain.Table
import Direct.Output
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
open TermOf
section
variable {x : ℕ → 𝔽} {first n : ℕ}
theorem sum_state (j) (c : 𝔽) : ∑ s ∈ range (n + 1), (if s = j then 1 else 0) * c * stateOf x first n s = c * stateOf x first n j := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]; split; · rfl
  rw [stateOf, if_neg (by omega), if_neg (by omega), mul_zero]
theorem sum_states (m) (f : ℕ → ℕ) (u : ℕ → 𝔽) : ∑ s ∈ range (n + 1), (∑ a ∈ range m, (if s = f a then 1 else 0) * u a) * stateOf x first n s =
    ∑ a ∈ range m, u a * stateOf x first n (f a) := by simp only [sum_mul]; rw [sum_comm]; simp only [sum_state]
theorem sum_above (m k) (u : ℕ → 𝔽) : ∑ s ∈ range (n + 1), (∑ a ∈ range m, (if k + s = a then 1 else 0) * u a) * stateOf x first n s =
    ∑ a ∈ range m, u a * if k ≤ a then stateOf x first n (a - k) else 0 := by
  simp only [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  split; · rw [← sum_state]; exact sum_congr rfl fun s _ => by rw [if_congr (by omega : _ ↔ s = a - k) rfl rfl]
  rw [mul_zero]; exact sum_eq_zero fun s _ => by rw [if_neg (by omega)]; simp
end
variable [Setting] {t : Grid.V} {A B : Axes} {a b : Tensor.V} {u v : Tabs 𝔽 → Place → 𝔽}
/-- A tensor on these axes. -/
def Is (a : Tensor.V) (A : Axes) (v : Tabs 𝔽 → Place → 𝔽) : Prop := (∀ x, x ∈ a.axes ↔ x ∈ A) ∧ ∀ θ, Has a θ (v θ)
theorem Is.congr (h : Is a A u) (e : ∀ x, x ∈ A ↔ x ∈ B) (k : ∀ θ η, InRange η → u θ η = v θ η) : Is a B v :=
  ⟨fun x => (h.1 x).trans (e x), fun θ => (h.2 θ).congr (k θ)⟩
theorem Is.mul (h : Is a A u) (k : Is b B v) : Is (a * b) (A ++ B) fun θ η => u θ η * v θ η :=
  ⟨fun x => by rw [mem_mul, h.1, k.1, List.mem_append], fun θ => (h.2 θ).mul (k.2 θ)⟩
theorem Is.add (h : Is a A u) (k : Is b B v) : Is (a + b) (A ++ B) fun θ η => u θ η + v θ η :=
  ⟨fun x => by rw [mem_add, h.1, k.1, List.mem_append], fun θ => (h.2 θ).add (k.2 θ)⟩
theorem Is.summed (h : Is a A u) (n : B.Nodup) (p : Bare B) : Is (Tensor.summed.V a B) (A.removeAll B) fun θ => sumOn B (u θ) :=
  ⟨fun x => by rw [mem_summed p, h.1, mem_remove], fun θ => (h.2 θ).summed n p⟩
theorem _root_.Readable.Shows.is {x f} (h : Shows x A f) : Is x A fun _ => f := ⟨fun _ => h.1 ▸ .rfl, h.2⟩
theorem makes_stored {name} (p : Bare B) (h : ∀ θ, Has a θ (u θ)) : Makes (stored.V name a B) (Is · B u) :=
  fun _ => (gives_stored p).mono fun _ _ _ k => ⟨fun _ => k.1.1 ▸ .rfl, fun θ => k.2.2 θ _ (h θ)⟩
omit [Setting] in
theorem _root_.Readable.Direct.Makes.map {α β} {m : Direct.V α} {f : α → β} {Q} (h : Makes m fun x => Q (f x)) : Makes (f <$> m) Q :=
  map_eq_pure_bind f m ▸ h.bind fun _ => .pure
theorem makes_reading (p : Proper (Grid.axes.V t)) (m : ∀ m ∈ t.masks, m = []) {first n w} : Makes (reading.V t first n w) fun x =>
    (x.axes = Grid.axes.V t ∧ x.masks = t.masks) ∧ x.Good ∧
    ∀ θ is, x.val θ is = ∑ s ∈ range (n + 1), w s * stateOf (t.bit θ is) first n s := by
  refine makes_define.bind fun y W => makes_define.bind fun c ⟨shape, C⟩ => ?_
  replace W s (h : s < n + 1) : y [s] = w s := W.2 _ (.cons h .nil)
  replace C q (h : q < first + n + 1) := C [0, 0, q] (.cons one_pos (.cons one_pos (.cons h .nil)))
  rw [bind_assoc]; refine (makes_knownOn (by simp [Bare, axis])).bind fun z Z _ => gives_tagged.mono ?_
  rintro _ _ - ⟨id', -, -, rfl⟩
  have P := Z.proper; have U := unmasked_masked (A := Grid.axes.V t) m; have G := (Z.2 0).1
  have sz : Tensor.sized.V z false = _ := (G.sized _).trans Z.1; rw [sz]
  refine ⟨⟨rfl, rfl⟩, Atom.V.good_iff.2 ⟨⟨p.1, fun v m => ⟨p.2.2 v m, (p.2.1 v m).2⟩, U.fitted, rfl, le_rfl, (absurd rfl ·),
    fun θ θ' e => funext fun is => ?_, ⟨rfl, rfl, ?_⟩, fun _ => rfl, nofun⟩, nofun, List.forall_mem_singleton.2
      (good_atom.1 (has_named (Z.2 0) P (fun v k _ => Z.1 ▸ k) (absurd rfl ·) fun _ => ⟨rfl, rfl⟩).1).1⟩, fun θ is => ?_⟩
  on_goal 2 =>
    rintro _ ⟨⟩
    have e : (Tensor.named.V z "coefs" [axis "form" 1, axis "plane" (first + n + 1)] false).const 0 =
      Tensor.fix.V (Tensor.fix.V z [axis "form" 1] 0) [axis "plane" (first + n + 1)] 0 :=
      congrArg (fun A => Tensor.fix.V (Tensor.fix.V ⟨A, [⟨1, [(z, z.axes)]⟩]⟩ [axis "form" 1] 0) [axis "plane" (first + n + 1)] 0) Z.1.symm
    refine ⟨fun v k => (P.2.1 v k).1, nofun, fun v k => ?_, fun s a f b v k o => (Z.1 ▸ G.free s a f b v k o : v ∈ [_, _]), fun θ η r _ => ?_⟩ <;> rw [e] at *
    · rw [mem_fix', mem_fix', show (z : Tensor.V).axes = _ from Z.1] at k; simp [Readable.bare, axis] at k; tauto
    · rw [(((Z.2 θ).fix (P.of_sub (by simp) (by simp))).fix (P.of_sub (by simp) (by simp))).2 η r]; simp [sumOn, axis, shape]
  · simp only [atom_val_eq, Kind.V.val, Grid.V.bit, e _ (.head _)]
  rw [atom_val_eq, ind_pos U.opened, one_mul, Kind.V.val, sum_range_succ', shape]
  change c [0, 0, 0] + ∑ q ∈ range (first + n), c [0, 0, 1 + q] * _ = _
  rw [C _ (by omega), sum_congr (s₁ := range (first + n)) rfl fun q m => by rw [C _ (by have := mem_range.1 m; omega)]]
  simp only [onFirst_cons, onNone_nil, W 0 (by omega), if_true, one_mul, add_mul, sum_mul, sum_add_distrib]
  rw [sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul], sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul, zero_mul], sum_comm,
    sum_congr rfl fun k m => show _ = w (k + 1) * stateOf (t.bit θ is) first n (k + 1) - w 0 * t.bit θ is (first + k) from ?_]
  · simp only [sum_sub_distrib, ← mul_sum, show stateOf _ first n 0 = _ from if_pos rfl]; ring
  have := mem_range.1 m
  rw [sum_eq_single_of_mem (first + k) (by simpa) fun q _ _ => by rw [if_neg (by omega)]; simp, if_pos (by omega), W _ (by omega),
    stateOf, if_neg (by omega), if_pos (by omega), add_comm 1]; simp [sub_mul]
theorem makes_read (p : Proper (Grid.axes.V t)) (m : ∀ m ∈ t.masks, m = []) {first n w} : Makes (reading.V t first n w)
    (Is · (Grid.axes.V t) fun θ η => ∑ s ∈ range (n + 1), w s * stateOf (t.at θ η) first n s) := (makes_reading p m).mono fun _ h =>
  ⟨fun _ => h.1.1 ▸ .rfl, fun _ => ⟨good_atom.2 ⟨h.2.1, fun v m => (p.2.1 v (h.1.1 ▸ m)).1, .inr (unmasked_masked (h.1.2 ▸ m))⟩,
    fun _ _ => by rw [val_atom, h.2.2, h.1.1]; rfl⟩⟩
theorem is_only (p : Proper A) {n} : Is (Tensor.only.V A n) A fun _ η => if index A η = n then 1 else 0 := by
  simp only [Tensor.only.V, Atom.laid.V, Atom.laid, p.2.1.unmasked.bare]
  have U := unmasked_masked (A := A) (List.forall_mem_map.2 fun v m => (p.2.1 v m).2)
  exact ⟨fun _ => .rfl, fun θ => Has.atom p rfl
    (fun u => ⟨p.1, u, U.fitted, rfl, le_rfl, fun h => absurd rfl h,
      fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, Kind.V.val], oneHot_index (A := []) (v := fun _ => n) p fun η _ => by simp [flat_map'],
      fun h => absurd rfl h, fun _ => by simp⟩) (by simp) ⟨rfl, U⟩ fun η _ => by simp [Kind.V.val, flat_map']⟩
theorem added_within {ts : List Tensor.V} (h : ∀ a ∈ ts, a.axes ⊆ A) : (added.V ts).axes ⊆ A := by
  suffices ∀ a : Tensor.V, a.axes ⊆ A → (ts.foldl (· + ·) a).axes ⊆ A from this _ nofun
  induction ts with
  | nil => exact fun _ => id
  | cons x ts ih => exact fun a k => ih (fun b m => h b (.tail _ m)) _ fun v m => (mem_add.1 m).elim (k ·) (h x (.head _) ·)
variable [M : Far]
theorem has_states (p : Proper (Grid.axes.V t)) (m : ∀ m ∈ t.masks, m = []) (w : t.table.width = code.width) :
    (states.V t).axes ⊆ Grid.axes.V t ++ [rank] ∧ ∀ θ, Has (states.V t) θ fun η => rankOf (t.at θ η) (η rank) := by
  have r : Proper [rank] := ⟨by simp, by simp [Bare, rank, axis], by simp [rank, axis]⟩
  have le : code.rank + code.ranks ≤ t.table.width := by rw [w, code, KL.Far.Setting.code]; split <;> decide
  have one θ k (h : k < code.ranks) : Has (Grid.number.V t [code.rank + k]) θ (t.at θ · (code.rank + k)) :=
    (has_form p m ⟨by simp, fun _ => by split <;> simp⟩).congr fun η _ => by
      rw [sum_eq_single_of_mem (code.rank + k) (mem_range.2 (by omega)) fun q _ ne => by simp [ne]]; simp
  unfold states.V; extract_lets planes
  have P θ : List.Forall₂ (fun k a => Has a θ (t.at θ · (code.rank + k))) (List.range code.ranks) planes := by
    simp only [planes, List.range'_eq_map_range, List.forall₂_map_right_iff, List.forall₂_same, List.mem_range]; exact one θ
  have ax : ∀ a ∈ planes, a.axes ⊆ Grid.axes.V t := List.forall_mem_map.2 fun _ _ => List.Subset.refl _
  refine ⟨added_within fun a h v k => ?_, fun θ => (has_added (l := List.range (code.ranks + 1))
    (f := fun i η => (if η rank = i then 1 else 0) * rankOf (t.at θ η) i) ?_).congr fun η i => ?_⟩
  · obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 h
    refine List.mem_append.2 ((mem_mul.1 k).symm.imp (fun k => ?_) ((is_only r).1 v).1)
    obtain e | e := List.mem_cons.1 (List.getElem_mem lt); swap; · exact ax _ e k
    rw [e] at k; exact (mem_sub.1 k).elim nofun (added_within ax ·)
  · have o i : Has _ θ fun η => if η rank = i then 1 else 0 := ((is_only r (n := i)).2 θ).congr (by simp)
    rw [List.range_succ_eq_map, List.mapIdx_cons]
    refine .cons ((o 0).mul (((Has.ofNat (n := 1)).sub (has_added (P θ))).congr fun η _ => by simp [rankOf, stateOf]; rfl)) ?_
    refine List.forall₂_iff_get.2 ⟨by simp [planes], fun i h _ => ?_⟩
    have h : i < code.ranks := by simpa using h
    simp only [planes, List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx, List.getElem_range, List.getElem_range', one_mul]
    exact (o _).mul ((one θ i h).congr fun η _ => by rw [rankOf, stateOf, if_neg (by omega), if_pos (by omega)]; rfl)
  · have := sum_state (x := t.at θ η) (first := code.rank) (n := code.ranks) (η rank) 1
    simp only [mul_one, one_mul, eq_comm (b := η rank)] at this; exact this
/-- **States under their weights are a reading.** -/
theorem makes_readStates {x : TermV} (h : x.Good) : Makes (readStates.V x) fun y => y.Good ∧ (∀ θ, y.val θ [] 0 = x.val θ [] 0) := by
  obtain ⟨c, _ | ⟨⟨a, vs⟩, fs⟩⟩ := x; · exact .fail
  have G := h.atoms _ List.mem_cons_self; obtain ⟨size, U⟩ := h.vars _ List.mem_cons_self
  unfold readStates.V; simp only [List.head!_cons, List.tail_cons, List.partition_eq_filter_filter] at size U G ⊢
  cases e : a.parts.head!.factors[1]!.1.kind <;> try exact .fail
  rename_i t _
  refine .bind .require fun _ k => .bind .require fun _ l => .bind makes_evaluable fun _ shown => ?_
  obtain ⟨ax, same, pr, width⟩ := of_decide_eq_true k; obtain ⟨n, single, none⟩ := of_decide_eq_true l
  have ne : a.parts ≠ [] := fun z => by rw [z] at e; cases e
  have parts := (Atom.V.good_iff.1 G).2.1
  obtain ⟨own, masks⟩ : (∀ m ∈ a.masks, m = []) ∧ ∀ m ∈ t.masks, m = [] := by simpa using none
  have P : Proper a.axes := ⟨G.fine.nodup, fun v m => ⟨by simp [proper] at pr; exact (pr.2 v m).2, (G.fine.axes v m).2⟩, fun v m => (G.fine.axes v m).1⟩
  have p : Proper (Grid.axes.V t) := P.of_sub (List.nodup_append.1 (ax ▸ P.1)).1 (ax ▸ List.subset_append_left ..)
  obtain ⟨within, S⟩ := has_states p masks width
  have val θ is s (b : InBox (is ++ [s]) (sizes a.axes)) : a.val θ (is ++ [s]) = rankOf (t.bit θ is) s := by
    obtain ⟨η, r, u⟩ := exists_place P.1 b
    rw [u, G.fine.parts ne θ η r, ind_pos (by exact (unmasked_masked own).alive.many), one_mul]; rw [ax, List.map_append] at u; obtain ⟨rfl, u'⟩ := List.append_inj' u rfl
    cases u'; refine Eq.trans ?_ ((S θ).sumVal P.2.1 (fun v m _ => ax ▸ within m) r)
    have g := (S θ).1.terms; generalize a.parts = l, (states.V t).terms = l' at parts g same
    induction l generalizing l' with
    | nil => cases l'; exacts [rfl, nomatch same]
    | cons y l ih =>
      obtain _ | ⟨z, l'⟩ := l'; · cases same
      rw [List.forall_mem_cons] at parts g; replace same := Bool.and_eq_true_iff.1 same
      rw [sumVal, sumVal, alike_val parts.1 g.1 same.1, ih _ parts.2 g.2 same.2]
  obtain rfl | ⟨vs, v, rfl⟩ := vs.eq_nil_or_concat; · simp [ax, sizes] at size
  simp only [List.concat_eq_append, List.dropLast_concat, show (vs ++ [v]).getLast! = v by simp] at *
  have perm := List.filter_append_perm (fun f : FactorV => v ∈ f.2) fs
  have on : ∀ f ∈ fs.filter (v ∈ ·.2), f.2 = [v] := fun f m => by
    obtain ⟨z, e⟩ := List.length_eq_one_iff.1 (of_decide_eq_true (List.all_eq_true.1 single f m))
    have := of_decide_eq_true (List.mem_filter.1 m).2; rw [e] at this ⊢; rw [List.mem_singleton.1 this]
  have off : ∀ f ∈ fs.filter (not ∘ fun f => v ∈ f.2), v ∉ f.2 := fun f m => by simpa using (List.mem_filter.1 m).2
  change (_ ++ fs.filter (not ∘ fun f => v ∈ f.2)).Perm fs at perm
  generalize fs.filter (v ∈ ·.2) = gs, fs.filter (not ∘ _) = ks at *
  have sub f (m : f ∈ gs ++ ks) := List.mem_cons_of_mem (a, vs ++ [v]) (perm.subset m)
  have sz := size; rw [ax] at sz; simp only [sizes, List.map_append] at sz; replace sz := List.append_inj' sz rfl
  have nv : v ∉ vs := fun m => (List.nodup_append.1 n).2.2 v m v (.head _) rfl
  refine (makes_reading p masks).bind fun y ⟨⟨ya, _⟩, yg, yv⟩ => .pure ⟨⟨⟨h.coef, List.forall_mem_cons.2 ⟨⟨ya ▸ sz.1, fun z m => U z (by simp [m])⟩,
    fun f m => h.vars f (sub f (by simp [m]))⟩⟩, List.forall_mem_cons.2 ⟨yg, fun f m => h.atoms f (sub f (by simp [m]))⟩⟩, fun θ => ?_⟩
  have out : v ∉ vars.V ⟨c, (y, vs) :: ks⟩ := by simpa [mem_varsV, nv] using off
  rw [← val_perm (perm.cons _), val_eq, val_eq, List.removeAll_nil, sumOn_same (l' := vars.V ⟨c, (y, vs) :: ks⟩ ++ [v]) nodup_others
    (nodup_variablesOf.append (by simp) (by simpa)) fun z => ?_, sumOn_append]
  swap
  · simp only [mem_remove, mem_varsV, List.exists_mem_cons_iff, List.mem_append, or_and_right, exists_or, List.mem_singleton, List.not_mem_nil]
    have : (∃ f ∈ gs, z ∈ f.2) → z = v := fun ⟨f, m, k⟩ => List.mem_singleton.1 (on f m ▸ k)
    grind
  refine sumOn_congr .zero fun η r _ => ?_
  have vz : v.size = code.ranks + 1 := (List.cons.inj sz.2).1
  simp only [sumOn, prodVal, factorVal, yv, prodVal_append, vz, sum_mul, mul_sum]
  refine sum_congr rfl fun s m => ?_
  have e : vs.map (Function.update η v s) = vs.map η := List.map_congr_left fun z j => Function.update_of_ne (by rintro rfl; exact nv j) ..
  rw [List.map_append, List.map_singleton, Function.update_self, val, e, (reads_prodVal (fs := ks)).update (by simpa [mem_variablesOf] using off),
    value_eq (θ := θ) (η := 0) (h.sub (by simp) fun f m => sub f (by simp [m])) shown _ _ (by simpa [vz] using fun _ => mem_range.1 m), val_eq,
    List.eq_nil_iff_forall_not_mem.2 fun z k => let ⟨⟨f, i, j⟩, k⟩ := (mem_remove.1 k).imp_left mem_varsV.1; k (by simpa [on f i] using j), sumOn,
    reads_prodVal _ (Function.update η v s) fun z k => let ⟨f, i, j⟩ := mem_variablesOf.1 k; by
      cases List.mem_singleton.1 (on f i ▸ j); simp [assign]]
  · simp only [Rat.cast_one, rankOf]; ring
  have r := r.update (vz ▸ mem_range.1 m)
  have : InBox ((vs ++ [v]).map (Function.update η v s)) (sizes (vs ++ [v])) := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun z k => r z (h.pos z (mem_varsV.2 ⟨_, .head _, k⟩)).1))
  simpa [size] using this
end Readable.Chain
