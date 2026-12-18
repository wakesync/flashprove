-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules under masks and a switch (KL.Spec.Masks), in a zone. -/
import Direct.ZoneTactics
import Direct.Shape
import Direct.MenuSyntax
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Finset Function
variable [Setting] (K : Masks) (Z : Zone) (x : Both) (D : Dict)
/-- Switch and masks of K are those of the zone. -/
structure Fit' : Prop where
  switch : ∀ e, Ok e → K.switch.val x.W e = if Z.up then 1 else 0
  gates : ∀ q ∈ D, Gate Z q.1 q.2 ((K.masked q.1 1).val x.W)
/-- Of the variables with masks, these are D's. -/
def Exactly (vs : List Var) : Prop := ∀ v, K.find v ≠ none → (v ∈ vs ↔ v ∈ D.vars)
/-- No definition of a stored tensor. -/
def Loose (z : Spec.Ex) : Prop := ∀ a b, z = .add a b → K.head a = none ∨ ¬b.free ⊆ a.free
def Both.Dim (q : Spec.Cell × ℕ) : Prop := ∀ z ∈ K.zeros ⟨q.1, q.2, [], {}⟩, x.Zero z
/-- **The rules under K**, with tables that are 0 where they are dead. -/
def Dimmed (R : Rules) : Prop := (K.rules R).Hold x.W ∧ ∀ q ∈ R.bits, Both.Dim K x q
variable {K Z x D} {E : Dict} {a : Tensor.V} {z : Spec.Ex} {t : Grid.V} {c : Spec.Cell} {A : Axes} {v : Var} {y : Atom.V}
  {η : Place} {e : Env} {n : Nm} {groups : List Axes} {ixs : List Spec.Ix} {k w : ℕ} {R : Rules}
theorem masked_iff : Dimmed K x R ↔ (∀ z ∈ R.zero, x.Zero (K.rule z)) ∧ (∀ q ∈ R.bits, x.Bits q ∧ Both.Dim K x q) ∧ ∀ q ∈ R.within, x.Within q := by
  have : Booked := { has _ _ _ := False }
  simp only [Dimmed, x.hold_iff, Masks.rules, List.forall_mem_map, forall₂_and]; tauto
theorem masked_all {l} : Dimmed K x (.all l) ↔ ∀ R ∈ l, Dimmed K x R := by simp only [masked_iff, Rules.all, List.forall_mem_flatMap, forall₂_and]
theorem masked_append {R'} : Dimmed K x (R ++ R') ↔ Dimmed K x R ∧ Dimmed K x R' := by
  rw [masked_iff, show R ++ R' = ⟨R.zero ++ R'.zero, R.bits ++ R'.bits, R.within ++ R'.within⟩ from rfl]; simp only [masked_iff, List.forall_mem_append]; tauto
/-- At one entry of the last index. -/
theorem vals_fixed (new : v ∉ varsOf ixs) : vals (update e v k) (ixs ++ [.on [v]]) = vals e (ixs ++ [.num k]) := by
  have : vals (update e v k) ixs = vals e ixs := List.map_congr_left fun y m => by
    cases y; swap; · rfl
    exact Aff.congr _ fun u j => update_of_ne (by rintro rfl; exact new (List.mem_flatMap.2 ⟨_, m, by rwa [radix_vars'] at j⟩)) ..
  simp only [vals, List.map_append] at this ⊢; simp [this]
theorem Both.Bits.fixed (h : x.Bits (⟨n, ixs ++ [.on [v]]⟩, w)) (le : k ≤ v.top) (new : v ∉ varsOf ixs) : x.Bits (⟨n, ixs ++ [.num k]⟩, w) := fun e o => by
  have := h _ (o.update le); unfold Cell.bits at *; rwa [vals_fixed new] at this
theorem Both.Dim.fixed (h : Both.Dim K x (⟨n, ixs ++ [.on [v]]⟩, w)) (le : k ≤ v.top) (name : v.name ≠ 94) (new : v ∉ varsOf ixs ++ K.switch.free) :
    Both.Dim K x (⟨n, ixs ++ [.num k]⟩, w) := by
  rw [List.mem_append, not_or] at new
  have key (g : Spec.Ex) (u : v ∉ g.free) (z : let y := Spec.Ex.leaf n (.on [⟨w - 1, 94⟩] :: ixs ++ [.on [v]]); x.Zero (y - y * g)) :
      let y := Spec.Ex.leaf n (.on [⟨w - 1, 94⟩] :: ixs ++ [.num k]); x.Zero (y - y * g) := fun e o => by
    have := z _ (o.update le); simp only [Ex.val_sub, Ex.val_mul, Ex.val_leaf] at this ⊢
    rwa [vals_fixed (by rintro (_ | ⟨_, m⟩); exacts [name rfl, new.1 m]), g.val_free fun _ j => update_of_ne (by rintro rfl; exact u j) ..] at this
  refine List.forall_mem_cons.2 ⟨key _ new.2 (h _ (.head _)), List.forall_mem_filterMap.2 fun u m z j => ?_⟩
  obtain ⟨q, i, rfl⟩ := Option.map_eq_some_iff.1 j
  replace m : u ∈ varsOf ixs := by simpa [Free.plane, Free.append, Free.num, Free.nil] using m
  exact key _ (fun c => new.1 (List.mem_singleton.1 c ▸ m)) (h _ (.tail _ (List.mem_filterMap.2 ⟨u, by simp [Free.plane, Free.append, m], by rw [i]; rfl⟩)))
theorem Exactly.of {vs} (h : vs ⊆ D.vars) (g : ∀ v ∈ D.vars, K.find v = none ∨ v ∈ vs) : Exactly K D vs :=
  fun v n => ⟨(h ·), fun m => (g v m).resolve_left n⟩
theorem Exactly.congr {us vs} (h : Exactly K D us) (e : ∀ v, v ∈ vs ↔ v ∈ us) : Exactly K D vs := fun v n => (e v).trans (h v n)
theorem Exactly.congr' {us vs} (h : Exactly K D us) (e : ∀ v, K.find v ≠ none → (v ∈ vs ↔ v ∈ us)) : Exactly K D vs := fun v n => (e v n).trans (h v n)
theorem Exactly.cons {vs} (h : Exactly K D vs) : Exactly K ((v, A) :: D) (v :: vs) := fun u n => by simp [← h u n, show Dict.vars ((v, A) :: D) = v :: D.vars from rfl]
theorem Exactly.append {vs} (h : Exactly K D vs) (E : Dict) : Exactly K (E ++ D) (vs ++ E.vars) := fun u n => by
  rw [show Dict.vars (E ++ D) = E.vars ++ D.vars from List.map_append, List.mem_append, List.mem_append, h u n, or_comm]
theorem Exactly.skip {vs} (h : Exactly K D vs) (no : K.find v = none) : Exactly K ((v, A) :: D) vs :=
  h.cons.congr' fun u n => by simp [show u ≠ v by rintro rfl; exact n no]
theorem Exactly.sub {vs us} (h : Exactly K D vs) (s : us ⊆ vs) : ∀ v ∈ us, K.find v = none ∨ v ∈ D.vars := fun v m => or_iff_not_imp_left.2 fun n => (h v n).1 (s m)
/-- Zoned tokens and further axes. -/
theorem Exactly.tok [Outline] {B} [S : Seats B] (l : K.Lacks [0, 1, 2, 3]) (E : Dict) {us} (e : ∀ v, v ∈ us ↔ v ∈ E.vars) :
    Exactly K (E ++ Seats.dict B) (varsOf (Nemotron.tok B us)) := by
  refine (Exactly.append (vs := varsOf B.token) (fun v n => iff_of_false (fun m => n ?_) fun m => n (l.find ?_)) E).congr (by simp [Free.tok, e])
  · simp only [Free.token, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> exact l.find (by simp [Batch.card, Batch.slot, Batch.span, pos])
  · obtain ⟨q, i, rfl⟩ := List.mem_map.1 m; have := S.listed.vars.subset (List.mem_map_of_mem i); simp at this ⊢; tauto
namespace Loose
variable {b : Spec.Ex}
theorem add (h : K.head z = none) : Loose K (z + b) := by rintro _ _ ⟨⟩; exact .inl h
theorem sub (h : K.head z = none) : Loose K (z - b) := add h
theorem mul : Loose K (z * b) := nofun
theorem inSum : Loose K (.sum v z) := nofun
theorem leaf : Loose K (.leaf n ixs) := nofun
theorem form {cs} (h : ¬K.stored c.table) : Loose K (c.form k cs) := by cases cs; exacts [nofun, add (Masks.head_mul (Masks.head_plane h))]
theorem number (h : ¬K.stored c.table) : Loose K (c.number k w) := form h
theorem rule (h : Loose K z) : K.rule z = K.live z.free (K.sums z) := by
  cases z <;> first | rfl | exact if_neg fun c => (h _ _ rfl).elim (fun e => by simp [e] at c) (· c.2)
end Loose
macro "headless" : tactic => `(tactic| repeat first
  | exact Masks.head_number | exact Masks.head_form | exact Masks.head_upTo | exact Masks.head_total | exact Masks.head_mul_mul | assumption | rfl
  | exact Masks.head_leaf (by assumption) | exact Masks.head_number_mul (by first | omega | decide) | with_reducible apply Masks.head_mul)
/-- Proves Loose, with tables that aren't stored in the context. -/
macro "loose" : tactic => `(tactic| first
  | exact Loose.mul | exact Loose.inSum | exact Loose.leaf | exact Loose.number (by assumption) | exact Loose.form (by assumption)
  | (refine Loose.add ?_; headless; done))
theorem Zone.along_iff : Z.Along D.axes η ↔ ∀ q ∈ D, Z.Along q.2 η := List.forall_mem_flatMap
theorem val_foldr {W vs} : (List.foldr K.masked z vs).val W e = (vs.map fun v => (K.masked v 1).val W e).prod * z.val W e := by
  induction vs with
  | nil => simp
  | cons v vs ih => rw [List.foldr_cons, Masks.val_masked, ih, List.map_cons, List.prod_cons, mul_assoc]
namespace Fit'
theorem mono (h : Fit' K Z x D) (s : E ⊆ D) : Fit' K Z x E := ⟨h.1, fun q m => h.2 q (s m)⟩
theorem cons (h : Fit' K Z x D) (g : Gate Z v A ((K.masked v 1).val x.W)) : Fit' K Z x ((v, A) :: D) := ⟨h.1, List.forall_mem_cons.2 ⟨g, h.2⟩⟩
theorem free (h : Fit' K Z x D) (no : K.find v = none) (l : ∀ u ∈ A, ∀ i, Z.live u i) : Fit' K Z x ((v, A) :: D) :=
  h.cons (by rw [Masks.masked_none no]; exact Gate.free l)
variable (h : Fit' K Z x D)
include h
theorem gate (m : Match D η e) (up : Z.up) {q} (i : q ∈ D) : (K.masked q.1 1).val x.W e = if Z.Along q.2 η then 1 else 0 :=
  h.2 q i up η e (m.mono (by simpa))
theorem lit {vs : List Var} (s : ∀ v ∈ vs, K.find v = none ∨ v ∈ D.vars) (m : Match D η e) (i : Z.In D η) : ∀ v ∈ vs, (K.masked v 1).val x.W e = 1 := fun v k => by
  obtain no | j := s v k; · rw [Masks.masked_none no]; rfl
  obtain ⟨q, o, rfl⟩ := List.mem_map.1 j; rw [h.gate m i.1 o, if_pos (Zone.along_iff.1 i.2 q o)]
theorem unlit {vs} (s : Exactly K D vs) (m : Match D η e) (up : Z.up) (i : ¬Z.In D η) : ∃ v ∈ vs, (K.masked v 1).val x.W e = 0 := by
  obtain ⟨q, j, no⟩ : ∃ q ∈ D, ¬Z.Along q.2 η := by simpa only [Zone.In, up, true_and, Zone.along_iff, not_forall, exists_prop] using i
  have := h.gate m up j; rw [if_neg no] at this
  exact ⟨_, (s _ fun c => by rw [Masks.masked_none c] at this; cases this).2 (List.mem_map_of_mem j), this⟩
theorem live_in {vs} (s : ∀ v ∈ vs, K.find v = none ∨ v ∈ D.vars) (m : Match D η e) (i : Z.In D η) : (K.live vs z).val x.W e = z.val x.W e := by
  rw [Masks.live, Ex.val_mul, val_foldr, h.1 e m.ok, if_pos i.1, List.prod_eq_one (List.forall_mem_map.2 fun v k => h.lit s m i v (List.mem_dedup.1 k))]; simp
theorem live {vs} (s : Exactly K D vs) (m : Match D η e) : (K.live vs z).val x.W e = if Z.In D η then z.val x.W e else 0 := by
  split; · exact h.live_in (s.sub fun _ => id) m ‹_›
  rw [Masks.live, Ex.val_mul, val_foldr, h.1 e m.ok]; split; swap; · simp
  obtain ⟨v, k, o⟩ := h.unlit s m ‹_› ‹_›
  rw [List.prod_eq_zero (List.mem_map.2 ⟨v, List.mem_dedup.2 k, o⟩)]; simp
theorem rule_at (s : ∀ v ∈ z.free, K.find v = none ∨ v ∈ D.vars) (m : Match D η e) (i : Z.In D η) : (K.rule z).val x.W e = (K.sums z).val x.W e := by
  unfold Masks.rule; split; swap; · exact h.live_in s m i
  split; swap; · exact h.live_in s m i
  exact congrArg (_ + ·) (h.live_in (fun v k => s v (List.mem_append_left _ k)) m i)
variable (V : D.Valid)
include V
omit h in
theorem _root_.Readable.Direct.Dict.Valid.matched {P : Place → Env → Prop} {Q : Env → Prop} (k : ∀ η e, Match D η e → (P η e ↔ Q e)) :
    (∀ η e, Match D η e → P η e) ↔ ∀ e, Ok e → Q e :=
  ⟨fun p e o => let ⟨η, m⟩ := V.place o; (k η e m).1 (p η e m), fun q η e m => (k η e m).2 (q e m.ok)⟩
theorem zero (l : Loose K z) (s : Exactly K D z.free) : ZeroIn Z D ((K.sums z).val x.W) ↔ x.Zero (K.rule z) :=
  V.matched fun η e m => by rw [l.rule, h.live s m]; split <;> simp [*]
theorem dead (s : Exactly K D (c.plane 0).free) (fresh : ∀ v ∈ (c.plane 0).free ++ K.switch.free, v.name ≠ 94) (pos : 0 < w) :
    DeadOut Z x D c w ↔ Both.Dim K x (c, w) := by
  let p : Var := ⟨w - 1, 94⟩; let y := Spec.Ex.leaf c.table (.on [p] :: c.ixs)
  have val e : y.val x.W e = c.bits x.W e (e p) := by simp [y, Cell.bits]
  have dim : Both.Dim K x (c, w) ↔ x.Zero (y - y * K.switch) ∧ ∀ v ∈ (c.plane 0).free, x.Zero (y - y * K.masked v 1) := by
    refine List.forall_mem_cons.trans (and_congr_right' (List.forall_mem_filterMap.trans (forall₂_congr fun v _ => ?_)))
    unfold Masks.masked; cases K.find v <;> simp [Both.Zero, y, p]
  rw [dim]
  refine ⟨fun d => ?_, fun d η e m no k lt => ?_⟩
  · have key (g : Spec.Ex) (u : ∀ η e, Match D η e → Z.In D η → g.val x.W e = 1) : x.Zero (y - y * g) := fun e o => by
      obtain ⟨η, m⟩ := V.place o; have : e p ≤ w - 1 := o p
      by_cases i : Z.In D η; · simp [u η e m i]
      simp [val, d η e m i (e p) (by omega)]
    exact ⟨key _ fun η e m i => by rw [h.1 e m.ok, if_pos i.1], fun v k => key _ fun η e m i => h.lit (s.sub fun _ => id) m i v k⟩
  · have o : Ok (update e p k) := m.ok.update (show k ≤ w - 1 by omega)
    have same (a : Spec.Ex) (u : a.free ⊆ (c.plane 0).free) : a.val x.W (update e p k) = a.val x.W e :=
      a.val_free fun v i => update_of_ne (by rintro rfl; exact fresh _ (List.mem_append_left _ (u i)) rfl) ..
    have key (g : Spec.Ex) (z : x.Zero (y - y * g)) (u : g.val x.W (update e p k) = 0) : c.bits x.W e k = 0 := by
      have := z _ o; rw [Ex.val_sub, Ex.val_mul, u, val, update_self, mul_zero, sub_zero, show c.bits x.W _ k = c.bits x.W e k from same (c.plane k) fun _ => id] at this
      exact zero_of_small this (by have := x.small c.table (k :: vals e c.ixs); have := abs_nonneg (c.bits x.W e k); unfold Cell.bits at *; omega)
    by_cases up : Z.up; swap; · exact key _ d.1 (by rw [h.1 _ o, if_neg up])
    obtain ⟨v, i, u⟩ := h.unlit s m up no
    refine key _ (d.2 v i) ((same _ ?_).trans u)
    unfold Masks.masked; cases K.find v <;> simp [Free.mul, Free.leaf, Free.on, Free.nil, Free.ofNat, i]
variable (st : K.stored n) (s : Exactly K D (Spec.Ex.leaf n ixs).free) (sub : z.free ⊆ (Spec.Ex.leaf n ixs).free)
include st s sub
theorem defined : Defined Z x D 1 n ixs ((K.sums z).val x.W) ↔ x.Zero (K.rule (.leaf n ixs - z)) := V.matched fun η e m => by
  rw [show K.rule (.leaf n ixs - z) = _ from if_pos ⟨by simp [Masks.head, st], sub⟩, Ex.val_add, h.live s m]; split <;> simp [sub_eq_add_neg]
theorem defined' {j} : Defined Z x D j n ixs ((K.sums z).val x.W) ↔ x.Zero (K.rule (.num j * .leaf n ixs - z)) := V.matched fun η e m => by
  rw [show K.rule (.num j * .leaf n ixs - z) = _ from if_pos ⟨congrArg Option.isSome (if_pos st), sub⟩, Ex.val_add, h.live (vs := Ex.free (_ * _)) s m]
  split <;> simp [sub_eq_add_neg]
end Fit'
theorem val_sums_sums {W vs} (n : List.Nodup vs) : (K.sums (z.sums vs)).val W e =
    Spec.summed vs (fun e => (vs.map fun v => (K.masked v 1).val W e).prod * (K.sums z).val W e) e := by
  have pull {vs} (g f : Env → ℤ) (u : ∀ v ∈ vs, ∀ e i, g (update e v i) = g e) e : Spec.summed vs (fun e => g e * f e) e = g e * Spec.summed vs f e := by
    induction vs generalizing e with
    | nil => rfl
    | cons v vs ih => simp only [Spec.summed, ih (List.forall_mem_cons.1 u).2, u v (.head _), mul_sum]
  induction vs generalizing e with
  | nil => simp [Spec.summed]
  | cons v vs ih =>
    refine sum_congr rfl fun i _ => ?_
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [pull _ _ fun u k e i => Ex.val_free _ fun w j => update_of_ne ?_ .., ← ih n.of_cons]; · exact Masks.val_masked
    rintro rfl; revert j; unfold Masks.masked; cases K.find v <;> simp [Free.mul, Free.leaf, Free.on, Free.nil, Free.ofNat]
    rintro rfl; exact n.notMem k
/-- A sum as K has it. -/
theorem Zoned.sumsK (E : Dict) (h : Zoned Z x (E ++ D) a ((K.sums z).val x.W)) (V : Dict.Valid (E ++ D)) (p : (Readable.bare A).Perm E.axes) (o : Dark Z x a E.axes)
    (f : Fit' K Z x E) : Zoned Z x D (Tensor.summed.V a A) ((K.sums (z.sums E.vars)).val x.W) := by
  refine (h.sums E V p o fun up η e m => ?_).congr fun _ _ _ _ => (val_sums_sums (V.sub (List.sublist_append_left ..)).vars).symm
  split
  · exact List.prod_eq_one (List.forall_mem_map.2 (f.lit (fun _ => .inr) m ⟨up, ‹_›⟩))
  · exact List.prod_eq_zero (List.mem_map.2 (f.unlit (fun _ _ => .rfl) m up fun i => ‹¬_› i.2))
theorem Zoned.sumK (v : Var) (h : Zoned Z x ((v, Readable.bare A) :: D) a ((K.sums z).val x.W)) (V : Dict.Valid ((v, Readable.bare A) :: D))
    (o : Dark Z x a (Readable.bare A)) (f : Fit' K Z x ((v, Readable.bare A) :: D)) : Zoned Z x D (Tensor.summed.V a A) ((K.sums (.sum v z)).val x.W) :=
  h.sumsK [(v, _)] V (by simp [Dict.axes]) (by simpa [Dict.axes] using o) (f.mono (by simp))
variable [Booked] {H S post : Known} {l l' : Log} {names : List Nm} {tabs : List Tab}
namespace Tells
variable (V : D.Valid)
include V
theorem ruleK (z) (o : Loose K z ∧ Exactly K D z.free) (u : Z.Spans D A)
    (s : ∀ x, H x → Fit' K Z x D ∧ Wears a A ∧ Zoned Z x D a ((K.sums z).val x.W)) (h : Tells H l names S tabs post) :
    Tells H (.ruled (Tensor.on.V a (Tensor.sized.V a true)) :: l) names (fun x => x.Zero (K.rule z) ∧ S x) tabs post :=
  ruled V (fun x k => let ⟨f, p, q⟩ := s x k; ⟨⟨q.fair.fitted, q.spans p u⟩, q.1, f.zero V o.1 o.2⟩) h
theorem ruledK (z) (o : Loose K z ∧ Exactly K D z.free) (u : Fitted A ∧ Z.Spans D (among A a.axes))
    (s : ∀ x, H x → Fit' K Z x D ∧ Eqs Z x D a ((K.sums z).val x.W)) (h : Tells H l names S tabs post) :
    Tells H (.ruled (Tensor.on.V a A) :: l) names (fun x => x.Zero (K.rule z) ∧ S x) tabs post :=
  ruled V (fun x k => ⟨u, (s x k).2, (s x k).1.zero V o.1 o.2⟩) h
theorem ownK (z) (o : Loose K z ∧ Exactly K D z.free) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t))
    (s : ∀ x, H x → Fit' K Z x D ∧ Eqs Z x D a ((K.sums z).val x.W)) (h : Tells H l names S tabs post) :
    Tells H (.own t a :: l) names (fun x => x.Zero (K.rule z) ∧ S x) tabs post :=
  ownOn V G u (fun x k => ⟨(s x k).2, (s x k).1.zero V o.1 o.2⟩) h
theorem tableK (s : Spells D ixs groups) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (laid : Covers groups (Grid.axes.V t)) (width : t.table.width = w ∧ 0 < w)
    (o : let vs := (Cell.plane ⟨n, ixs⟩ 0).free; Exactly K D vs ∧ ∀ v ∈ vs ++ K.switch.free, v.name ≠ 94) (f : ∀ x, H x → Fit' K Z x D)
    (h : Tells (fun x => H x ∧ (Spread x n groups t ∧ Unlit x n groups t) ∧ SitsOn Z x D t ⟨n, ixs⟩) l names S tabs post)
    (one : t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ .table t n groups :: l, u.Given x) tabs t n groups (.table t n groups :: l)) :
    Tells H (.table t n groups :: l) (n :: names) (fun x => (x.Bits (⟨n, ixs⟩, w) ∧ Both.Dim K x (⟨n, ixs⟩, w)) ∧ S x) tabs post :=
  tableOn V s G u laid width.1 (fun x k => (f x k).dead V o.1 o.2 width.2) h one
theorem keptK (z) (p : Spells D ixs groups) (st : Stores y A a) (laid : Covers groups (Readable.bare A)) (u : Z.Spans D A)
    (o : K.stored n ∧ Exactly K D (Spec.Ex.leaf n ixs).free ∧ z.free ⊆ (Spec.Ex.leaf n ixs).free)
    (s : ∀ x, H x → Fit' K Z x D ∧ Eqs Z x D a ((K.sums z).val x.W)) (h : Tells (fun x => H x ∧ NamedOn x n groups A y) l names S tabs post) :
    Tells H (.kept y n groups :: l) (n :: names) (fun x => x.Zero (K.rule (.leaf n ixs - z)) ∧ S x) tabs post :=
  keptOn V p st laid (fun x k => ⟨u, (s x k).2, (s x k).1.defined V o.1 o.2.1 o.2.2⟩) h
theorem entersK {r} (N : EntersOn t l r) (u : Z.Spans D (Grid.sized.V t)) (o : ∀ z ∈ r c, K.sums z = z ∧ Loose K z ∧ Exactly K D z.free)
    (s : ∀ x, H x → Fit' K Z x D ∧ SitsOn Z x D t c) (h : Tells H l' names S tabs post) :
    Tells H (l ++ l') names (fun x => (∀ z ∈ r c, x.Zero (K.rule z)) ∧ S x) tabs post :=
  entersOn N V u (fun x k => ⟨(s x k).2, forall₂_congr fun z m => by simpa only [(o z m).1] using (s x k).1.zero V (o z m).2.1 (o z m).2.2⟩) h
end Tells
/-- A prescribed table owes its plain rules at live entries. -/
theorem Pins.maskedPlace {q : Tab} (m : K.tab q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (o : ∀ z ∈ q.cell.plane 0 :: q.own.zero, ∀ v ∈ z.free, K.find v = none ∨ v ∈ D.vars)
    (h : ∀ x, H x → Fit' K Z x D ∧ ((∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ ξ, t.Mates η ξ → t.live ξ → ∀ v ∈ l, v.owner = t.table.id → v.At x ξ) → Rules.At { q.own with zero := q.own.zero.map K.sums } x.W e)) : Pins H tabs t n groups l :=
  .zonePlace m V G u w s fun x k c η e p i y => by
    obtain ⟨f, r⟩ := h x k; have r := r c η e p i y
    refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun z j => ?_, List.forall_mem_map.2 fun j _ => ?_⟩,
      List.forall_mem_append.2 ⟨r.2, nofun⟩, List.forall_mem_append.2 ⟨r.3, nofun⟩⟩
    · rw [f.rule_at (o z (.tail _ j)) p i]; exact r.1 _ (List.mem_map_of_mem j)
    · rw [Ex.val_sub, f.live_in (vs := (q.cell.plane j).free) (o (q.cell.plane 0) (.head _)) p i]; simp
theorem Pins.masked' {q : Tab} (m : K.tab q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (o : ∀ z ∈ q.cell.plane 0 :: q.own.zero, ∀ v ∈ z.free, K.find v = none ∨ v ∈ D.vars)
    (h : ∀ x, H x → Fit' K Z x D ∧ ((∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ v ∈ l, v.owner = t.table.id → v.At x η) → Rules.At { q.own with zero := q.own.zero.map K.sums } x.W e)) : Pins H tabs t n groups l :=
  maskedPlace m V G u w s o fun x k => (h x k).imp_right fun r c η e p i y => r c η e p i (y η ⟨p.range, fun _ _ => rfl⟩ ((u.live G p.range).2 i))
theorem Pins.masked {q : Tab} (m : K.tab q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (o : ∀ z ∈ q.cell.plane 0 :: q.own.zero, ∀ v ∈ z.free, K.find v = none ∨ v ∈ D.vars)
    (h : ∀ x, H x → Fit' K Z x D ∧ ((∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ v ∈ l, v.owner = t.table.id → v.At x η) → Rules.At { q.own with zero := q.own.zero.map K.sums } x.W e)) : Pins H tabs t n groups l :=
  masked' m V G u w s o fun x a => (h x a).imp_right fun k c => k fun v i n j p => c v i n j (.inl p)
end Readable.Direct
