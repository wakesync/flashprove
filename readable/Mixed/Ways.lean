-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ways of a scan keep the value of the claims. -/
import Mixed.WaysParts
import Modular.Floor
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace Readable.Direct.Mod
open List hiding keys span
open TermOf Ways Menu.Hybrid Mixed Readable.Model
open Readable.Mixed (byToken scanHeads headChannels members group either states ofBC)
variable [M : Readable.Mixed]
local notation "H" => byToken scanHeads
local notation "G" => tokens ++ group :: states
local notation "E" => by' (newName position Mixed.keys)
def seat : Axes := [card, slot]
theorem bare_split {name n l} : Bare (splitAxis name n l) := fun v m => by obtain ⟨_, _, rfl⟩ := mem_mapIdx.1 m; exact ⟨rfl, rfl⟩
/-- How the axes lie. -/
structure Laid : Prop where
  all : Proper (seat ++ (position ++ (group :: members ++ (headChannels ++ (Mixed.keys ++ either :: states)))))
  heads : ∀ v, v ∈ H ↔ v ∈ seat ∨ v ∈ position ∨ v = group ∨ v ∈ members
  (tokens : tokens = seat ++ position) (one : byToken [group] ~ seat ++ group :: position) (nodup : (H).Nodup) (span : span ∈ position)
theorem laid (h : proper (H ++ headChannels ++ Mixed.keys ++ either :: states)) : Laid := by
  simp only [proper, decide_eq_true_eq, all_eq_true] at h
  have p : (H ++ headChannels ++ Mixed.keys ++ either :: states) ~ seat ++ (position ++ (group :: members ++ (headChannels ++ (Mixed.keys ++ either :: states)))) := by
    have : H ~ seat ++ (position ++ group :: members) := .cons _ (.cons _ (.cons _ perm_append_comm))
    simpa only [append_assoc] using this.append_right (headChannels ++ (Mixed.keys ++ either :: states))
  refine ⟨⟨p.nodup_iff.1 h.1, ?_, fun v m => (h.2 v (p.symm.subset m)).1⟩, fun v => ?_, rfl, .cons _ (.cons _ (.swap ..)),
    h.1.of_append_left.of_append_left.of_append_left, .head _⟩
  · simp only [Bare, forall_mem_append, forall_mem_cons]
    exact ⟨by simp [seat, card, cardAxis, slot, axis], by simp [position, Outline.spanAxes, pos, axis], ⟨⟨rfl, rfl⟩, bare_split⟩, bare_split,
      by simp [Mixed.keys, Bfloat.keySpan, Model.key, axis], ⟨rfl, rfl⟩, bare_split⟩
  · simp only [Readable.Mixed.byToken, scanHeads, seat, show position = [Model.span, pos] from rfl, mem_append, mem_cons, not_mem_nil]; tauto
namespace Laid
variable (L : Laid) {A : Axes}
include L
theorem apart (v : Axis) : let p := v ∈ position; let m := v ∈ members; let c := v ∈ headChannels; let k := v ∈ Mixed.keys; let s := v ∈ states
    (v ∈ seat → ¬(p ∨ v = group ∨ m ∨ c ∨ k ∨ v = either ∨ s)) ∧ (p → ¬(v = group ∨ m ∨ c ∨ k ∨ v = either ∨ s)) ∧
    (v = group → ¬(m ∨ c ∨ k ∨ v = either ∨ s)) ∧ (m → ¬(c ∨ k ∨ v = either ∨ s)) ∧ (c → ¬(k ∨ v = either ∨ s)) ∧ (k → ¬(v = either ∨ s)) ∧ (v = either → ¬s) := by
  have := L.all.1; simp only [nodup_append, cons_append, nodup_cons, mem_append, mem_cons] at this; grind
theorem each : seat.Nodup ∧ position.Nodup ∧ members.Nodup ∧ headChannels.Nodup ∧ Mixed.keys.Nodup ∧ states.Nodup := by
  have := L.all.1; simp only [nodup_append, cons_append, nodup_cons] at this; tauto
end Laid
/-- Memberships in lists of axes. -/
macro "among " L:term : tactic => `(tactic| (
  intro v; have := Laid.apart $L v; have := Laid.heads $L v
  simp only [Laid.tokens $L, ofBC, take, mem_append, mem_cons, not_mem_nil, Perm.mem_iff (Laid.one $L)] at *; grind))
theorem Laid.proper (L : Laid) {A : Axes} (n : A.Nodup) (s : ∀ v ∈ A, v ∈ seat ++ (position ++ (group :: members ++ (headChannels ++ (Mixed.keys ++ either :: states))))) :
    Proper A := L.all.of_sub n s
macro "proper " L:term : tactic => `(tactic| (
  refine Laid.proper $L ?_ (by among $L)
  have := Laid.apart $L; have := Laid.each $L; have := Laid.heads $L; have := Laid.nodup $L
  simp only [Laid.tokens $L, nodup_append, nodup_cons, nodup_nil, mem_append, mem_cons, not_mem_nil, Perm.nodup_iff (Laid.one $L)] at *; grind))
variable [Setting] {θ : Tabs F} {a : Tensor.V} {s : Scan.V} {more : Axes} {t u : TermV} {f x : Place → F} (L : Laid)
section
include L
theorem Has.picked {n} (h : Has a θ f) (lt : n < 2) : Has (Tensor.fix.V a [either] n) θ (at' either n f) :=
  sum_picked (R := F) (e := either) lt ▸ h.fix (by proper L)
theorem Has.earlier (h : Has a θ f) : Has (earlier.V a) θ (E f) :=
  h.rename (show Proper position by proper L).2.1 (show Proper Mixed.keys by proper L).2.1 (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> rfl)
theorem mem_picked {v n} : v ∈ (Tensor.fix.V a [either] n).axes ↔ v ∈ a.axes ∧ v ≠ either := (mem_fix (show Proper [either] by proper L).2.1).trans (by simp)
theorem mem_earlier {v} (m : v ∈ (earlier.V a).axes) : v ∈ a.axes ∧ v ∉ position ∨ v ∈ Mixed.keys := by
  obtain ⟨w, k, rfl⟩ := (mem_rename (show Proper position by proper L).2.1 (show Proper Mixed.keys by proper L).2.1).1 m
  refine or_iff_not_imp_right.2 fun n => ?_
  rw [name_in n]; refine ⟨k, fun c => n ?_⟩
  have := names (a := span) (b := pos) (c := Bfloat.keySpan) (d := Model.key) (show Proper (position ++ Mixed.keys) by proper L).1
  obtain rfl | rfl : w = span ∨ w = pos := (mem_cons.1 c).imp_right mem_singleton.1
  exacts [this.1.symm ▸ .head _, this.2.symm ▸ .tail _ (.head _)]
end
/-- The tensors are in order, and on their axes. -/
structure Fits (s : Scan.V) (more : Axes) : Prop where
  (laid : Laid) (good : ∀ x ∈ Scan.all.V s, x.Good)
  (x : ∀ v ∈ s.x.axes, v ∈ H ++ more) (bc : ∀ v ∈ s.bc.axes, v ∈ tokens ++ ofBC) (query : ∀ v ∈ s.query.axes, v ∈ H) (octave : ∀ v ∈ s.octave.axes, v ∈ H)
  (unit : ∀ v, v ∈ s.unit.axes ↔ v ∈ tokens ++ ofBC.take 2) (windows : ∀ v ∈ s.windows.axes, v ∈ H ++ Mixed.keys) (skip : ∀ v ∈ s.skip.axes, v ∈ H)
  (onMembers : ∀ v ∈ s.onMembers.axes, v ∈ H ∧ v ∉ position)
theorem fits (h : Scan.fits.V s more) (g : ∀ x ∈ Scan.all.V s, (∀ v ∈ x.axes, v.masks = []) ∧ ∀ t ∈ x.terms, t.Good) : Fits s more := by
  obtain ⟨a, b, c, d, e⟩ := of_decide_eq_true h
  simp only [Scan.all.V, zip_cons_cons, zip_nil_left, all_cons, all_nil, within, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at d
  refine ⟨laid b, fun x m => ?_, d.1, d.2.1, d.2.2.1, d.2.2.2.1, fun v => (isPerm_iff.1 e).mem_iff.symm, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1,
    fun v m => ⟨d.2.2.2.2.2.2.2.1 v m, fun k => (by simpa [meets] using c : ∀ x ∈ position, x ∉ s.onMembers.axes) v k m⟩⟩
  have := all_eq_true.1 a x m; simp only [proper, decide_eq_true_eq, all_eq_true] at this
  exact ⟨⟨this.1.1, fun v k => ⟨(this.1.2 v k).2, (g x m).1 v k⟩, fun v k => (this.1.2 v k).1⟩, (g x m).2,
    fun t i f j v k z => (this.2 t i v (mem_vars.2 ⟨f, j, k⟩)).resolve_left (· z)⟩
theorem Weights.value {A these y} (w : Weights t a A these y) (h : Has a θ f) : t.val θ [] 0 = sumOn A (y.1.val θ * y.2.val θ * f) 0 :=
  (w.worth θ).trans (sumOn_congr .zero fun η r _ => congrArg (_ * ·) (h.2 η r))
/-- The decay from a key to a token, B and C. -/
def decay (s : Scan.V) (θ : Tabs F) : Place → F := s.windows.val θ * E (s.octave.val θ * at' either 0 (s.unit.val θ))
def side (s : Scan.V) (θ : Tabs F) (n : ℕ) : Place → F := at' either n (s.bc.val θ)
section
variable (L : Laid) (g : ∀ x ∈ Scan.all.V s, x.Good)
include L g
theorem has_paired : Has (Scan.paired.V s) θ (decay s θ) := by
  simp only [Scan.all.V, forall_mem_cons] at g
  exact (Has.self g.2.2.2.2.2.1).mul (((Has.self g.2.2.2.1).mul ((Has.self g.2.2.2.2.1).picked L two_pos)).earlier L)
theorem has_side {n} (lt : n < 2) : Has (Tensor.fix.V s.bc [either] n) θ (side s θ n) := (Has.self (g _ (.tail _ (.head _)))).picked L lt
theorem has_sums (h : Has s.x θ x) : Has (Scan.sums.V s) θ (sumOn Mixed.keys (decay s θ * sumOn states (side s θ 1 * E (side s θ 0)) * E x)) :=
  (((has_paired L g).mul (((has_side L g one_lt_two).mul ((has_side L g two_pos).earlier L)).summed L.each.2.2.2.2.2 bare_split)).mul
    (h.earlier L)).summed L.each.2.2.2.2.1 (show Proper Mixed.keys by proper L).2.1
theorem has_stateSums : Has (Scan.stateSums.V s) θ (sumOn (Mixed.keys ++ members) (s.onMembers.val θ * decay s θ * E (s.x.val θ * side s θ 0))) :=
  have p : Proper (Mixed.keys ++ members) := by proper L
  (((Has.self (g _ (by simp [Scan.all.V]))).mul (has_paired L g)).mul (((Has.self (g _ (.head _))).mul (has_side L g two_pos)).earlier L)).summed p.1 p.2.1
end
namespace Fits
variable (h : Fits s more)
include h
theorem off_side {A n} (d : ∀ v ∈ tokens ++ ofBC, v ∉ A ∨ v = either) : Off A (side s θ n) := fun η ξ e => val_congr fun v m => by
  by_cases k : v = either <;> simp [k]; exact e v ((d v (h.bc v m)).resolve_right k)
theorem off_unit {A n} (d : ∀ v ∈ tokens ++ ofBC.take 2, v ∉ A) : Off A (at' either n (s.unit.val θ)) := (off_val fun v m => d v ((h.unit v).1 m)).at _ _
theorem off_decay {A} (d : ∀ v ∈ A, v ∉ H ++ Mixed.keys ∧ v ≠ either) : Off A (decay s θ) := have L := h.laid
  (off_val fun v m k => (d v k).1 (h.windows v m)).mul (((off_val fun v m k => (d v k).1 (mem_append_left _ (h.octave v m))).mul
    (h.off_unit fun v m k => by have := d v k; revert v; among L)).named fun v k m => (d v k).1 (mem_append_right _ m))
theorem mem_paired : ∀ v ∈ (Scan.paired.V s).axes, v ∈ H ++ Mixed.keys := by
  have L := h.laid; intro v m
  obtain m | m := mem_mul.1 m; · exact h.windows v m
  obtain m | m := mem_earlier L m; swap; · exact mem_append_right _ m
  have := h.octave v; have := h.unit v; simp only [mem_mul, ofB.V, mem_picked L] at m; revert v; among L
theorem mem_sums : ∀ v ∈ (Scan.sums.V s).axes, v ∈ H ++ more := by
  have L := h.laid; intro v m
  simp only [Scan.sums.V, mem_summed (show Proper Mixed.keys by proper L).2.1, mem_summed (show Bare states from bare_split), mem_mul] at m
  have := h.mem_paired v; have := @mem_earlier _ _ s.x L v; have := @mem_earlier _ _ (ofB.V s.bc) L v; have := h.x v; have := h.bc v
  simp only [ofB.V, ofC.V, mem_picked L] at *; revert v; among L
end Fits
abbrev Kept (ts out : List TermV) : Prop := (∀ t ∈ out, t.Good) ∧ ∀ θ, owed θ out = owed θ ts
omit M in
theorem Kept.of {ts a b} (h : ∀ θ, ∃ x y, ((∀ t ∈ a, t.Good) ∧ owed θ a = x) ∧ ((∀ t ∈ b, t.Good) ∧ owed θ b = y) ∧ x + y = owed θ ts) :
    Kept ts (a ++ b) := ⟨let ⟨_, _, p, q, _⟩ := h 0; forall_mem_append.2 ⟨p.1, q.1⟩, fun θ => let ⟨_, _, p, q, e⟩ := h θ; sumVal_append.trans (by rw [← e, ← p.2, ← q.2]; rfl)⟩
omit M in
theorem owed_one : owed θ [t] = t.val θ [] 0 := add_zero _
theorem makes_byHeads (h : Fits s headChannels) (T : t.Good) : Makes (Scan.byHeads.V s t) (Kept [t]) := by
  have L := h.laid; have p : Proper H := by proper L
  have g := h.good; simp only [Scan.all.V, forall_mem_cons] at g
  have y θ : Has (Scan.y.V s) θ _ := (((Has.self g.2.2.1).mul ((Has.self g.2.2.2.2.1).picked L one_lt_two)).mul
    (has_sums L h.good (.self g.1))).add ((Has.self g.2.2.2.2.2.2.1).mul (.self g.1))
  refine .bind (makes_weights T (y 0).1 (by proper L) (fun v m => ?_) bare_split) fun z ⟨w, free⟩ => .bind (makes_stored p.2.1) fun x' hx => ?_
  · have := h.mem_sums v; have := h.query v; have := h.unit v; have := h.skip v; have := h.x v
    simp only [Scan.y.V, mem_add, mem_mul, ofC.V, mem_picked L] at m; revert v; among L
  replace free := free.resolve_left fun e => (L.apart _).2.1 L.span (by simp [e, L.span])
  have X θ := hx.2 θ _ (((Has.self w.good.1).mul (.self g.1)).summed L.each.2.2.2.1 bare_split)
  have g' : ∀ x ∈ Scan.all.V { s with x := x' }, x.Good := forall_mem_cons.2 ⟨(X 0).1, (forall_mem_cons.1 h.good).2⟩
  refine .bind (makes_store g' p.2.1) fun d hd => .bind (makes_stored p.2.1) fun e he => .pure (.of fun θ => ⟨_, _,
    (((Has.self g.2.2.1).mul ((Has.self g.2.2.2.2.1).picked L one_lt_two)).mul (he.2 θ _ ((Has.self w.good.2).mul (hd.2 θ _ (has_sums L g' (X θ)))))).whole p.1 ?_,
    (((Has.self w.good.2).mul (.self g.2.2.2.2.2.2.1)).mul (X θ)).whole p.1 ?_, ?_⟩)
  · intro v; have := h.query v; have := h.unit v; simp only [mem_mul, mem_picked L, he.1]; revert v; among L
  · intro v; have := h.skip v; have := w.within v; have := w.second v; simp only [mem_mul, hx.1]; revert v; among L
  rw [owed_one, w.value (y θ), sumOn_append, ← sumOn_add]
  refine congrFun (congrArg _ (by_heads (P := position) (K := Mixed.keys) ⟨?_, ?_⟩ (off_val free) (off_val fun v m => ?_) (off_val w.second)
    ((off_val fun v m => ?_).mul (h.off_unit ?_)) (off_val fun v m => ?_) ((h.off_decay ?_).mul (.sum ((h.off_side ?_).mul ((h.off_side ?_).named ?_)) _))).symm) 0
  any_goals among L
  · have := w.within v; revert v; among L
  · have := h.query v; revert v; among L
  · have := h.skip v; revert v; among L
theorem makes_byStates (h : Fits s []) (T : t.Good) : Makes (Scan.byStates.V s t) (Kept [t]) := by
  have L := h.laid; have p : Proper (G) := by proper L
  have y θ := has_sums (θ := θ) L h.good (.self (h.good _ (.head _)))
  refine .bind (makes_weights T (y 0).1 (by proper L) (fun v m => by simpa using h.mem_sums v m) bare_split) fun z ⟨w, _⟩ => ?_
  have g' : ∀ x ∈ Scan.all.V { s with onMembers := z.1 }, x.Good := by
    have := h.good; have := w.good.1; simp only [Scan.all.V, forall_mem_cons] at *; tauto
  refine .bind (makes_store g' p.2.1) fun d hd => .bind (makes_stored p.2.1) fun c hc => .pure ?_
  have k θ := (((Has.self w.good.2).mul (hd.2 θ _ (has_stateSums L g'))).mul (hc.2 θ _ (has_side L h.good one_lt_two))).whole p.1 (by
    intro v; have := w.within v; have := w.second v; simp only [mem_mul, hd.1, hc.1]; revert v; among L)
  refine ⟨(k 0).1, fun θ => ?_⟩
  rw [(k θ).2, owed_one, w.value (y θ), sumOn_same L.nodup (l' := (tokens ++ [group]) ++ members) (show Proper _ by proper L).1 (by among L),
    ← singleton_append (x := group), ← append_assoc, sumOn_append, sumOn_append (l' := members)]
  refine congrFun (congrArg _ (by_states (off_val fun v m => ?_) (off_val w.second) (h.off_side ?_) (h.off_side ?_) (off_val fun v m => ?_)
    (off_val fun v m => ?_) (h.off_decay ?_) ((off_val fun v m => ?_).named ?_)).symm) 0
  any_goals among L
  iterate 3 have := w.within v; revert v; among L
  have := h.x v; revert v; among L
theorem Fits.onKeys (h : Fits s []) {z q o : Tensor.V} (Z : ∀ a ∈ z.axes, a ∈ G ∧ a ∉ position) (Q : ∀ a ∈ q.axes, a ∈ G ∧ a ∉ states)
    (O : ∀ a ∈ o.axes, (a ∈ G ∧ a ∉ states) ∧ a ∉ position) :
    sumOn ((seat ++ [group]) ++ (members ++ position)) (o.val θ * s.onMembers.val θ * s.octave.val θ *
      by' (newName Mixed.keys position) (sumOn position (q.val θ * s.windows.val θ)) * s.x.val θ *
      sumOn [either] ((fun η => if index [either] η = 0 then 1 else 0) * s.unit.val θ * sumOn states (z.val θ * s.bc.val θ))) 0 =
    sumOn (G) (z.val θ * (q.val θ * o.val θ) * sumOn (Mixed.keys ++ members) (s.onMembers.val θ * decay s θ * E (s.x.val θ * side s θ 0))) 0 := by
  have L := h.laid
  rw [sumOn_same (l := G) (l' := (seat ++ [group]) ++ (position ++ states)) (show Proper _ by proper L).1 (show Proper _ by proper L).1 (by among L),
    both (seat ++ [group]), both (seat ++ [group]), both members, both position, folded (e := either) two_pos ((L.apart _).2.2.2.2.2.2 rfl)
      (off_val fun a m => by have := Z a m; revert a; among L)]
  have off {A} {a : Tensor.V} {P : Axis → Prop} (k : ∀ v ∈ a.axes, P v) (d : ∀ v, P v → v ∉ A) : Off A (a.val θ) := off_val fun v m => d v (k v m)
  exact congrFun (congrArg _ (by_keys' (P := position) (K := Mixed.keys) rfl rfl (show Proper _ by proper L).1 ⟨rfl, rfl⟩ ⟨by among L, by among L⟩
    (off Z fun _ => And.right) (off Z (by among L)) (off Z (by among L)) (off Q fun _ => And.right) (off Q (by among L)) (off Q (by among L))
    (off O fun _ => And.right) (off O (by among L)) (off h.onMembers fun _ => And.right) (off h.onMembers (by among L)) (off h.windows (by among L))
    (((off h.octave (by among L)).mul (h.off_unit (by among L))).mul (off h.x (by among L))) (h.off_side (by among L))
    (off O fun _ k => k.1.2) (off h.onMembers (by among L)) (((off h.octave (by among L)).mul (h.off_unit (by among L))).mul (off h.x (by among L))))) 0
theorem on_states (L : Laid) {z o b : Place → F} (Z : Off [either] z) (O : Off [either] o) (S : Off states o) :
    sumOn ((tokens ++ [group]) ++ [either]) (o * (fun η => if index [either] η = 1 then 1 else 0) * sumOn states (z * b)) 0 =
    sumOn (G) (z * o * at' either 1 b) 0 := by
  rw [show G = (tokens ++ [group]) ++ states by simp, both _ [either], both _ states, mul_comm o,
    folded (e := either) one_lt_two ((L.apart _).2.2.2.2.2.2 rfl) Z, O.at_eq, push S, mul_left_comm, mul_assoc]
theorem makes_byKeys (h : Fits s []) (T : t.Good) (U : u.Good) : Makes (Scan.byKeys.V s t u) (Kept [t, u]) := by
  have L := h.laid; have p : Proper (G) := by proper L
  have q : Proper H := by proper L
  have P : Proper position := by proper L
  have K : Proper Mixed.keys := by proper L
  have g := h.good; simp only [Scan.all.V, forall_mem_cons] at g
  have y θ := has_stateSums (θ := θ) L h.good; have c θ := has_side (θ := θ) L h.good one_lt_two
  have sub : (Scan.stateSums.V s).axes ⊆ G := fun v m => by
    simp only [Scan.stateSums.V, mem_summed (show Proper (Mixed.keys ++ members) by proper L).2.1, mem_mul] at m
    have := h.mem_paired v; have := @mem_earlier _ _ (s.x * ofB.V s.bc) L v; have := h.x v; have := h.bc v; have := h.onMembers v
    simp only [ofB.V, mem_picked L, mem_mul] at *; revert v; among L
  refine .bind (makes_weights T (y 0).1 p sub bare_split) fun z ⟨w, free⟩ => .bind (makes_weights U (c 0).1 p (fun v m => ?_) bare_split)
    fun z' ⟨w', _⟩ => .bind .require fun _ same => ?_
  · have := h.bc v; simp only [ofC.V, mem_picked L] at m; revert v; among L
  replace free := free.resolve_left fun e => (L.apart _).2.1 L.span (by simp [e, L.span])
  obtain ⟨r, one, rest⟩ := w.rest; have good := w.good.2.terms r (one ▸ .head _)
  rw [one, head!_cons]
  refine .bind (makes_weights ⟨⟨T.coef, forall_mem_cons.2 ⟨T.vars _ w.head, good.vars⟩⟩, forall_mem_cons.2 ⟨T.atoms _ w.head, good.atoms⟩⟩
    (y 0).1 p sub P.2.1) fun x ⟨v, _⟩ => .bind (makes_stored q.2.1) fun reach hr => .bind (makes_stored q.2.1) fun on ho =>
    .bind (.bind (makes_stored g.2.2.2.2.1.axes.2.1) fun _ k => .pure (Q := fun y : Tensor.V => y.axes = _ ∧ ∀ θ f, Has _ θ f → Has y θ f) k) fun fold hf =>
    .bind (makes_vectorOn (show Proper [either] by proper L).2.1) fun e₀ h₀ => .bind (makes_stored (show Proper (Readable.Mixed.byToken [group]) by proper L).2.1) fun b hb =>
    .bind (makes_vectorOn (show Proper [either] by proper L).2.1) fun e₁ h₁ => .pure (.of fun θ => ?_)
  have lies a (m : a ∈ x.1.axes ++ x.2.axes) : a ∈ G ∧ a ∉ states := (v.within a m).imp_right fun k =>
    let ⟨f, i, j⟩ := mem_variablesOf.1 k; w.second a (w.good.2.free r (one ▸ .head _) f i a j (p.2.1 a (v.within a m).1).1)
  have F := hf.2 θ _ (((Has.self w.good.1).mul (.self g.2.1)).summed L.each.2.2.2.2.2 bare_split)
  have R := hr.2 θ _ ((((Has.self v.good.1).mul (.self g.2.2.2.2.2.1)).summed P.1 P.2.1).rename K.2.1 P.2.1 (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> rfl))
  have off : Off [either] (z.1.val θ) := off_val fun a m => by have := w.within a; revert a; among L
  refine ⟨_, _, (((ho.2 θ _ ((((Has.self v.good.2).mul (.self g.2.2.2.2.2.2.2.1)).mul (.self g.2.2.2.1)).mul R)).mul (.self g.1)).mul
      (hb.2 θ _ ((((h₀.2 θ).mul (.self g.2.2.2.2.1)).mul F).summed (by simp) (show Proper [either] by proper L).2.1))).whole
      (A := (seat ++ [group]) ++ (members ++ position)) (show Proper _ by proper L).1 ?_,
    (((Has.self w'.good.2).mul (h₁.2 θ)).mul F).whole (A := (tokens ++ [group]) ++ [either]) (show Proper _ by proper L).1 ?_,
    congrArg₂ _ ?_ (Eq.trans ?_ (add_zero _).symm)⟩
  · intro a; have := h.x a; simp only [mem_mul, ho.1, hb.1]; revert a; among L
  · intro a; have := w'.within a; have := w'.second a; have := h.unit a; simp only [mem_mul, h₁.1, hf.1]; revert a; among L
  · rw [w.value (y θ)]
    exact (h.onKeys (fun a m => ⟨(w.within a (mem_append_left _ m)).1, free a m⟩) (fun a m => lies a (mem_append_left _ m))
      fun a m => ⟨lies a (mem_append_right _ m), v.second a m⟩).trans (sumOn_congr .zero fun η r _ => congrArg (· * _) (congrArg (_ * ·)
        ((v.both θ η r).trans (rest θ η r).symm)))
  · rw [w'.value (c θ)]
    refine (on_states L off (off_val fun a m => by have := w'.within a; revert a; among L) (off_val w'.second)).trans
      (sumOn_congr .zero fun ξ k _ => ?_)
    simp only [Pi.mul_apply, side]; congr 2
    exact (((Has.self w.good.1).sumVal p.2.1 (fun a m _ => (w.within a (mem_append_left _ m)).1) k).symm.trans
      (alike_sum w.good.1.terms w'.good.1.terms same)).trans ((Has.self w'.good.1).sumVal p.2.1 (fun a m _ => (w'.within a (mem_append_left _ m)).1) k)
/-- **The ways keep the value.** -/
theorem keeps_scanWays : KeepsValue scanWays.V := fun ts g => by
  unfold scanWays.V; dsimp only
  generalize e : map _ _ = l
  rcases l with _ | ⟨x, _ | ⟨bc, _ | ⟨q, _ | ⟨o, _ | ⟨n, _ | ⟨w, _ | ⟨k, _ | ⟨m, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact .fail
  refine .bind .require fun _ h => ?_
  obtain ⟨ne, h⟩ := of_decide_eq_true h
  obtain _ | ⟨t, ts⟩ := ts; · exact .fail
  have T := g t (.head _)
  replace h := fits h fun a m => by
    obtain ⟨f, i, rfl⟩ := mem_map.1 ((congrArg (a ∈ ·) e).mpr m)
    obtain ⟨c, _ | ⟨b, fs⟩⟩ := t; · exact absurd rfl ne
    have := ((Atom.V.good_iff.1 (T.atoms b (.head _))).2 _ (by rw [getLast!_eq_getLast?_getD, getLast?_eq_some_getLast ne]; exact getLast_mem ne)).atoms f i
    exact ⟨fun v j => (this.fine.axes v j).2, (Atom.V.good_iff.1 this).2⟩
  obtain _ | ⟨u, _ | _⟩ := ts; rotate_right; · exact .fail
  · dsimp only; split <;> rename_i c
    exacts [makes_byHeads (by rwa [if_pos c] at h) T, makes_byStates (by rwa [if_neg c] at h) T]
  exact .bind .require fun _ c => makes_byKeys (by rwa [if_neg (of_decide_eq_true c)] at h) T (g u (.tail _ (.head _)))
end Readable.Direct.Mod
