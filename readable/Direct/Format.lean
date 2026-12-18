-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a format states, and what its gadgets add to that. -/
import Direct.Twins.Format
import Direct.TensorAlgebra
import Direct.FormatSums
noncomputable section
namespace Readable
open Direct Direct.Once Finset Function Model
local notation "𝔽" => Direct.F
variable [Setting]

def Atom.V.part (w : Atom.V) : ℕ := match w.kind with | .weight _ part .. => part | _ => 0
/-- The entries of a committed tensor, one after the other. -/
def Atom.V.entry (w : Atom.V) (θ : Tabs 𝔽) (n : ℕ) : 𝔽 := θ (w.reads.headD 0) [w.part, n]
def Atom.V.limb (w : Atom.V) (θ : Tabs 𝔽) (n l : ℕ) : 𝔽 := θ (w.reads.headD 0) [w.part, n, l]
def Values.Has (q : Values) (x : ℕ → 𝔽) : Prop := ∃ r ∈ q.listed, (List.range 4).map x = r.map (↑)
/-- Entry n is among the values. -/
def Atom.V.Among (w : Atom.V) (q : Values) (θ : Tabs 𝔽) (n : ℕ) : Prop :=
  q.unit.elim (Once.Among q.least q.most (w.entry θ n)) fun _ => q.Has (w.limb θ n)
structure Atom.V.Weight [M : Outline] (w : Atom.V) (oracle : ℕ) : Prop where
  (axes : Proper w.axes) (reads : w.reads = [oracle])
  (tag : w.tag.number = none) (plain : w.parts = [] ∧ (∀ m ∈ w.masks, m = []) ∧ w.way = 0 ∧ w.beside = [] ∧ w.onLimb = none ∧ w.reach = 92)
  kind : ∃ rows line, w.kind = .weight oracle w.part rows line ∧ M.cards ∣ volume (w.axes.take rows)
theorem Atom.V.Weight.has [Outline] {w : Atom.V} {o} (h : w.Weight o) (θ) : Has w θ fun η => w.entry θ (index w.axes η) :=
  let ⟨_, _, k, _⟩ := h.kind; (has_weight h.axes k (by simp [h.reads]) h.tag h.plain).congr (by simp [entry, h.reads])
theorem bears_first {a : Tensor.V} {v m p} (z : v.copy = 0) (k : Marks ((a.terms.flatMap (·.factors)).find? p).toList v m) : a.Bears v m :=
  let ⟨f, i, j⟩ := marks_iff.1 k; let ⟨s, x, y⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some (Option.mem_toList.1 i)); ⟨z, s, x, marks_iff.2 ⟨f, y, j⟩⟩
theorem Tensor.V.Good.written {a : Tensor.V} (h : a.Good) : Tensor.written.V a = a.axes := (List.map_congr_left fun v m => sizedBy_eq
  (fun x k => h.plain v x (bears_first (h.axes.2.1 v m).1 k)) (h.axes.2.1 v m).2).trans (List.map_id _)
theorem makes_marks {A : Axes} (b : Bare A) {p} : Makes (marking.V A p) (Shows · A fun η => if p (index A η) then 1 else 0) :=
  (makes_numbers' b).mono fun _ h => h.1.of fun q η r => by simp [indicator, index_lt r q.volume_pos]

namespace Format
/-- **What the format states.** -/
structure V.Holds (x : V) (θ : Tabs 𝔽) : Prop where
  members : ∀ m ∈ x.members, ∀ n < volume m.1.axes, m.1.Among m.2 θ n
  rules : ∀ a ∈ x.rules, ∀ η, InRange η → a.val θ η = 0
/-- Members are given tensors, or the parts of the advice in their order. -/
structure V.Fine [Outline] (x : V) (given : Atom.V → Prop) : Prop where
  members : ∀ m ∈ x.members, given m.1 ∨ m.1.Weight x.advice
  rules : ∀ a ∈ x.rules, a.Good
  order : (x.members.toList.filter (·.1.reads = [x.advice])).map (·.1.part) = List.range x.parts
  apart : ∀ w, given w → ∃ o ≠ x.advice, w.Weight o
/-- Equal but for advice that is still to come. -/
def V.Same (x : V) (θ θ' : Tabs 𝔽) : Prop := ∀ i l, (i = x.advice → l.headD 0 < x.parts) → θ' i l = θ i l
/-- x' states what x does, and that some advice shows C. -/
structure V.Step (x x' : V) (C : Tabs 𝔽 → Prop) : Prop where
  (advice : x'.advice = x.advice) (parts : x.parts ≤ x'.parts)
  sound : ∀ θ, x'.Holds θ → x.Holds θ ∧ C θ
  fill : ∀ θ, C θ → ∃ θ', x.Same θ θ' ∧ ∀ ϑ, x'.Same θ' ϑ → x.Holds ϑ → x'.Holds ϑ
variable [M : Outline] {given : Atom.V → Prop} {U α β : Type} {u : Tabs 𝔽 → U} {C D E : U → Prop}
/-- m returns what meets Q and states C of the values u, which read no later advice. -/
def Adds (given : Atom.V → Prop) (u : Tabs 𝔽 → U) (m : StateT V Direct.V α) (Q : α → Prop) (C : U → Prop) : Prop :=
  ∀ x : V, x.Fine given → (∀ θ θ', x.Same θ θ' → u θ' = u θ) → Makes (m x) fun y => Q y.1 ∧ y.2.Fine given ∧ x.Step y.2 (C <| u ·)
omit M in
theorem V.Same.mono {x x' : V} {θ θ'} (h : x'.Same θ θ') (a : x'.advice = x.advice) (p : x.parts ≤ x'.parts) : x.Same θ θ' :=
  fun i l k => h i l fun e => (k (e.trans a)).trans_le p
omit M in
theorem V.Step.trans {x y z : V} {C D E} (h : x.Step y C) (g : y.Step z D) (s : ∀ θ, C θ → D θ → E θ)
    (f : ∀ θ, E θ → C θ ∧ ∀ θ', x.Same θ θ' → D θ') : x.Step z E :=
  ⟨g.advice.trans h.advice, h.parts.trans g.parts, fun θ k => have := h.sound θ (g.sound θ k).1; ⟨this.1, s θ this.2 (g.sound θ k).2⟩, fun θ e =>
    let ⟨a, p, q⟩ := h.fill θ (f θ e).1; let ⟨b, p', q'⟩ := g.fill a ((f θ e).2 a p)
    ⟨b, fun i l k => (p'.mono h.advice h.parts i l k).trans (p i l k),
      fun ϑ r k => q' ϑ r (q ϑ (fun i l k => (r.mono g.advice g.parts i l k).trans (p' i l k)) k)⟩⟩
namespace Adds
variable {m : StateT V Direct.V α} {Q : α → Prop} {R : β → Prop} {a : Tensor.V} {f : U → Place → 𝔽} {w : Atom.V}
theorem pure {y} (h : Q y) : Adds given u (pure y) Q fun _ => True := fun _ p _ =>
  .pure ⟨h, p, rfl, le_rfl, fun _ h => ⟨h, trivial⟩, fun θ _ => ⟨θ, fun _ _ _ => rfl, fun _ _ => id⟩⟩
theorem mono {Q'} (h : Adds given u m Q C) (q : ∀ y, Q y → Q' y) (e : ∀ θ, C (u θ) ↔ D (u θ)) : Adds given u m Q' D := fun x p s =>
  (h x p s).mono fun y k => ⟨q _ k.1, k.2.1, by simpa only [e] using k.2.2⟩
theorem congr (h : Adds given u m Q C) (e : ∀ θ, C (u θ) ↔ D (u θ)) : Adds given u m Q D := h.mono (fun _ => id) e
theorem bind {k : α → StateT V Direct.V β} (h : Adds given u m Q C) (g : ∀ y, Q y → Adds given u (k y) R D) :
    Adds given u (m >>= k) R fun z => C z ∧ D z := fun x p s => (h x p s).bind fun y ⟨q, p', t⟩ =>
  (g _ q _ p' fun _ _ e => s _ _ (e.mono t.advice t.parts)).mono fun _ ⟨r, p'', t'⟩ =>
    ⟨r, p'', t.trans t' (fun _ => And.intro) fun _ e => ⟨e.1, fun _ k => s _ _ k ▸ e.2⟩⟩
theorem made {m : Direct.V α} {k : α → StateT V Direct.V β} (h : Makes m Q) (g : ∀ y, Q y → Adds given u (k y) R C) :
    Adds given u (StateT.lift m >>= k) R C := fun x p s => h.bind fun y q => g y q x p s
theorem shown {m : Direct.V Atom.V} {Q} {k : Tensor.V → StateT V Direct.V β} (h : Makes m Q) (g : ∀ y, Q y → Adds given u (k y) R C) :
    Adds given u ((StateT.lift m >>= fun a => Pure.pure (a : Tensor.V)) >>= k) R C := made h g
theorem fail : Adds given u (StateT.lift V.fail) Q C := fun _ _ _ => .fail
theorem when {c : Prop} [Decidable c] {m : StateT V Direct.V Unit} {k : Unit → StateT V Direct.V β} (h : c → Adds given u m (fun _ => True) C)
    (g : Adds given u (k ()) R D) : Adds given u (if c then m >>= k else k ()) R fun z => (c → C z) ∧ D z := by
  split
  · exact ((h ‹_›).bind fun _ _ => g).congr (by simp [*])
  · exact g.congr (by simp [*])
theorem forIn {l : List α} {k : α → PUnit → StateT V Direct.V (ForInStep PUnit)} {C : α → U → Prop}
    (h : ∀ y ∈ l, Adds given u (k y ⟨⟩) (fun r => r = .yield ⟨⟩ ∧ Q y) (C y)) : Adds given u (forIn l ⟨⟩ k) (fun _ => ∀ y ∈ l, Q y) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (pure nofun).congr (by simp)
  | cons y l ih =>
    rw [List.forIn_cons]
    refine ((h y (.head _)).bind (D := fun z => ∀ y ∈ l, C y z) fun r ⟨e, q⟩ => ?_).congr fun _ => by rw [List.forall_mem_cons]
    subst e; exact (ih fun y m => h y (.tail _ m)).mono (fun _ k => List.forall_mem_cons.2 ⟨q, k⟩) fun _ => .rfl
theorem rule (h : ∀ θ, Has a θ (f (u θ))) : Adds given u (rule.V a) (fun _ => True) fun z => ∀ η, InRange η → f z η = 0 := fun x p s => by
  have g := (h 0).1
  have e (θ) : V.Holds { x with rules := x.rules.push a } θ ↔ x.Holds θ ∧ ∀ η, InRange η → f (u θ) η = 0 :=
    ⟨fun k => ⟨⟨k.1, fun b m => k.2 b (by simp [m])⟩, fun η r => (h θ).2 η r ▸ k.2 a (by simp) η r⟩,
      fun k => ⟨k.1.1, Array.forall_mem_push.2 ⟨fun η r => ((h θ).2 η r).trans (k.2 η r), k.1.2⟩⟩⟩
  rw [rule.V, g.sized, g.on fun v m => (g.axes.2.1 v m).2]
  exact .pure ⟨trivial, ⟨p.1, Array.forall_mem_push.2 ⟨g, p.2⟩, p.3, p.4⟩, rfl, le_rfl, fun θ => (e θ).1,
    fun θ c => ⟨θ, fun _ _ _ => rfl, fun ϑ k b => (e ϑ).2 ⟨b, s _ _ k ▸ c⟩⟩⟩
omit M in
theorem holds_member {x : V} {n q θ} : V.Holds { x with parts := n, members := x.members.push q } θ ↔
    x.Holds θ ∧ ∀ n < volume q.1.axes, q.1.Among q.2 θ n :=
  ⟨fun k => ⟨⟨fun b m => k.1 b (by simp [m]), k.2⟩, k.1 q (by simp)⟩, fun k => ⟨Array.forall_mem_push.2 ⟨k.2, k.1.1⟩, k.1.2⟩⟩
theorem among (h : given w) {least most unit} {t : U → ℕ → Prop} (e : ∀ θ, w.Among ⟨least, most, unit⟩ θ = t (u θ)) :
    Adds given u (member.V w least most unit) (fun _ => True) fun z => ∀ n < volume w.axes, t z n := fun x p s => by
  obtain ⟨o, ne, k⟩ := p.apart w h
  exact .pure ⟨trivial, ⟨Array.forall_mem_push.2 ⟨.inl h, p.1⟩, p.2, by simpa [k.reads, ne] using p.3, p.4⟩, rfl, le_rfl,
    fun θ k => by simpa only [e] using holds_member.1 k, fun θ c => ⟨θ, fun _ _ _ => rfl, fun ϑ k b => holds_member.2 ⟨b, by rwa [e, s _ _ k]⟩⟩⟩
theorem member (h : given w) {t : U → ℕ → 𝔽} (e : ∀ θ, w.entry θ = t (u θ)) {least most} :
    Adds given u (member.V w least most none) (fun _ => True) fun z => ∀ n < volume w.axes, Among least most (t z n) :=
  among h fun θ => e θ ▸ rfl
omit [Setting] in
theorem mem_adviceAxes {limb : Axis} {A : Axes} (n : (adviceAxes limb A).Nodup) : limb ∉ A ∧
    ∀ v, (v = limb ∨ v ∈ A → v ∈ adviceAxes limb A) ∧ (v ∈ adviceAxes limb A → v = limb ∨ v ∈ A ∨ v = Model.card ∧ ¬M.cards ∣ volume A) := by
  have d : ¬M.cards ∣ volume (limb :: A) → ¬M.cards ∣ volume A := mt fun h => volume_cons ▸ h.mul_left _
  simp only [adviceAxes, List.partition_eq_filter_filter] at n ⊢
  replace n := (List.nodup_cons.1 (List.nodup_middle.1 n)).1
  split_ifs at n ⊢ with c <;> simp only [List.isEmpty_iff, List.filter_eq_nil_iff] at c <;> simp at n ⊢ <;> grind
omit M in
theorem lift_run {m : Direct.V α} {k : α → StateT V Direct.V β} {x R} (h : Makes m Q) (g : ∀ y, Q y → Makes (k y x) R) : Makes ((StateT.lift m >>= k) x) R := h.bind g
omit M in
theorem modify_run {f : V → α × V} {k : α → StateT V Direct.V β} {x R} (g : Makes (k (f x).1 (f x).2) R) : Makes ((StateT.modifyGet f >>= k) x) R := g
theorem limbs_run {limb A most} (b : Bare (limb :: A)) (x : V) : Makes (limbs.V limb A most x) fun y => ∃ w : Atom.V, w.Weight x.advice ∧ w.part = x.parts ∧
    w.axes = adviceAxes limb A ∧ y = (↑w, { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, most, none⟩) }) := by
  refine lift_run .require fun _ r => ?_
  obtain ⟨n, p⟩ := of_decide_eq_true r
  have B : Bare (adviceAxes limb A) := fun v m => by
    obtain rfl | m | ⟨rfl, -⟩ := ((mem_adviceAxes (n.of_map _)).2 v).2 m; exacts [b _ (.head _), b _ (.tail _ m), ⟨rfl, rfl⟩]
  have e : bare (adviceAxes limb A) = _ := Unmasked.bare fun v m => (B v m).2
  generalize h : List.find? _ _ = rows; cases rows; · exact .fail
  rw [Option.elim]
  refine modify_run <| lift_run (Q := fun _ => True) (fun _ => Gives.fresh.mono fun _ _ _ _ => trivial) fun _ _ => Makes.pure ?_
  refine ⟨_, ?_, ?_, ?_, rfl⟩; rotate_left; exact rfl; exact e
  have h := List.find?_some h
  exact ⟨(congrArg Proper e).mpr ⟨n.of_map _, B, fun v m => Nat.pos_of_ne_zero fun z => p.ne' (List.prod_eq_zero (List.mem_map.2 ⟨v, m, z⟩))⟩, rfl, rfl,
    ⟨rfl, List.forall_mem_map.2 fun v m => (B v m).2, rfl, rfl, rfl, rfl⟩, _, _, rfl, by simpa only [Atom.laid.V, e] using (of_decide_eq_true h).1⟩
/-- A number g is committed, of which the rest may speak. -/
theorem number {A : Axes} {most} {k : Tensor.V → StateT V Direct.V β} {D : U × (Place → 𝔽) → Prop} (b : Bare A)
    (h : (limbsFor most).size ≤ 17 → ∀ a (r : _ → Place → 𝔽), (∀ θ, Has a θ (r θ)) → (M.cards ∣ volume A → ∀ θ, ReadsOnly (r θ) (· ∈ A)) → Adds given (fun θ => (u θ, r θ)) (k a) R D)
    (sound : ∀ θ g, (M.cards ∣ volume A → ReadsOnly g (· ∈ A)) → (∀ η, InRange η → Spelled (limbsFor most).size (g η)) → D (u θ, g) → C (u θ))
    (fill : ∀ θ, C (u θ) → ∃ g, ReadsOnly g (· ∈ A) ∧ (∀ η, InRange η → Spelled (limbsFor most).size (g η)) ∧ ∀ g', (∀ η, InRange η → g' η = g η) → D (u θ, g')) :
    Adds given u (number.V A most >>= k) R C := fun x p s => by
  simp only [number.V, bind_assoc, pure_bind]
  refine (limbs_run (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, b⟩) x).bind ?_
  rintro _ ⟨w, W, part, ax, rfl⟩
  have one : Bare [limbsFor most] := List.forall_mem_singleton.2 ⟨rfl, rfl⟩
  refine lift_run .require fun _ few => lift_run (makes_numbers' one) fun z ⟨Z, _⟩ => ?_
  obtain ⟨out, mem⟩ := mem_adviceAxes (ax ▸ W.axes.1); rw [← ax] at mem
  have same {θ θ'} (e : V.Same { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, 127, none⟩) } θ θ') : w.entry θ' = w.entry θ :=
    funext fun _ => e _ _ fun _ => by simp [part]
  have only (v : M.cards ∣ volume A) (θ) : ReadsOnly (spelled w.axes (limbsFor most) (w.entry θ)) (· ∈ A) := spelled_reads.mono fun a m => by have := (mem a).2 m.1; tauto
  refine Makes.mono (h (by have := of_decide_eq_true few; omega) _ (fun θ => spelled w.axes _ (w.entry θ))
    (fun θ => (((Z.2 θ).mul (W.has θ)).summed (by simp) one).congr fun _ _ => spelled_val) only { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, 127, none⟩) }
    ⟨Array.forall_mem_push.2 ⟨.inr W, p.1⟩, p.2, by simpa [W.reads, part, List.range_succ] using p.3, p.4⟩
    fun θ θ' e => by simp only [same e, s _ _ (e.mono rfl (Nat.le_succ _))]) fun y ⟨q, p', t⟩ => ?_
  refine ⟨q, p', t.advice, (Nat.le_succ _).trans t.parts, fun θ c => ?_, fun θ c => ?_⟩
  · obtain ⟨a, d⟩ := t.sound θ c; obtain ⟨a, l⟩ := holds_member.1 a
    exact ⟨a, sound θ _ (only · θ) (fun _ => spelled_in W.axes.volume_pos l) d⟩
  obtain ⟨g, r, l, d⟩ := fill θ c
  obtain ⟨v, l, e⟩ := exists_limbs W.axes.1 W.axes.volume_pos ((mem _).1 (.inl rfl)) (r.mono fun a m => ⟨(mem a).1 (.inr m), ne_of_mem_of_not_mem m out⟩) l
  let θ₁ : Tabs 𝔽 := fun i l => if i = x.advice ∧ l.headD 0 = x.parts then v (l.getD 1 0) else θ i l
  have first : x.Same θ θ₁ := fun i l k => if_neg fun c => (k c.1).ne c.2
  have ev : w.entry θ₁ = v := funext fun _ => if_pos (by simp [W.reads, part])
  obtain ⟨θ₂, a, c⟩ := t.fill θ₁ (by simpa only [s _ _ first, ev] using d _ e)
  exact ⟨θ₂, fun i l k => (a.mono (x := x) rfl (Nat.le_succ _) i l k).trans (first i l k),
    fun ϑ z k => c ϑ z (holds_member.2 ⟨k, show ∀ n < _, Among 0 127 (w.entry ϑ n) by rwa [same (z.mono t.advice t.parts), same a, ev]⟩)⟩
theorem notNegative (h : ∀ θ, Has a θ (f (u θ))) {most} : Adds given u (notNegative.V a most) (fun _ => (limbsFor most).size ≤ 17)
    fun z => ∀ η, InRange η → Spelled (limbsFor most).size (f z η) := by
  rw [notNegative.V, (h 0).1.written]
  exact number (D := fun z => ∀ η, InRange η → f z.1 η - z.2 η = 0) (h 0).1.axes.2.1 (fun few _ _ k _ => (rule (f := fun z η => f z.1 η - z.2 η) fun θ => (h θ).sub (k θ)).mono (fun _ _ => few) fun _ => .rfl)
    (fun θ g _ s d η r => sub_eq_zero.1 (d η r) ▸ s η r) fun θ c => ⟨a.val θ, fun _ _ => val_congr, fun η r => (h θ).2 η r ▸ c η r,
      fun g e η r => sub_eq_zero.2 (((e η r).trans ((h θ).2 η r)).symm)⟩
omit [Setting] M in
theorem lt_limbs (most : ℤ) : most < 128 ^ (limbsFor most).size := by
  have : most.toNat < 128 ^ (limbsFor most).size := most.toNat.lt_size_self.trans_le (by
    rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by simp only [limbsFor, axis, ceilDiv]; omega))
  zify at this; omega
theorem between (h : ∀ θ, Has a θ (f (u θ))) {least most room} (le : least ≤ most) (fits : most - least ≤ room) :
    Adds given u (between.V a least most room) (fun _ => True) fun z => ∀ η, InRange η → Among least most (f z η) := fun x p s =>
  (((notNegative (f := fun z η => f z η - least) fun θ => (h θ).sub .intCast).bind fun _ _ =>
    notNegative (f := fun z η => most - f z η) fun θ => Has.intCast.sub (h θ)) x p s).mono fun _ ⟨few, p, t⟩ =>
      ⟨trivial, p, by simpa only [← forall_and, between_iff (fits.trans_lt (lt_limbs room)) le few] using t⟩
end Adds
end Format
end Readable
