-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps of a format against rules with advice of their own (KL.Spec). -/
import Direct.Format
import Floats.FormatTwins
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL.Spec KL.Nemotron
open KL (Env Ok Var)
local notation "𝔽" => Direct.F
variable [Setting]
/-- The tensors of the text beside those of the rules. -/
abbrev Beside := Tabs 𝔽 → KL.Spec.World → Prop
variable {L L' : Beside} {D E : Dict} {a b : Tensor.V} {g h : KL.Spec.Ex} {v : Var} {A : Axes} {η ξ : Place} {e : Env}
omit [Setting] in
theorem again (V : D.Valid) (m : (v, A) ∈ D) : Dict.Valid ((v, A) :: D.erase (v, A)) := have p := (List.perm_cons_erase m).symm
  ⟨(p.map _).nodup_iff.2 V.vars, (p.flatMap_right _).nodup_iff.2 V.nodup, fun a x => V.bare a ((p.flatMap_right _).subset x),
    fun q x => V.size q (p.subset x)⟩
omit [Setting] in
theorem moved (V : D.Valid) (m : (v, A) ∈ D) (k : Match D η e) (r : InRange ξ) (u : ∀ a ∉ A, ξ a = η a) : Match D ξ (update e v (index A ξ)) :=
  ((k.mono List.erase_subset).cons (again V m) r u).mono (List.perm_cons_erase m).subset
omit [Setting] in
theorem proper (V : D.Valid) (m : (v, A) ∈ D) : Proper A := have U := again V m
  ⟨U.head, fun a x => U.bare a (List.mem_append_left _ x), fun a x => Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem x))
    (Nat.zero_lt_of_lt (V.size _ m).ge)⟩
def Sees (L : Beside) (D : Dict) (a : Tensor.V) (g : KL.Spec.Ex) : Prop :=
  a.Good ∧ ∀ θ W, L θ W → ∀ η e, Match D η e → a.val θ η = g.val W e
namespace Sees
theorem of {φ : _ → _ → 𝔽} (k : ∀ θ, Has a θ (φ θ)) (s : ∀ θ W, L θ W → ∀ η e, Match D η e → φ θ η = g.val W e) : Sees L D a g :=
  ⟨(k 0).1, fun θ W l η e m => ((k θ).2 η m.range).trans (s θ W l η e m)⟩
theorem int {z : ℤ} : Sees L D z (.num z) := of (fun _ => .intCast) (by simp)
theorem nat {n : ℕ} : Sees L D (OfNat.ofNat n) (.num n) := of (fun _ => .ofNat) (by simp)
theorem two {n : ℕ} : Sees L D (2 ^ n) (.num (2 ^ n)) := of (fun _ => Has.ofNat.pow) (by simp)
variable (x : Sees L D a g) (y : Sees L D b h)
include x
theorem congr (s : ∀ θ W, L θ W → ∀ e, Ok e → (g.val W e : 𝔽) = h.val W e) : Sees L D a h :=
  ⟨x.1, fun θ W l η e m => (x.2 θ W l η e m).trans (s θ W l e m.ok)⟩
theorem mono (s : ∀ θ W, L' θ W → L θ W) : Sees L' D a g := ⟨x.1, fun θ W l => x.2 θ W (s θ W l)⟩
theorem summed (V : D.Valid) (m : (v, A) ∈ D) : Sees L D (Tensor.summed.V a A) (.«sum» v g) :=
  of (fun _ => (Has.self x.1).summed (proper V m).1 (proper V m).2.1) fun θ W l η e k => by
    rw [sumOn_index (g := fun i => (g.val W (update e v i) : 𝔽)) (proper V m).1 k.range fun ξ r u => x.2 θ W l _ _ (moved V m k r u), V.size _ m]; simp
theorem fix (p : Proper A) (s : ∀ η e ξ, Match D η e → InRange ξ → (∀ a ∉ A, ξ a = η a) → index A ξ = 0 →
    ∃ u, Match D ξ u ∧ ∀ W, g.val W u = h.val W e) : Sees L D (Tensor.fix.V a A 0) h :=
  of (fun _ => (Has.self x.1).fix p) fun θ W l η e k => by
    rw [sumOn_index (g := fun i => if i = 0 then (h.val W e : 𝔽) else 0) p.1 k.range fun ξ r u => ite_congr rfl
      (fun z => let ⟨_, m, c⟩ := s η e ξ k r u z; c W ▸ x.2 θ W l _ _ m) fun _ => rfl]
    simp [p.volume_pos]
theorem first (V : D.Valid) (m : (v, A) ∈ D) (s : ∀ W e, g.val W (update e v 0) = h.val W e) : Sees L D (Tensor.fix.V a A 0) h :=
  x.fix (proper V m) fun _ e _ k r u z => ⟨_, moved V m k r u, fun W => z ▸ s W e⟩
include y
theorem add : Sees L D (a + b) (g + h) := of (fun _ => (Has.self x.1).add (.self y.1)) fun θ W l η e m => by simp [x.2 θ W l η e m, y.2 θ W l η e m]
theorem sub : Sees L D (a - b) (g - h) := of (fun _ => (Has.self x.1).sub (.self y.1)) fun θ W l η e m => by simp [x.2 θ W l η e m, y.2 θ W l η e m]
theorem mul : Sees L D (a * b) (g * h) := of (fun _ => (Has.self x.1).mul (.self y.1)) fun θ W l η e m => by simp [x.2 θ W l η e m, y.2 θ W l η e m]
omit x y
theorem added {l gs} (k : List.Forall₂ (Sees L D) l gs) : Sees L D (added.V l) (.total gs) := by
  have {b g} (y : Sees L D b g) : Sees L D (l.foldl (· + ·) b) (g + .total gs) := by
    induction k generalizing b g with
    | nil => exact y.congr (by simp)
    | cons p _ ih => exact (ih (y.add p)).congr (by simp [add_assoc])
  exact (this (nat (n := 0))).congr (by simp)
end Sees
theorem makes_seen {values} (b : Bare A) (s : ∀ θ W, L θ W → ∀ η e, Match D η e → index A η < volume A → values.length = volume A →
    values.getD (index A η) 0 = g.val W e) : Makes (numbers.V A values) fun y => Sees L D y g := (makes_numbers' b).mono fun _ k =>
  .of k.1.2 fun θ W l η e m => congrArg _ (s θ W l η e m (index_lt m.range k.1.proper.volume_pos) k.2)

variable [M : Bfloat] {given : Atom.V → Prop} {α β : Type} {N N' : List Nm} {R R' : KL.Spec.World → Prop}
/-- x' states what x does, and that R holds with some cells of these names. -/
structure V.Tells (x x' : V) (L : Beside) (N : List Nm) (R : KL.Spec.World → Prop) : Prop where
  (advice : x'.advice = x.advice) (parts : x.parts ≤ x'.parts)
  sound : ∀ θ, x'.Holds θ → x.Holds θ ∧ (N.Nodup → Fills (· ∈ N) fun W => L θ W → R W)
  fill : ∀ θ W, L θ W → R W → ∃ θ', x.Same θ θ' ∧ ∀ ϑ, x'.Same θ' ϑ → x.Holds ϑ → x'.Holds ϑ
def Tells (given : Atom.V → Prop) (L : Beside) (m : StateT V Direct.V α) (Q : α → Prop) (N : List Nm) (R : KL.Spec.World → Prop) : Prop :=
  ∀ x : V, x.Fine given → (∀ θ θ', x.Same θ θ' → ∀ W, L θ W → L θ' W) → Makes (m x) fun y => Q y.1 ∧ y.2.Fine given ∧ x.Tells y.2 L N R
def Zero (g : KL.Spec.Ex) (W : KL.Spec.World) : Prop := ∀ e, Ok e → KL.Spec.prime ∣ g.val W e
namespace Tells
variable {m : StateT V Direct.V α} {Q : α → Prop} {P : β → Prop} {k : α → StateT V Direct.V β} {l : List α}
theorem of {U} {u : _ → U} {C} (h : Adds given u m Q C) (s : ∀ x : V, x.Fine given → ∀ θ θ', x.Same θ θ' → u θ' = u θ)
    (c : ∀ θ, (C (u θ) → Fills (· ∈ N) fun W => L θ W → R W) ∧ ∀ W, L θ W → R W → C (u θ)) : Tells given L m Q N R := fun x p _ =>
  (h x p (s x p)).mono fun _ ⟨q, f, t⟩ => ⟨q, f, t.advice, t.parts, fun θ k => (t.sound θ k).imp_right fun z _ => (c θ).1 z,
    fun θ W l r => t.fill θ ((c θ).2 W l r)⟩
theorem pure {y} (h : Q y) : Tells given L (pure y) Q [] fun _ => True :=
  of (u := fun _ => ()) (.pure h) (by simp) fun _ => ⟨fun _ => .none (by simp), by simp⟩
theorem mono {Q'} (h : Tells given L m Q N R) (q : ∀ y, Q y → Q' y) (n : N = N') (r : ∀ W, R W ↔ R' W) : Tells given L m Q' N' R' := fun x p s =>
  (h x p s).mono fun y k => ⟨q _ k.1, k.2.1, by simpa only [← n, funext fun W => propext (r W)] using k.2.2⟩
theorem congr (h : Tells given L m Q N R) (r : ∀ W, R W ↔ R' W) (n : N = N' := by simp) : Tells given L m Q N' R' := h.mono (fun _ => id) n r
theorem bind (h : Tells given L m Q N R) (g : ∀ y, Q y → Tells given L (k y) P N' R') :
    Tells given L (m >>= k) P (N ++ N') fun W => R W ∧ R' W := fun x p s => (h x p s).bind fun y ⟨q, p', t⟩ =>
  (g _ q _ p' fun _ _ e => s _ _ (e.mono t.advice t.parts)).mono fun _ ⟨r, p'', t'⟩ => ⟨r, p'', t'.advice.trans t.advice, t.parts.trans t'.parts,
    fun θ c => have a := t'.sound θ c; have b := t.sound θ a.1; ⟨b.1, fun n => ((b.2 n.of_append_left).and (a.2 n.of_append_right)
      fun _ x y => List.disjoint_of_nodup_append n x y).mono (fun _ => List.mem_append.2) fun _ z l => ⟨z.1 l, z.2 l⟩⟩,
    fun θ W l c => let ⟨a, p, q⟩ := t.fill θ W l c.1; let ⟨b, p', q'⟩ := t'.fill a W (s _ _ p W l) c.2
      ⟨b, fun i l k => (p'.mono t.advice t.parts i l k).trans (p i l k),
        fun ϑ z k => q' ϑ z (q ϑ (fun i l k => (z.mono t'.advice t'.parts i l k).trans (p' i l k)) k)⟩⟩
theorem made {m : Direct.V α} (h : Makes m Q) (g : ∀ y, Q y → Tells given L (k y) P N R) : Tells given L (StateT.lift m >>= k) P N R :=
  fun x p s => h.bind fun y q => g y q x p s
theorem when {c : Prop} [Decidable c] {m : StateT V Direct.V Unit} {k : Unit → StateT V Direct.V β} (h : c → Tells given L m (fun _ => True) [] R)
    (g : Tells given L (k ()) P N R') : Tells given L (if c then m >>= k else k ()) P N fun W => (c → R W) ∧ R' W := by
  split; exacts [((h ‹_›).bind fun _ _ => g).congr (by simp [*]), g.congr (by simp [*])]
theorem discard (h : Tells given L m Q N R) : Tells given L (m >>= fun _ => Pure.pure ()) (fun _ => True) N R :=
  (h.bind fun _ _ => pure trivial).congr (by simp)
variable {N : α → List Nm} {R : α → KL.Spec.World → Prop}
theorem mapM {P : α → β → Prop} (h : ∀ y ∈ l, Tells given L (k y) (P y) (N y) (R y)) :
    Tells given L (l.mapM k) (List.Forall₂ P l) (l.flatMap N) fun W => ∀ y ∈ l, R y W := by
  induction l with
  | nil => exact (pure .nil).congr (by simp)
  | cons y l ih =>
    rw [List.mapM_cons]
    exact ((h y (.head _)).bind fun _ q => (ih fun y m => h y (.tail _ m)).bind fun _ r => pure (.cons q r)).congr (by simp)
theorem flatMapM {γ} {k : α → StateT V Direct.V (List β)} {f : α → List γ} {P : γ → β → Prop} (h : ∀ y ∈ l, Tells given L (k y) (List.Forall₂ P (f y)) (N y) (R y)) :
    Tells given L (l.flatMapM k) (List.Forall₂ P (l.flatMap f)) (l.flatMap N) fun W => ∀ y ∈ l, R y W := by
  induction l with
  | nil => exact (pure .nil).congr (by simp)
  | cons y l ih =>
    rw [List.flatMapM_cons]
    exact ((h y (.head _)).bind fun _ q => (ih fun y m => h y (.tail _ m)).bind fun _ r => pure (List.rel_append q r)).congr (by simp)
theorem forM {k : α → StateT V Direct.V PUnit} (h : ∀ y ∈ l, Tells given L (k y) (fun _ => True) (N y) (R y)) :
    Tells given L (l.forM k) (fun _ => True) (l.flatMap N) fun W => ∀ y ∈ l, R y W := by
  induction l with
  | nil => exact (pure trivial).congr (by simp)
  | cons y l ih => exact ((h y (.head _)).bind fun _ _ => ih fun y m => h y (.tail _ m)).congr (by simp)
theorem forIn {k : α → PUnit → StateT V Direct.V (ForInStep PUnit)} (h : ∀ y ∈ l, Tells given L (k y ⟨⟩) (Eq (.yield ⟨⟩)) (N y) (R y)) :
    Tells given L (forIn l ⟨⟩ k) (fun _ => True) (l.flatMap N) fun W => ∀ y ∈ l, R y W := by
  induction l with
  | nil => exact (pure trivial).congr (by simp)
  | cons y l ih =>
    rw [List.forIn_cons]
    exact ((h y (.head _)).bind (P := fun _ => True) fun r e => by subst e; exact ih fun y m => h y (.tail _ m)).congr (by simp)
variable (U : D.Valid) {N : List Nm} {R : KL.Spec.World → Prop}
include U
theorem rule (h : Sees L D a g) : Tells given L (rule.V a) (fun _ => True) [] (Zero g) := fun x p s => by
  have z θ W (l : L θ W) : (∀ η, InRange η → a.val θ η = 0) ↔ Zero g W :=
    U.forall_iff fun η e m => by rw [h.2 θ W l η e m, ← Int.cast_zero, Once.cast_eq, sub_zero]
  have e (θ) : V.Holds { x with rules := x.rules.push a } θ ↔ x.Holds θ ∧ ∀ η, InRange η → a.val θ η = 0 :=
    ⟨fun k => ⟨⟨k.1, fun b m => k.2 b (by simp [m])⟩, k.2 a (by simp)⟩, fun k => ⟨k.1.1, Array.forall_mem_push.2 ⟨k.2, k.1.2⟩⟩⟩
  rw [rule.V, h.1.sized, h.1.on fun v m => (h.1.axes.2.1 v m).2]
  exact .pure ⟨trivial, ⟨p.1, Array.forall_mem_push.2 ⟨h.1, p.2⟩, p.3, p.4⟩, rfl, le_rfl,
    fun θ c => ((e θ).1 c).imp_right fun c _ => .none fun W l => (z θ W l).1 c,
    fun θ W l c => ⟨θ, fun _ _ _ => rfl, fun ϑ k b => (e ϑ).2 ⟨b, (z ϑ W (s _ _ k W l)).2 c⟩⟩⟩
theorem leading {odd} (h : Sees L D a g) (m : (v, A) ∈ D) {key} (s : ∀ θ W, L θ W → ∀ i ≤ v.top, W ⟨.data, 0, key⟩ [i] = odd.getD i 0) :
    Tells given L (leading.V a A odd) (fun _ => True) [] (Zero (.«sum» v (datum key [v] * g) - .«sum» v g * .«sum» v g)) :=
  made (makes_seen (proper U m).2.1 fun θ W l η e k _ _ => by
    simp [datum, s θ W l _ (k.ok v), ← k.get m]; cases odd[e v]? <;> rfl) fun _ y => rule U (((y.mul h).summed U m).sub ((h.summed U m).mul (h.summed U m)))
/-- The cells hold bits. -/
def Bits (n : Nm) (vs : List Var) (W : KL.Spec.World) : Prop :=
  ∀ e, Ok e → 0 ≤ W n (vals e (each (Axis.limb 1 :: vs))) ∧ W n (vals e (each (Axis.limb 1 :: vs))) ≤ 1
/-- Bits are committed, of which the rest may speak. -/
theorem bits {k : Tensor.V → StateT V Direct.V β} (E : Dict) (sub : E.Sublist D) (axes : E.axes = A) (dvd : M.cards ∣ volume A) (i key)
    (h : ∀ a L', (∀ θ W, L' θ W → L θ W) → (∀ D, E ⊆ D → Sees L' D a (.leaf ⟨.cell, i, key⟩ (.num 0 :: each (E.map (·.1))))) →
      Tells given L' (k a) P N R) :
    Tells given L (bits.V A >>= k) P (⟨.cell, i, key⟩ :: N) fun W => Bits ⟨.cell, i, key⟩ (E.map (·.1)) W ∧ R W := fun x p s => by
  replace U := U.sub sub; subst axes
  simp only [bits.V, bind_assoc, pure_bind]
  generalize e : Model.axis "limb1" 1 = limb; have size : limb.size = 1 := e ▸ rfl; have one : Bare [limb] := e ▸ by simp [Bare, Model.axis]
  refine (Adds.limbs_run (List.forall_mem_cons.2 ⟨one _ (.head _), U.bare⟩) x).bind ?_
  rintro _ ⟨w, G, part, ax, rfl⟩
  obtain ⟨out, mem⟩ := Adds.mem_adviceAxes (ax ▸ G.axes.1); rw [← ax] at mem
  let x₁ : V := { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, 1, none⟩) }
  have same {θ θ'} (e : x₁.Same θ θ') : w.entry θ' = w.entry θ := funext fun _ => e _ _ fun _ => by simp [part, x₁]
  have zero {η} (r : InRange η) : η limb = 0 := by have := r limb (by omega); omega
  let place (η : Place) := 0 :: E.map (index ·.2 η)
  have at' {η ξ} (r : InRange η) (q : InRange ξ) : place η = place ξ ↔ index w.axes η = index w.axes ξ :=
    ⟨fun c => index_congr fun a m => ((mem a).2 m).elim (· ▸ (zero r).trans (zero q).symm) fun m => let ⟨y, m, u⟩ := List.mem_flatMap.1 (m.resolve_right (·.2 dvd))
      index_inj r q (Nat.zero_lt_of_lt (U.size y m).ge) (List.map_inj_left.1 (List.cons.inj c).2 y m) a u,
    fun c => congrArg (0 :: ·) (List.map_congr_left fun y m => index_congr fun a u =>
      index_inj r q G.axes.volume_pos c a ((mem a).1 (.inr (List.mem_flatMap.2 ⟨y, m, u⟩))))⟩
  have spelt {η e} (m : Match E η e) : 0 :: (E.map (·.1)).map e = place η := by simpa [place] using fun _ _ => m.get
  let L' : Beside := fun θ W => L θ W ∧ ∀ η, InRange η → w.entry θ (index w.axes η) = W ⟨.cell, i, key⟩ (place η)
  refine Makes.mono (h _ L' (fun _ _ => And.left) (fun D u => .of (fun θ => (G.has θ).summed (by simp) one) fun θ W l η e m => ?_) x₁
    ⟨Array.forall_mem_push.2 ⟨.inr G, p.1⟩, p.2, by simpa [x₁, G.reads, part, List.range_succ] using p.3, p.4⟩
    fun θ θ' e W l => ⟨s _ _ (e.mono rfl (Nat.le_succ _)) W l.1, same e ▸ l.2⟩) fun y ⟨q, p', t⟩ => ?_
  · simp [sumOn, size, ← zero m.range, l.2 η m.range, ← spelt (m.mono u)]
  have all {P} := all_index (P := P) G.axes.1 G.axes.volume_pos
  refine ⟨q, p', t.advice, (Nat.le_succ _).trans t.parts, fun θ c => ?_, fun θ W l c => ?_⟩
  · obtain ⟨a, d⟩ := t.sound θ c; obtain ⟨a, b⟩ := Adds.holds_member.1 a
    choose! f f0 f1 f2 using all.2 b
    let y l := f (Classical.epsilon fun η => InRange η ∧ (place η = l ∨ ∀ η, InRange η → place η ≠ l))
    have r l := Classical.epsilon_spec (p := fun η => InRange η ∧ (place η = l ∨ ∀ η, InRange η → place η ≠ l))
      (by by_contra! n; obtain ⟨η, r, u⟩ := (n 0 .zero).2; exact (n η r).1 u)
    refine ⟨a, fun n => ((Fills.tensor (i := i) key y).and (d n.of_cons) ?_).mono ?_ fun W z l => ?_⟩
    · rintro ⟨_, _, _⟩ ⟨rfl, rfl, _ | ⟨_, ⟨⟩⟩⟩; exact (List.nodup_cons.1 n).1
    · rintro ⟨_, _, _⟩ (⟨rfl, rfl, _ | ⟨_, ⟨⟩⟩⟩ | u) <;> simp [*]
    have b l : 0 ≤ y l ∧ y l ≤ 1 := And.intro (f0 _ (r l).1) (f1 _ (r l).1); have c l := z.1 l (abs_le.2 (by have := b l; constructor <;> omega))
    exact ⟨fun _ _ => c _ ▸ b _, z.2 ⟨l, fun η u => by rw [c, ← f2 _ (r _).1, (at' (r _).1 u).1 ((r _).2.resolve_right (· η u rfl))]⟩⟩
  obtain ⟨v, ev⟩ := factors (f := fun η => W ⟨.cell, i, key⟩ (place η)) (fun η ξ e => by
    simp only [show place η = place ξ from congrArg (0 :: ·) (List.map_congr_left fun y m => index_congr fun a u =>
      e a ((mem a).1 (.inr (List.mem_flatMap.2 ⟨y, m, u⟩))))]) G.axes.volume_pos
  let θ₁ : Tabs 𝔽 := fun i l => if i = x.advice ∧ l.headD 0 = x.parts then v (l.getD 1 0) else θ i l
  have first : x.Same θ θ₁ := fun i l k => if_neg fun c => (k c.1).ne c.2
  have e₁ : w.entry θ₁ = v := funext fun _ => if_pos (by simp [G.reads, part])
  obtain ⟨θ₂, a, d⟩ := t.fill θ₁ W ⟨s _ _ first W l, fun η r => e₁ ▸ (ev η r).symm⟩ c.2
  refine ⟨θ₂, fun i l k => (a.mono (x := x) rfl (Nat.le_succ _) i l k).trans (first i l k), fun ϑ z k => d ϑ z (Adds.holds_member.2 ⟨k, all.1 fun η r => ?_⟩)⟩
  obtain ⟨e, m⟩ := U.env r; have := c.1 e m.ok
  rw [vals_each, List.map_cons, Nat.le_zero.1 (m.ok (Axis.limb 1)), spelt m] at this
  exact ⟨_, this.1, this.2, by rw [same (z.mono t.advice t.parts), same a, e₁, ← ev η r]⟩
end Tells
end Readable.Format
