-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the format of a class states, step by step. -/
import Direct.Twins.MenuFormat
import Direct.TensorBounds
import Direct.Format
import Direct.ClassSees
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model
open Format (adviceAxes limbsFor)
local notation "𝔽" => Direct.F
variable [Setting]
/-- A part of the advice, on axes with masks. -/
structure _root_.Readable.Atom.V.Limbs [M : Outline] (w : Atom.V) (oracle : ℕ) : Prop where
  (axes : Proper w.axes) (reads : w.reads = [oracle]) (tag : w.tag.number = none)
  plain : w.parts = [] ∧ Fitted (Atom.sized.V w) ∧ w.beside = [] ∧ w.onLimb = none ∧ w.reach ≤ 92
  kind : ∃ rows line, w.kind = .weight oracle w.part rows line ∧ M.cards ∣ volume (w.axes.take rows)
abbrev GV := StateT Facts.V (StateT Format.V V)
def Zero (a : Tensor.V) (θ : Tabs 𝔽) : Prop := ∀ η, InRange η → a.val θ η = 0
/-- **What is stated**, but for the sets of weights. -/
structure Holds (s : Facts.V) (x : Format.V) (θ : Tabs 𝔽) : Prop where
  members : ∀ m ∈ x.members, m.1.reads = [x.advice] → ∀ n < volume m.1.axes, Among m.2.least m.2.most (m.1.entry θ n)
  (rules : ∀ a ∈ x.rules, Zero a θ) (identities : ∀ a ∈ s.identities, Zero a θ)
/-- The advice and the tensors in two parts. -/
class Stating where
  (advice : ℕ) (doubled : List String)
/-- y is a copy of these words. -/
def Copies (name : String) (y : Atom.V) (θ : Tabs 𝔽) : Prop :=
  ∀ η, InRange η → (y : Tensor.V).val θ η = ind (Alive (Atom.sized.V y) η) * wordOf name (index y.axes η)
variable [M : Outline] [T : Stating]
structure Fine (s : Facts.V) (x : Format.V) : Prop where
  (advice : x.advice = T.advice) (doubled : s.doubled = T.doubled)
  members : ∀ m ∈ x.members, m.2.unit = none ∧ (m.1.Limbs x.advice ∨ x.advice ∉ m.1.reads)
  (rules : ∀ a ∈ x.rules, a.Fair) (identities : ∀ a ∈ s.identities, a.Fair ∧ Tensor.reads.V a = [])
  order : (x.members.toList.filter (·.1.reads = [x.advice])).map (·.1.part) = List.range x.parts
  copies : ∀ name y, s.copies[name]? = some y → (Bordered y (Atom.sized.V y) ∧ (y : Tensor.V).Fair) ∧ ∀ θ, Holds s x θ → Copies name y θ
variable {U U' α β : Type}
structure Step (L : Tabs 𝔽 → U → Prop) (s : Facts.V) (x : Format.V) (s' : Facts.V) (x' : Format.V) (C : U → Prop) : Prop where
  (parts : x.parts ≤ x'.parts) (back : ∀ θ, Holds s' x' θ → Holds s x θ)
  sound : ∀ θ z, L θ z → Holds s' x' θ → C z
  fill : ∀ θ z, L θ z → C z → ∃ θ', x.Same θ θ' ∧ ∀ ϑ, x'.Same θ' ϑ → Holds s x ϑ → Holds s' x' ϑ
/-- If N is known, m returns what meets Q and states C. -/
def Adds (N : Tabs 𝔽 → U → Prop) (m : GV α) (Q : α → Prop) (C : U → Prop) : Prop :=
  ∀ s x (L : Tabs 𝔽 → U → Prop), Fine s x → (∀ θ θ' z, x.Same θ θ' → L θ z → L θ' z) → (∀ θ z, L θ z → Holds s x θ → N θ z) →
    Makes (m s x) fun y => Q y.1.1 ∧ Fine y.1.2 y.2 ∧ Step L s x y.1.2 y.2 C
/-- The same, whatever it returns. -/
abbrev Says (N : Tabs 𝔽 → U → Prop) (m : GV α) (C : U → Prop) : Prop := Adds N m (fun _ => True) C
variable {N N' L : Tabs 𝔽 → U → Prop} {C D : U → Prop} {m : GV α} {k : α → GV β} {Q : α → Prop} {R : β → Prop} {a : Tensor.V} {w : Atom.V} {A : Axes}
omit M T in
theorem same_trans {x : Format.V} {θ θ' ϑ} (h : x.Same θ θ') (g : x.Same θ' ϑ) : x.Same θ ϑ := fun i l k => (g i l k).trans (h i l k)
namespace Adds
theorem pure {y} (h : Q y) : Adds N (pure y) Q fun _ => True := fun _ _ _ p _ _ =>
  .pure ⟨h, p, le_rfl, fun _ => id, fun _ _ _ _ => trivial, fun θ _ _ _ => ⟨θ, fun _ _ _ => rfl, fun _ _ => id⟩⟩
/-- Other values, of which more may be known. -/
theorem pull {N' : Tabs 𝔽 → U' → Prop} {C'} (h : Adds N' m Q C') (r : U → U' → Prop) (know : ∀ θ z z', N θ z → r z z' → N' θ z')
    (sound : ∀ θ z, N θ z → ∃ z', r z z' ∧ (C' z' → C z)) (fill : ∀ θ z, N θ z → C z → ∃ z', r z z' ∧ C' z') : Adds N m Q C := fun s x L p st n =>
  (h s x (fun θ z' => ∃ z, L θ z ∧ r z z') p (fun _ _ _ e => .imp fun _ => .imp_left (st _ _ _ e)) fun θ z' ⟨z, l, q⟩ o => know θ z z' (n θ z l o) q).mono
    fun y ⟨q, p', t⟩ => ⟨q, p', t.parts, t.back, fun θ z l o => let ⟨z', u, v⟩ := sound θ z (n θ z l (t.back θ o)); v (t.sound θ z' ⟨z, l, u⟩ o), fun θ z l c => by
      by_cases e : ∃ ϑ, N ϑ z
      · obtain ⟨ϑ, e⟩ := e; obtain ⟨z', u, v⟩ := fill ϑ z e c; exact t.fill θ z' ⟨z, l, u⟩ v
      · exact ⟨θ, fun _ _ _ => rfl, fun ϑ u o => (e ⟨ϑ, n ϑ z (st _ _ _ (u.mono (p'.advice.trans p.advice.symm) t.parts) l) o⟩).elim⟩⟩
theorem weak (h : Adds N' m Q C) (n : ∀ θ z, N θ z → N' θ z) (e : ∀ θ z, N θ z → (C z ↔ D z)) : Adds N m Q D :=
  h.pull Eq (fun θ z _ k u => u ▸ n θ z k) (fun θ z k => ⟨z, rfl, (e θ z k).1⟩) fun θ z k c => ⟨z, rfl, (e θ z k).2 c⟩
theorem congr (h : Adds N m Q C) (e : ∀ θ z, N θ z → (C z ↔ D z)) : Adds N m Q D := h.weak (fun _ _ => id) e
theorem mono {Q'} (h : Adds N m Q C) (q : ∀ y, Q y → Q' y) : Adds N m Q' C := fun s x L p st n => (h s x L p st n).mono fun _ => .imp_left (q _)
theorem bind' {P : α → Tabs 𝔽 → Prop} (h : ∀ s x (L : Tabs 𝔽 → U → Prop), Fine s x → (∀ θ θ' z, x.Same θ θ' → L θ z → L θ' z) → (∀ θ z, L θ z → Holds s x θ → N θ z) →
      Makes (m s x) fun y => (Q y.1.1 ∧ ∀ θ, Holds y.1.2 y.2 θ → P y.1.1 θ) ∧ Fine y.1.2 y.2 ∧ Step L s x y.1.2 y.2 C)
    (g : ∀ y, Q y → Adds (fun θ z => (N θ z ∧ P y θ) ∧ C z) (k y) R D) : Adds N (m >>= k) R fun z => C z ∧ D z := fun s x L p st n =>
  (h s x L p st n).bind fun y ⟨q, p', t⟩ => have e := p'.advice.trans p.advice.symm
  (g _ q.1 _ _ L p' (fun _ _ _ u => st _ _ _ (u.mono e t.parts)) fun θ z l o => ⟨⟨n θ z l (t.back θ o), q.2 θ o⟩, t.sound θ z l o⟩).mono fun _ ⟨r, p'', t'⟩ =>
    ⟨r, p'', t.parts.trans t'.parts, fun θ o => t.back θ (t'.back θ o), fun θ z l o => ⟨t.sound θ z l (t'.back θ o), t'.sound θ z l o⟩, fun θ z l c =>
      let ⟨a, u, v⟩ := t.fill θ z l c.1; let ⟨b, u', v'⟩ := t'.fill a z (st _ _ _ u l) c.2
      ⟨b, same_trans u (u'.mono e t.parts), fun ϑ i o => v' ϑ i (v ϑ (same_trans u' (i.mono (p''.advice.trans p'.advice.symm) t'.parts)) o)⟩⟩
/-- What was stated is known from then on. -/
theorem learn (h : Adds N m Q C) (g : ∀ y, Q y → Adds (fun θ z => N θ z ∧ C z) (k y) R D) : Adds N (m >>= k) R fun z => C z ∧ D z :=
  bind' (P := fun _ _ => True) (fun s x L p st n => (h s x L p st n).mono fun _ => .imp_left (⟨·, fun _ _ => trivial⟩))
    fun y q => (g y q).weak (fun _ _ k => ⟨k.1.1, k.2⟩) fun _ _ _ => .rfl
theorem bind (h : Adds N m Q C) (g : ∀ y, Q y → Adds N (k y) R D) : Adds N (m >>= k) R fun z => C z ∧ D z :=
  h.learn fun y q => (g y q).weak (fun _ _ => And.left) fun _ _ _ => .rfl
theorem next {m : GV Unit} {k : Unit → GV β} (h : Says N m C) (g : Adds N (k ()) R D) : Adds N (m >>= k) R fun z => C z ∧ D z := h.bind fun _ _ => g
/-- A step that states nothing. -/
theorem quiet (h : Adds N m Q fun _ => True) (g : ∀ y, Q y → Adds N (k y) R D) : Adds N (m >>= k) R D := (h.bind g).congr (by simp)
theorem made {m : Direct.V α} (h : Makes m Q) (g : ∀ y, Q y → Adds N (k y) R C) : Adds N (StateT.lift (StateT.lift m) >>= k) R C :=
  fun s x L p st n => h.bind fun y q => g y q s x L p st n
theorem lift {m : Direct.V α} (h : Makes m Q) : Adds N (StateT.lift (StateT.lift m)) Q fun _ => True := made (k := Pure.pure) h fun _ => pure
theorem fail : Adds N (StateT.lift (StateT.lift V.fail)) Q C := fun _ _ _ _ _ _ => .fail
theorem last (h : Adds N (m >>= Pure.pure) Q C) : Adds N m Q C := h
theorem assoc {γ} {k' : β → GV γ} {S} (h : Adds N (m >>= fun y => k y >>= k') S C) : Adds N ((m >>= k) >>= k') S C := h
theorem lifted {m : StateT Format.V V α} {k : α → StateT Format.V V β} (h : Adds N (StateT.lift m >>= fun y => StateT.lift (k y)) R C) :
    Adds N (StateT.lift (m >>= k)) R C := h
theorem when {c : Prop} [Decidable c] {m : GV Unit} {k : Unit → GV β} (h : c → Says N m C) (g : Adds N (k ()) R D) :
    Adds N (if c then m >>= k else k ()) R fun z => (c → C z) ∧ D z := by
  split
  · exact ((h ‹_›).next g).congr (by simp [*])
  · exact g.congr (by simp [*])
theorem forIn {l : List α} {k : α → PUnit → GV (ForInStep PUnit)} {C : α → U → Prop}
    (h : ∀ y ∈ l, Adds N (k y ⟨⟩) (· = .yield ⟨⟩) (C y)) : Says N (forIn l ⟨⟩ k) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (pure trivial).congr (by simp)
  | cons y l ih =>
    rw [List.forIn_cons]
    refine ((h y (.head _)).bind (D := fun z => ∀ y ∈ l, C y z) ?_).congr fun _ _ _ => by rw [List.forall_mem_cons]
    rintro _ rfl; exact ih fun y m => h y (.tail _ m)
theorem forM {l : List α} {k : α → GV PUnit} {C : α → U → Prop} (h : ∀ y ∈ l, Says N (k y) (C y)) : Says N (l.forM k) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (pure trivial).congr (by simp)
  | cons y l ih => exact ((h y (.head _)).next (ih fun y m => h y (.tail _ m))).congr fun _ _ _ => by rw [List.forall_mem_cons]
theorem mapM {l : List α} {k : α → GV β} {S : α → β → Prop} {C : α → U → Prop} (h : ∀ y ∈ l, Adds N (k y) (S y) (C y)) :
    Adds N (l.mapM k) (List.Forall₂ S l) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (pure .nil).congr (by simp)
  | cons y l ih =>
    rw [List.mapM_cons]
    exact ((h y (.head _)).bind fun _ p => (ih fun y m => h y (.tail _ m)).bind fun _ q => pure (.cons p q)).congr (by simp)

/-! ## Constraints -/
omit M T in
theorem zero_on (G : a.Fair) (big : ∀ v m, a.Bears v m → 1 < v.size) : let b := Tensor.on.V a (Tensor.sized.V a true)
    b.Fair ∧ ∀ θ, Zero b θ ↔ ∀ η, InRange η → a.Lit η → a.val θ η = 0 := by
  have v θ := (Val.self (θ := θ) G).within (G.fitted (all := true))
  refine ⟨(v 0).1, fun θ => forall₂_congr fun η r => ?_⟩
  have e : among (Tensor.sized.V a true) a.axes = Tensor.sized.V a true := List.filter_eq_self.2 fun w i => decide_eq_true (G.bare ▸ mem_bare i)
  rw [(v θ).2 η r, e]; dsimp only; rw [alive_many fun w i => or_iff_not_imp_right.2 fun z => let ⟨m, j⟩ := List.exists_mem_of_ne_nil _ z; (big _ m (G.bears ⟨w, i, rfl, j⟩) :), ← G.lit_iff]
  by_cases l : a.Lit η <;> simp [l]
omit M T in
theorem reads_on (h : Tensor.reads.V a = []) : Tensor.reads.V (Tensor.on.V a A) = [] := List.eq_nil_iff_forall_not_mem.2 fun i k => by
  obtain ⟨_, m, f, j, l⟩ := mem_reads.1 k; obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
  refine (List.mem_append.1 j).elim (fun j => List.not_mem_nil (h ▸ mem_reads.2 ⟨s, m', f, j, l⟩)) fun j => ?_
  obtain ⟨q, -, b⟩ := List.mem_filterMap.1 j; split at b <;> cases b; cases l
theorem adding {s x s' x'} {P : Tabs 𝔽 → Prop} (p : Fine s x) (st : ∀ θ θ' z, x.Same θ θ' → L θ z → L θ' z) (n : ∀ θ z, L θ z → Holds s x θ → N θ z)
    (e : ∀ θ, Holds s' x' θ ↔ Holds s x θ ∧ P θ) (same : x'.advice = x.advice ∧ x'.parts = x.parts) (h : ∀ θ z, N θ z → (P θ ↔ C z)) : Step L s x s' x' C :=
  ⟨same.2.ge, fun θ o => ((e θ).1 o).1, fun θ z l o => (h θ z (n θ z l ((e θ).1 o).1)).1 ((e θ).1 o).2, fun θ z l c =>
    ⟨θ, fun _ _ _ => rfl, fun ϑ u o => (e ϑ).2 ⟨o, (h ϑ z (n ϑ z (st _ _ _ (u.mono same.1 same.2.ge) l) o)).2 c⟩⟩⟩
section
variable (G : a.Fair) (big : ∀ v m, a.Bears v m → 1 < v.size) (h : ∀ θ z, N θ z → ((∀ η, InRange η → a.Lit η → a.val θ η = 0) ↔ C z))
include G big
theorem ruled {s x} (p : Fine s x) : let x' := { x with rules := x.rules.push (Tensor.on.V a (Tensor.sized.V a true)) }
    Fine s x' ∧ ∀ θ, Holds s x' θ ↔ Holds s x θ ∧ ∀ η, InRange η → a.Lit η → a.val θ η = 0 :=
  have z := zero_on G big
  have e θ : Holds s { x with rules := x.rules.push _ } θ ↔ _ := ⟨fun o => ⟨⟨o.1, (Array.forall_mem_push.1 o.2).2, o.3⟩, (z.2 θ).1 (Array.forall_mem_push.1 o.2).1⟩,
    fun o => ⟨o.1.1, Array.forall_mem_push.2 ⟨(z.2 θ).2 o.2, o.1.2⟩, o.1.3⟩⟩
  ⟨{ p with rules := Array.forall_mem_push.2 ⟨z.1, p.rules⟩, copies n y i := (p.copies n y i).imp_right fun c θ o => c θ ((e θ).1 o).1 }, e⟩
include h
theorem rule : Says N (StateT.lift (Format.rule.V a)) C := fun _ _ _ p st n =>
  .pure ⟨trivial, (ruled G big p).1, adding p st n (ruled G big p).2 ⟨rfl, rfl⟩ h⟩
theorem holds : Says N (holds.V a) C := by
  unfold holds.V; split; · exact rule G big h
  split
  · exact (pure trivial).congr fun θ z n => iff_of_true trivial ((h θ z n).1 fun η _ _ => by simp_all [G.val_eq])
  intro s x L p st n
  have z := zero_on G big
  have e θ : Holds { s with identities := s.identities.push _ } x θ ↔ _ := ⟨fun o => And.intro (⟨o.1, o.2, (Array.forall_mem_push.1 o.3).2⟩ : Holds s x θ)
    ((z.2 θ).1 (Array.forall_mem_push.1 o.3).1), fun o => ⟨o.1.1, o.1.2, Array.forall_mem_push.2 ⟨(z.2 θ).2 o.2, o.1.3⟩⟩⟩
  exact .pure ⟨trivial, { p with
    identities := Array.forall_mem_push.2 ⟨⟨z.1, reads_on (by simp_all)⟩, p.identities⟩
    copies n y i := (p.copies n y i).imp_right fun c θ o => c θ ((e θ).1 o).1 }, adding p st n e ⟨rfl, rfl⟩ h⟩
end
theorem member (h : T.advice ∉ w.reads) {least most} : Says N (StateT.lift (Format.member.V w least most none)) fun _ => True := fun s x L p st n =>
  have ne : w.reads ≠ [x.advice] := fun e => h (by simp [e, p.advice])
  have e θ : Holds s { x with members := x.members.push (w, ⟨least, most, none⟩) } θ ↔ Holds s x θ ∧ True :=
    ⟨fun o => ⟨⟨(Array.forall_mem_push.1 o.1).2, o.2, o.3⟩, trivial⟩, fun o => ⟨Array.forall_mem_push.2 ⟨(absurd · ne), o.1.1⟩, o.1.2, o.1.3⟩⟩
  .pure ⟨trivial, { p with
    members := Array.forall_mem_push.2 ⟨⟨rfl, .inr (p.advice ▸ h)⟩, p.members⟩, order := by simpa [ne] using p.order
    copies n y i := (p.copies n y i).imp_right fun c θ o => c θ ((e θ).1 o).1 }, adding p st n e ⟨rfl, rfl⟩ fun _ _ _ => .rfl⟩
omit T in
theorem limbs_run {limb most} (b : Sized (limb :: A)) (x : Format.V) : Makes (Format.limbs.V limb A most x) fun y => ∃ w : Atom.V, w.Limbs x.advice ∧ w.part = x.parts ∧
    Atom.sized.V w = adviceAxes limb A ∧ y = (↑w, { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, most, none⟩) }) := by
  refine Format.Adds.lift_run .require fun _ r => ?_
  obtain ⟨n, p⟩ := of_decide_eq_true r
  have B : Sized (adviceAxes limb A) := by
    have k v m := ((Format.Adds.mem_adviceAxes (n.of_map _)).2 v).2 m
    constructor <;> intro v m <;> obtain rfl | m | ⟨rfl, -⟩ := k v m
    exacts [b.1 _ (.head _), b.1 _ (.tail _ m), nofun, b.2 _ (.head _), b.2 _ (.tail _ m), rfl]
  generalize h : List.find? _ _ = rows; cases rows; · exact .fail
  rw [Option.elim]
  refine Format.Adds.modify_run <| Format.Adds.lift_run (Q := fun _ => True) (fun _ => Gives.fresh.mono fun _ _ _ _ => trivial) fun _ _ => Makes.pure ?_
  refine ⟨_, ?_, ?_, ?_, rfl⟩; rotate_left; exact rfl; exact masked_bare
  have h := List.find?_some h
  exact ⟨⟨n, bare_bare' B.2, List.forall_mem_map.2 fun v m => Nat.pos_of_ne_zero fun z => p.ne' (List.prod_eq_zero (List.mem_map.2 ⟨v, m, z⟩))⟩, rfl, rfl,
    ⟨rfl, by simpa [Atom.laid.V, Atom.sized.V] using B.1, rfl, rfl, le_rfl⟩, _, _, rfl, by
      simpa only [Atom.laid.V, bare, ← List.map_take] using (volume_bare ▸ (of_decide_eq_true h).1 :)⟩
/-- Numbers t are committed, of which the rest may speak. -/
theorem limbs {limb most} {k : Tensor.V → GV β} {D : U × (ℕ → 𝔽) → Prop} (b : Sized (limb :: A))
    (h : ∀ w : Atom.V, Bordered w (adviceAxes limb A) → (∀ θ, Val w θ fun η => ind (Alive (adviceAxes limb A) η) * w.entry θ (index w.axes η)) →
      Adds (fun θ z => N θ z.1 ∧ w.entry θ = z.2) (k w) R D) :
    Adds N (StateT.lift (Format.limbs.V limb A most) >>= k) R fun z => ∃ t, (∀ n < volume (adviceAxes limb A), Among 0 most (t n)) ∧ D (z, t) := fun s x L p st n => by
  refine (limbs_run b x).bind ?_
  rintro _ ⟨w, W, part, ax, rfl⟩
  set x' : Format.V := { x with parts := x.parts + 1, members := x.members.push (w, ⟨0, most, none⟩) }
  obtain ⟨_, _, kind, -⟩ := W.kind
  have v θ := ax ▸ val_weight (θ := θ) W.axes kind (by simp [W.reads]) W.tag W.plain
  have vol : volume w.axes = volume (adviceAxes limb A) := (v 0).1.1.1 ▸ volume_bare
  have e θ : Holds s x' θ ↔ Holds s x θ ∧ ∀ n < volume (adviceAxes limb A), Among 0 most (w.entry θ n) := vol ▸
    ⟨fun o => ⟨⟨(Array.forall_mem_push.1 o.1).2, o.2, o.3⟩, (Array.forall_mem_push.1 o.1).1 W.reads⟩, fun o => ⟨Array.forall_mem_push.2 ⟨fun _ => o.2, o.1.1⟩, o.1.2, o.1.3⟩⟩
  have same {θ θ'} (u : x'.Same θ θ') : w.entry θ' = w.entry θ := funext fun _ => u _ _ fun _ => by simp [part, x']
  have p' : Fine s x' := { p with
    members := Array.forall_mem_push.2 ⟨⟨rfl, .inl W⟩, p.members⟩, order := by simpa [W.reads, part, List.range_succ, x'] using p.order
    copies n y i := (p.copies n y i).imp_right fun c θ o => c θ ((e θ).1 o).1 }
  refine (h w (v 0).1 (fun θ => (v θ).2.congr (by simp [Atom.V.entry, W.reads])) s x' (fun θ z => L θ z.1 ∧ w.entry θ = z.2) p'
    (fun _ _ _ u l => ⟨st _ _ _ (u.mono rfl (Nat.le_succ _)) l.1, same u ▸ l.2⟩) fun θ z l o => ⟨n θ _ l.1 ((e θ).1 o).1, l.2⟩).mono fun y ⟨q, p'', t⟩ =>
    ⟨q, p'', (Nat.le_succ _).trans t.parts, fun θ o => ((e θ).1 (t.back θ o)).1, fun θ z l o => ⟨_, ((e θ).1 (t.back θ o)).2, t.sound θ (z, _) ⟨l, rfl⟩ o⟩, ?_⟩
  rintro θ z l ⟨u, r, d⟩
  let θ₁ : Tabs 𝔽 := fun i l => if i = x.advice ∧ l.headD 0 = x.parts then u (l.getD 1 0) else θ i l
  have first : x.Same θ θ₁ := fun i l k => if_neg fun c => (k c.1).ne c.2
  have ev : w.entry θ₁ = u := funext fun _ => if_pos (by simp [W.reads, part])
  obtain ⟨θ₂, a, c⟩ := t.fill θ₁ (z, u) ⟨st _ _ _ first l, ev⟩ d
  exact ⟨θ₂, same_trans first (a.mono rfl (Nat.le_succ _)), fun ϑ i o => c ϑ i ((e ϑ).2 ⟨o, by
    rwa [same (i.mono (p''.advice.trans p'.advice.symm) t.parts), same a, ev]⟩)⟩
/-- A committed number on the axes A, or on the cards besides if these can't share them. -/
structure _root_.Readable.Menu.Said.Spelt (A : Axes) (a : Tensor.V) (r : Tabs 𝔽 → Place → 𝔽) : Prop where
  (val : ∀ θ, Val a θ fun η => ind (Alive A η) * r θ η) (bears : ∀ v m, a.Bears v m → Bounds' A v m)
  axes : M.cards ∣ volume A → a.axes.Perm (bare A)
omit T [Setting] in
theorem bare_advice {limb : Axis} (l : limb.masks = []) : bare (adviceAxes limb A) = adviceAxes limb (bare A) := by
  have f (p : Bool → Bool) : (bare A).filter (p ·.isCard) = bare (A.filter (p ·.isCard)) := List.filter_map
  have e (B) : bare (limb :: B) = limb :: bare B := congrArg (· :: _) (unmask l)
  simp only [adviceAxes, List.partition_eq_filter_filter, bare_append, e, comp_def, f fun b => b, f not, volume_cons, volume_bare, show ∀ B, (bare B).isEmpty = B.isEmpty from fun _ => List.isEmpty_map]
  split <;> rfl
section
variable {k : Tensor.V → GV β} {D : U × (Place → 𝔽) → Prop} {limb : Axis} (b : Sized A)
  (sound : ∀ θ z g, N θ z → (M.cards ∣ volume A → ReadsOnly g (· ∈ bare A)) → (∀ η, InRange η → Spelled limb.size (g η)) → D (z, g) → C z)
  (fill : ∀ θ z, N θ z → C z → ∃ g, ReadsOnly g (· ∈ bare A) ∧ (∀ η, InRange η → Spelled limb.size (g η)) ∧ ∀ g', (∀ η, InRange η → g' η = g η) → D (z, g'))
include b sound fill
theorem spelling (l : Bare [limb]) (h : Proper (bare A) → ∀ w r, (∀ y : Atom.V, Shows y [limb] (128 ^ · limb) → Spelt A (Tensor.summed.V (y * w) [limb]) r) →
    Adds (fun θ z => N θ z.1 ∧ r θ = z.2) (k w) R D) : Adds N (StateT.lift (Format.limbs.V limb A 127) >>= k) R C := by
  have l0 := l _ (.head _)
  have s : Sized (limb :: A) := ⟨fitted_append.2 ⟨l.sized.1, b.1⟩, List.forall_mem_cons.2 ⟨l0.1, b.2⟩⟩
  have e := bare_advice (A := A) l0.2
  by_cases P : Proper (adviceAxes limb (bare A)); swap
  · exact (limbs (D := (C ·.1)) s fun w W => (P (e ▸ W.1.2)).elim).congr fun _ _ _ => ⟨fun ⟨_, _, c⟩ => c, fun c => ⟨0, fun _ _ => ⟨0, by simp⟩, c⟩⟩
  obtain ⟨out, mem⟩ := Format.Adds.mem_adviceAxes P.1; rw [volume_bare] at mem
  obtain ⟨-, mem'⟩ := Format.Adds.mem_adviceAxes (.of_map _ (e ▸ P.1 : (bare _).Nodup))
  have bd v m : Bounds' (adviceAxes limb A) v m ↔ Bounds' A v m := exists_congr fun u => and_congr_left fun x => ⟨fun i => by
    obtain rfl | i | ⟨rfl, -⟩ := (mem' u).2 i; exacts [absurd x.2 (by simp [l0]), i, nomatch x.2], fun i => (mem' u).1 (.inr i)⟩
  have n : (bare A).Nodup := by
    have := P.1; simp only [adviceAxes, List.partition_eq_filter_filter] at this
    refine (List.filter_append_perm (·.isCard) _).nodup_iff.1 ?_
    have := (List.nodup_middle.1 this).of_cons; split at this
    · rename_i c; rw [List.isEmpty_iff.1 c.1]; exact this.of_append_right
    · exact this
  set X := adviceAxes limb (bare A)
  have vol : volume (adviceAxes limb A) = volume X := e ▸ volume_bare.symm
  refine (limbs (D := fun z => D (z.1, spelled X limb z.2)) s fun w W v => ?_).congr fun θ z o => vol ▸ ⟨fun ⟨t, r, d⟩ =>
    sound θ z _ o (fun c => spelled_reads.mono fun a m => by have := (mem a).2 m.1; tauto) (fun _ => spelled_in P.volume_pos r) d, fun c => ?_⟩; swap
  · obtain ⟨g, r, i, d⟩ := fill θ z o c
    obtain ⟨t, i, j⟩ := exists_limbs P.1 P.volume_pos ((mem _).1 (.inl rfl)) (r.mono fun a m => ⟨(mem a).1 (.inr m), ne_of_mem_of_not_mem m out⟩) i
    exact ⟨t, i, d _ j⟩
  have ax := W.1.1.trans e
  refine (h (P.of_sub n fun a m => (mem a).1 (.inr m)) w (fun θ => spelled X limb (w.entry θ)) fun y Y => ?_).pull (fun z z' => z' = (z.1, spelled X limb z.2))
    (by rintro θ z _ ⟨o, q⟩ rfl; exact ⟨o, q ▸ rfl⟩) (fun _ _ _ => ⟨_, rfl, id⟩) fun _ _ _ c => ⟨_, rfl, c⟩
  have be u m (k : ((y : Tensor.V) * w).Bears u m) : Bounds' A u m := (bd ..).1 (W.bears.1 ((bears_mul (Y.2 0).1.toFair (v 0).1 k).resolve_left ((Y.2 0).1.plain u m)))
  have val θ := ((Y.2 θ).val.mul' (v θ) (.inr (.inr ⟨le_rfl, le_rfl⟩))).summed' (List.nodup_singleton limb) l fun η _ u i _ m k => by
    obtain ⟨x, j, rfl, -⟩ := be u m k.1; exact (out (List.mem_singleton.1 i ▸ mem_bare j)).elim
  refine ⟨fun θ => (val θ).congr fun η _ => ?_, fun u m k => be u m ((bears_summed l).1 k).1, fun c => (List.perm_ext_iff_of_nodup (val 0).1.axes.1 n).2 fun u => ?_⟩
  · simp only [sumOn, spelled, mul_sum, update_self, ax, alive_iff, bd]; simp only [← alive_iff]
    exact sum_congr rfl fun i _ => by rw [alive_congr (ξ := η) fun u m => update_of_ne (ne_of_mem_of_not_mem m out) .., mul_left_comm]
  · have := mem u; have := ne_of_mem_of_not_mem (a := u) (b := limb) (s := bare A)
    simp only [mem_summed l, mem_mul, Y.1, ax, List.mem_singleton]; tauto
end
theorem number {most} {k : Tensor.V → GV β} {D : U × (Place → 𝔽) → Prop} (b : Sized A)
    (h : (limbsFor most).size ≤ 17 → Proper (bare A) → ∀ a r, Spelt A a r → Adds (fun θ z => N θ z.1 ∧ r θ = z.2) (k a) R D)
    (sound : ∀ θ z g, N θ z → (M.cards ∣ volume A → ReadsOnly g (· ∈ bare A)) → (∀ η, InRange η → Spelled (limbsFor most).size (g η)) → D (z, g) → C z)
    (fill : ∀ θ z, N θ z → C z → ∃ g, ReadsOnly g (· ∈ bare A) ∧ (∀ η, InRange η → Spelled (limbsFor most).size (g η)) ∧
      ∀ g', (∀ η, InRange η → g' η = g η) → D (z, g')) : Adds N (StateT.lift (Format.number.V A most) >>= k) R C :=
  have one : Bare [limbsFor most] := List.forall_mem_singleton.2 ⟨rfl, rfl⟩
  spelling (k := fun w => StateT.lift (StateT.lift _) >>= fun _ => StateT.lift (StateT.lift _) >>= fun y : Atom.V => k (Tensor.summed.V (y * w) _)) b sound fill one
    fun p w r s => made .require fun _ few => made (makes_numbers' one) fun y Y => h (by have := of_decide_eq_true few; omega) p _ r
      (s y (Y.1.of fun q η i => by simp [i _ (q.2.2 _ (.head _))]))
omit M T in
theorem written_of (G : a.Fair) : let A := Tensor.written.V a; bare A = a.axes ∧ Sized A ∧ ∀ v m, Bounds' A v m → a.Bears v m := by
  have k v (i : v ∈ a.axes) m j := bears_first (a := a) (m := m) (p := (v ∈ ·.2)) (G.axes.2.1 v i).1 j
  refine ⟨List.map_map.trans G.axes.2.1.unmasked.bare, ⟨List.forall_mem_map.2 fun v i m j => ?_, List.forall_mem_map.2 fun v i => (G.axes.2.1 v i).1⟩, ?_⟩
  · obtain ⟨_, s, x, y⟩ := k v i m j; exact y.fits (G.terms s x).goods
  · rintro _ m ⟨_, i, rfl, j⟩; obtain ⟨v, x, rfl⟩ := List.mem_map.1 i; exact (unmask (G.axes.2.1 v x).2).symm ▸ k v x m j
omit M T in
theorem lit_congr (G : a.Fair) {η ξ} (e : ∀ v ∈ a.axes, η v = ξ v) : a.Lit η ↔ a.Lit ξ := forall₃_congr fun v _ k => by rw [e v (k.mem G)]
omit T in
/-- The rule that a has the number. -/
theorem spelt_rule {n r} (G : a.Fair) (s : Spelt A n r) (be : ∀ v m, Bounds' A v m → a.Bears v m) : (a - n).Fair ∧ (∀ v m, (a - n).Bears v m ↔ a.Bears v m) ∧
    ∀ θ η, InRange η → a.Lit η → (a - n).val θ η = a.val θ η - r θ η :=
  have v θ := (HasOn.self (θ := θ) G).sub ((s.val θ).on (g := r θ) fun η _ l => ⟨fun v m k => l v m (be v m (s.bears v m k)), by
    rw [ind_pos (alive_iff.2 fun v m k => l v m (be v m k)), one_mul]⟩)
  ⟨(v 0).1, fun v m => (bears_sub G (s.val 0).1).trans (or_iff_left_of_imp fun k => be v m (s.bears v m k)), fun θ η i l => ((v θ).2 η i l).2⟩
/-- a has as many limbs as the axis has entries. -/
theorem spells {n : ℕ} (G : a.Fair) (big : ∀ v m, a.Bears v m → 1 < v.size) (e : bare A = a.axes) (be : ∀ v m, Bounds' A v m → a.Bears v m)
    (one : ∀ θ θ' z, N θ z → N θ' z → ∀ η, InRange η → a.Lit η → a.val θ η = a.val θ' η) :
    let C z := ∀ θ, N θ z → ∀ η, InRange η → a.Lit η → Spelled n (a.val θ η)
    ∃ D : U × (Place → 𝔽) → Prop, (∀ y r, Spelt A y r → Says (fun θ z => N θ z.1 ∧ r θ = z.2) (StateT.lift (Format.rule.V (a - y))) D) ∧
      (∀ z g, (∀ η, InRange η → Spelled n (g η)) → D (z, g) → C z) ∧ ∀ θ z, N θ z → C z → ∃ g, ReadsOnly g (· ∈ bare A) ∧
        (∀ η, InRange η → Spelled n (g η)) ∧ ∀ g', (∀ η, InRange η → g' η = g η) → D (z, g') := by
  refine ⟨fun z => ∀ θ, N θ z.1 → ∀ η, InRange η → a.Lit η → a.val θ η = z.2 η, fun y r s => ?_, fun z g s d θ o η i l => d θ o η i l ▸ s η i, fun θ z o c =>
    ⟨fun η => ind (a.Lit η) * a.val θ η, fun η ξ k => by rw [e] at k; simp only [lit_congr G k, val_congr k], fun η i => ?_, fun g k ϑ o' η i l => ?_⟩⟩
  · obtain ⟨F, B, v⟩ := spelt_rule G s be
    refine rule F (fun u m k => big u m ((B u m).1 k)) ?_
    rintro θ ⟨z, _⟩ ⟨o, rfl⟩; simp only [Tensor.V.Lit, B]
    exact ⟨fun k ϑ o' η i l => (one ϑ θ z o' o η i l).trans (sub_eq_zero.1 (v θ η i l ▸ k η i l)), fun k η i l => (v θ η i l).trans (sub_eq_zero.2 (k θ o η i l))⟩
  · by_cases l : a.Lit η
    · simpa [l] using c θ o η i l
    · exact ⟨0, le_rfl, Int.le_sub_one_of_lt (by positivity), by simp [l]⟩
  · simp [k η i, l, one ϑ θ z o' o η i l]
theorem notNegative' {most} (G : a.Fair) (big : ∀ v m, a.Bears v m → 1 < v.size)
    (one : ∀ θ θ' z, N θ z → N θ' z → ∀ η, InRange η → a.Lit η → a.val θ η = a.val θ' η) :
    Adds N (StateT.lift (Format.notNegative.V a most)) (fun _ => (limbsFor most).size ≤ 17)
      fun z => ∀ θ, N θ z → ∀ η, InRange η → a.Lit η → Spelled (limbsFor most).size (a.val θ η) :=
  let ⟨e, s, be⟩ := written_of G; let ⟨_, x, y, z⟩ := spells G big e be one
  lifted (number s (fun few _ n r k => (x n r k).mono fun _ _ => few) (fun _ u g _ _ => y u g) z)
omit M T in
theorem shift (G : a.Fair) (c : ℤ) : ∀ x ∈ [(a - c, (· - (c : 𝔽))), (c - a, (c - ·))], x.1.Fair ∧ (∀ v m, x.1.Bears v m ↔ a.Bears v m) ∧
    ∀ θ η, InRange η → a.Lit η → x.1.val θ η = x.2 (a.val θ η) := by
  have n θ := Has.intCast (θ := θ) (z := c)
  have p θ := (HasOn.self (θ := θ) G).sub (n θ).on; have q θ := (n θ).on.sub (HasOn.self (θ := θ) G)
  exact List.forall_mem_cons.2 ⟨⟨(p 0).1, fun v m => (bears_sub G (n 0).1.toFair).trans (or_iff_left ((n 0).1.plain v m)), fun θ η i l => ((p θ).2 η i l).2⟩,
    List.forall_mem_singleton.2 ⟨(q 0).1, fun v m => (bears_sub (n 0).1.toFair G).trans (or_iff_right ((n 0).1.plain v m)), fun θ η i l => ((q θ).2 η i l).2⟩⟩
/-- What m returns may be used in what it states. -/
theorem given {p : Prop} (h : Adds N m (fun _ => p) C) (e : p → ∀ θ z, N θ z → (C z ↔ D z)) : Says N m D := by
  by_cases c : p; · exact (h.congr (e c)).mono fun _ _ => trivial
  exact fun s x L f st n => (h s x L f st n).mono fun _ k => (c k.1).elim
/-- All entries lie in a range that has 0. -/
theorem between {least most} {φ : U → Place → 𝔽} (G : a.Fair) (big : ∀ v m, a.Bears v m → 1 < v.size) (le : least ≤ 0 ∧ 0 ≤ most)
    (h : ∀ θ z, N θ z → ∀ η, InRange η → a.val θ η = φ z η ∧ (¬a.Lit η → φ z η = 0)) :
    Says N (StateT.lift (Format.between.V a least most (most - least))) fun z => ∀ η, InRange η → Among least most (φ z η) := by
  have k (c : ℤ) (x : Tensor.V × (𝔽 → 𝔽)) (m : x ∈ [(a - c, (· - (c : 𝔽))), (c - a, (c - ·))]) : Adds N (StateT.lift (Format.notNegative.V x.1 (most - least))) (fun _ => (limbsFor (most - least)).size ≤ 17)
      fun z => ∀ η, InRange η → a.Lit η → Spelled (limbsFor (most - least)).size (x.2 (φ z η)) := by
    obtain ⟨F, B, v⟩ := shift G c x m
    have l η : x.1.Lit η ↔ a.Lit η := by simp only [Tensor.V.Lit, B]
    have v θ z o η i j := (h θ z o η i).1 ▸ v θ η i j
    exact (notNegative' F (fun u m k => big u m ((B u m).1 k)) fun θ θ' z o o' η i j => (v θ z o η i ((l η).1 j)).trans (v θ' z o' η i ((l η).1 j)).symm).congr
      fun θ z o => ⟨fun q η i j => v θ z o η i j ▸ q θ o η i ((l η).2 j), fun q ϑ o' η i j => v ϑ z o' η i ((l η).1 j) ▸ q η i ((l η).1 j)⟩
  refine (lifted ((k least _ (.head _)).bind fun _ _ => k most _ (.tail _ (.head _)))).given fun few θ z o => ?_
  simp only [← forall_and, between_iff (Format.Adds.lt_limbs _) (le.1.trans le.2) few]
  exact forall₂_congr fun η i => ⟨fun q => (em _).elim q fun l => ⟨0, le.1, le.2, by simp [(h θ z o η i).2 l]⟩, fun q _ => q⟩
theorem get {k : Facts.V → GV β} (h : ∀ s x, Fine s x → Adds (fun θ z => N θ z ∧ Holds s x θ) (k s) R C) : Adds N (StateT.get >>= k) R C :=
  fun s x L p st n => h s x p s x L p st fun θ z l o => ⟨n θ z l o, o⟩
omit M T in
theorem big_of (W : Bordered w A) (big : ∀ v ∈ A, 1 < v.size ∨ v.masks = []) (v m) (k : (w : Tensor.V).Bears v m) : 1 < v.size := by
  obtain ⟨u, i, rfl, j⟩ := W.bears.1 k; exact (big u i).resolve_right (List.ne_nil_of_mem j)
theorem inRange {φ : U → Place → 𝔽} (W : Bordered w (Atom.sized.V w)) (G : (w : Tensor.V).Fair) (big : ∀ v ∈ Atom.sized.V w, 1 < v.size ∨ v.masks = [])
    (other : T.advice ∉ w.reads) {least most} (e : weightRange w.name w.bits = (least, most)) (le : least ≤ 0 ∧ 0 ≤ most)
    (h : ∀ θ z, N θ z → ∀ η, InRange η → ((w : Tensor.V).val θ η = φ z η ∧ (¬Alive (Atom.sized.V w) η → φ z η = 0)) ∧
      (setsOf w.name w.bits (w.name ∈ T.doubled) ≠ [] → Among least most (φ z η))) :
    Says N (inRange.V w) fun z => ∀ η, InRange η → Among least most (φ z η) := by
  refine get fun s x p => ?_
  simp only [p.doubled, e]; split
  · exact between G (big_of W big) le fun θ z o η i => (h θ z o.1 η i).1.imp_right (· ∘ mt W.lit.2)
  · refine (next (forIn (C := fun _ _ => True) fun y _ => quiet (member ?_) fun _ _ => pure (by rfl)) (pure trivial)).congr
      fun θ z o => iff_of_true (by simp) fun η i => (h θ z o.1 η i).2 ‹_›
    exact other
omit M T in
theorem written_atom (W : Bordered w A) (one : ∀ v ∈ A, v.masks.length ≤ 1) : Tensor.written.V w = A := by
  obtain ⟨⟨a, p⟩, s, n⟩ := W
  refine ((congrArg (List.map _) a).trans List.map_map).trans ((List.map_congr_left fun v i => ?_).trans (List.map_id _))
  have f : ([(w, bare A)] : List FactorV).find? ({ v with masks := [] } ∈ ·.2) = some (w, bare A) := by simp [mem_bare i]
  have k m : Marks [(w, bare A)] { v with masks := [] } m ↔ m ∈ v.masks := by
    simp only [marks_iff, List.mem_singleton, exists_eq_left, n, not_false_iff, true_and]
    rw [lookup_masked p, ← a, show masked w.axes w.masks = A from s]
    exact ⟨fun ⟨u, j, e, x⟩ => List.inj_on_of_nodup_map p.1 j i e ▸ x, fun x => ⟨v, i, rfl, x⟩⟩
  have q : (sizedBy.V [(w, bare A)] { v with masks := [] }).masks.Perm v.masks := (List.perm_ext_iff_of_nodup
    ((List.perm_insertionSort ..).nodup_iff.2 (nodup_dedup _)) (by have := one v i; rcases h : v.masks with _ | ⟨_, _ | _⟩ <;> simp_all)).2 k
  have : (sizedBy.V [(w, bare A)] { v with masks := [] }).masks = v.masks := by
    have := one v i; revert q; rcases h : v.masks with _ | ⟨_, _ | _⟩ <;> simp_all
  simp only [comp_apply, List.flatMap_singleton, a, f, Option.toList_some]
  exact congrArg ({ v with masks := · }) this
/-- The copy y of words that keep their range. -/
theorem copy {name} {k : Tensor.V → GV β} (W : ShowsOn w A fun η => wordOf name (index (bare A) η)) (big : ∀ v ∈ A, 1 < v.size ∧ v.masks.length = 1 ∨ v.masks = [])
    (range : ∀ θ z, N θ z → ∀ j < volume A, Among (wordRange name).1 (wordRange name).2 (wordOf name j))
    (h : ∀ y : Atom.V, Bordered y A → (y : Tensor.V).Fair → Adds (fun θ z => N θ z ∧ Copies name y θ) (k y) R C) :
    Adds N (copyOfWords.V name w >>= k) R C := by
  have e := written_atom W.1.1 fun v i => by rcases big v i with x | x <;> simp [x]
  have G := (W.2 0).1; have s : Sized A := e ▸ (written_of G).2.1; have big' v i := (big v i).imp_left And.left
  refine assoc (get fun t x p => ?_)
  rw [e]; cases c : Option.filter _ _; swap
  · obtain ⟨c, d⟩ := Option.filter_eq_some_iff.1 c; have q := p.copies _ _ c
    exact (h _ (of_decide_eq_true d ▸ q.1.1) q.1.2).weak (fun θ _ o => ⟨o.1, q.2 θ o.2⟩) fun _ _ _ => .rfl
  generalize wordRange name = ab at *; obtain ⟨least, most⟩ := ab
  refine weak (assoc (number (C := C) (D := fun z => (∀ η, InRange η → Alive A η → wordOf name (index (bare A) η) = z.2 η + least) ∧ C z.1) s
    (fun _ P n r sp => assoc (made (fun _ => (gives_stored' s.1).mono fun _ _ _ k => And.intro k.1 k.2.2.2) fun y ⟨Y, v⟩ => ?_)) (fun _ _ _ _ _ _ => And.right) fun θ z o c =>
      ⟨fun η => wordOf name (index (bare A) η) - least, fun _ _ k => by simp only [index_congr k], fun η i => ?_, fun g k => ⟨fun η i _ => by simp [k η i], c⟩⟩))
    (fun _ _ => And.left) fun _ _ _ => .rfl; swap
  · obtain ⟨j, a, b, q⟩ := range θ z o _ (volume_bare ▸ index_lt i W.1.1.1.2.volume_pos); have := Format.Adds.lt_limbs (most - least)
    exact ⟨j - least, by omega, by dsimp only at *; omega, by simp [q]⟩
  have num θ := Has.intCast (θ := θ) (z := least)
  have val θ := ((sp.val θ).on (g := r θ) fun η _ l => ⟨fun v m k => alive_iff.1 l v m (sp.bears v m k), by rw [ind_pos l, one_mul]⟩).add (num θ).on
  have dif θ := (W.on (θ := θ)).sub (val θ)
  have be u m : ((w : Tensor.V) - (n + least)).Bears u m ↔ (w : Tensor.V).Bears u m := (bears_sub G (val 0).1).trans (or_iff_left_of_imp fun k =>
    W.1.1.bears.2 (sp.bears u m (((bears_add (sp.val 0).1 (num 0).1.toFair).1 k).resolve_right ((num 0).1.plain u m))))
  have zero θ : (∀ η, InRange η → ((w : Tensor.V) - (n + least)).Lit η → ((w : Tensor.V) - (n + least)).val θ η = 0) ↔
      ∀ η, InRange η → Alive A η → wordOf name (index (bare A) η) = r θ η + least := forall₂_congr fun η i => by
    simp only [Tensor.V.Lit, be]; rw [← Tensor.V.Lit, W.1.1.lit]; exact forall_congr' fun l => by rw [((dif θ).2 η i l).2, sub_eq_zero]
  have Fy := (v 0 _ (.self (val 0).1)).1
  refine bind' (Q := (· = (y : Tensor.V))) (P := fun _ => Copies name y) (fun s x L p st o => ?_) ?_; swap
  · rintro _ rfl
    exact (h y Y Fy).pull (·.1 = ·) (by rintro θ z _ o rfl; exact ⟨o.1.1.1, o.1.2⟩) (fun _ _ _ => ⟨_, rfl, id⟩) fun _ _ _ c => ⟨_, rfl, c⟩
  obtain ⟨f, q⟩ := ruled (dif 0).1 (fun u m k => big_of W.1.1 big' u m ((be u m).1 k)) p
  simp only [zero] at q
  have back {x θ} : Holds { s with copies := s.copies.insert name y } x θ ↔ Holds s x θ := ⟨fun o => ⟨o.1, o.2, o.3⟩, fun o => ⟨o.1, o.2, o.3⟩⟩
  have cop θ o := (fun q η i => by
    rw [(v θ _ (.self (val θ).1)).2 η i, Y.2.1, Y.1.1]; dsimp only; rw [alive_many big']
    by_cases l : Alive A η; exacts [by rw [((val θ).2 η i l).2, q η i l], by simp [l]] : (∀ η, _) → Copies name y θ) ((q θ).1 (back.1 o)).2
  refine .pure ⟨⟨rfl, cop⟩, { f with copies j u i := ?_ }, adding p st o (fun θ => back.trans (q θ)) ⟨rfl, rfl⟩ fun θ z k => k.2 ▸ .rfl⟩
  rw [Assoc.get?_insert] at i; split at i
  · cases i; subst j; exact ⟨⟨Y.2.1.symm ▸ Y, Fy⟩, cop⟩
  · exact (f.copies j u i).imp_right fun c θ o => c θ (back.1 o)
end Adds
/-- a has the masks of these axes. -/
def Covers (A : Axes) (a : Tensor.V) : Prop := ∀ v m, Bounds' A v m → v ∈ a.axes → a.Bears v m
omit M T in
theorem makes_confinedTo (G : a.Fair) : Makes (confinedTo.V A a) fun y => y = a ∧ Covers A a := .bind .require fun _ h => .pure ⟨rfl, by
  rintro _ m ⟨v, i, rfl, j⟩ k
  obtain ⟨u, x, y⟩ := List.any_eq_true.1 (List.all_eq_true.1 h v (List.mem_filter.2 ⟨i, decide_eq_true k⟩))
  obtain ⟨x, z⟩ := List.mem_filter.1 x
  exact G.bears ⟨u, x, List.mem_singleton.1 (of_decide_eq_true z), of_decide_eq_true y j⟩⟩
end Readable.Menu.Said
