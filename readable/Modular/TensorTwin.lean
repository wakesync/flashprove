-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twinM of the page on tensors. -/
import Modular.TensorRules
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open List
twin_structureM Grid
structure TermOf (α : Type) where
  coef : ℚ := 1
  factors : List (α × Axes)
deriving Inhabited
instance {α : Type} [BEq α] : BEq (TermOf α) := ⟨fun s t => s.coef == t.coef && s.factors == t.factors⟩
section
variable [Setting]
inductive _root_.Readable.Direct.Mod.Kind.V
  | form (t : Grid.V) (f : Form)
  | varying (t : Grid.V) (i : ℕ) (coefs : LeafV)
  | weight (commitment part rows line : ℕ)
  | named (stored : Bool)
  | known (entry : Values)
  | pending
  | map (sources : ℕ) (entry : Values)
  | link (sources : ℕ) (copy : Copy.V) (t source : Grid.V) (entry : Values)
structure _root_.Readable.Direct.Mod.Atom.V where
  (id : ℕ) (name : String) (axes : Axes) (kind : Kind.V) (reads : List ℕ) (parts : List (TermOf Atom.V))
  (bulk : ℕ) (hasLink : Bool) (masks : List (List Mask)) (way : ℕ) (beside : List Atom.V)
  (point : List CoinV) (origin : ℕ × ℕ × ℕ) (tag : TagV) (bits : ℕ) (carried lasting brief : Bool) (reach : ℕ)
abbrev _root_.Readable.Direct.Mod.Atom.V.onLimb (_ : Atom.V) : Option Unit := none
abbrev FactorV := Atom.V × Axes
abbrev TermV := TermOf Atom.V
variable {ω : World}

inductive KindDen (ω : World) : Kind → Kind.V → Prop
  | form {t u f} : den ω t u → KindDen ω (.form t f) (.form u f)
  | varying {t u i c d} : den ω t u → den ω c d → KindDen ω (.varying t i c) (.varying u i d)
  | weight {a b c d} : KindDen ω (.weight a b c d) (.weight a b c d)
  | named {b} : KindDen ω (.named b) (.named b)
  | known {e f} : den ω e f → KindDen ω (.known e) (.known f)
  | pending : KindDen ω .pending .pending
  | map {n e f} : den ω e f → KindDen ω (.map n e) (.map n f)
  | link {n c d t u t' u' e f} : den ω c d → den ω t u → den ω t' u' → den ω e f → KindDen ω (.link n c t t' e) (.link n d u u' f)
instance : Sem Kind Kind.V := ⟨KindDen, fun le h => by cases h <;> constructor <;> exact Sem.mono le ‹_›⟩
@[denM] theorem den_form {t u f} : den ω t u → den ω (Kind.form t f) (.form u f) := .form
@[denM] theorem den_varying {t u i c d} : den ω t u → den ω c d → den ω (Kind.varying t i c) (.varying u i d) := .varying
@[denM] theorem den_weight {a b c d} : den ω (Kind.weight a b c d) (.weight a b c d) := .weight
@[denM] theorem den_kindNamed {b} : den ω (Kind.named b) (.named b) := .named
@[denM] theorem den_known {e f} : den ω e f → den ω (Kind.known e) (.known f) := .known
@[denM] theorem den_pending : den ω Kind.pending .pending := .pending
@[denM] theorem den_kindMap {n e f} : den ω e f → den ω (Kind.map n e) (.map n f) := .map
@[denM] theorem den_link {n c d t u t' u' e f} : den ω c d → den ω t u → den ω t' u' → den ω e f →
    den ω (Kind.link n c t t' e) (.link n d u u' f) := .link
@[denM] theorem den_kindCases {α β} [Sem α β] {k : Kind} {k'} {a b c d e f g h a' b' c' d' e' f' g' h'} : den ω k k' →
    den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' → den ω f f' → den ω g g' → den ω h h' →
    den ω (Kind.casesOn (motive := fun _ => α) k a b c d e f g h) (Kind.V.casesOn (motive := fun _ => β) k' a' b' c' d' e' f' g' h') := by
  intro hk _ _ _ _ _ _ _ _
  cases hk <;> dsimp only <;> repeat first | assumption | exact den_refl _ _ | apply den_app

instance {α β} [Sem α β] : Sem (Readable.TermOf α) (TermOf β) :=
  ⟨fun ω s t => s.coef = t.coef ∧ den ω s.factors t.factors, fun le h => ⟨h.1, Sem.mono le h.2⟩⟩
section
variable {α β : Type} [Sem α β]
@[denM] theorem den_term {c} {l : List (α × Axes)} {m} : den ω l m → den ω (Readable.TermOf.mk c l) ⟨c, m⟩ := And.intro rfl
@[denM] theorem den_coef {s : Readable.TermOf α} {t} : den ω s t → den ω s.coef t.coef := And.left
@[denM] theorem den_factors {s : Readable.TermOf α} {t} : den ω s t → den ω s.factors t.factors := And.right
instance : Defaults (Readable.TermOf α) := ⟨fun _ => ⟨rfl, .nil⟩⟩
end
/-- One level of the relation on atoms. -/
structure AtomStep (ω : World) (R : Atom → Atom.V → Prop) (a : Atom) (b : Atom.V) : Prop where
  (id : den ω a.id b.id) (name : den ω a.name b.name) (axes : den ω a.axes b.axes) (kind : den ω a.kind b.kind) (reads : den ω a.reads b.reads)
  parts : Forall₂ (fun s t => s.coef = t.coef ∧ Forall₂ (fun p q => R p.1 q.1 ∧ den ω p.2 q.2) s.factors t.factors) a.parts b.parts
  (bulk : den ω a.bulk b.bulk) (hasLink : den ω a.hasLink b.hasLink) (masks : den ω a.masks b.masks) (way : den ω a.way b.way)
  (beside : Forall₂ R a.beside b.beside) (point : den ω a.point b.point) (origin : den ω a.origin b.origin) (tag : den ω a.tag b.tag)
  (bits : den ω a.bits b.bits) (carried : den ω a.carried b.carried) (lasting : den ω a.lasting b.lasting)
  (brief : den ω a.brief b.brief) (reach : den ω a.reach b.reach)
theorem AtomStep.mono {ω' R S a b} (le : ω ≤ ω') (h : ∀ a b, R a b → S a b) (x : AtomStep ω R a b) : AtomStep ω' S a b :=
  { x with axes := Sem.mono le x.axes, kind := Sem.mono le x.kind, reads := Sem.mono le x.reads, masks := Sem.mono le x.masks
           parts := x.parts.imp fun _ _ y => ⟨y.1, y.2.imp fun _ _ z => ⟨h _ _ z.1, Sem.mono le z.2⟩⟩, beside := x.beside.imp h
           point := Sem.mono le x.point, origin := Sem.mono le x.origin, tag := Sem.mono le x.tag }
instance : Sem Atom Atom.V := ⟨fun ω a b => ∃ R, R a b ∧ ∀ a b, R a b → AtomStep ω R a b,
  fun le ⟨R, h, g⟩ => ⟨R, h, fun a b x => (g a b x).mono le fun _ _ => id⟩⟩
theorem den_atom {a : Atom} {b} : den ω a b ↔ AtomStep ω (den ω) a b := by
  have out {a : Atom} {b} : den ω a b → AtomStep ω (den ω) a b := fun ⟨R, h, g⟩ => (g a b h).mono le_rfl fun _ _ x => ⟨R, x, g⟩
  exact ⟨out, fun h => ⟨AtomStep ω (den ω), h, fun _ _ x => x.mono le_rfl fun _ _ => out⟩⟩
@[denM] theorem den_atomMk {id name axes k k' reads p p' bulk link masks way b b' r r' o t t' bits c l brief reach} :
    den ω k k' → den ω p p' → den ω b b' → den ω r r' → den ω t t' →
    den ω (Atom.mk id name axes k reads p bulk link masks way b r o t bits c l brief reach)
      ⟨id, name, axes, k', reads, p', bulk, link, masks, way, b', r', o, t', bits, c, l, brief, reach⟩ := fun hk hp hb hr ht =>
  den_atom.2 ⟨rfl, rfl, den_refl .., hk, den_refl .., hp, rfl, rfl, den_refl .., rfl, hb, hr, den_refl .., ht, rfl, rfl, rfl, rfl, rfl⟩
section
variable {a : Atom} {b : Atom.V} (h : den ω a b)
include h
@[denM] theorem den_atom_id : den ω a.id b.id := (den_atom.1 h).id
@[denM] theorem den_atom_name : den ω a.name b.name := (den_atom.1 h).name
@[denM] theorem den_atom_axes : den ω a.axes b.axes := (den_atom.1 h).axes
@[denM] theorem den_atom_kind : den ω a.kind b.kind := (den_atom.1 h).kind
@[denM] theorem den_atom_reads : den ω a.reads b.reads := (den_atom.1 h).reads
@[denM] theorem den_atom_parts : den ω a.parts b.parts := (den_atom.1 h).parts
@[denM] theorem den_atom_bulk : den ω a.bulk b.bulk := (den_atom.1 h).bulk
@[denM] theorem den_atom_hasLink : den ω a.hasLink b.hasLink := (den_atom.1 h).hasLink
@[denM] theorem den_atom_masks : den ω a.masks b.masks := (den_atom.1 h).masks
@[denM] theorem den_atom_way : den ω a.way b.way := (den_atom.1 h).way
@[denM] theorem den_atom_beside : den ω a.beside b.beside := (den_atom.1 h).beside
@[denM] theorem den_atom_point : den ω a.point b.point := (den_atom.1 h).point
@[denM] theorem den_atom_origin : den ω a.origin b.origin := (den_atom.1 h).origin
@[denM] theorem den_atom_tag : den ω a.tag b.tag := (den_atom.1 h).tag
@[denM] theorem den_atom_bits : den ω a.bits b.bits := (den_atom.1 h).bits
@[denM] theorem den_atom_carried : den ω a.carried b.carried := (den_atom.1 h).carried
@[denM] theorem den_atom_lasting : den ω a.lasting b.lasting := (den_atom.1 h).lasting
@[denM] theorem den_atom_brief : den ω a.brief b.brief := (den_atom.1 h).brief
@[denM] theorem den_atom_reach : den ω a.reach b.reach := (den_atom.1 h).reach
end
instance : Inhabited Atom.V := ⟨⟨0, "", [], .pending, [], [], 0, false, [], 0, [], [], (0, 0, 0), ⟨none, 0⟩, 0, false, false, false, 92⟩⟩
instance : Defaults Atom := ⟨fun _ => den_atomMk .pending .nil .nil .nil den_noTag⟩
inheritM flat
twinM Grid.place Grid.axes Grid.sized Grid.cut Grid.fits Kind.mark Atom.alike
instance : BEq Atom.V := ⟨Atom.alike.V⟩
instance : Compares Atom := ⟨fun h g => den_app (den_app Atom.alike.den h) g⟩
instance : Compares Term := ⟨fun h g => congrArg₂ and (congrArg₂ BEq.beq h.1 g.1) (Compares.den h.2 g.2)⟩
twinM evaluable Atom.secret Atom.label variablesOf Atom.sized Atom.laid ones sizedBy masksOf
twinM TermOf.vars TermOf.secrets TermOf.isPublic TermOf.renamed TermOf.unused TermOf.times TermOf.confined TermOf.under
twinM TermOf.unmasked TermOf.spread TermOf.substitute
def _root_.Readable.Direct.Mod.TermOf.opened.V (opens : Atom.V → Bool) (free : Axes) : ℕ → TermV → List TermV
  | 0, t => [t]
  | fuel + 1, t => (t.factors.findIdx? (opens ·.1)).elim [t] fun i => (TermOf.substitute.V t i free).flatMap (V opens free fuel)
@[denM] theorem den_opened {p q free n} (h : den ω p q) : den ω (TermOf.opened p free n) (TermOf.opened.V q free n) := by
  induction n with
  | zero => exact fun _ _ _ _ g => .cons g .nil
  | succ n ih =>
    intro ω' le s t g; replace h := Sem.mono le h; replace ih := Sem.mono le ih
    rw [TermOf.opened, TermOf.opened.V]; generalize TermOf.opened p free n = x at ih ⊢; show den _ _ _; twinM
twinM TermOf.expanded TermOf.merged
def _root_.Readable.Direct.Mod.TermOf.readOnce.V : ℕ → TermV → TermV
  | 0, t => t
  | fuel + 1, t => ((TermOf.merged.V t).map (V fuel)).getD t
@[denM] theorem den_readOnce {n} : den ω (TermOf.readOnce n) (TermOf.readOnce.V n) := by
  induction n with
  | zero => exact fun _ _ _ _ g => g
  | succ n ih =>
    intro ω' le s t g; replace ih := Sem.mono le ih
    rw [TermOf.readOnce, TermOf.readOnce.V]; generalize TermOf.readOnce n = x at ih ⊢; show den _ _ _; twinM
twinM TermOf.canonical TermOf.value groupsOf grouped splits
end
twin_structureM Tensor Ruled
variable [Setting] {ω : World}
instance : Coe Atom.V Tensor.V := ⟨fun a => ⟨a.axes, [⟨1, [(a, a.axes)]⟩]⟩⟩
twinM Grid.form Grid.number Grid.planes Grid.field Tensor.number? Tensor.reads Tensor.sized Tensor.on Tensor.named
def _root_.Readable.Direct.Mod.Tensor.form?.V : Tensor.V → Option (Grid.V × Form)
  | ⟨axes, [⟨c, [({ kind := .form t f, .. }, vs)]⟩]⟩ => if c = 1 ∧ axes = Grid.axes.V t ∧ vs = axes then some (t, f) else none
  | _ => none
@[denM] theorem den_form? : den ω Tensor.form? Tensor.form?.V := by
  rintro ω - ⟨_, _⟩ ⟨_, _⟩ ⟨e, _ | @⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨⟨⟩, _ | @⟨⟨⟨⟩, _⟩, ⟨⟨⟩, _⟩, _, _, ⟨h, e'⟩, u⟩⟩, w⟩, -⟩
  iterate 2 exact .none
  cases den_eq e; cases den_eq e'; have k := den_atom_kind h
  cases k <;> cases u <;> cases w <;> first | exact .none | skip
  rw [Tensor.form?, Tensor.form?.V]; show den _ _ _; twinM
twinM Tensor.number Tensor.scaled Tensor.mul
open Tensor in
def _root_.Readable.Direct.Mod.Tensor.add.V (a b : Tensor.V) : Tensor.V := match form?.V a, form?.V b, number?.V a, number?.V b with
  | _, _, some c, some d => number.V (c + d)
  | some (t, f), _, _, some c | _, some (t, f), some c, _ => Grid.form.V t f.coef (f.const + c)
  | _, _, some _, _ => ⟨b.axes, b.terms ++ a.terms⟩
  | f, g, _, _ => let frame (x : Grid.V × Form) := (Grid.cut.V x.1, x.1.masks); match f, g, a.axes == b.axes && f.map frame == g.map frame with
    | some (t, f), some (_, g), true => Grid.form.V t (fun p => f.coef p + g.coef p) (f.const + g.const)
    | _, _, _ => ⟨(a.axes ++ b.axes).eraseDups, a.terms ++ b.terms⟩
theorem den_plus : den ω Tensor.add Tensor.add.V := fun _ _ a x h ω le b y g => by
  replace h := Sem.mono le h
  have p := den_app den_form? h; have q := den_app den_form? g
  unfold Tensor.add Tensor.add.V; rw [den_eq (den_app Tensor.number?.den h), den_eq (den_app Tensor.number?.den g)]
  generalize a.form? = f, b.form? = f', Tensor.form?.V x = k, Tensor.form?.V y = k' at p q
  have c : (a.axes == b.axes && f.map (fun x => (x.1.cut, x.1.masks)) == f'.map fun x => (x.1.cut, x.1.masks)) =
      (x.axes == y.axes && k.map (fun x => (Grid.cut.V x.1, x.1.masks)) == k'.map fun x => (Grid.cut.V x.1, x.1.masks)) :=
    den_eq (ω := ω) (by twinM)
  rcases p with @⟨⟨_, _⟩, ⟨_, _⟩, _, ⟨⟩⟩ | _ <;> rcases q with @⟨⟨_, _⟩, ⟨_, _⟩, _, ⟨⟩⟩ | _ <;>
    cases Tensor.number?.V x <;> cases Tensor.number?.V y <;> dsimp only at * <;> first | (show den _ _ _; twinM) | skip
  rw [c]; generalize (_ && _) = z; cases z <;> dsimp only <;> show den _ _ _ <;> twinM
instance : Add Tensor.V := ⟨Tensor.add.V⟩
instance : Mul Tensor.V := ⟨Tensor.mul.V⟩
instance (n : ℕ) : OfNat Tensor.V n := ⟨Tensor.number.V n⟩
instance : IntCast Tensor.V := ⟨(Tensor.number.V ·)⟩
instance : NatCast Tensor.V := ⟨(Tensor.number.V ·)⟩
instance : Neg Tensor.V := ⟨(· * Tensor.number.V (-1))⟩
instance : Sub Tensor.V := ⟨fun a b => a + -b⟩
instance : HPow Tensor.V ℕ Tensor.V := ⟨fun a n => (replicate n a).foldl (· * ·) 1⟩
instance : HDiv Tensor.V ℕ Tensor.V := ⟨fun a n => Tensor.scaled.V (1 / n) a⟩
section
variable {a b : Tensor} {x y : Tensor.V} {n : ℕ}
theorem den_number' {c} : den ω (Tensor.number c) (Tensor.number.V c) := den_app Tensor.number.den rfl
@[denM] theorem den_tensorAdd (h : den ω a x) (g : den ω b y) : den ω (a + b) (x + y) := (den_app (den_app den_plus h) g :)
@[denM] theorem den_tensorMul (h : den ω a x) (g : den ω b y) : den ω (a * b) (x * y) := (den_app (den_app Tensor.mul.den h) g :)
@[denM] theorem den_tensorNat : den ω (OfNat.ofNat n : Tensor) (OfNat.ofNat n) := den_number'
@[denM] theorem den_tensorIntCast {c : ℤ} : den ω (c : Tensor) (c : Tensor.V) := den_number'
@[denM] theorem den_tensorNatCast : den ω (n : Tensor) (n : Tensor.V) := den_number'
@[denM] theorem den_tensorNeg (h : den ω a x) : den ω (-a) (-x) := den_tensorMul h den_number'
@[denM] theorem den_tensorSub (h : den ω a x) (g : den ω b y) : den ω (a - b) (x - y) := den_tensorAdd h (den_tensorNeg g)
@[denM] theorem den_tensorPow (h : den ω a x) : den ω (a ^ n) (x ^ n) :=
  den_foldl (fun _ _ _ _ h _ le _ _ g => den_tensorMul (Sem.mono le h) g) den_tensorNat (den_replicate h)
@[denM] theorem den_tensorDiv (h : den ω a x) : den ω (a / n) (x / n) := (den_app (den_app Tensor.scaled.den (den_refl ω _)) h :)
end
twinM Tensor.slice Tensor.plane Tensor.summed Tensor.rename Tensor.fix Tensor.array
end Readable.Direct.Mod
