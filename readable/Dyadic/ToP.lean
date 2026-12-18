-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Dyadic tensors modulo the prime. -/
import Dyadic.TensorAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List
variable [Direct.Setting] {ω : World}
local notation "φ" => Dya.into Direct.F
def LeafV.toP (x : LeafV) : Direct.LeafV := { x with entry := φ ∘ x.entry }
def CoinV.toP (x : CoinV) : Direct.CoinV := { x with val := φ ∘ x.val }
def TagV.toP (x : TagV) : Direct.TagV := ⟨x.number, Dya.push _ x.meant⟩
def Grid.V.toP (t : Grid.V) : Readable.Grid.V := { t with }
def Grid.V.ofP (t : Readable.Grid.V) : Grid.V := { t with }
def Kind.V.toP : Kind.V → Readable.Kind.V
  | form t f => .form t.toP f | varying t i c => .varying t.toP i c.toP | weight a b c d => .weight a b c d | named b => .named b
  | known e => .known (φ ∘ e) | pending => .pending | map n e => .map n (φ ∘ e) | link n c t u e => .link n c t.toP u.toP (φ ∘ e)
mutual
def Atom.V.toP : Atom.V → Readable.Atom.V
  | ⟨a, b, c, kind, d, parts, e, f, g, h, beside, point, i, tag, j, k, l, m, n⟩ => ⟨a, b, c, kind.toP, d, termsToP parts, e, f, g, h,
    atomsToP beside, point.map (·.toP), i, tag.toP, j, k, l, m, n⟩
def atomsToP : List Atom.V → List Readable.Atom.V | [] => [] | a :: l => a.toP :: atomsToP l
def termsToP : List TermV → List Direct.TermV | [] => [] | t :: l => t.toP :: termsToP l
def TermOf.toP : TermV → Direct.TermV | ⟨c, fs⟩ => ⟨c, factorsToP fs⟩
def factorsToP : List FactorV → List Direct.FactorV | [] => [] | f :: l => factorToP f :: factorsToP l
def factorToP : FactorV → Direct.FactorV | (a, vs) => (a.toP, vs)
end
def Tensor.V.toP (a : Tensor.V) : Readable.Tensor.V := ⟨a.axes, a.terms.map (·.toP)⟩
def Ruled.V.toP (y : Ruled.V) : Readable.Ruled.V :=
  { toGrid := y.toGrid.toP, rules := y.rules.map (·.toP), exact := y.exact.map (·.toP), wholes := y.wholes.map (.map (·.toP) id) }
variable {a : Atom.V} {t : TermV} {x : Tensor.V} {g : Grid.V}
theorem termsToP_eq (l) : termsToP l = l.map (·.toP) := by induction l <;> simp_all [termsToP]
theorem factorToP_eq (f) : factorToP f = (f.1.toP, f.2) := by cases f; rw [factorToP]
theorem term_toP : t.toP = ⟨t.coef, t.factors.map (.map (·.toP) id)⟩ := by
  obtain ⟨c, l⟩ := t; rw [TermOf.toP]; congr; induction l <;> simp_all [factorsToP, factorToP_eq, Prod.map]
theorem atom_toP : a.toP = { a with
    kind := a.kind.toP, parts := a.parts.map (·.toP), beside := a.beside.map (·.toP)
    point := a.point.map (·.toP), tag := a.tag.toP } := by
  have this l : atomsToP l = l.map (·.toP) := by induction l <;> simp_all [atomsToP]
  cases a; rw [Atom.V.toP, this, termsToP_eq]
@[simp] theorem toP_axes : a.toP.axes = a.axes := by rw [atom_toP]
@[simp] theorem toP_reads : a.toP.reads = a.reads := by rw [atom_toP]
@[simp] theorem toP_kind : a.toP.kind = a.kind.toP := by rw [atom_toP]
theorem toP_coe : (a : Tensor.V).toP = a.toP := by simp [Tensor.V.toP, term_toP]
theorem toP_tensorReads : Readable.Tensor.reads.V x.toP = Tensor.reads.V x := by
  simp [Readable.Tensor.reads.V, Tensor.reads.V, Tensor.V.toP, term_toP, flatMap_map]

/-! ## Meanings -/
theorem den_leafP {u : Leaf} {v} (h : den ω u v) : Direct.den ω u v.toP := by
  convert h.1; rw [h.2]; simp [LeafV.toP, LeafV.of, LeafV.held, Function.comp_def]
theorem den_coinP {u : Coin} {v} (h : den ω u v) : Direct.den ω u v.toP :=
  ⟨h.1, .inl ((h.2.resolve_right (·.1)).imp_right (.imp_right fun e => funext fun _ => by simp [CoinV.toP, e]; try rfl))⟩
theorem den_tagP {u : Tag} {v} (h : den ω u v) : Direct.den ω u v.toP := ⟨h.1, fun n m => ⟨_, h.2 n m, rfl⟩⟩
theorem den_gridP {u : Grid} : den ω u g ↔ Direct.den ω u g.toP := .rfl
theorem den_kindP {u : Kind} {v} (h : den ω u v) : Direct.den ω u v.toP := by
  cases h <;> constructor <;> first | assumption | exact den_leafP ‹_› | exact den_entryP ‹_›
theorem den_atomP {u : Atom} (h : den ω u a) : Direct.den ω u a.toP := by
  refine ⟨fun u c => ∃ b, den ω u b ∧ b.toP = c, ⟨a, h, rfl⟩, ?_⟩
  rintro u _ ⟨b, h, rfl⟩; replace h := den_atom.1 h; rw [atom_toP]
  exact { h with
    kind := den_kindP h.kind, tag := den_tagP h.tag, beside := forall₂_map_right_iff.2 (h.beside.imp fun _ _ d => ⟨_, d, rfl⟩)
    parts := forall₂_map_right_iff.2 (h.parts.imp fun _ _ d => term_toP ▸ ⟨d.1, forall₂_map_right_iff.2 (d.2.imp fun _ _ e => ⟨⟨_, e.1, rfl⟩, e.2⟩)⟩)
    point := forall₂_map_right_iff.2 (h.point.imp fun _ _ => den_coinP) }
theorem den_termP {u : Term} (h : den ω u t) : Direct.den ω u t.toP :=
  term_toP ▸ ⟨h.1, forall₂_map_right_iff.2 (h.2.imp fun _ _ e => ⟨den_atomP e.1, e.2⟩)⟩
theorem den_tensorP {u : Tensor} (h : den ω u x) : Direct.den ω u x.toP := ⟨h.1, forall₂_map_right_iff.2 (h.2.1.imp fun _ _ => den_termP), trivial⟩
theorem den_ruledP {u : Ruled} {y} (h : den ω u y) : Direct.den ω u y.toP :=
  ⟨h.1, forall₂_map_right_iff.2 (h.2.1.imp fun _ _ => den_tensorP), forall₂_map_right_iff.2 (h.2.2.1.imp fun _ _ => den_tensorP),
    forall₂_map_right_iff.2 (h.2.2.2.1.imp fun _ _ e => ⟨den_atomP e.1, e.2⟩), trivial⟩
instance exactlyP {α β} [Sem α β] : Direct.Sem (Exactly α) β := ⟨fun ω a => den ω a.get, Sem.mono⟩
instance exactDefaultsP {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : Direct.Defaults (Exactly α) := ⟨Defaults.den (α := α)⟩
@[den] theorem den_getAtomP {u : Exactly Atom} : Direct.den ω u a → Direct.den ω u.get a.toP := den_atomP
@[den] theorem den_getTensorP {u : Exactly Tensor} : Direct.den ω u x → Direct.den ω u.get x.toP := den_tensorP

/-! ## Values -/
def tabsP (θ : Tabs Dya) : Tabs Direct.F := fun i l => φ (θ i l)
theorem tabsP_lift (θ : Tabs Direct.F) : tabsP (fun i l => .lift (θ i l)) = θ := funext₂ fun _ _ => Dya.into_lift _
variable (θ : Tabs Dya)
theorem bit_toP (is k) : g.toP.bit (tabsP θ) is k = φ (g.bit θ is k) := rfl
theorem at_toP (η k) : g.toP.at (tabsP θ) η k = φ (g.at θ η k) := rfl
abbrev AllGood (l : List FactorV) : Prop := ∀ f ∈ l, f.1.Good
mutual
theorem val_toP : ∀ {a : Atom.V}, a.Good → ∀ is, a.toP.val (tabsP θ) is = φ (a.val θ is)
  | { axes, kind, parts, .. }, ⟨h, _, g⟩, is => by
    rw [Atom.V.toP, Readable.Atom.V.val, Atom.V.val, sumVal_toP' axes parts g, ind_pos (unmasked_masked h.masks).opened, one_mul]
    cases kind <;> simp only [Kind.V.toP, Readable.Kind.V.val, Kind.V.val, map_add, map_sum, map_mul, Halved.map_cast] <;>
      first | rfl | (rw [Copy.V.through, h.kind.2]; rfl)
theorem sumVal_toP' (free) : ∀ l, (∀ t ∈ l, AllGood t.factors) → ∀ η, Readable.sumVal (tabsP θ) free (termsToP l) η = φ (sumVal θ free l η)
  | [], _, _ => by simp [termsToP, Readable.sumVal, sumVal]
  | t :: l, h, η => by rw [termsToP, Readable.sumVal, sumVal, map_add, termVal_toP free t (h _ (.head _)), sumVal_toP' free l fun _ m => h _ (.tail _ m)]
theorem termVal_toP (free) : ∀ (t : TermV), AllGood t.factors → ∀ η, t.toP.val (tabsP θ) free η = φ (t.val θ free η)
  | ⟨c, fs⟩, h, η => by
    have : Readable.variablesOf.V (factorsToP fs) = variablesOf.V fs := by
      unfold Readable.variablesOf.V variablesOf.V; congr 1; clear h; induction fs <;> simp_all [factorsToP, factorToP_eq]
    rw [TermOf.toP, Readable.TermOf.val, TermOf.val, map_sumOn, this]; simp only [map_mul, Halved.map_cast, prodVal_toP fs h]
theorem prodVal_toP : ∀ l, AllGood l → ∀ η, Readable.prodVal (tabsP θ) (factorsToP l) η = φ (prodVal θ l η)
  | [], _, _ => by simp [factorsToP, Readable.prodVal, prodVal]
  | f :: l, h, η => by rw [factorsToP, Readable.prodVal, prodVal, map_mul, factorVal_toP f (h _ (.head _)), prodVal_toP l fun _ m => h _ (.tail _ m)]
theorem factorVal_toP : ∀ f : FactorV, f.1.Good → ∀ η, Readable.factorVal (tabsP θ) (factorToP f) η = φ (factorVal θ f η)
  | (a, vs), h, η => by rw [factorToP, Readable.factorVal, factorVal, val_toP (a := a) h]
end
theorem sumVal_toP (free) {l : List TermV} (h : ∀ t ∈ l, t.Good) (η) : Readable.sumVal (tabsP θ) free (l.map (·.toP)) η = φ (sumVal θ free l η) :=
  termsToP_eq l ▸ sumVal_toP' θ free l (fun t m => (h t m).2) η
theorem tensorVal_toP (h : x.Good) (η) : x.toP.val (tabsP θ) η = φ (x.val θ η) := sumVal_toP _ _ h.terms _
variable {θ}
theorem core_toP (h : a.Good) : a.toP.core = Dya.push _ a.core := funext₂ fun c l => by
  rw [Dya.push_eq (by decide), Readable.Atom.V.core, Atom.V.core, toP_kind, ← tabsP_lift fun _ _ => c _]
  cases a.kind <;> first | exact val_toP _ h l | rfl
theorem Atom.V.Good.fineP (G : a.Good) : a.toP.Fine := by
  have hot {n s e} (o : OneHot n s e) : Readable.OneHot n s (φ ∘ e) := fun is js u v w => by
    have := o is js u v w; split <;> aesop
  obtain ⟨h, g⟩ := Atom.V.good_iff.1 G; have u := unmasked_masked (A := a.axes) h.masks
  have core := core_toP G; have val := (val_toP · G); rw [atom_toP] at core val ⊢
  refine { h with
    masks := u.fitted, reach := h.reach.le, onLimb := rfl, parts e θ η r := ?_, reads θ θ' e := funext fun _ => ?_
    tagged e := by rw [core, ← h.tagged e]; rfl, kind := ?_, untagged e := ?_ }
  · rw [← tabsP_lift θ, val, sumVal_toP _ _ g, h.parts (by simpa using e) _ η r, ind_pos (by exact u.alive.many), one_mul]
  · rw [← tabsP_lift θ, ← tabsP_lift θ', val, val, h.reads _ _ fun i m => by rw [e i m]]
  · have := h.kind; revert this; dsimp only
    cases a.kind <;> first | exact hot | exact fun _ => trivial | exact fun k => ⟨k.1, k.2.1, k.2.2.1.ne, (k.2.2.2 · |>.ne)⟩ | intro k
    exacts [⟨k.1, k.2, by simp [h.beside]⟩, fun p => absurd (by rw [k.1]; rfl) p, by unfold Kind.V.toP Copy.V.through; dsimp only; rw [k.2]; exact hot k.1]
  · have := h.untagged e; revert this; dsimp only
    rcases a.kind with _ | _ | _ | ⟨_ | _⟩ | _ | _ | ⟨_ | _, _⟩ | _ <;> first | exact (·) | exact False.elim | skip
    rintro ⟨n, rfl⟩; exact ⟨n, funext fun is => (apply_ite φ ..).trans (by rw [map_one, map_zero])⟩
theorem TermOf.Fits.toP (h : t.Fits) : t.toP.Fits := term_toP ▸ ⟨h.coef.ne, forall_mem_map.2 fun f m => by simpa using h.vars f m⟩
theorem Atom.V.Good.toP (h : a.Good) : a.toP.Good := by
  induction h with | intro f g k ih => ?_
  refine ⟨Good.fineP ⟨f, g, k⟩, ?_, ?_, ?_⟩ <;> rw [atom_toP] <;> refine forall_mem_map.2 fun t m => ?_
  exacts [(g t m).toP, term_toP ▸ forall_mem_map.2 (ih t m), by simp [f.beside] at m]
theorem TermOf.Good.toP (h : t.Good) : t.toP.Good := ⟨h.1.toP, term_toP ▸ forall_mem_map.2 fun f m => (h.2 f m).toP⟩
theorem vars_toP : Readable.TermOf.vars.V t.toP = TermOf.vars.V t := by
  simp [term_toP, Readable.TermOf.vars.V, TermOf.vars.V, Readable.variablesOf.V, variablesOf.V, flatMap_map]
theorem Tensor.V.Good.toP (h : x.Good) : x.toP.Good :=
  ⟨⟨h.1, forall_mem_map.2 fun t m => (h.2 t m).toP, forall_mem_map.2 fun t m => term_toP ▸ forall_mem_map.2 (h.3 t m)⟩, fun v m ⟨_, _, k, c⟩ => by
    obtain ⟨s, i, rfl⟩ := mem_map.1 k; rw [marks_iff, term_toP] at c; obtain ⟨_, j, -, l, p, q⟩ := c; obtain ⟨f, u, rfl⟩ := mem_map.1 j
    have := (of_mem_zip (mem_of_lookup p)).2; rw [Prod.map, atom_toP] at this
    cases (Atom.V.good_iff.1 ((h.2 s i).2 f u)).1.masks l this; cases q⟩
theorem Grid.V.Good.ofP (h : g.toP.Good) : g.Good := { h with plain := by have := h.plain; tauto }
end Readable.Direct.Dy
