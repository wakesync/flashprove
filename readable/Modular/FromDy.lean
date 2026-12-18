-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Dyadic tensors modulo q. -/
import Dyadic.ToP
import Modular.TensorAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List
variable [Mod.Setting] {ω : World}
local notation "φ" => Dya.into Mod.F
def LeafV.toM (x : LeafV) : Mod.LeafV := { x with entry := φ ∘ x.entry }
def ArrV.toM (a : ArrV) : Mod.ArrV := ⟨a.shape, φ ∘ a⟩
def CoinV.toM (x : CoinV) : Mod.CoinV := { x with val := φ ∘ x.val }
def TagV.toM (x : TagV) : Mod.TagV := ⟨x.number, Dya.push _ x.meant⟩
def Grid.V.toM (t : Grid.V) : Mod.Grid.V := { t with }
def Grid.V.ofM (t : Mod.Grid.V) : Grid.V := { t with }
def Kind.V.toM : Kind.V → Mod.Kind.V
  | form t f => .form t.toM f | varying t i c => .varying t.toM i c.toM | weight a b c d => .weight a b c d | named b => .named b
  | known e => .known (φ ∘ e) | pending => .pending | map n e => .map n (φ ∘ e) | link n c t u e => .link n c t.toM u.toM (φ ∘ e)
mutual
def Atom.V.toM : Atom.V → Mod.Atom.V
  | ⟨a, b, c, kind, d, parts, e, f, g, h, beside, point, i, tag, j, k, l, m, n⟩ => ⟨a, b, c, kind.toM, d, termsToM parts, e, f, g, h,
    atomsToM beside, point.map (·.toM), i, tag.toM, j, k, l, m, n⟩
def atomsToM : List Atom.V → List Mod.Atom.V | [] => [] | a :: l => a.toM :: atomsToM l
def termsToM : List TermV → List Mod.TermV | [] => [] | t :: l => t.toM :: termsToM l
def TermOf.toM : TermV → Mod.TermV | ⟨c, fs⟩ => ⟨c, factorsToM fs⟩
def factorsToM : List FactorV → List Mod.FactorV | [] => [] | f :: l => factorToM f :: factorsToM l
def factorToM : FactorV → Mod.FactorV | (a, vs) => (a.toM, vs)
end
def Tensor.V.toM (a : Tensor.V) : Mod.Tensor.V := ⟨a.axes, a.terms.map (·.toM)⟩
variable {a : Atom.V} {t : TermV} {x : Tensor.V} {g : Grid.V}
theorem termsToM_eq (l) : termsToM l = l.map (·.toM) := by induction l <;> simp_all [termsToM]
theorem factorToM_eq (f) : factorToM f = (f.1.toM, f.2) := by cases f; rw [factorToM]
theorem term_toM : t.toM = ⟨t.coef, t.factors.map (.map (·.toM) id)⟩ := by
  obtain ⟨c, l⟩ := t; rw [TermOf.toM]; congr; induction l <;> simp_all [factorsToM, factorToM_eq, Prod.map]
theorem atom_toM : a.toM = { a with
    kind := a.kind.toM, parts := a.parts.map (·.toM), beside := a.beside.map (·.toM)
    point := a.point.map (·.toM), tag := a.tag.toM } := by
  have this l : atomsToM l = l.map (·.toM) := by induction l <;> simp_all [atomsToM]
  cases a; rw [Atom.V.toM, this, termsToM_eq]
@[simp] theorem toM_axes : a.toM.axes = a.axes := by rw [atom_toM]
@[simp] theorem toM_reads : a.toM.reads = a.reads := by rw [atom_toM]
@[simp] theorem toM_kind : a.toM.kind = a.kind.toM := by rw [atom_toM]
theorem toM_coe : (a : Tensor.V).toM = a.toM := by simp [Tensor.V.toM, term_toM]
theorem toM_tensorReads : Mod.Tensor.reads.V x.toM = Tensor.reads.V x := by
  simp [Mod.Tensor.reads.V, Tensor.reads.V, Tensor.V.toM, term_toM, flatMap_map]

/-! ## Meanings -/
theorem den_entryM {e : List Ix → Ex} {f} (h : den ω e f) : Mod.den ω e (φ ∘ f) := fun _ l _ _ g => (h _ l _ _ g).into _ nofun
theorem den_arrM {u : Arr} {v} (h : den ω u v) : Mod.den ω u v.toM := ⟨h.1, den_entryM h.2⟩
theorem den_leafM {u : Leaf} {v} (h : den ω u v) : Mod.den ω u v.toM :=
  ⟨h.1, by rw [h.2]; simp [LeafV.toM, LeafV.of, LeafV.held, Mod.LeafV.of, Mod.LeafV.held, Function.comp_def]⟩
theorem den_coinM {u : Coin} {v} (h : den ω u v) : Mod.den ω u v.toM :=
  ⟨h.1, .inl ((h.2.resolve_right (·.1)).imp_right (.imp_right fun e => funext fun _ => by simp [CoinV.toM, e]; try rfl))⟩
theorem den_tagM {u : Tag} {v} (h : den ω u v) : Mod.den ω u v.toM := ⟨h.1, fun n m => ⟨_, h.2 n m, rfl⟩⟩
theorem den_gridM {u : Grid} : den ω u g ↔ Mod.den ω u g.toM := .rfl
theorem den_kindM {u : Kind} {v} (h : den ω u v) : Mod.den ω u v.toM := by
  cases h <;> constructor <;> first | assumption | exact den_leafM ‹_› | exact den_entryM ‹_›
theorem den_atomM {u : Atom} (h : den ω u a) : Mod.den ω u a.toM := by
  refine ⟨fun u c => ∃ b, den ω u b ∧ b.toM = c, ⟨a, h, rfl⟩, ?_⟩
  rintro u _ ⟨b, h, rfl⟩; replace h := den_atom.1 h; rw [atom_toM]
  exact { h with
    kind := den_kindM h.kind, tag := den_tagM h.tag, beside := forall₂_map_right_iff.2 (h.beside.imp fun _ _ d => ⟨_, d, rfl⟩)
    parts := forall₂_map_right_iff.2 (h.parts.imp fun _ _ d => term_toM ▸ ⟨d.1, forall₂_map_right_iff.2 (d.2.imp fun _ _ e => ⟨⟨_, e.1, rfl⟩, e.2⟩)⟩)
    point := forall₂_map_right_iff.2 (h.point.imp fun _ _ => den_coinM) }
theorem den_termM {u : Term} (h : den ω u t) : Mod.den ω u t.toM :=
  term_toM ▸ ⟨h.1, forall₂_map_right_iff.2 (h.2.imp fun _ _ e => ⟨den_atomM e.1, e.2⟩)⟩
theorem den_tensorM {u : Tensor} (h : den ω u x) : Mod.den ω u x.toM := ⟨h.1, forall₂_map_right_iff.2 (h.2.1.imp fun _ _ => den_termM), trivial⟩
instance exactlyM {α β} [Sem α β] : Mod.Sem (Exactly α) β := ⟨fun ω a => den ω a.get, Sem.mono⟩
instance exactDefaultsM {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : Mod.Defaults (Exactly α) := ⟨Defaults.den (α := α)⟩
@[denM] theorem den_getAtomM {u : Exactly Atom} : Mod.den ω u a → Mod.den ω u.get a.toM := den_atomM
@[denM] theorem den_getTensorM {u : Exactly Tensor} : Mod.den ω u x → Mod.den ω u.get x.toM := den_tensorM

/-! ## Values -/
def tabsM (θ : Tabs Dya) : Tabs Mod.F := fun i l => φ (θ i l)
theorem tabsM_lift (θ : Tabs Mod.F) : tabsM (fun i l => .lift (θ i l)) = θ := funext₂ fun _ _ => Dya.into_lift _
variable (θ : Tabs Dya)
theorem bit_toM (is k) : g.toM.bit (tabsM θ) is k = φ (g.bit θ is k) := rfl
theorem at_toM (η k) : g.toM.at (tabsM θ) η k = φ (g.at θ η k) := rfl
mutual
theorem val_toM : ∀ (a : Atom.V) is, a.toM.val (tabsM θ) is = φ (a.val θ is)
  | { axes, kind, parts, .. }, is => by
    rw [Atom.V.toM, Mod.Atom.V.val, Atom.V.val, sumVal_toM' axes parts]
    cases kind <;> simp only [Kind.V.toM, Mod.Kind.V.val, Kind.V.val, map_add, map_sum, map_mul, Halved.map_cast] <;> rfl
theorem sumVal_toM' (free) : ∀ l η, Mod.sumVal (tabsM θ) free (termsToM l) η = φ (sumVal θ free l η)
  | [], _ => by simp [termsToM, Mod.sumVal, sumVal]
  | t :: l, η => by rw [termsToM, Mod.sumVal, sumVal, map_add, termVal_toM free t, sumVal_toM' free l]
theorem termVal_toM (free) : ∀ (t : TermV) η, t.toM.val (tabsM θ) free η = φ (t.val θ free η)
  | ⟨c, fs⟩, η => by
    have : Mod.variablesOf.V (factorsToM fs) = variablesOf.V fs := by
      unfold Mod.variablesOf.V variablesOf.V; congr 1; induction fs <;> simp_all [factorsToM, factorToM_eq]
    rw [TermOf.toM, Mod.TermOf.val, TermOf.val, map_sumOn, this]; simp only [map_mul, Halved.map_cast, prodVal_toM fs]
theorem prodVal_toM : ∀ l η, Mod.prodVal (tabsM θ) (factorsToM l) η = φ (prodVal θ l η)
  | [], _ => by simp [factorsToM, Mod.prodVal, prodVal]
  | f :: l, η => by rw [factorsToM, Mod.prodVal, prodVal, map_mul, factorVal_toM f, prodVal_toM l]
theorem factorVal_toM : ∀ f η, Mod.factorVal (tabsM θ) (factorToM f) η = φ (factorVal θ f η)
  | (a, vs), η => by rw [factorToM, Mod.factorVal, factorVal, val_toM a]
end
theorem sumVal_toM (free) (l : List TermV) (η) : Mod.sumVal (tabsM θ) free (l.map (·.toM)) η = φ (sumVal θ free l η) :=
  termsToM_eq l ▸ sumVal_toM' θ free l η
theorem tensorVal_toM (η) : x.toM.val (tabsM θ) η = φ (x.val θ η) := sumVal_toM ..
variable {θ}
theorem core_toM : a.toM.core = Dya.push _ a.core := funext₂ fun c l => by
  rw [Dya.push_eq Mod.q_odd.1, Mod.Atom.V.core, Atom.V.core, toM_kind, ← tabsM_lift fun _ _ => c _]
  cases a.kind <;> first | exact val_toM _ a l | rfl
theorem Atom.V.Fine.toM (h : a.Fine) : a.toM.Fine := by
  have hot {n s e} (o : OneHot n s e) : Mod.OneHot n s (φ ∘ e) := fun is js u v w => by
    have := o is js u v w; aesop
  have core := core_toM (a := a); have val := (val_toM · a); rw [atom_toM] at core val ⊢
  refine { h with
    beside := by simp [h.beside], onLimb := rfl, parts e θ η r := ?_, reads θ θ' e := funext fun _ => ?_
    tagged e := by rw [core, ← h.tagged e]; rfl, kind := ?_, untagged e := ?_ }
  · rw [← tabsM_lift θ, val, sumVal_toM, h.parts (by simpa using e) _ η r]
  · rw [← tabsM_lift θ, ← tabsM_lift θ', val, val, h.reads _ _ fun i m => by rw [e i m]]
  · have := h.kind; revert this; dsimp only
    cases a.kind <;> first | exact hot | exact fun _ => trivial | exact fun _ _ _ => trivial | exact (hot ·.1) | exact (·.1) | exact fun k => ⟨k.1, (k.2.1 ▸ h.masks :), k.2.2⟩
  · have := h.untagged e; revert this; dsimp only
    rcases a.kind with _ | _ | _ | ⟨_ | _⟩ | _ | _ | ⟨_ | _, _⟩ | _ <;> first | exact (·) | skip
    rintro ⟨-, rfl⟩; funext is; exact (apply_ite φ ..).trans (by rw [map_one, map_zero])
theorem TermOf.Fits.toM (h : t.Fits) : t.toM.Fits := term_toM ▸ ⟨h.coef, forall_mem_map.2 fun f m => by simpa using h.vars f m⟩
theorem Atom.V.Good.toM (h : a.Good) : a.toM.Good := by
  induction h with | intro f g _ ih => ?_
  refine ⟨f.toM, ?_, ?_⟩ <;> rw [atom_toM] <;> refine forall_mem_map.2 fun t m => ?_
  exacts [(g t m).toM, term_toM ▸ forall_mem_map.2 (ih t m)]
theorem TermOf.Good.toM (h : t.Good) : t.toM.Good := ⟨h.1.toM, term_toM ▸ forall_mem_map.2 fun f m => (h.2 f m).toM⟩
theorem vars_toM : Mod.TermOf.vars.V t.toM = TermOf.vars.V t := by
  simp [term_toM, Mod.TermOf.vars.V, TermOf.vars.V, Mod.variablesOf.V, variablesOf.V, flatMap_map]
theorem Tensor.V.Good.toM (h : x.Good) : x.toM.Good :=
  ⟨h.1, forall_mem_map.2 fun t m => (h.2 t m).toM, forall_mem_map.2 fun t m => term_toM ▸ forall_mem_map.2 (h.3 t m)⟩
theorem good_gridM : g.toM.Good ↔ g.Good := ⟨fun h => { h with }, fun h => { h with }⟩
end Readable.Direct.Dy
