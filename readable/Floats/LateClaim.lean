-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The late claim in the logic over the prime. -/
import Modular.Ground
import Direct.SheetFrame
import Floats.LateBridge
noncomputable section
namespace Readable
namespace Direct
namespace Mod
variable [Setting] {ω : World}
def LateClaim.V.of (x : Readable.LateClaim.V) : LateClaim.V :=
  { x with q := .of x.q, phi := .of x.phi, tables := x.tables.map (.map .of (.map (.map id .of))), weights := x.weights.map (.map id (.map .of .of))
           numbers := x.numbers.map (.map .of id), cells := x.cells.map (.map .of (.map .of id)), carried := x.carried.map .of
           left := x.left.map .of }
theorem den_ofClaim {a : LateClaim} {b} (h : Direct.den ω a b) : den ω a (.of b) := by
  obtain ⟨⟨q, phi, sheet, t, w, n, r, c, h⟩, named, y, next, l⟩ := h
  refine ⟨⟨den_of q, den_of phi, sheet, ?_, ?_, ?_, r, ?_, h⟩, named, ?_, next, ?_⟩ <;>
        refine List.forall₂_map_right_iff.2 (.imp (fun _ _ e => ?_) ‹_›)
  exacts [⟨den_of e.1, List.forall₂_map_right_iff.2 (e.2.imp fun _ _ e => ⟨e.1, den_of e.2⟩)⟩, ⟨e.1, den_of e.2.1, den_of e.2.2⟩,
        ⟨den_of e.1, e.2⟩,
    ⟨den_of e.1, den_of e.2.1, e.2.2⟩, ⟨e.1, ⟨den_of e.2.1.1, e.2.1.2⟩, ⟨den_of e.2.2.1.1, e.2.2.1.2⟩, e.2.2.2⟩, den_of e]
end Mod
/-- The first step of a lead, modulo any prime. -/
structure First where
  (run : ∀ [Mod.Setting], Mod.FV Unit) (leads : ∀ [Mod.Setting], Mod.Leading run)
instance : Coe Unit First := ⟨fun _ => ⟨pure (), Mod.leads_pure⟩⟩
structure _root_.Readable.Lead.V [Setting] where
  (run : ∀ {q n}, letI := lateAt q n; Mod.FV Mod.Taking) (size : ℕ) (returns : List Number) (held : List ℕ)
@[reducible, coe] def First.lead [Setting] (x : First) : Lead.V := ⟨@fun q n => letI := lateAt q n; Mod.Lead.plain.V x.run, 0, [], []⟩
instance [Setting] : Coe First Lead.V := ⟨First.lead⟩
variable [Setting] {ω : World}
instance : Sem Lead Lead.V := ⟨fun ω a b => (∀ q n, letI := lateAt q n; Mod.den ω a b.run) ∧
  (a.size, a.returns, a.held) = (b.size, b.returns, b.held), fun l => .imp_left fun h q n => letI := lateAt q n; Mod.Sem.mono l (h q n)⟩
section
variable {a : Lead} {b} (h : den ω a b)
include h
@[den] theorem den_leadSize : den ω a.size b.size := congrArg (·.1) h.2
@[den] theorem den_returns : den ω a.returns b.returns := den_of_eq (congrArg (·.2.1) h.2) (den_refl ..)
@[den] theorem den_leadHeld : den ω a.held b.held := den_of_eq (congrArg (·.2.2) h.2) (den_refl ..)
end
theorem den_first {x} {b : First} (h : ∀ q n, letI := lateAt q n; Mod.den ω x b.run) : den ω (Lead.plain x) b.lead :=
  ⟨fun q n => letI := lateAt q n; Mod.Lead.plain.den _ le_rfl _ _ (h q n), rfl⟩
theorem den_plainLead : den ω (Lead.plain : Lead) (() : First).lead := den_first fun q n =>
      letI := lateAt q n; Mod.den_pure rfl
def V.lateSteps (q : LeafV) (masks : Table.V) (rules : List Dy.Tensor.V) (x : LateClaim.V) (lead : Lead.V) (queries :
      Array Queries.V) (terms : ℕ) :
    V (LateClaim.V × ℕ) := V.modulo q fun n => letI := lateAt q n
  Prod.map (·.out) id <$> Mod.lateSteps.V masks rules (.of x) lead.run queries terms
@[den] theorem den_lateSteps {q q' masks masks' rules rules' x x' lead lead' queries queries' terms terms'} :
    den ω q q' → den ω masks masks' → den ω rules rules' → den ω x x' → den ω (lead : Lead) lead' → den ω queries queries' →
    den ω terms terms' → den ω (modulo q (lateSteps masks rules x lead queries terms))
          (V.lateSteps q' masks' rules' x' lead' queries' terms') := by
  rintro a b c d l e rfl
  refine den_modulo a fun n => ?_
  let _ := lateAt q' n
  refine Mod.returns _ ?_ fun _ _ _ g => by exact ⟨Mod.den_out g.1, g.2⟩
  exact Mod.lateSteps.den _ le_rfl _ _ b _ le_rfl _ _ c _ le_rfl _ _ (Mod.den_ofClaim d) _ le_rfl _ _
    (l.1 q' n) _ le_rfl _ _ e _ le_rfl _ _ rfl
twin lateClaim
theorem Dy.Links.onCopies {q a d t source} (h : Dy.Links q a d t source) (l) :
      Dy.Links { q with onCopies := l } a d t source := { h with }
theorem modulus_of {q : LeafV} {x} (e : q.entry = KL.Made.prime.val Setting.ground.gen x) : q.Modulus := by
  have := KL.primeOf_range x; have k : KL.oddPart (q [0]) = _ := e ▸ KL.prime_val _ x
  exact ⟨by rw [k, e]; exact KL.clip_in _ (.cons le_rfl .nil), by omega, by omega⟩
omit [Setting] in
theorem modify_push {o : Oracles.V} {y f} :
      { o with sheets := (o.sheets.push y).modify o.sheets.size f } = { o with sheets := o.sheets.push (f y) } := by
  congr 1; refine Array.ext_getElem? fun i => ?_; rw [Array.getElem?_modify, Array.getElem?_push, Array.getElem?_push]; grind
theorem pending_lt [Decoding] {o : Oracles.V} {μ s} (f : o.Fine μ s) : ∀ k ∈ s.pending, k < 2 * s.count := fun k m =>
      (f.pending k m).2
end Readable.Direct
