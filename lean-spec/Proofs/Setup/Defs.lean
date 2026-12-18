-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RoomsProof
import Proofs.Base.Faithful
import Proofs.Checks.PlacementEq
import Proofs.Checks.ReadingEq

/-! The page's secrets and placements are the implementation's, for any scope. -/

noncomputable section
open scoped Classical
open Statements HashCore.F128
open KL.Klv (Papers)

namespace Proofs.Setup
variable {m n : ℕ}

/-- The inverse of `arrayOf`. -/
def matrixOf (m n : ℕ) (v : List ℕ → Scalar) : Matrix (Fin m) (Fin n) Scalar := fun r c => v [c, r]

theorem arrayOf_apply (M : Matrix (Fin m) (Fin n) Scalar) (r : Fin m) (c : Fin n) : arrayOf M [c, r] = M r c :=
  (if_pos (.cons (by omega) (.cons (by omega) .nil))).trans (dif_pos ⟨r.2, c.2⟩)

theorem matrixOf_arrayOf (M : Matrix (Fin m) (Fin n) Scalar) : matrixOf m n (arrayOf M) = M :=
  funext₂ (arrayOf_apply M)

theorem arrayOf_injective : Function.Injective (arrayOf (m := m) (n := n)) :=
  Function.LeftInverse.injective matrixOf_arrayOf

theorem clip_arrayOf (M : Matrix (Fin m) (Fin n) Scalar) : KL.clip [n - 1, m - 1] (arrayOf M) = arrayOf M :=
  KL.clip_clip _ _

theorem arrayOf_matrixOf (hm : 0 < m) (hn : 0 < n) (v) : arrayOf (matrixOf m n v) = KL.clip [n - 1, m - 1] v := by
  funext l
  refine if_ctx_congr .rfl (fun h => ?_) fun _ => rfl
  obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := h
  exact dif_pos ⟨by simp; omega, by simp; omega⟩

/-- Matrices with a condition are the implementation's clipped vectors with it. -/
def secretEquiv (hm : 0 < m) (hn : 0 < n) (c : (List ℕ → ZMod p128) → Prop) :
    {M : Matrix (Fin m) (Fin n) Scalar // c (arrayOf M)} ≃
      {v : List ℕ → ZMod p128 // KL.clip [n - 1, m - 1] v = v ∧ c v} where
  toFun M := ⟨arrayOf M.1, clip_arrayOf _, M.2⟩
  invFun v := ⟨matrixOf m n v.1, (congrArg c ((arrayOf_matrixOf hm hn v.1).trans v.2.1)).mpr v.2.2⟩
  left_inv M := Subtype.ext (matrixOf_arrayOf M.1)
  right_inv v := Subtype.ext ((arrayOf_matrixOf hm hn v.1).trans v.2.1)

/-- Neither matrix is empty. -/
structure Sizes (T : Papers) : Prop where
  rows : 0 < T.model.rows
  tail : T.model.tail < T.model.code.len
  spare : T.index.spare < T.guard.rows
  guardTail : T.guard.tail < T.guard.code.len

theorem accepts_sizes {S : KL.Programs} (h : S.accepts) : S.tail < S.code.len ∧ 0 < S.rows :=
  have k := of_decide_eq_true h
  ⟨k.2.1, k.2.2.1⟩

theorem sizes_of_passes {T : Papers} (h : T.pair.passes) : Sizes T := by
  obtain ⟨sides, -, -, ⟨-, indexed⟩, -⟩ := of_decide_eq_true h
  exact ⟨(accepts_sizes (sides false)).2, (accepts_sizes (sides false)).1,
    (of_decide_eq_true indexed).2.2.2.2.2.2.1, (accepts_sizes (sides true)).1⟩

/-- For any files and condition. The right side is `Weights` of the implementation's systems. -/
def weightsEquivOf (T : Papers) (rows : 0 < T.model.rows) (tail : T.model.tail < T.model.code.len)
    (c : (List ℕ → ZMod p128) → Prop) :
    (formatOf T false c).Secret ≃ {v : List ℕ → ZMod p128 // KL.clip T.pair.shape v = v ∧ c v} :=
  secretEquiv (m := T.model.rows) (n := T.model.code.len - T.model.tail) rows (by omega) c

/-- For any files and condition. The right side is `Bare` of the implementation's systems. -/
def safeguardEquivOf (T : Papers) (z : Sizes T) (c : (List ℕ → ZMod p128) → Prop) :
    (formatOf T true c).Secret ≃ {v : List ℕ → ZMod p128 // KL.clip T.pair.bare v = v ∧ c v} :=
  secretEquiv (m := T.guard.rows - T.index.spare) (n := T.guard.code.len - T.guard.tail)
    (Nat.sub_pos_of_lt z.spare) (Nat.sub_pos_of_lt z.guardTail) c

variable (S : KL.Final.Setup)

theorem vouched : S.kernel.Vouched (1 / 2 ^ 128) KL.perCheck := (KL.Final.Proof.checked S.accepted).1
theorem passes : S.schedules.pair.passes := (vouched S).passes
theorem sizes : Sizes S.schedules := sizes_of_passes (passes S)

theorem same_unique {p q places} (a : PlacementEq.Same S p places) (b : PlacementEq.Same S q places) : p = q := by
  refine PlacementEq.bytes_injective S ?_
  obtain ⟨⟨files, F, _ | _⟩, yes, l⟩ := S
  · exact (PlacementEq.bytes_one p rfl).2.trans (PlacementEq.bytes_one q rfl).2.symm
  · exact congrArg (·.data.toList)
      ((PlacementEq.picked (T := files.schedules) a).symm.trans (PlacementEq.picked (T := files.schedules) b))

/-- A placement stands for the places that the implementation reads off its bytes. -/
def placeEquivOf : BatchLayout (batchShapeOf S.schedules S.shared) ≃ S.Places :=
  .ofBijective (fun p => (PlacementEq.same_exists S p).choose)
    ⟨fun p q e => same_unique S (PlacementEq.same_exists S p).choose_spec
        ((PlacementEq.same_exists S q).choose_spec.trans (congrArg some e.symm)),
      fun places => (PlacementEq.same_onto S places).imp fun p h =>
        Option.some.inj ((PlacementEq.same_exists S p).choose_spec.symm.trans h)⟩

theorem same (p) : PlacementEq.Same S p (placeEquivOf S p) := (PlacementEq.same_exists S p).choose_spec

end Proofs.Setup

namespace Statements.ParsedVerifierDescription
open Proofs.Setup
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

/-- The page's weights as arrays. -/
def arraysEquiv : files.iop.Weights ≃
    {v : List ℕ → ZMod p128 // KL.clip (files.contents 0).schedules.pair.shape v = v ∧ files.IsWeights v} :=
  weightsEquivOf (files.contents 0).schedules (sizes (files.rooms.setup 0)).rows (sizes (files.rooms.setup 0)).tail files.IsWeights

def weightsEquiv [k : files.Faithful] : files.iop.Weights ≃ files.rooms.Weights :=
  files.arraysEquiv.trans (.subtypeEquivRight fun v => and_congr_right' ⟨k.back v, k.weights v⟩)

def safeguardEquiv [k : files.Wide] : files.iop.Safeguard ≃ files.rooms.Safeguard :=
  (safeguardEquivOf (files.contents 0).schedules (sizes (files.rooms.setup 0)) files.IsSafeguard).trans
    (.subtypeEquivRight fun v => and_congr_right' (k.safeguard v))

/-- The implementation's weights as the page's. -/
def weightsOf [k : files.Wide] (v : files.rooms.Weights) : files.iop.Weights := files.arraysEquiv.symm ⟨v.1, v.2.1, k.weights _ v.2.2⟩

@[simp] theorem arrayOf_weightsOf [files.Wide] (v) : arrayOf (files.weightsOf v).1 = v.1 :=
  congrArg Subtype.val (files.arraysEquiv.apply_symm_apply _)

/-- The placements of one set of files. -/
def placeEquiv (i : Fin (files.last + 1)) : (files.parameters i).BatchLayout ≃ (files.rooms.setup i).Places :=
  placeEquivOf (files.rooms.setup i)

/-- The placements of all sets. -/
def placementEquiv : files.iop.BatchLayout ≃ files.rooms.Places where
  toFun p := ⟨p.1, files.placeEquiv p.1 p.2⟩
  invFun p := ⟨p.1, (files.placeEquiv p.1).symm p.2⟩
  left_inv p := congrArg (Sigma.mk p.1) ((files.placeEquiv p.1).symm_apply_apply p.2)
  right_inv p := congrArg (Sigma.mk p.1) ((files.placeEquiv p.1).apply_symm_apply p.2)

@[simp] theorem weightsEquiv_val [files.Faithful] (w) : (files.weightsEquiv w).1 = arrayOf w.1 := rfl
@[simp] theorem safeguardEquiv_val [files.Wide] (g) : (files.safeguardEquiv g).1 = arrayOf g.1 := rfl
@[simp] theorem weightsEquiv_at_val [files.Faithful] (w i) : ((files.weightsEquiv w).at i).1 = arrayOf w.1 := rfl
@[simp] theorem safeguardEquiv_at_val [files.Wide] (g i) : ((files.safeguardEquiv g).at i).1 = arrayOf g.1 := rfl
@[simp] theorem arrayOf_weightsEquiv_symm [files.Faithful] (w) : arrayOf (files.weightsEquiv.symm w).1 = w.1 :=
  congrArg Subtype.val (files.weightsEquiv.apply_symm_apply w)
@[simp] theorem arrayOf_safeguardEquiv_symm [files.Wide] (g) : arrayOf (files.safeguardEquiv.symm g).1 = g.1 :=
  congrArg Subtype.val (files.safeguardEquiv.apply_symm_apply g)
theorem placementEquiv_apply (p) : files.placementEquiv p = ⟨p.1, files.placeEquiv p.1 p.2⟩ := rfl
@[simp] theorem placementEquiv_fst (p) : (files.placementEquiv p).1 = p.1 := rfl
@[simp] theorem placementEquiv_symm_fst (p) : (files.placementEquiv.symm p).1 = p.1 := rfl

/-- The hypothesis of the lemmas in Checks/PlacementEq. -/
theorem placeEquiv_same (i) (p : (files.parameters i).BatchLayout) :
    PlacementEq.Same (files.rooms.setup i) p (files.placeEquiv i p) := same (files.rooms.setup i) p

end Statements.ParsedVerifierDescription
