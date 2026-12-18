-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Norms, activations and heads' outputs of the families ints and wide. -/
import Direct.ClassTold
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Ints (is pow2 planeAxis sideAxis cellAxis endAxis)
variable [Setting] [Depth] [Fact Sane] [Outline] [Stating] [Menu.Reach] {b : Bool} {i x more N} (F lt plain h) (near : b → Depth.far = false) (weight) (r : Bool)
local notation "𝕔" => block (b := b) (i := i) (x := x) (more := more) (N := N) F lt plain h
theorem half_sited : let m := half r (blockScope weight b i); Sited 𝕔 m.switch (if r then 2 else 1) m.bounds (blockLabels b) := by
  cases r; exacts [(block_sites F lt plain h weight).1, (block_sites F lt plain h weight).2]
include near
theorem says_smallForms (s : Bool) : Says (𝕔).N (smallForms.V (half s (blockScope weight b i)) (halfName r)) fun W =>
    ∀ q ∈ switchedAsks b r (i + 1) (halfKind s) [KL.Sized.siluRoom (i + 1) (halfName r) (halfVar b r)], q.Met W := by
  have p := block_placed F lt plain h near; have t := half_sited F lt plain h weight s
  simp only [switchedAsks, List.map, List.forall_mem_singleton, smallForms.V]
  cases b <;> cases r <;> cases s <;> (
    word y; table z
    as z (List.getD _ · 0) (is KL.Ints.three 0 * pow2 38 + is KL.Ints.three 1 * pow2 20 + is KL.Ints.three 2 * pow2 52)
    step t)
omit near in
theorem ends_seen {y} (z : Sees 𝕔 y [(60, 0), (61, 0), (62, 0), (10, 0)] [] fun _ e => endPlanes.getD ((KL.radix [sideAxis, cellAxis, endAxis, planeAxis]).val e) 0) :
    Sees 𝕔 y [(60, 0), (61, 0), (62, 0), (10, 0)] [] fun W => (datum (lead b ++ "curve/ends") [sideAxis, cellAxis, endAxis, planeAxis]).val W :=
  z.congr fun θ W n e he _ => by
    rw [table_is (φ := (KL.Ints.boundData.headD ⟨⟨.data, 0, ""⟩, [], 0⟩).2.2) (by decide +kernel) he]
    exact congrArg _ ((h θ W n).1.datum he (.head _)).symm
def curveAsks (b r : Bool) (j : ℕ) : List Ask := switchedAsks b r j (halfKind r) (KL.Sized.halfRooms j (halfName r) (halfVar b r)) ++
  noughts (cut b) (under b r j (switchEx b j (halfKind r))) ((["zero0", "zero1", "zero2"].map (halfName r ++ ·)).zip (KL.Ints.curveZeros j (halfName r) (halfVar b r)))
theorem adds_curve : Adds (𝕔).N (curve.V (half r (blockScope weight b i)) (halfName r))
    (Sees 𝕔 · (halfLabels r) (halfLabels r) fun W => ((cut b).ex (KL.Ints.onGroup (i + 1) (halfName r) (halfVar b r) "curve")).val W)
    fun W => ∀ q ∈ curveAsks b r (i + 1), q.Met W := by
  have p := block_placed F lt plain h near; have t := half_sited F lt plain h weight r; have ends := @ends_seen _ _ _ _ _ _ _ _ _ _ _ F lt plain h
  simp only [curve.V, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.range_succ, List.range_zero, List.map, List.cons_append, List.nil_append,
    List.forIn_cons, List.forIn_nil, show cellStarts.getLast! = 2785280 by decide]
  ordered [0, 7, 8, 9, 1, 2, 3, 4, 5, 6]
  cases b <;> cases r <;> (
    word x1; word x2; word x3; word x4; word x5; word x6; word x7
    step t; table y; as y (fun i => if decide (0 < i ∧ i ≤ 27) then 1 else 0) (.upTo 27 fun k => is planeAxis (k + 1))
    step t; step t; step t; step t
    table z; as z (List.getD _ · 0) (.upTo 27 fun k => pow2 k * is planeAxis (k + 1))
    step t; step t
    iterate 3 refine .made (sees_numbers (c := block F lt plain h) [sideAxis, cellAxis, endAxis, planeAxis] (by evident)) fun _ u => ?_; replace u := ends u
    table v; as v (List.getD _ · 0) ((is sideAxis 0 - is sideAxis 1) * is cellAxis 18 * is endAxis 1)
    step t; step t; step t; exact .pure (x7.congr fun _ _ _ _ _ _ => by evident))
end Readable.Menu.Said
