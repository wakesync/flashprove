-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A twin of the text as a closed same-weights description, whose IOP is the text's. -/
import Direct.Same
import Direct.TwinPapers
import Top.TwinIop
import Proofs.Closed.Twin
import Proofs.MasterSound.Claims
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Twinned.Passes
open Statements Proofs
variable {V : ParsedVerifierDescription} {t : Twinned} {K N H A} (r : t.Passes K N H A (V.contents 0).layout) (is : (V.contents 0).schedules = K.papers N H A) (x : ByteArray)
def closed : ClosedTwin V := have yes := Option.isSome_of_eq_some (is ▸ r.ahead :)
  { contents := t.rooted K N H A _, accepted := yes, indexCommitment := x, slots := rfl, bits := rfl, kinds := kinds_same (is ▸ r.undrawn) ..
    formed := KL.Final.Proof.twinFormed (setup := V.rooms.setup 0) (V.formedOnce 0) yes ⟨congrArg (Option.map _) r.index.1, r.data.2.2⟩ }
theorem joint : (r.closed is x).E.joint.schedules = t.papers K N H A := (congrArg (KL.Bond.Root.on _ · false) is).trans r.on
theorem compared (d) : ((r.closed is x).protocol d).compared = none := if_pos ((Surface.full_iff _).2 (congrArg (!·) r.whole))
/-- The program holds the text's steps. -/
theorem kept (form : (K.kept N H).formedOnce) (named : N.indexLabel false ≠ []) : let u := r.closed is x; let T := (V.contents 0).schedules; let k := (t.key K).kept (t.labels N) (picks H)
    (∃ A ∈ u.contents.ahead T (V.contents 0).layout false (), k = KL.Klv.keptOf (u.contents.on T false) A) ∧ k.formedOnce ∧ u.contents.papers.guard.part.near = none :=
  ⟨⟨_, is ▸ r.ahead, (congrArg (KL.Klv.keptOf · _) (r.joint is x).symm :)⟩, r.formedOnce form named, congrArg (Option.map _) r.index.1⟩
theorem plans {d y} (a : t.apart N) : let T := t.papers K N H A; KL.Klv.honest T (KL.Bond.scrolls false (Front.used d y.1 V 0) y.2) ⟨[], [], []⟩ (KL.Klv.tier T.pair) →
    y.2.guard.1.promised.getD 0 {} = {} → (y.2.batch.1.promised.getD 0 {}).sub (t.vow K) → (r.closed is x).Plans d y := fun h u v => by
  unfold ClosedTwin.Plans SameWeightsVerifierDescription.Passes
  rw [r.joint, is, Surface.queryBound_eq]; exact ⟨r.planned h u v, r.beside a r.undrawn⟩
theorem parameters : let N' := t.labels N; (t.key K).Sees N' →
    (t.key K).seen.twinParameters (N'.free (fun _ => True) (fun _ => True) x) = { asRead (r.closed is x).E.parameters with tokens := 3, firstToken := none } := by
  intro N' s
  let J := t.key K; let T := t.papers K N H A; let X := N'.free (fun _ => True) (fun _ => True) x
  have flat : J.shared = false := by simp [J, Key.shared, key, Program.earliest, r.data]
  have e := s.parameters (H := picks H) (A := t.asides K N A) (L := (V.contents 0).layout) (further := none) (x := x) (M := ⟨⟨3, none, V.model.logits⟩, fun _ => True, fun _ => True⟩) ⟨rfl, rfl⟩
  have arrays : (fun string i => J.seen.array [] string (J.seen.batch.origin X.files i)) = publicArraysOf T true T.part.data T.data :=
    .trans (funext₂ fun _ i => congrArg _ (by simp only [Program.origin, J, Key.seen, Program.seen, key, r.data, List.lookup]; split <;> rfl)) (Prod.mk.inj (Option.some.inj (congrArg (·.index) e))).2
  have shape : J.seen.shape = batchShapeOf T false := flat ▸ s.shape
  have own : J.seen.batch.own.map (·.id) = T.part.own.map (·.1) := by symm; exact List.map_map
  obtain ⟨F, z⟩ : ∃ F : KL.Final.Files, (r.closed is x).E.joint = ⟨{ F with schedules := T }, none, false⟩ := ⟨_, congrArg (fun T => (⟨{ V.contents 0 with schedules := T }, none, false⟩ : KL.Final.PublicFiles)) (r.joint is x)⟩
  unfold Key.twinParameters SameWeightsVerifierDescription.parameters
  erw [e, arrays, shape, own, z, Key.files, flat]
  dsimp only [asRead, parametersOf]
  congr 1
  funext _ slot p o; exact if_congr (and_iff_left nofun).symm (congrArg some (funext₂ fun _ _ => congrArg _ (.symm ((if_pos (.inl rfl)).trans (by simp only [show (batchShapeOf T false).question = 0 from rfl, true_and]; rfl))))) rfl
/-- **The IOP is the text's**, and both matrices are read by the weights' layout. -/
theorem iop_eq (d) : let L := (V.contents 0).layout; let N' := t.labels N; let I := ((r.closed is x).protocol d).toKeyed; let read := tensorsOf (L.laid.headD []); (t.key K).Sees N' →
    (⟨I.iop, I.weights, I.safeguard⟩ : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors)) =
      ⟨twinIop ((t.key K).seen.twinParameters (N'.free (fun _ => True) (fun _ => True) x)) (), (read <| arrayOf ·.1), (read <| arrayOf ·.1)⟩ := by
  intro L N' I read s
  let f (y : Σ Φ : Statements.Parameters, Φ.BatchLayout) : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors) := ⟨twinIop y.1 y.2, (read <| arrayOf ·.1), (read <| arrayOf ·.1)⟩
  refine .trans ?_ (congrArg f (Sigma.ext (x := ⟨_, ()⟩) (y := ⟨_, ()⟩) (r.parameters is x s).symm .rfl))
  have a : tensorsOf (r.closed is x).E.reference.layout = read := (MasterSound.tensorsOf_filter _).trans ((congrArg _ (MasterSound.only_head ..).symm).trans (MasterSound.tensorsOf_filter _))
  have b : (r.closed is x).E.joint.schedules.classes = 1 := if_neg (by simp [key, r.index])
  simp only [I, ClosedTwin.protocol, Extra.Equal.interp, SameWeightsVerifierDescription.iop, a]; rw [b]; rfl
end Readable.Twinned.Passes
