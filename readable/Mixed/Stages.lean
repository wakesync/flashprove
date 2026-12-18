-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the stages of a batch with all kinds. -/
import Prover.MixedBatch
import Floats.Body
import Mixed.Lead
noncomputable section
namespace Readable.Mixed
open Model Bfloat
variable [M : Mixed]
def opening : Y Unit := do
  let w ← (weight tenants.name : X _)
  let .weight oracle part .. := w.kind | throw "bits"
  giveBits oracle part (volume w.axes) sides
def body [Seating] (own : String → Own) : F (List OwnCheck) :=
  (Bfloat.stages own oracles supported (function (@layer _)) (.plain (modify ({ · with ways := scanWays }))) opening).run' ({}, {}) |>.run' {}
end Readable.Mixed
namespace Readable.Direct.Dy.Ho
open Readable.Bfloat Bfloat List Direct.Ho
inheritD giveBits
twinD Mixed.opening
variable [Setting] [M : Readable.Mixed] {ω : World} (Q : Readable.Seating.V) (own : String → Own)
def stages.V (function : XV (List Table.V × List Plan.V)) : YV (List OwnCheck.V) := do
  LiftSem.lift P Y (V.require (decide (Readable.Mixed.supported ∧ M.terms.rows = Model.positions)))
  let kept ← declaring (declareAll.V Readable.Mixed.oracles); Mixed.opening.V; let y ← declaring function; let s ← get; let t ← get
  LiftSem.lift P Y (V.require (decide (wellPlanned.V s.1 kept y.1 y.2 ∧ t.1.named.all (!·.kind.links))))
  let u ← get; LiftSem.lift P Y (V.ghost (Mind.tablesBy (Fulfils Q (kept, y.2, u.1))))
  forIn kept PUnit.unit fun q _ => StateT.lift (StateT.lift (registerRows.V q.1 (.inl (q.2.1.plain, q.2.2)))) >>= fun _ => pure (.yield ⟨⟩)
  LiftSem.lift B Y (hashTables.V y.1 false)
  let checks ← y.2.flatMapM (run.V (sending Q own Direct.Mixed.first)); let f ← StateT.lift get
  StateT.lift (StateT.lift (endBatch.V ((y.2.flatMap (·.outputs)).map (·.toP)) (Ho.advisedRiders.V.run' f))); pure checks
theorem den_stages {q f g} (a : Direct.den ω q Q) (b : den ω f g) :
    den ω (@Bfloat.stages _ q own Readable.Mixed.oracles Readable.Mixed.supported f
    (.plain (modify ({ · with ways := Readable.Mixed.scanWays }))) Readable.Mixed.opening) (stages.V Q own g) := by
  have out {ω} {a : List Model.Output} {b} (h : den ω a b) : Direct.den ω a (b.map (·.toP)) := forall₂_map_right_iff.2 (h.imp fun _ _ => den_outputP)
  have c : den ω (@Bfloat.sendWithin _ q own (.plain (modify ({ · with ways := Readable.Mixed.scanWays })))) (sending Q own Direct.Mixed.first) := fun _ l _ _ x _ k _ _ y =>
    Ho.sendWithin.den _ le_rfl _ _ a _ le_rfl _ _ (Direct.den_refl ..) _ le_rfl _ _ Direct.den_scanLead _ l _ _ x _ k _ _ (out y)
  have d : den ω (@endBatch _) fun l => endBatch.V (l.map (·.toP)) := fun _ l _ _ x => endBatch.den _ l _ _ (out x)
  have e := den_tables (ω := ω) Q
  unfold Bfloat.stages stages.V; generalize @Bfloat.sendWithin _ q own _ = x, @endBatch _ = y, @hint _ "tables" = z at c d e ⊢
  show den _ _ _; twinD
end Readable.Direct.Dy.Ho
namespace Readable.Mixed
open Direct
variable [Setting] [M : Mixed]
def body.V (Q : Seating.V) (own : String → Own) : FV (List OwnCheck.V) := (Dy.Ho.stages.V Q own Dy.Mixed.function.V).run'
  (⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [], []⟩) |>.run'
  (⟨[], [], [], [], [], [], ()⟩, ⟨[], [], [], none, default, default, false, [], [], none⟩)
theorem body.den {ω} : den ω (@body _) body.V := fun _ _ _ _ q _ l _ _ e => by
  cases den_eq e
  exact den_run' (Dy.den_run' (Dy.Ho.den_stages _ _ (Sem.mono l q) (by unfold Bfloat.function Dy.Mixed.function.V; twinD)) (by twinD))
    (Ho.den_mk .nil .nil .nil .nil .nil .nil (by twin))
end Readable.Mixed
