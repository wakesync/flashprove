-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the stages of a batch in bf16. -/
import Prover.FloatsBatch
import Dyadic.Twins.CopyLink
import Direct.Twins.Batch
noncomputable section
namespace Readable.Direct
twin Bfloat.sendWithin
namespace Dy
open Readable.Bfloat Bfloat List
inherit_typeD Binary Stages Descent Floats Due OwnCheck
inheritD narrowRiders hashTables advisedRiders
section
variable [Setting] {ω : World}
abbrev YV := StateT (Sites.V × Relation.V) LV
/-- A declaration between stages. -/
def declaring {β} (m : XV β) : YV β := fun p => LiftSem.lift P L ((m.run p.1).run p.2) >>= fun y => pure (y.1.1, y.1.2, y.2)
instance : LiftSem X Y := ⟨declaring, fun h _ le _ _ d => den_bind (den_monadLift (den_run (den_run (Sem.mono le h) d.1) d.2))
  fun _ _ _ _ e => den_pure ⟨e.1.1, e.1.2, e.2⟩⟩
@[denD] theorem den_orHoused {α β} [Sem α β] {x : S α} {y z} : den ω x y → den ω (orHoused x z) (StateT.lift (StateT.lift y)) :=
  @Direct.den_orHoused _ _ _ _ (Sem.out α) _ _ _
@[denD] theorem den_due {a a' b b' c c' d d' e e' f f' g g' h h' i i' j j'} : den ω a a' → den ω b b' → den ω c c' →
    den ω d d' → den ω e e' →
    den ω f f' → den ω g g' → den ω h h' → den ω i i' → den ω j j' →
    den ω (Due.mk a b c d e f g h i j) ⟨a', b', c', d'.map (·.toP), e', f', g', h', i', j'⟩ := fun a b c d e f g h i j =>
  ⟨a, b, c, forall₂_map_right_iff.2 (d.imp fun _ _ => den_tensorP), e, f, g, h, i, j⟩
@[denD] theorem den_register {a a' b b'} (g : den ω a a') (h : den ω b b') :
    den ω (registerRows a (.inl b)) (registerRows.V a' (.inl (b'.1.plain, b'.2))) :=
  registerRows.den _ le_rfl _ _ g _ le_rfl _ _ (.inl ⟨h.1.1 ▸ Kept.den_plain h.1.2, h.2⟩)
end
twinD takeCopies Plan.run
variable [Setting] [M : Bfloat] {ω : World} (Q : Readable.Seating.V) (own : String → Own)
def Bfloat.sending (x : Due.V) (outputs : List Model.Output.V) := sendWithin.V Q own (() : First) x (outputs.map (·.toP))
def Kind.V.links (k : Kind.V) : Bool := k.casesOn (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ =>
    false) (fun _ => false)
  false (fun _ _ => false) fun _ _ _ _ _ => true
def Bfloat.stages.V (function : XV (List Table.V × List Plan.V)) : YV (List OwnCheck.V) := do
  LiftSem.lift P Y (V.require (decide (supported ∧ M.terms.rows = Model.positions)))
  let kept ← declaring (declareAll.V oracles); pure (); let y ← declaring function; let s ← get; let t ← get
  LiftSem.lift P Y (V.require (decide (wellPlanned.V s.1 kept y.1 y.2 ∧ t.1.named.all (!·.kind.links))))
  let u ← get; LiftSem.lift P Y (V.ghost (Mind.tablesBy (Fulfils Q (kept, y.2, u.1))))
  forIn kept PUnit.unit fun q _ => StateT.lift (StateT.lift (registerRows.V q.1 (.inl (q.2.1.plain, q.2.2)))) >>= fun _ =>
      pure (.yield ⟨⟩)
  LiftSem.lift B Y (hashTables.V y.1 false)
  let checks ← y.2.flatMapM (Plan.run.V (sending Q own)); let f ← StateT.lift get
  StateT.lift (StateT.lift (endBatch.V ((y.2.flatMap (·.outputs)).map (·.toP)) (advisedRiders.V.run' f))); pure checks
theorem den_stages {q f g} (a : Direct.den ω q Q) (b : den ω f g) :
    den ω (@Bfloat.stages _ q own oracles supported f .plain (pure ())) (Bfloat.stages.V Q own g) := by
  have out {ω} {a : List Model.Output} {b} (h : den ω a b) : Direct.den ω a (b.map (·.toP)) :=
      forall₂_map_right_iff.2 (h.imp fun _ _ => den_outputP)
  have c : den ω (@sendWithin _ q own .plain) (sending Q own) := fun _ l _ _ x _ k _ _ y =>
    sendWithin.den _ le_rfl _ _ a _ le_rfl _ _ (Direct.den_refl ..) _ le_rfl _ _ Direct.den_plainLead _ l _ _ x _ k _ _ (out y)
  have d : den ω (@endBatch _) fun l => endBatch.V (l.map (·.toP)) := fun _ l _ _ x => endBatch.den _ l _ _ (out x)
  have e := den_tables (ω := ω) Q
  unfold Bfloat.stages Bfloat.stages.V; generalize @sendWithin _ q own _ = x, @endBatch _ = y, @hint _ "tables" = z at c d e ⊢
  show den _ _ _; twinD
end Readable.Direct.Dy
