-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceAnyMet
import Proofs.Keyed.Reframed
import Proofs.Keyed.Sides

/-! Facts about the implementation's picked files. Replacing the strings changes nothing else. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Picked
open KL KL.Final KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
variable (x : KL.Final.Picked)

open Lean Elab Tactic Meta in
/-- Proves an equation by `rfl` and leaves its check to the kernel, which is quicker at it than the elaborator. -/
scoped elab "unfolds" : tactic => liftMetaFinishingTactic fun goal => do
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "not an equation"
  goal.assign (← mkEqRefl left)

theorem format_eq : x.files.meaning.Format = x.setup.meaning.Format ∧ x.files.meaning.Shaped = x.setup.meaning.Shaped := by
  obtain ⟨⟨⟨_, _ | _, _⟩, _⟩⟩ := x <;> exact ⟨rfl, rfl⟩

def weightsIn : x.setup.Weights ≃ x.files.Weights where
  toFun w := ⟨w.1, w.2.1, (congrFun (format_eq x).1 _).mpr w.2.2⟩
  invFun w := ⟨w.1, w.2.1, (congrFun (format_eq x).1 _).mp w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def safeguardIn : x.setup.Safeguard ≃ x.files.Safeguard where
  toFun w := ⟨w.1, w.2.1, (congrFun (format_eq x).2 _).mpr w.2.2⟩
  invFun w := ⟨w.1, w.2.1, (congrFun (format_eq x).2 _).mp w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def placesIn : x.setup.Places ≃ x.files.Places := .cast (by obtain ⟨⟨⟨_, _, _ | _⟩, _⟩⟩ := x <;> rfl)

theorem valid_in (w) : x.files.ValidOutput (weightsIn x w) = x.setup.ValidOutput w := rfl

theorem verdict_in (w g) : x.files.IsVerdict (weightsIn x w) (safeguardIn x g) = x.setup.IsVerdict w g := rfl

theorem describe_in (places) : x.files.kernel.describe (placesIn x places) =
    x.batch ++ (x.setup.kernel.describe places).drop x.setup.schedules.describe.length := by
  rw [(Proof.at_seats x.files _).1, (Proof.at_seats x.setup.toPublicFiles places).1, List.drop_left]
  obtain ⟨⟨⟨_, _, _ | _⟩, _⟩⟩ := x <;> rfl

theorem formed_in (k : x.setup.kernel.FormedOnce) : x.files.kernel.FormedOnce := by
  rw [show x.files = x.setup.sealed x.seal from rfl, ← PublicFiles.sealedKernel_eq]
  exact ⟨fun g => by have := k.1 g; cases g <;> exact this, k.2⟩

open Statements Proofs.Iop in
theorem outers_in {P : HolographicProtocol} {p places F F'} (out : Bool → P.BatchResult → System.Outcome HashCore.F128.p128) (formed : x.files.Formed) (index : P.index p = some (kernelIndex x.setup.kernel places x.indexFrame))
    (string : x.setup.kernel.index.pieces = P.randomString) (w : Side F x.files.kernel x.files.onceFrame false x.files.protocols.model x.files.protocols.modelLink)
    (s : Side F' x.files.kernel x.files.onceFrame true x.files.safeguardPart x.files.protocols.safeguardLink)
    (ew : P.weights.index = F.encoding.index ∧ ∀ {k K}, F.encoding.Keyed false x.files.protocols.model x.files.protocols.modelLink k K → P.weights.Keyed false x.files.protocols.model x.files.protocols.modelLink k K)
    (es : P.safeguard.index = F'.encoding.index ∧ ∀ {k K}, F'.encoding.Keyed true x.files.safeguardPart x.files.protocols.safeguardLink k K → P.safeguard.Keyed true x.files.safeguardPart x.files.protocols.safeguardLink k K)
    (online : ∀ tag, P.held.BatchMatches (p, tag) { x.setup.tagged.batch (places, tag) with configuration := (x.files.tagged.batch (placesIn x places, tag)).configuration } out)
    (rounds : ∀ (tag : KL.Tag) (sealed : Compiler.Bytes), tag.1.drop 32 = (sealed.drop 32).take 32 → ∀ second string a b,
      x.setup.kernel.roundsFrom sealed second (((x.setup.kernel.tagged x.setup.schedules.describe.length).at string).seenBoth (places, tag) a b) = (P.onlineBatch p second string a b (sealed.drop 32)).toRounds (out second))
    (take : ∀ h tag sealed, Compiler.Check.at h (x.setup.kernel.unseals x.indexFrame (places, tag) sealed) = some () ↔
      Statements.Check.at h ((kernelIndex x.setup.kernel places x.indexFrame).check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag) :
    P.Outers p (placesIn x places) x.files.tagged x.files.outer := by
  have all := outers_kernel (P := P) (q := p) (S := x.files.kernel) (mode := placesIn x places) (front := x.batch.length) (frame := x.indexFrame) formed out ?_ ?_ w s ew es ?_ ?_ ?_
  · unfold PublicFiles.outer; exact all
  all_goals clear w s ew es formed; obtain ⟨⟨⟨_, _ | _, _ | _⟩, _⟩⟩ := x
  iterate 4 exact byKernel% index
  iterate 4 exact byKernel% string
  iterate 4 exact byKernel% online
  iterate 4 exact byKernel% rounds
  iterate 4 exact byKernel% take

theorem same_guard {x y : KL.Final.Picked} {C Q g g'} (a : g ∈ x.safeguard C Q) (b : g' ∈ y.safeguard C Q) :
    x.safeguardFrame = y.safeguardFrame ∧ reading x.setup.schedules x.setup.layout true = reading y.setup.schedules y.setup.layout true ∧
      x.part = y.part :=
  have k := (Option.ite_none_right_eq_some.1 a).1.one (Option.ite_none_right_eq_some.1 b).1
  ⟨k.1, k.2.1, k.2.2 rfl⟩

/-- As the implementation's oneSafeguard, in KL/FinalPolicy. -/
theorem one_safeguard {one other : KL.Final.Picked} {C' Q' s t} (x : s ∈ one.safeguard C' Q') (y : t ∈ other.safeguard C' Q') : s.1 = t.1 := by
  obtain ⟨p, x⟩ := Option.ite_none_right_eq_some.1 x; obtain ⟨q, y⟩ := Option.ite_none_right_eq_some.1 y; have n := p.one q
  exact KL.Final.Proof.sameVector n.2.1 n.1 x y

end Proofs.Picked
