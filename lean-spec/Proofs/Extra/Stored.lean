-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Labels

/-! Under the stored labels, the interpretation is the description's own. -/

noncomputable section
namespace Proofs.Core
open Statements Proofs.Front

section
variable {D : Type} (I : KeyedIOP D) (a b c d : Bytes) (i j : Option PublicIndex) (f : I.iop.BatchLayout → Bytes × Bytes) (l : List PublicIndex)

abbrev reIop : HolographicProtocol :=
  { I.iop with
    weights := { I.iop.weights with label := a, proofLabel := b, index := i }
    safeguard := { I.iop.safeguard with label := c, proofLabel := d, index := j }
    describe := f, indices := l }

def reLabelled : KeyedIOP D :=
  { I with
    iop := reIop I a b c d i j f l
    provers data secrets := {y | ∃ H ∈ I.provers data secrets,
      y = ⟨{ H.1 with
        modelCommitter w ρ ρ' := { H.1.modelCommitter w ρ ρ' with }
        safeguardCommitter secrets ρ ρ' := { H.1.safeguardCommitter secrets ρ ρ' with } }, H.2⟩} }

theorem reLabelled_self (e : reIop I a b c d i j f l = I.iop) : reLabelled I a b c d i j f l = I := by
  obtain rfl : a = I.iop.weights.label := congrArg (·.weights.label) e
  obtain rfl : b = I.iop.weights.proofLabel := congrArg (·.weights.proofLabel) e
  obtain rfl : c = I.iop.safeguard.label := congrArg (·.safeguard.label) e
  obtain rfl : d = I.iop.safeguard.proofLabel := congrArg (·.safeguard.proofLabel) e
  obtain rfl : i = I.iop.weights.index := congrArg (·.weights.index) e
  obtain rfl : j = I.iop.safeguard.index := congrArg (·.safeguard.index) e
  obtain rfl : l = I.iop.indices := congrArg (·.indices) e
  obtain rfl : f = I.iop.describe := eq_of_heq (Sigma.mk.inj (congrArg (fun P : HolographicProtocol => (⟨P.BatchLayout, P.describe⟩ : Σ B : Type, B → Bytes × Bytes)) e)).2
  exact congrArg (fun p => ({ I with provers := p } : KeyedIOP D)) (funext₂ fun _ _ => Set.ext fun y => ⟨fun ⟨_, m, e⟩ => e ▸ m, fun m => ⟨y, m, rfl⟩⟩)
end

theorem under_self {D} (I : KeyedIOP D) (x : DomainSeparators) (e : I.iop.under x = I.iop) : I.under x = I := reLabelled_self I _ _ _ _ _ _ _ _ e

theorem Chosen.stored [KL.Final.Intake] {files V} (c : Chosen files V) : (Statements.translate files).under (publishedSeparators files) = Core.bare files V := by
  obtain ⟨version, last, raw⟩ := files
  obtain rfl : V.last = last := c.is.1
  rw [Honest.stored_eq (Is.read c.is), c.bare]
  exact under_self _ _ (Honest.own_iop V)

theorem stored_reads [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) :
    ∃ V, Chosen pp.description V ∧ Says pp.onTensors pp.shapes V ∧ pp.published.translated = bare pp.description V :=
  let ⟨V, c, s⟩ := reads pp; ⟨V, c, s, c.stored⟩

end Proofs.Core
