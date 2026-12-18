-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedSpun.lean: the honest side under other frames and first bytes, which a first step makes. After KL/IndexZk, IndexLink and IndexLift. -/
import KL.Sealed
import KL.AnyRoster
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Sealed
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
abbrev Pair.named (S : Pair) (a b : Bytes) : Pair := { S with bound := a, guard := { S.guard with bound := b } }
section
variable {S : Pair} {H : PairPlans} (a b : Bytes)
theorem PairPlans.passes_named (k : H.passes S) : H.passes (S.named a b) :=
  have k := of_decide_eq_true k; have one (Q : Plans) (P : Programs) (x) : Q.accepts { P with bound := x } = Q.accepts P := rfl
  decide_eq_true ⟨Bool.rec ((one _ (S.side false) a).trans (k.1 false)) ((one _ (S.side true) b).trans (k.1 true)), k.2⟩
theorem PairPlans.hopeful_named {c t} (k : H.hopeful S c t) : H.hopeful (S.named a b) c t := have k := of_decide_eq_true k; decide_eq_true ⟨Bool.rec (k.1 false) (k.1 true), k.2⟩
theorem PairLinks.passes_named {L : PairLinks} (k : L.passes S H) : L.passes (S.named a b) H :=
  have k := of_decide_eq_true k; decide_eq_true ⟨PairPlans.passes_named a b k.1, Bool.rec (k.2 false) (k.2 true)⟩
theorem Pair.toils_named {s n} (k : S.toils s n) : (S.named a b).toils s n := have k := of_decide_eq_true k; decide_eq_true ⟨Bool.rec (k.1 false) (k.1 true), k.2⟩
end
/-- The first bytes of the one-time proofs, the frames, and the first bytes of batches. -/
structure Names (Mode : Type) where
  (bound guardBound frame guardFrame : Bytes)
  describe : Mode → Bytes
namespace Spun
/-- The same programs under other bytes. -/
abbrev named (S : Spun p) (x : Names S.Mode) : Spun p := { S with bound := x.bound, guard := { S.guard with bound := x.guardBound }, frame := x.frame, guardFrame := x.guardFrame, describe := x.describe }
variable {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks}
def Witnesses.named (W : S.Witnesses) (x) : (S.named x).Witnesses := { W with model := { W.model with }, safe s := { W.safe s with } }
theorem Planned.named {c t} (k : S.Planned H W c t) (x) : (S.named x).Planned H (W.named x) c t :=
  ⟨PairPlans.passes_named _ _ k.1, PairPlans.hopeful_named _ _ k.2, ⟨k.3.1, fun s => Pair.toils_named _ _ (k.3.2 s)⟩, k.4, k.5⟩
theorem hopes_named {c t} (k : (S.after H L).hopeful S.atLink.toPair c t) (x) : ((S.named x).after H L).hopeful (S.named x).atLink.toPair c t := PairPlans.hopeful_named (S := S.atLink.toPair) (H := S.after H L) x.bound x.guardBound k
end Spun
end KL
