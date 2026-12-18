-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueSealedAdopt.lean: KL/GlueAdopt under other frames and first bytes. -/
import KL.GlueAdopt
import KL.FinalSealedRoomsArgument
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
theorem Spun.adopt_named {p} [Big p] {S : Spun p} (W W₀ : S.Witnesses) (x : S.Secrets) (N) : (W.named N).adopt (W₀.named N) x = (W.adopt W₀ x).named N :=
  congrArg (fun V : S.Secrets → (S.named N).Witnesses => ({ (W.adopt W₀ x).named N with index s y := (V y).index s y, carries s y := (V y).carries s y, batch s m y := (V y).batch s m y, verdict m y := (V y).verdict m y } : (S.named N).Witnesses))
    (funext fun y => (apply_ite (Witnesses.named · N) (y = x) W W₀).symm)
set_option maxHeartbeats 1000000 in
theorem Troupe.adoptedUnder {p I} [Big p] (C : Troupe p I) (N : Names C.Mode) (x : (C.named N).Secrets) (L) (first : (C.named N).Mode) (trees) (W W₀ : Spun.Witnesses C.S) (t) (blank blank' : (C.named N).Secrets) :
    let D (W : Spun.Witnesses C.S) := (C.named N).taking (W.named _) (C.taking W t C.verdict).best.tables C.verdict; let W' := W.adopt W₀ x
    let h := (D W).dressed first blank (fun _ => True) trees; let h' := (D W').dressed first blank' (fun _ => True) trees
    h.linkingService ((D W).later L first blank (fun _ => True) trees) x = h'.linkingService ((D W').later L first blank' (fun _ => True) trees) x ∧
    h.commitOnce x = h'.commitOnce x ∧ ∀ {Pf} (pick : _ → (C.named N).Mode) (wrap : (C.named N).Mode → _ → Pf) (r : (C.named N).S.Both C.H × Salts), h.proveAlone pick wrap (x, r) = h'.proveAlone pick wrap (x, r) := by
  have := (C.named N).adopted x L first trees (W.named _) (W₀.named _) t blank blank'
  erw [Spun.adopt_named] at this
  exact ⟨this.1, this.2.1.1, fun a b r => (this.2.1.2 a b r).1⟩
set_option maxHeartbeats 1000000 in
theorem Cards.Rooms.adoptedUnder {I} (C : Troupe HashCore.F128.p128 I) (N : Names C.Mode) (x : C.Secrets) (L) (first : C.Mode) (W W₀ : Spun.Witnesses C.S) (t) (blank blank' : C.Secrets) :
    let D := C.taking W t C.verdict; let D' := C.taking (W.adopt W₀ x) t C.verdict; let h := D.best.dressedUnder first blank (2 ^ 26) N; let h' := D'.best.dressedUnder first blank' (2 ^ 26) N
    (∀ budget, @Eq (Service (face C)) (unruledUnder D L first blank budget N x) (unruledUnder D' L first blank' budget N x)) ∧
    @Eq (RandomizedOracleAlgorithm (Commitment × C.Secrets × C.S.Both C.H × Salts)) (h.commitOnce x) (h'.commitOnce x) ∧
    ∀ {Pf} (pick : _ → C.Mode) (wrap : C.Mode → _ → Pf) (r : C.S.Both C.H × Salts) text, h.proveAlone pick wrap (x, r) text = h'.proveAlone pick wrap (x, r) text :=
  have k := C.adoptedUnder N x L first (2 ^ 26) W W₀ t blank blank'
  ⟨fun budget => congrArg (LinkingService.within · budget) k.1, k.2.1, fun a b r => congrFun (k.2.2 a b r)⟩
end KL
