-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnKitsSealed.lean: KL/FinalOwnKitsRoutine for sealed files. -/
import KL.FinalOwnKitsRoutine
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
theorem Spun.adoptUnder {p} [Big p] {S : Spun p} (W W₀ : S.Witnesses) (x y) : (W.named y).adopt (W₀.named y) x = (W.adopt W₀ x).named y := by
  have e (z : S.Secrets) : (if z = x then W.named y else W₀.named y) = (if z = x then W else W₀).named y := by split <;> rfl
  let f (V : S.Secrets → (S.named y).Witnesses) : (S.named y).Witnesses := { (W.named y).adopt (W₀.named y) x with index s z := (V z).index s z, carries s z := (V z).carries s z, batch s m z := (V z).batch s m z, verdict m z := (V z).verdict m z }
  exact congrArg f (funext e)
theorem Troupe.bestUnder {p I} [Big p] (C : Troupe p I) (y) : (C.named y).best = C.best.named y := by unfold Troupe.best Troupe.Serve; rfl
set_option maxHeartbeats 800000 in
theorem Troupe.actsUnder {p I} [Big p] (C : Troupe p I) (y) (x : C.Secrets) (L) (first : C.Mode) (trees W W₀ t) : let D W := ((C.named y).taking (Spun.Witnesses.named W _) (C.taking W t C.verdict).best.tables C.verdict).acts x L first trees
    D (Spun.Witnesses.adopt W W₀ x) = D W := by
  let T := List Bytes → (C.named y).Mode → (C.named y).Secrets → Texts → Leaves (ZMod p); let n (W : Spun.Witnesses C.S) : Spun.Witnesses (C.named y).S := W.named _
  let f (V) (u : T) : (C.named y).Acts := ((C.named y).taking V u C.verdict).acts x L first trees; let g (V) : T := ((C.named y).taking V t C.verdict).best.tables
  have k : f ((n W).adopt (n W₀) x) (g ((n W).adopt (n W₀) x)) = f (n W) (g (n W)) := (C.named y).acts_adopt x L first trees (n W) (n W₀) t C.verdict
  have c W : g (n W) = (C.taking W t C.verdict).best.tables := eq_of_heq (congr_arg_heq Troupe.tables ((C.taking W t C.verdict).bestUnder y) :)
  have e : (n W).adopt (n W₀) x = n (W.adopt W₀ x) := Spun.adoptUnder W W₀ x _
  rw [e, c, c] at k; exact k
namespace Final.Beside
variable {J : Beside}
namespace Routines
variable {x : J.Secrets} (routines : Routines x) (bytes : J.Seal)
abbrev troupeUnder (kit) := (routines kit).troupe.best.named ((J.sets kit).names (bytes.1 kit))
def writtenUnder (kit) (drawn : Fin (J.guards + 1) → _) := (routines.troupeUnder bytes kit).written J.size (drawn ∘ J.master kit)
end Routines
end Final.Beside
end KL
