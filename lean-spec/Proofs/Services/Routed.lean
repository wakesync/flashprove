-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Base

/-! The step for services that pick the mode of a turn and name it in the file. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty.Carry
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
/-- The step for turns whose file names the mode that ran. -/
theorem servesRouted {M P F N : Type} {claims : Claims (inTurns M P (M × F)) M} {limits : Limits M} {Old New T g leak S ε count} {opens : SealedInTurns S fun a : M × List (Option ℕ) × _ => a.2.2} (tells : Tells claims g (servedSlots ·.2.2) bitsInTurn leak)
    (carries : Carries claims limits.admits () openingAt seatInTurn Old New) (names : ∀ m l f, f.1 = claims.declared m l → claims.Names (claims.declared m l) f) (same : limits.batches = count) :
    let Step s := ServesWithBits () openingAt seatInTurn s limits Old T opens.simulator (bitsLeak (servedSlots ·.2.2) bitsInTurn leak) ε → Serves s.handsBitsInTurns limits claims New (bitsSimulator g (servedSlots ·.2.2) opens.simulator count N) ε
    (∀ s, Step ((routed (I := inTurns M P F) claims.declared s).underRule endRule)) ∧ ∀ n (s : Fin (n + 1) → _) keys (route : _ → M → _ → M), (∀ c m l, route c m l = claims.declared m l) → Step (Service.underRule endRule <| fromKeys keys <| drawnService fun c => routed (I := inTurns M P F) (route c) (s c)) :=
  ⟨fun _ k => serves k tells carries ((FilesAll.files (routes names)).underRule _) same, fun _ s keys route e k => serves k tells carries (.keyed (fun c => FilesAll.files (routes (I := inTurns M P F) (s := s c) (route := route c) fun m l f u => names m l f (u.trans (e ..)))) keys) same⟩
theorem triesRouted {M P F N : Type} {claims : Claims (inTurns M P (M × F)) M} {limits : Limits M} {Old New T g leak S ε count may keeps} {opens : SealedInTurns S fun a : M × List (Option ℕ) × _ => a.2.2} (tells : Tells claims g (servedSlots ·.2.2) bitsInTurn leak)
    (carries : Carries claims (fun m l => limits.admits m l ∧ keeps m l) () openingAt seatInTurn Old New) (names : ∀ m l f, f.1 = claims.declared m l → claims.Names (claims.declared m l) f) (same : limits.batches = count)
    {s attempt} (t : Tries (routed (I := inTurns M P F) claims.declared s) attempt limits.admits keeps) (keys) : let s := Service.underRule endRule <| fromKeys keys <| byTries _ attempt
    TriesWithBits (servedSlots ·.2.2) bitsInTurn opens limits Old T leak may keeps s ε →
      ServesByTries New () openingAt seatInTurn limits claims may keeps (bitsSimulator (I := trying _) (g.passed (some ·.1)) (slotsIf (servedSlots ·.2.2)) opens.tried.simulator count N) s ε :=
  fun k => servesByTries tells k carries (((FilesAll.tried (routes names) t).files.fromKeys _).underRule _) same
theorem servesAlike {I : Interface} {D N s s' limits} {claims claims' : Claims I D} {New New' ε ε'} {S : BitsSimulator I N D} (a : Serves s limits claims New S ε) (b : Serves s' limits claims' New' S ε') : Alike s s' limits claims claims' N (ε + ε') := a.2.alike b.2
end TwoParty.Carry
