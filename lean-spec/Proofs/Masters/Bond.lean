-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Masters.Defs
import Proofs.Writer.Main

/-! A batch with one slot, as the page writes it, is the implementation's bond. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy)
open Top (tapeOf)
open Proofs.Writer
open DeterministicAlgorithm (evaluate_bind evaluate_pure evaluate_mapM)

theorem Lies.sent {a side half} (k : Lies a side half) {name symbols} (shows : KL.Shows side (name, copySize half, symbols)) :
    ∀ p < (copySize half).symbols, a.sent.1 p = symbols p := fun p lt => (k.shows p lt).trans (shows p lt).symm

theorem bond_eq {h : Hash} (finds : FlashProve.Compiler.SearchesFind h) {Z Both : Type} {D : KL.Ridden p128 Z Both} {P : HolographicProtocol} {p}
    (one : P.maxBatchSize p = 1) (describe : D.B.describe D.mode = P.batchHeader p {}) (plain : P.index p = none) (light : ∀ second j, (D.B.batchLayout second).work j ≤ 32)
    {r r' : CommitOutput} {side : Bool → Star.Side} {half half'} (lies : Lies r (side false) half) (lies' : Lies r' (side true) half')
    {symbols symbols'} (shows : KL.Shows (side false) (1, copySize half, symbols)) (shows' : KL.Shows (side true) (8, copySize half', symbols'))
    {online : OnlineProver} {z : Z × Both × D.A.Drawn D.plans} {t s}
    (masks : D.rider.masks z.1 t = ((online.masks [] 0).1, List.replicate 20 0, (online.masks [] 0).2))
    (attempts : ∀ second : Bool, let string := P.drawString.evaluate h
      let attempt := D.tries z.1 z.2.1 z.2.2 t (D.rider.pick s) r.sample r'.sample second
      Plays (2 ^ 26) (online.prover second string r.sample r'.sample []) attempt ∧
      ∃ (out : P.BatchResult → KL.System.Outcome p128) (v : FlashProve.Iop.Verifier ℕ _),
        v.dress (D.B.batchLayout second) 0 0 0 = (P.onlineBatch p second string r.sample r'.sample []).toRounds out ∧
        v.Accepts (¬second) (fun _ _ => True) attempt [(1, copySize half, symbols), (8, copySize half', symbols')]) (some salts) :
    let made := (P.proveBatch p {} (r, r') [D.text] online salts).evaluate h
    ((D.bondBy some).make z (t, salts) s side).evaluate h = [made.1, (made.2 0).1, (made.2 0).2] := by
  let B := D.bondBy some
  have seat : B.seat z (t, salts) = ⟨[], [], salts (0, 0, 0), (online.masks [] 0).1, salts (0, 0, 1), littleEndian 20 0, salts (1, 0, 0),
      (online.masks [] 0).2, salts (1, 0, 1)⟩ := by
    rw [FlashProve.Compiler.Star.Bond.seat, show B.masks z t = _ from masks]; rfl
  have key (slot : Bytes) := twoAttempts_eq (h := h) (agree := fun (_ : KL.System.Outcome p128) (_ : P.BatchResult) => True)
    (attempt := fun second => do
      (P.onlineBatch p second (P.drawString.evaluate h) r.sample r'.sample []).write (fun index => salts (2 + second.toNat, index))
        (online.prover second (P.drawString.evaluate h) r.sample r'.sample []) 0
        (← chain (littleEndian 32 0) "batch" (P.batchHeader p {} ++ r.statement ++ ([0, second.toUInt8] ++ slot ++ littleEndian 32 0) ++ r'.statement))
        [(1, r.sent), (8, r'.sent)] [])
    (attempts := B.tries z (t, salts) s side) (label := "batch") (statement := B.stated side slot)
    (trees := [(1, (side false).tree), (8, (side true).tree)]) fun second => by
      obtain ⟨plays, out, v, dressed, accepts⟩ := attempts second
      have e : B.tries z (t, salts) s side second = ([0, second.toUInt8], ((D.tries z.1 z.2.1 z.2.2 t (D.rider.pick s) r.sample r'.sample second).dress
          (D.B.batchLayout second) 0 0 0 true).salted fun index => salts (2 + second.toNat, index)) := by rw [← lies.data, ← lies'.data]; rfl
      have c : B.configuration = P.batchHeader p {} := describe
      simp only [e, FlashProve.Compiler.Star.Bond.stated, c, lies.statement, lies'.statement, evaluate_bind, Proofs.Compiler.chain_eq, List.append_assoc, plays.same]
      exact write_ends finds (light _) _ _ _ _ 0 0 0 _ _ _ _ _ _ dressed.symm accepts plays.robust plays.sends
        (fun _ _ _ => rfl) (length_chain ..) ((Holds.nil.cons 8 (lies'.sent shows') lies'.tree).cons 1 (lies.sent shows) lies.tree)
  choose second file a b kept ours theirs _ using key
  have options (slot) : (B.tries z (t, salts) s side (second slot)).1 = [0, (second slot).toUInt8] := rfl
  intro made
  simp only [made, HolographicProtocol.proveBatch, show ({} : CommittedIndex).key.sample = [] from rfl, List.take_nil, List.append_nil, show ({} : CommittedIndex).key = {} from rfl, show ({} : CommittedIndex).sent = [] from rfl, one, List.range_one, evaluate_bind, evaluate_pure, evaluate_mapM, List.map_singleton,
    over_eq, levels_one, toUInt8_eq, ours]
  simp only [FlashProve.Compiler.Star.Bond.make, FlashProve.Compiler.Ride.sealing, Src.evaluate_bind, Src.evaluate_pure]
  have theirs (slot) : (((D.bondBy some).tries z (t, salts) s side).write true (D.bondBy some).label ((D.bondBy some).stated side slot)
      [(((D.bondBy some).copy false).1, (side false).tree), (((D.bondBy some).copy true).1, (side true).tree)]).evaluate h =
      ([0, (second slot).toUInt8], file slot, b slot, kept slot) := theirs slot
  have seat : (D.bondBy some).seat z (t, salts) = _ := seat
  simp only [theirs, seat]
  simp only [FlashProve.Compiler.neighbours, List.append_nil, show (D.bondBy some).head = [] from rfl,
    show (D.bondBy some).text = wordBytes D.text.1.tail ++ wordBytes D.text.2 from rfl, ← List.append_assoc]
  rfl

end Proofs.Masters
