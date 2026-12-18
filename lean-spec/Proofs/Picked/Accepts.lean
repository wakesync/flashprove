-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import HashCoreProof.FS.Bits
import Proofs.Base.Algorithms

/-! What the page's verifier has tested when it accepts. -/

noncomputable section
open scoped Classical
namespace Proofs.Picked
open Statements
variable {α β : Type} {h : Hash}

def Gives (h : Hash) (c : Check α) (a : α) : Prop := (OptionT.run c).evaluate h = some a

theorem gives_bind {c : Check α} {f : α → Check β} {b} (k : Gives h (c >>= f) b) : ∃ a, Gives h c a ∧ Gives h (f a) b := by
  unfold Gives at *
  rw [OptionT.run_bind, Option.elimM, DeterministicAlgorithm.evaluate_bind] at k
  cases e : (OptionT.run c).evaluate h <;> rw [e] at k
  exacts [(nomatch k), ⟨_, rfl, k⟩]

theorem reads_bind {r : Reading α} {f : α → Reading β} {file b} (k : Gives h ((r >>= f).run file) b) :
    ∃ a rest, Gives h (r.run file) (a, rest) ∧ Gives h ((f a).run rest) b :=
  let ⟨x, u, v⟩ := gives_bind k; ⟨x.1, x.2, u, v⟩

theorem reads_read {n file a rest} (k : Gives h ((Statements.read n).run file) (a, rest)) : a = file.take n ∧ rest = file.drop n ∧ n ≤ file.length := by
  simp only [Statements.read, StateT.run] at k
  split at k <;> cases k
  exact ⟨rfl, rfl, ‹_›⟩

theorem reads_guard {p : Prop} [Decidable p] {file x} (k : Gives h ((guard p : Reading Unit).run file) x) : p := by
  by_contra n
  rw [guard, if_neg n] at k
  cases k

theorem reads_lift {x : DeterministicAlgorithm α} {file a rest} (k : Gives h ((liftM x : Reading α).run file) (a, rest)) :
    a = x.evaluate h := by
  obtain ⟨b, u, v⟩ := gives_bind (c := (liftM x : Check α)) k
  cases v
  exact (Option.some.inj ((DeterministicAlgorithm.evaluate_bind h x _).symm.trans u)).symm

/-- The string whose hash the verifier compares with a commitment. -/
def head (frame file : Bytes) : Bytes := tagged 7 (frame ++ (file.drop 2).take 32)

theorem checkFiles_head {Secret : Type} {S : Encoding Secret} {g string C files x} (k : Gives h (S.checkStrings g string C files) x) :
    34 ≤ files.commitString.length ∧ (digestOf (head S.label files.commitString)).evaluate h = C := by
  obtain ⟨_, -, k⟩ := gives_bind k
  obtain ⟨_, k, -⟩ := gives_bind k
  obtain ⟨_, k, -⟩ := gives_bind k
  obtain ⟨_, _, k, -⟩ := reads_bind k
  obtain ⟨_, _, a, k⟩ := reads_bind k
  obtain ⟨_, _, b, k⟩ := reads_bind k
  obtain ⟨_, _, -, k⟩ := reads_bind k
  obtain ⟨_, _, -, k⟩ := reads_bind k
  obtain ⟨_, _, c, k⟩ := reads_bind k
  obtain ⟨_, _, test, -⟩ := reads_bind k
  obtain ⟨-, rfl, -⟩ := reads_read a
  obtain ⟨rfl, -, long⟩ := reads_read b
  exact ⟨by rw [List.length_drop] at long; omega, (reads_lift c).symm.trans (reads_guard test).2.2⟩

theorem verify_true {P : HolographicProtocol} {C prompt output} {proof : P.Proof} (yes : (P.verify C prompt output proof).evaluate h = true) :
    (34 ≤ proof.2.2.weights.commitString.length ∧ (digestOf (head P.weights.label proof.2.2.weights.commitString)).evaluate (ruledHash h) = C) ∧
    (34 ≤ proof.2.2.safeguard.commitString.length ∧
      (digestOf (head P.safeguard.label proof.2.2.safeguard.commitString)).evaluate (ruledHash h) = proof.2.2.safeguardCommitment) ∧
    ∃ second outcome slot mask, P.acceptsSlot proof.1 second outcome slot mask prompt output := by
  obtain ⟨p, key, files⟩ := proof
  rw [HolographicProtocol.verify, evaluate_workRuled, HolographicProtocol.check] at yes
  obtain ⟨u, k⟩ := Option.isSome_iff_exists.1 ((DeterministicAlgorithm.evaluate_bind _ _ _).symm.trans yes)
  clear yes
  obtain ⟨⟨root, second, outcome, _⟩, batch, k⟩ := gives_bind k
  obtain ⟨_, -, batch⟩ := gives_bind batch
  obtain ⟨_, -, batch⟩ := gives_bind batch
  obtain ⟨⟨_, _, _⟩, a, batch⟩ := gives_bind batch
  obtain ⟨_, b, -⟩ := gives_bind batch
  refine ⟨checkFiles_head a, checkFiles_head b, ?_⟩
  obtain ⟨_, k, -⟩ := gives_bind k
  iterate 12 obtain ⟨_, _, -, k⟩ := reads_bind k
  exact ⟨_, _, _, _, reads_guard k⟩

theorem ruled_head (frame file) : (digestOf (head frame file)).evaluate (ruledHash h) = (digestOf (head frame file)).evaluate h := by
  show (FlashProve.Compiler.endRule (FlashProve.Compiler.bitsOf (head frame file))).evaluate h = _
  rw [FlashProve.Compiler.endRule, List.find?_eq_none.2]
  · rfl
  intro bits _ e
  have := congrArg List.getLast? (HashCore.bitsOfBytes_injective (of_decide_eq_true e))
  unfold head tagged FlashProve.Compiler.tagged at this
  split_ifs at this <;> simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at this <;>
    exact absurd this (by decide)

end Proofs.Picked
