-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Service

/-! An adversary that carries the batches and an output of another type, which is read off the view. After Library/FaceProof/PostingTree. -/

noncomputable section
namespace Proofs.Held
open Statements
variable {I : Interface} {Out : Type}

inductive Tree (I : Interface) (Out : Type) : Type
  | stop (out : Out)
  | query (input : BitString) (next : Digest → Tree I Out)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Tree I Out)
  | nextBatch (out : Out) (batch : Batch I.Mode) (next : Shown I → Tree I Out)
  | bitCheck (batch : ℕ) (what : I.Ask) (next : Option I.Answer → Tree I Out)

def Tree.erase : Tree I Out → Adversary I
  | .stop _ => .stop
  | .query x k => .query x fun d => (k d).erase
  | .sample b k => .sample b fun d => (k d).erase
  | .nextBatch _ _ k => .nextBatch fun s => (k s).erase
  | .bitCheck i a k => .ask i a fun p => (k p).erase

def Tree.first : Tree I Out → Out
  | .stop out => out
  | .query _ k => (k default).first
  | .sample _ k => (k 0).first
  | .nextBatch out _ _ => out
  | .bitCheck _ _ k => (k none).first

def Tree.replay : Tree I Out → Trace → List ℕ → List (Shown I) → List (ℕ × I.Ask × Option I.Answer) → Out × Option (Batch I.Mode)
  | .stop out, _, _, _, _ => (out, none)
  | .query _ k, [], _, _, _ => ((k default).first, none)
  | .query _ k, q :: qs, ss, bs, ps => (k q.2).replay qs ss bs ps
  | .sample _ k, _, [], _, _ => ((k 0).first, none)
  | .sample b k, qs, s :: ss, bs, ps => (k ⟨s % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩).replay qs ss bs ps
  | .nextBatch out b _, _, _, [], _ => (out, some b)
  | .nextBatch _ _ k, qs, ss, s :: bs, ps => (k s).replay qs ss bs ps
  | .bitCheck _ _ k, _, _, _, [] => ((k none).first, none)
  | .bitCheck _ _ k, qs, ss, bs, p :: ps => (k p.2.2).replay qs ss bs ps

def Tree.Batches (P : Batch I.Mode → Prop) : Tree I Out → Prop
  | .stop _ => True
  | .query _ k => ∀ d, (k d).Batches P
  | .sample _ k => ∀ d, (k d).Batches P
  | .nextBatch _ b k => P b ∧ ∀ s, (k s).Batches P
  | .bitCheck _ _ k => ∀ p, (k p).Batches P

theorem Tree.replay_batch {P : Batch I.Mode → Prop} : ∀ (t : Tree I Out), t.Batches P → ∀ qs ss bs ps,
    ∀ b ∈ (t.replay qs ss bs ps).2, P b := by
  intro t
  induction t with
  | stop _ => intro _ qs ss bs ps b hb; simp [Tree.replay] at hb
  | query x k ih => intro h qs ss bs ps b hb; cases qs with
    | nil => simp [Tree.replay] at hb
    | cons q qs => exact ih _ (h _) _ _ _ _ b (by simpa only [Tree.replay] using hb)
  | sample x k ih => intro h qs ss bs ps b hb; cases ss with
    | nil => simp [Tree.replay] at hb
    | cons q qs => exact ih _ (h _) _ _ _ _ b (by simpa only [Tree.replay] using hb)
  | nextBatch o x k ih => intro h qs ss bs ps b hb; cases bs with
    | nil => obtain rfl : x = b := by simpa [Tree.replay] using hb
             exact h.1
    | cons q qs => exact ih _ (h.2 _) _ _ _ _ b (by simpa only [Tree.replay] using hb)
  | bitCheck i a k ih => intro h qs ss bs ps b hb; cases ps with
    | nil => simp [Tree.replay] at hb
    | cons q qs => exact ih _ (h _) _ _ _ _ b (by simpa only [Tree.replay] using hb)

variable (root : Commitment → I.Published → Tree I Out)

def read (u : ServiceView I) (qs : Trace) (ss : List ℕ) (bs : List (Shown I)) (ps : List (ℕ × I.Ask × Option I.Answer)) :
    Out × Option (Batch I.Mode) :=
  (root u.commitment u.published).replay (u.trace ++ qs) (u.randomSamples ++ ss) (u.batches ++ bs) (u.asks ++ ps)

def scheduler (u : ServiceView I) : Option (Batch I.Mode) := (read root u [] [] [] []).2
def back (u : ServiceView I) : Out := (read root u [] [] [] []).1

def InStep (u : ServiceView I) (t : Tree I Out) : Prop := ∀ qs ss bs ps, read root u qs ss bs ps = t.replay qs ss bs ps

variable {root}
theorem InStep.query {u x k} (h : InStep root u (.query x k)) (d : Digest) :
    InStep root { u with trace := u.trace ++ [(x, d)] } (k d) := fun qs ss bs ps => by
  have := h ((x, d) :: qs) ss bs ps
  simp only [read, Tree.replay, List.append_assoc, List.singleton_append] at this ⊢
  exact this

theorem InStep.sample {u b k} (h : InStep root u (.sample b k)) (d : Fin (b + 1)) :
    InStep root { u with randomSamples := u.randomSamples ++ [d.val] } (k d) := fun qs ss bs ps => by
  have := h qs (d.val :: ss) bs ps
  simp only [read, Tree.replay, List.append_assoc, List.singleton_append, Nat.mod_eq_of_lt d.2] at this ⊢
  exact this

theorem InStep.batch {u o b k} (h : InStep root u (.nextBatch o b k)) (s : Shown I) :
    InStep root { u with batches := u.batches ++ [s] } (k s) := fun qs ss bs ps => by
  have := h qs ss (s :: bs) ps
  simp only [read, Tree.replay, List.append_assoc, List.singleton_append] at this ⊢
  exact this

theorem InStep.part {u i a k} (h : InStep root u (.bitCheck i a k)) (p : Option I.Answer) :
    InStep root { u with asks := u.asks ++ [(i, a, p)] } (k p) := fun qs ss bs ps => by
  have := h qs ss bs ((i, a, p) :: ps)
  simp only [read, Tree.replay, List.append_assoc, List.singleton_append] at this ⊢
  exact this

end Proofs.Held
