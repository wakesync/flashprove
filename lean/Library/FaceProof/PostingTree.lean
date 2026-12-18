-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/PostingTree.lean: an adversary that carries the batches and an output of another type; its output is read off the view.
-/
import FaceProof.SchedulerCoins

set_option autoImplicit false
noncomputable section

namespace FlashProve.Posting
open VerifiableInference
variable {I : Interface} {Out : Type}

inductive Tree (I : Interface) (Out : Type) : Type
  | stop (out : Out)
  | query (input : BitString) (next : Digest → Tree I Out)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Tree I Out)
  | nextBatch (out : Out) (batch : Batch I.Mode) (next : Shown I → Tree I Out)
  | askPart (batch : ℕ) (ask : I.Ask) (next : Option I.Part → Tree I Out)

def Tree.erase : Tree I Out → Adversary I
  | .stop _ => .stop
  | .query x k => .query x fun d => (k d).erase
  | .sample b k => .sample b fun d => (k d).erase
  | .nextBatch _ _ k => .nextBatch fun s => (k s).erase
  | .askPart i a k => .askPart i a fun p => (k p).erase

def Tree.first : Tree I Out → Out
  | .stop out => out
  | .query _ k => (k default).first
  | .sample _ k => (k 0).first
  | .nextBatch out _ _ => out
  | .askPart _ _ k => (k none).first

def Tree.replay : Tree I Out → QueryLog → List ℕ → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → Out × Option (Batch I.Mode)
  | .stop out, _, _, _, _ => (out, none)
  | .query _ k, [], _, _, _ => ((k default).first, none)
  | .query _ k, q :: qs, ss, bs, ps => (k q.2).replay qs ss bs ps
  | .sample _ k, _, [], _, _ => ((k 0).first, none)
  | .sample b k, qs, s :: ss, bs, ps => (k ⟨s % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩).replay qs ss bs ps
  | .nextBatch out b _, _, _, [], _ => (out, some b)
  | .nextBatch _ _ k, qs, ss, s :: bs, ps => (k s).replay qs ss bs ps
  | .askPart _ _ k, _, _, _, [] => ((k none).first, none)
  | .askPart _ _ k, qs, ss, bs, p :: ps => (k p.2.2).replay qs ss bs ps

def Tree.Batches (P : Batch I.Mode → Prop) : Tree I Out → Prop
  | .stop _ => True
  | .query _ k => ∀ d, (k d).Batches P
  | .sample _ k => ∀ d, (k d).Batches P
  | .nextBatch _ b k => P b ∧ ∀ s, (k s).Batches P
  | .askPart _ _ k => ∀ p, (k p).Batches P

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
  | askPart i a k ih => intro h qs ss bs ps b hb; cases ps with
    | nil => simp [Tree.replay] at hb
    | cons q qs => exact ih _ (h _) _ _ _ _ b (by simpa only [Tree.replay] using hb)

variable {m : Type → Type} [Monad m] (W : World m I)

def Tree.out : Tree I Out → ℕ → W.State → m Out
  | .stop out, _, _ => pure out
  | .query x k, n, σ => W.query σ x >>= fun y => (k y.1).out n y.2
  | .sample b k, n, σ => W.draw b >>= fun d => (k d).out n σ
  | .nextBatch out _ _, 0, _ => pure out
  | .nextBatch _ b k, n + 1, σ => W.batch σ b >>= fun y => (k y.1).out n y.2
  | .askPart i a k, n, σ => W.part σ i a >>= fun y => (k y.1).out n y.2

variable (root : Commitment → I.Published → Tree I Out)

def read (u : ServiceView I) (qs : QueryLog) (ss : List ℕ) (bs : List (Shown I)) (ps : List (ℕ × I.Ask × Option I.Part)) :
    Out × Option (Batch I.Mode) :=
  (root u.commitment u.published).replay (u.queryLog ++ qs) (u.randomSamples ++ ss) (u.batches ++ bs) (u.parts ++ ps)

def scheduler (u : ServiceView I) : Option (Batch I.Mode) := (read root u [] [] [] []).2
def back (u : ServiceView I) : Out := (read root u [] [] [] []).1

def InStep (u : ServiceView I) (t : Tree I Out) : Prop := ∀ qs ss bs ps, read root u qs ss bs ps = t.replay qs ss bs ps

variable {root}
theorem InStep.query {u x k} (h : InStep root u (.query x k)) (d : Digest) :
    InStep root { u with queryLog := u.queryLog ++ [(x, d)] } (k d) := fun qs ss bs ps => by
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

theorem InStep.part {u i a k} (h : InStep root u (.askPart i a k)) (p : Option I.Part) :
    InStep root { u with parts := u.parts ++ [(i, a, p)] } (k p) := fun qs ss bs ps => by
  have := h qs ss bs ((i, a, p) :: ps)
  simp only [read, Tree.replay, List.append_assoc, List.singleton_append] at this ⊢
  exact this

theorem steps_back [LawfulMonad m] : ∀ (t : Tree I Out) (n : ℕ) (u : ServiceView I) (σ : W.State), InStep root u t →
    back root <$> W.steps (scheduler root) t.erase n u σ = t.out W n σ := by
  intro t
  induction t with
  | stop out => intro n u σ h; simp only [Tree.erase, World.steps, Tree.out, map_pure, back, h [] [] [] [], Tree.replay]
  | query x k ih =>
    intro n u σ h
    simp only [Tree.erase, World.steps, Tree.out, map_bind]
    exact bind_congr fun y => ih y.1 n _ y.2 (h.query _)
  | sample b k ih =>
    intro n u σ h
    simp only [Tree.erase, World.steps, Tree.out, map_bind]
    exact bind_congr fun d => ih d n _ σ (h.sample _)
  | nextBatch out b k ih =>
    intro n u σ h
    cases n with
    | zero => simp only [Tree.erase, World.steps, Tree.out, map_pure, back, h [] [] [] [], Tree.replay]
    | succ n =>
      have e : scheduler root u = some b := by simp only [scheduler, h [] [] [] [], Tree.replay]
      simp only [Tree.erase, World.steps, Tree.out, e, map_bind]
      exact bind_congr fun y => ih y.1 n _ y.2 (h.batch _)
  | askPart i a k ih =>
    intro n u σ h
    simp only [Tree.erase, World.steps, Tree.out, map_bind]
    exact bind_congr fun y => ih y.1 n _ y.2 (h.part _)

end FlashProve.Posting
