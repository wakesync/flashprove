-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Unfolded
import Proofs.Serves.Renewals

/-! Turns as batches of the service that makes all openings. The nonce of a client's request codes its score and its slot. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Hand
open Statements Proofs.Prover

abbrev Seen : Type := List (ℕ × ProofRequest)
/-- The shown requests, and the bits at opened slots. -/
abbrev Shows : Type := Seen × List (ℕ × ℕ)
def classesOf (r : ClientRequest) : List ℕ := [r.nonce.unpair.1]
def ask (m : ProofRequest × ℕ) : ClientRequest := ⟨m.1.prompt, m.1.output, m.1.score.pair m.2⟩
def members (shown : Seen) (requests : List ProofRequest) : List (ClientRequest × Bool) := requests.zipIdx.map fun m => (ask m, decide (m.swap ∈ shown))
/-- The shown requests in the order of their slots. -/
def marked (shown : Seen) : List (ProofRequest × ℕ) := Classical.epsilon fun l => l.Pairwise (·.2 < ·.2) ∧ ∀ m, m ∈ l ↔ m.swap ∈ shown
def slotOf (r : ClientRequest) : ℕ := r.nonce.unpair.2
def ownOf {α : Type} (l : List (ClientRequest × α)) (i : ℕ) : Option α := (l.find? (slotOf ·.1 = i)).map (·.2)
/-- All slots that are opened, with their bits. -/
def bitsOf (s : Shows) : List (ℕ × ℕ) := s.1.map (fun x => (x.1, x.2.bits)) ++ s.2

section
variable {shown : Seen} {requests : List ProofRequest} (placed : ∀ i r, (i, r) ∈ shown → requests[i]? = some r)
include placed

theorem marked_eq : marked shown = requests.zipIdx.filter fun m => decide (m.swap ∈ shown) := by
  have k : (requests.zipIdx.filter fun m => decide (m.swap ∈ shown)).Pairwise (·.2 < ·.2) ∧ ∀ m, m ∈ (requests.zipIdx.filter fun m => decide (m.swap ∈ shown)) ↔ m.swap ∈ shown := by
    refine ⟨.filter _ (List.pairwise_map.1 (by rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range')), fun m => ?_⟩
    rw [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun u => List.mem_zipIdx_iff_getElem?.2 (placed _ _ u)
  have e := Classical.epsilon_spec (p := fun l : List (ProofRequest × ℕ) => l.Pairwise (·.2 < ·.2) ∧ ∀ m, m ∈ l ↔ m.swap ∈ shown) ⟨_, k⟩
  refine List.Perm.eq_of_pairwise (le := fun a b : ProofRequest × ℕ => a.2 < b.2) (fun _ _ _ _ a b => (lt_asymm a b).elim) e.1 k.1 ?_
  refine (List.perm_ext_iff_of_nodup (e.1.imp fun u v => ?_) (k.1.imp fun u v => ?_)).2 fun m => (e.2 m).trans (k.2 m).symm <;> exact lt_irrefl _ (v ▸ u)

theorem mem_marked {m} : m ∈ marked shown ↔ m.swap ∈ shown := by
  rw [marked_eq placed, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun u => List.mem_zipIdx_iff_getElem?.2 (placed _ _ u)

theorem filter_members {α : Type} (f : ClientRequest → ℕ → α) :
    ((members shown requests).zipIdx.filter (·.1.2)).map (fun m => f m.1.1 m.2) = (marked shown).map fun m => f (ask m) m.2 := by
  rw [show (members shown requests).zipIdx = requests.zipIdx.map fun m => ((ask m, decide (m.swap ∈ shown)), m.2) from
    List.ext_getElem (by simp [members]) fun _ _ _ => by simp [members], List.filter_map, List.map_map, marked_eq placed]
  rfl

theorem corrupted_members {M : Type} (p : M) : Batch.corrupted ⟨p, members shown requests⟩ = (marked shown).map ask := by
  rw [Batch.corrupted, members, List.filter_map, List.map_map, marked_eq placed]; rfl

theorem ownOf_eq {α : Type} (g : ℕ → α) {x} (m : x ∈ shown) : ownOf ((marked shown).map fun m => (ask m, g m.2)) x.1 = some (g x.1) := by
  rw [ownOf, List.find?_map]
  cases e : List.find? _ (marked shown) with
  | none => simpa [slotOf, ask] using List.find?_eq_none.1 e x.swap ((mem_marked placed).2 m)
  | some y => simpa [slotOf, ask] using congrArg g (show y.2 = x.1 by simpa [slotOf, ask] using List.find?_some e)
end

variable {P : HolographicProtocol}

/-- What the service admits, in the terms of the protocol. -/
structure Fair (x : P.Secrets) (p : P.BatchLayout) (s : Shows) (requests : List ProofRequest) : Prop where
  admitted : P.Admitted p (requests.zipIdx.map ask)
  valid : ∀ r ∈ requests, P.ValidOutput x.1 (r.score :: r.prompt) r.output ∨ r.score = 0 ∧ ∀ c, ¬ P.ValidOutput x.1 (c :: r.prompt) r.output
  placed : ∀ i r, (i, r) ∈ s.1 → requests[i]? = some r
  shown : ∀ i r, (i, r) ∈ s.1 → P.ValidOutput x.1 (r.score :: r.prompt) r.output
  right : ∀ i b, (i, b) ∈ bitsOf s → i < P.maxBatchSize p ∧ P.bitsAt p x.1 x.2 (requests.map fun r => (r.score :: r.prompt, r.output)) i = b

variable {H : HonestProvers P} (classes : H.scoresToTry = classesOf) {x : P.Secrets} {p shown requests}

theorem members_fst {shown} : (members shown requests).map (·.1) = requests.zipIdx.map ask := List.map_map

include classes
theorem score_ask {w} {m : ProofRequest × ℕ} (ok : P.ValidOutput w (m.1.score :: m.1.prompt) m.1.output) : H.score w (ask m) = some m.1.score := by
  simp [HonestProvers.score, classes, classesOf, ask, ok]

theorem Fair.scored (k : Fair x p shown requests) : H.scored x.1 (requests.zipIdx.map ask) = requests.map fun r => (r.score :: r.prompt, r.output) := by
  rw [HonestProvers.scored, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 requests, List.map_map]
  refine List.map_congr_left fun m u => ?_
  obtain a | ⟨a, b⟩ := k.valid _ (List.fst_mem_of_mem_zipIdx u)
  · simp only [Function.comp, score_ask classes a]; rfl
  · simp [HonestProvers.score, classes, classesOf, ask, a, b]

omit classes
def kind {α : Type} (y : Option α) : Turn := y.elim .renewal fun _ => .batch

theorem allows {α β : Type} {bound : ChosenProofBound} {l : List (Option α)} {y} (f : α → β) (k : bound.Admits l y) : bound.Allows (l.map kind) (y.map f) := by
  obtain _ | y := y
  · refine lt_of_eq_of_lt ?_ k
    rw [List.count, List.countP_map]
    exact List.countP_congr fun | none, _ => by simp [kind] | some _, _ => by simp [kind]
  · refine lt_of_le_of_lt (List.count_le_length.trans (le_of_eq ?_)) k
    simp only [List.rtakeWhile, List.length_reverse, ← List.map_reverse, List.takeWhile_map, List.length_map]
    congr 2; funext y; cases y <;> simp [kind]

theorem keys_eq {I : KeyedIOP ProverDescription} {spec test h keys} (e : (I.forSpec spec test).index.evaluate h = some keys) (p) : (keys.2 p).1 = (p, (I.iop.indexer.underOverride workFallback).evaluate h p) := by
  rw [index_unfolded] at e
  replace e := (DeterministicAlgorithm.evaluate_bind ..).symm.trans e
  cases t : test.evaluate h <;> rw [t] at e
  · cases e
  · replace e := (evaluate_workRuled ..).symm.trans e
    iterate 3 replace e := (DeterministicAlgorithm.evaluate_bind ..).symm.trans e
    rw [evaluate_workRuled]; cases e; rfl

end Proofs.Core.Hand
