-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsRender.lean: what a proof shows, as a function of its moves, salts and labels; it reads salts at opened places and shown labels only.
About definitions, not programs.
-/
import Hide.Twin2.HitsProof
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr
variable {Name α A : Type}

variable [DecidableEq Name]

/-- The shown entries of a proof's trees, from the moves. -/
def nowOf (ω : A → Digest) (i : Ad → A) (moves : List (Move Name)) (σ : ℕ → ℕ → Bytes) : List (BitString × Digest) :=
  (oraclesOf moves).zipIdx.flatMap fun o => ((TL.of ω i o.2).now o.1.2 (leavesAt moves o.1.1 (σ o.2)) (opened moves o.1.1)).map (·.2)

theorem treesNow_eq (ω : A → Digest) (i : Ad → A) {τ : Tosses} {given : Oracles Name} {s : Strategy Name α} (regular : s.Regular (given.map fun o => (o.1, o.2.1)) 0) :
    treesNow ω i (s.play τ given [] []).moves (s.play τ given [] []).sent = nowOf ω i (s.play τ given [] []).moves (saltsOf (s.play τ given [] []).sent) := by
  rw [nowOf, ← play_sent τ given s [] [] rfl, List.zipIdx_map, List.flatMap_map, treesNow]
  refine List.flatMap_congr fun o m => ?_
  have e := List.mem_zipIdx_iff_getElem?.1 m
  rw [now_leavesAt regular _ (.inl (List.mem_of_getElem? e)), ← show saltsOf (s.play τ given [] []).sent o.2 = fun place => (o.1.2.2 place).1 from funext fun place => by rw [saltsOf, e]; rfl]
  rfl

/-- All that a proof shows: its bytes, the questions of its transcript, the shown entries of its trees. -/
def proofOf (ω : A → Digest) (i : Ad → A) (σ : ℕ → ℕ → Bytes) (label : String) (statement : Bytes) (moves : List (Move Name)) (seen : List (Name × Shown)) : Bytes × List (BitString × Digest) :=
  let replay := labRun ω (attemptA i (showsAt ω i σ) label statement moves seen)
  (replay.1, replay.2.map (·.2) ++ nowOf ω i moves σ)

/-- **It reads states, cells, tries, and of each tree the shown labels and the salts of opened leaves.** -/
theorem proofOf_congr {ω ω' : A → Digest} {i : Ad → A} {σ σ' : ℕ → ℕ → Bytes} (label : String) (statement : Bytes) {moves : List (Move Name)} {seen seen' : List (Name × Shown)}
    (states : ∀ a, (∀ k (l : Loc), a ≠ l.ad k) → ω' (i a) = ω (i a)) (given : List.Forall₂ (fun a b => a.1 = b.1 ∧ SameAt moves a.1 a.2 b.2) seen seen')
    (own : ∀ k, ∀ s ∈ pubOf moves k, (∀ l, Seen s.1 s.2 l → ω (i (l.ad k)) = ω' (i (l.ad k))) ∧ (s.1.rule.saltLength ≠ 0 → ∀ p ∈ s.2, σ k p = σ' k p)) :
    proofOf ω i σ label statement moves seen = proofOf ω' i σ' label statement moves seen' := by
  have own := fun (o : (Name × TreeShape) × ℕ) (m : o ∈ (oraclesOf moves).zipIdx) => own o.2 (o.1.2, opened moves o.1.1) (by rw [pubOf, List.mem_zipIdx_iff_getElem?.1 m]; rfl)
  have lab := fun o m l (z : Seen _ _ l) => (TL.at_of ω i _ l).trans (((own o m).1 l z).trans (TL.at_of ω' i _ l).symm)
  simp only [proofOf]
  rw [attempt_blind (shows' := showsAt ω' i σ') states label statement moves given fun o m => shown_same (lab o m) (own o m).2]
  refine congrArg (fun x => (_, _ ++ x)) (List.flatMap_congr fun o m => congrArg _ ?_)
  exact (TL.now_seen (lab o m) _).trans (now_salts _ _ fun p mp _ => ⟨rfl, fun z => (own o m).2 z p mp⟩)

theorem sameAt_refl (moves : List (Move Name)) (seen : List (Name × Shown)) : List.Forall₂ (fun a b => a.1 = b.1 ∧ SameAt moves a.1 a.2 b.2) seen seen :=
  List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

/-- A regular play opens the oracles that it sent inside their leaves. -/
theorem opened_inside {τ : Tosses} {given : Oracles Name} {s : Strategy Name α} (regular : s.Regular (given.map fun o => (o.1, o.2.1)) 0) :
    ∀ o ∈ (s.play τ given [] []).sent, ∀ p ∈ opened (s.play τ given [] []).moves o.1, p < o.2.1.leaves := by
  have key : ∀ (s : Strategy Name α) moves (sent : Oracles Name) taken, s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken →
      (∀ n, ∀ p ∈ opened moves n, ∃ o ∈ (sent.reverse ++ given).lookup n, p < o.1.leaves) →
      ∀ n, ∀ p ∈ opened (s.play τ given moves sent).moves n, ∃ o ∈ ((s.play τ given moves sent).sent.reverse ++ given).lookup n, p < o.1.leaves := by
    intro s
    induction s with
    | done => exact fun _ _ _ _ h => h
    | message _ _ ih => exact fun _ _ _ r h => ih _ _ _ r (by simpa [opened] using h)
    | work _ _ ih => exact fun _ _ _ r h => ih _ _ _ _ r.2 (by simpa [opened] using h)
    | coins _ _ ih => exact fun _ _ _ r h => ih _ _ _ _ (r.2 _ (Twin.coins_values ..)) (by simpa [opened] using h)
    | draw _ _ ih => exact fun _ _ _ r h => ih _ _ _ _ (r.2.2 _ (Twin.coins_values ..)) (by simpa [opened] using h)
    | answer names places _ _ ih =>
      refine fun moves sent _ r h => ih _ _ _ r.2 fun n p m => ?_
      simp only [opened, List.flatMap_append, List.toFinset_append, Finset.mem_union, List.flatMap_singleton, List.mem_toFinset (a := p) (l := ite _ _ _)] at m
      refine m.elim (h n p) fun m => ?_
      split_ifs at m with c
      · obtain ⟨shape, a, b⟩ := r.1 n c
        rw [Option.mem_def, lookup_shape, Option.map_eq_some_iff] at a
        obtain ⟨o, a, rfl⟩ := a
        exact ⟨o, a, b p m⟩
      · cases m
    | oracle name shape leaves next ih =>
      refine fun moves sent _ r h => ih _ _ 0 (by simpa using r.2.2) fun n p m => ?_
      obtain ⟨o, a, b⟩ := h n p (by simpa [opened] using m)
      have other : n ≠ name := fun same => by have := r.1; rw [lookup_shape, ← same, Option.mem_def.1 a] at this; cases this
      exact ⟨o, by simpa [List.lookup_cons, beq_false_of_ne other] using a, b⟩
  intro o m p hp
  obtain ⟨o', a, b⟩ := key s [] [] 0 regular (by simp [opened]) o.1 p hp
  rw [Option.mem_def, (names_nodup τ given s [] [] 0 regular nofun).1 o m] at a
  cases a; exact b

omit [DecidableEq Name] in
theorem saltsOf_sentAll {l : List (ℕ × ℕ)} (σ : ℕ × ℕ → Bytes) {sent : Oracles Name} {k p : ℕ} {o} (h : o ∈ sent[k]?) (m : (k, p) ∈ l) (z : o.2.1.rule.saltLength ≠ 0) (lt : p < o.2.1.leaves) :
    saltsOf (sentAll l σ sent) k p = σ (k, p) := by
  simp [saltsOf, sentAll_get, Option.mem_def.1 h, saltsAt, m, z, lt]

theorem mem_treeKeys {n k p : ℕ} (a : k < n) (b : p < 2 ^ 40) : (k, p) ∈ treeKeys n := List.mem_product.2 ⟨List.mem_range.2 a, List.mem_range.2 b⟩

end FlashProve.Compiler.Twin
