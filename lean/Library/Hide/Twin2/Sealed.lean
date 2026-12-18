-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Sealed.lean: programs with salted commitments (HashCoreProof/ZK/Game) whose salts are drawn when they are first needed. The library's hop from real
hashing to labels (deferS) draws all salts before the program starts; here the same two runs are given with the salt of an index drawn at its commitment
(real hashing, kept for the opening) or at its opening (labels; each index opened once). Generic: no service, no prover.
-/
import HashCoreProof.ZK.DeferS
import Face.SimulatorFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.ZK Prob

variable {ι S α β : Type}

/-! ## 1. Real hashing, salts drawn at first use and kept -/

/-- The salts drawn so far. -/
abbrev Env (ι S : Type) : Type := ι → Option S

/-- The salt of an index: the one drawn, or a fresh one. -/
def pick [Fintype S] [Nonempty S] (K : Env ι S) (i : ι) : PMF S :=
  match K i with
  | some s => PMF.pure s
  | none => unif S

/-- The run with real hashing against a table. -/
def lrealK [Fintype S] [Nonempty S] : G ι S α → Env ι S → Ans → PMF (α × Env ι S × Ans)
  | .done a, K, T => PMF.pure (a, K, T)
  | .ask x k, K, T => (askL T x).bind fun z => lrealK (k z.1) K z.2
  | .sample b k, K, T => (unif (Fin (b + 1))).bind fun d => lrealK (k d) K T
  | .com i x k, K, T => (pick K i).bind fun s => (askL T (x s)).bind fun z => lrealK (k z.1) (Function.update K i (some s)) z.2
  | .opn i _ _ k, K, T => (pick K i).bind fun s => lrealK (k s) (Function.update K i (some s)) T
  | .set x d k, K, T => lrealK k K (G.prog T x d)

theorem ov_update {K : Env ι S} {i : ι} (h : K i = none) (τ : ι → S) (s : S) :
    ov K (Function.update τ i s) = ov (Function.update K i (some s)) τ := by
  funext j
  by_cases e : j = i
  · subst e; simp [ov, h]
  · simp [ov, Function.update_of_ne e]

theorem ov_known {K : Env ι S} {i : ι} {s : S} (h : K i = some s) (τ : ι → S) : ov K τ i = s := by simp [ov, h]

theorem update_known {K : Env ι S} {i : ι} {s : S} (h : K i = some s) : Function.update K i (some s) = K := by
  rw [← h]; exact Function.update_eq_self i K

variable [Fintype ι] [Fintype S] [Nonempty S]

/-- What reads the salt of one index, under uniform salts beyond those drawn. -/
theorem expect_pick (K : Env ι S) (i : ι) (Φ : S → (ι → S) → ℝ≥0∞) (Ψ : S → Env ι S → ℝ≥0∞)
    (h : ∀ s K', expect (unif (ι → S)) (fun τ => Φ s (ov K' τ)) = Ψ s K') :
    expect (unif (ι → S)) (fun τ => Φ (ov K τ i) (ov K τ)) = expect (pick K i) fun s => Ψ s (Function.update K i (some s)) := by
  unfold pick
  cases e : K i with
  | some s =>
    simp only [expect_pure, update_known e, ← h, ov_known e]
  | none =>
    rw [expect_resample i]
    refine expect_congr _ fun s => ?_
    rw [← h]
    refine expect_congr _ fun τ => ?_
    rw [ov_update e]
    simp [ov]

/-- **Real hashing: salts drawn before the start or at first use, one law of results.** -/
theorem expect_lrealK (f : α → ℝ≥0∞) : ∀ (g : G ι S α) (K : Env ι S) (T : Ans),
    expect (unif (ι → S)) (fun τ => expect (g.lreal (ov K τ) T) fun z => f z.1) = expect (lrealK g K T) fun z => f z.1
  | .done a, K, T => by simp [G.lreal, lrealK, expect_pure, expect_const]
  | .ask x k, K, T => by
    simp only [G.lreal, lrealK, expect_bind]
    rw [expect_comm]
    exact expect_congr _ fun z => expect_lrealK f (k z.1) K z.2
  | .sample b k, K, T => by
    simp only [G.lreal, lrealK, expect_bind]
    rw [expect_comm]
    exact expect_congr _ fun d => expect_lrealK f (k d) K T
  | .com i x k, K, T => by
    simp only [G.lreal, lrealK, expect_bind]
    refine expect_pick K i (fun s σ => expect (askL T (x s)) fun z => expect ((k z.1).lreal σ z.2) fun z => f z.1)
      (fun s K' => expect (askL T (x s)) fun z => expect (lrealK (k z.1) K' z.2) fun z => f z.1) fun s K' => ?_
    rw [expect_comm]
    exact expect_congr _ fun z => expect_lrealK f (k z.1) K' z.2
  | .opn i x l k, K, T => by
    simp only [G.lreal, lrealK, expect_bind]
    exact expect_pick K i (fun s σ => expect ((k s).lreal σ T) fun z => f z.1)
      (fun s K' => expect (lrealK (k s) K' T) fun z => f z.1) fun s K' => expect_lrealK f (k s) K' T
  | .set x d k, K, T => by
    simp only [G.lreal, lrealK]
    exact expect_lrealK f k K _

/-! ## 2. Labels, a fresh salt at each opening -/

/-- The run with labels. -/
def idealF : G ι S α → Ans → PMF (α × Ans)
  | .done a, T => PMF.pure (a, T)
  | .ask x k, T => (askL T x).bind fun z => idealF (k z.1) z.2
  | .sample b k, T => (unif (Fin (b + 1))).bind fun d => idealF (k d) T
  | .com _ _ k, T => (unif Digest).bind fun d => idealF (k d) T
  | .opn _ x l k, T => (unif S).bind fun s => idealF (k s) (G.prog T (x s) l)
  | .set x d k, T => idealF k (G.prog T x d)

/-- No index of U is opened, and none is opened twice. -/
def OpensOnce : G ι S α → Set ι → Prop
  | .done _, _ => True
  | .ask _ k, U => ∀ d, OpensOnce (k d) U
  | .sample _ k, U => ∀ d, OpensOnce (k d) U
  | .com _ _ k, U => ∀ d, OpensOnce (k d) U
  | .opn i _ _ k, U => i ∉ U ∧ ∀ s, OpensOnce (k s) (insert i U)
  | .set _ _ k, U => OpensOnce k U

omit [Fintype ι] [Fintype S] [Nonempty S] in
/-- The run with labels reads the salts of the indices that it opens. -/
theorem ideal_congr : ∀ (g : G ι S α) (U : Set ι) (σ σ' : ι → S) (T : Ans), OpensOnce g U → (∀ i, i ∉ U → σ i = σ' i) → g.ideal σ T = g.ideal σ' T
  | .done _, _, _, _, _, _, _ => rfl
  | .ask x k, U, σ, σ', T, h, e => by
    simp only [G.ideal]; exact congrArg _ (funext fun z => ideal_congr (k z.1) U σ σ' z.2 (h _) e)
  | .sample b k, U, σ, σ', T, h, e => by
    simp only [G.ideal]; exact congrArg _ (funext fun d => ideal_congr (k d) U σ σ' T (h _) e)
  | .com i x k, U, σ, σ', T, h, e => by
    simp only [G.ideal]; exact congrArg _ (funext fun d => ideal_congr (k d) U σ σ' T (h _) e)
  | .opn i x l k, U, σ, σ', T, h, e => by
    simp only [G.ideal, e i h.1]
    exact ideal_congr (k (σ' i)) (insert i U) σ σ' _ (h.2 _) fun j hj => e j fun m => hj (Set.mem_insert_of_mem _ m)
  | .set x d k, U, σ, σ', T, h, e => by
    simp only [G.ideal]; exact ideal_congr k U σ σ' _ h e

/-- **Labels: salts drawn before the start or at the opening, one law of results**, if no index is opened twice. -/
theorem expect_idealF (f : α → ℝ≥0∞) : ∀ (g : G ι S α) (U : Set ι) (T : Ans), OpensOnce g U →
    expect (unif (ι → S)) (fun σ => expect (g.ideal σ T) fun z => f z.1) = expect (idealF g T) fun z => f z.1
  | .done a, U, T, _ => by simp [G.ideal, idealF, expect_pure, expect_const]
  | .ask x k, U, T, h => by
    simp only [G.ideal, idealF, expect_bind]
    rw [expect_comm]
    exact expect_congr _ fun z => expect_idealF f (k z.1) U z.2 (h _)
  | .sample b k, U, T, h => by
    simp only [G.ideal, idealF, expect_bind]
    rw [expect_comm]
    exact expect_congr _ fun d => expect_idealF f (k d) U T (h _)
  | .com i x k, U, T, h => by
    simp only [G.ideal, idealF, expect_bind]
    rw [expect_comm]
    exact expect_congr _ fun d => expect_idealF f (k d) U T (h _)
  | .opn i x l k, U, T, h => by
    simp only [G.ideal, idealF, expect_bind]
    rw [expect_resample i]
    refine expect_congr _ fun s => ?_
    rw [← expect_idealF f (k s) (insert i U) _ (h.2 s)]
    refine expect_congr _ fun σ => ?_
    simp only [Function.update_self]
    rw [ideal_congr (k s) (insert i U) (Function.update σ i s) σ _ (h.2 s) fun j hj =>
      Function.update_of_ne (fun e : j = i => hj (by rw [e]; exact Set.mem_insert _ _)) _ _]
  | .set x d k, U, T, h => by
    simp only [G.ideal, idealF]
    exact expect_idealF f k U _ h

/-! ## 3. The hop -/

theorem expect_compl {γ : Type} (p : PMF γ) {f : γ → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) : expect p f + expect p (fun a => 1 - f a) = 1 := by
  exact (expect_add p _ _).symm.trans ((expect_congr p fun a => add_tsub_cancel_of_le (hf a)).trans (expect_const p 1))

/-- **Labels have at most the probabilities of real hashing**, but for the library's error (deferS), with the salts drawn when they are needed. -/
theorem idealF_le_lrealK {key : BitString → Option S} {g : G ι S α} {q n : ℕ} {T : Ans} (wf : WFS key g (fun _ => none) q) (once : OpensOnce g ∅)
    (small : Small key T n) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    (expect (idealF g T) fun z => f z.1) ≤ (expect (lrealK g (fun _ => none) T) fun z => f z.1) +
      (n + q + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
  have h := deferS wf small (fun a => 1 - f a) fun a => tsub_le_self
  have e : ∀ τ : ι → S, ov (fun _ => none) τ = τ := fun _ => rfl
  have real := expect_lrealK (fun a => 1 - f a) g (fun _ => none) T
  simp only [e] at real
  rw [real, expect_idealF (fun a => 1 - f a) g ∅ T once] at h
  have one := expect_compl (idealF g T) (f := fun z => f z.1) fun z => hf z.1
  have one' := expect_compl (lrealK g (fun _ => none) T) (f := fun z => f z.1) fun z => hf z.1
  have fin : (expect (idealF g T) fun z => 1 - f z.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self one)
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  calc _ = 1 := one
    _ = _ := one'.symm
    _ ≤ (expect (lrealK g (fun _ => none) T) fun z => f z.1) + ((expect (idealF g T) fun z => 1 - f z.1) +
        (n + q + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S)) := by gcongr
    _ = _ := by ring

/-! ## 4. Well-formed programs, with what holds at their end -/

/-- As WFS and OpensOnce together, with a condition on the result, the commitments, the opened indices and the questions left. -/
def WFP (key : BitString → Option S) : G ι S α → Coms ι S → Set ι → ℕ → (α → Coms ι S → Set ι → ℕ → Prop) → Prop
  | .done a, C, U, q, Q => Q a C U q
  | .ask x k, C, U, q, Q => (key x = none ∧ ∀ d, WFP key (k d) C U q Q) ∨ ∃ r, q = r + 1 ∧ ∀ d, WFP key (k d) C U r Q
  | .sample _ k, C, U, q, Q => ∀ d, WFP key (k d) C U q Q
  | .com i x k, C, U, q, Q => C i = none ∧ (∀ s, key (x s) = some s) ∧ ∀ d, WFP key (k d) (Function.update C i (some (x, d))) U q Q
  | .opn i x l k, C, U, q, Q => C i = some (x, l) ∧ i ∉ U ∧ ∀ s, WFP key (k s) C (insert i U) q Q
  | .set x _ k, C, U, q, Q => (key x = none ∧ WFP key k C U q Q) ∨ ∃ r, q = r + 1 ∧ WFP key k C U r Q

omit [Fintype ι] [Fintype S] [Nonempty S]
variable {key : BitString → Option S}

theorem WFP.bind {f : α → G ι S β} {R : β → Coms ι S → Set ι → ℕ → Prop} : ∀ {g : G ι S α} {C : Coms ι S} {U : Set ι} {q : ℕ}
    {Q : α → Coms ι S → Set ι → ℕ → Prop}, WFP key g C U q Q → (∀ a C U q, Q a C U q → WFP key (f a) C U q R) → WFP key (g.bind f) C U q R
  | .done _, _, _, _, _, h, k => k _ _ _ _ h
  | .ask _ _, _, _, _, _, h, k => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, fun d => (h' d).bind k⟩
    · exact .inr ⟨r, e, fun d => (h d).bind k⟩
  | .sample _ _, _, _, _, _, h, k => fun d => (h d).bind k
  | .com _ _ _, _, _, _, _, h, k => ⟨h.1, h.2.1, fun d => (h.2.2 d).bind k⟩
  | .opn _ _ _ _, _, _, _, _, h, k => ⟨h.1, h.2.1, fun s => (h.2.2 s).bind k⟩
  | .set _ _ _, _, _, _, _, h, k => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, h'.bind k⟩
    · exact .inr ⟨r, e, h.bind k⟩

theorem WFP.imp {Q R : α → Coms ι S → Set ι → ℕ → Prop} (k : ∀ a C U q, Q a C U q → R a C U q) : ∀ {g : G ι S α} {C : Coms ι S} {U : Set ι} {q : ℕ},
    WFP key g C U q Q → WFP key g C U q R
  | .done _, _, _, _, h => k _ _ _ _ h
  | .ask _ _, _, _, _, h => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, fun d => (h' d).imp k⟩
    · exact .inr ⟨r, e, fun d => (h d).imp k⟩
  | .sample _ _, _, _, _, h => fun d => (h d).imp k
  | .com _ _ _, _, _, _, h => ⟨h.1, h.2.1, fun d => (h.2.2 d).imp k⟩
  | .opn _ _ _ _, _, _, _, h => ⟨h.1, h.2.1, fun s => (h.2.2 s).imp k⟩
  | .set _ _ _, _, _, _, h => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, h'.imp k⟩
    · exact .inr ⟨r, e, h.imp k⟩

theorem WFP.wfs {Q : α → Coms ι S → Set ι → ℕ → Prop} : ∀ {g : G ι S α} {C : Coms ι S} {U : Set ι} {q : ℕ}, WFP key g C U q Q → WFS key g C q
  | .done _, _, _, _, _ => trivial
  | .ask _ _, _, _, _, h => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, fun d => (h' d).wfs⟩
    · exact .inr ⟨r, e, fun d => (h d).wfs⟩
  | .sample _ _, _, _, _, h => fun d => (h d).wfs
  | .com _ _ _, _, _, _, h => ⟨h.1, h.2.1, fun d => (h.2.2 d).wfs⟩
  | .opn _ _ _ _, _, _, _, h => ⟨h.1, fun s => (h.2.2 s).wfs⟩
  | .set _ _ _, _, _, _, h => by
    rcases h with ⟨h, h'⟩ | ⟨r, e, h⟩
    · exact .inl ⟨h, h'.wfs⟩
    · exact .inr ⟨r, e, h.wfs⟩

theorem WFP.once {Q : α → Coms ι S → Set ι → ℕ → Prop} : ∀ {g : G ι S α} {C : Coms ι S} {U : Set ι} {q : ℕ}, WFP key g C U q Q → OpensOnce g U
  | .done _, _, _, _, _ => trivial
  | .ask _ _, _, _, _, h => by
    rcases h with ⟨-, h'⟩ | ⟨r, -, h⟩
    · exact fun d => (h' d).once
    · exact fun d => (h d).once
  | .sample _ _, _, _, _, h => fun d => (h d).once
  | .com _ _ _, _, _, _, h => fun d => (h.2.2 d).once
  | .opn _ _ _ _, _, _, _, h => ⟨h.2.1, fun s => (h.2.2 s).once⟩
  | .set _ _ _, _, _, _, h => by
    rcases h with ⟨-, h'⟩ | ⟨r, -, h⟩
    · exact h'.once
    · exact h.once

/-- An oracle algorithm of at most c questions, each counted. -/
theorem WFP.emb {Q : α → Coms ι S → Set ι → ℕ → Prop} {P : α → Prop} {C : Coms ι S} {U : Set ι} : ∀ (a : ROA α) (c q : ℕ), a.QueryBound c → a.Always P →
    (∀ r, P r → ∀ q', q ≤ q' + c → Q r C U q') → c ≤ q → WFP key (G.emb a) C U q Q
  | .done r, c, q, _, p, h, _ => h r p q (Nat.le_add_right _ _)
  | .query x k, 0, q, b, _, _, _ => b.elim
  | .query x k, c + 1, q, b, p, h, le => .inr ⟨q - 1, by omega, fun d => WFP.emb (k d) c (q - 1) (b d) (p d) (fun r pr q' hq => h r pr q' (by omega)) (by omega)⟩
  | .sample _ k, c, q, b, p, h, le => fun d => WFP.emb (k d) c q (b d) (p d) h le

/-- An oracle algorithm none of whose questions holds a salt. -/
theorem WFP.quiet {Q : α → Coms ι S → Set ι → ℕ → Prop} {P : α → Prop} {C : Coms ι S} {U : Set ι} {q : ℕ} : ∀ (a : ROA α), a.AsksOnly (key · = none) → a.Always P →
    (∀ r, P r → Q r C U q) → WFP key (G.emb a) C U q Q
  | .done r, _, p, h => h r p
  | .query x k, b, p, h => .inl ⟨b.1, fun d => WFP.quiet (k d) (b.2 d) (p d) h⟩
  | .sample _ k, b, p, h => fun d => WFP.quiet (k d) (b d) (p d) h

end FlashProve.Compiler.Twin2
