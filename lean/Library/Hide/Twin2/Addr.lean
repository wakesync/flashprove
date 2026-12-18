-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Addr.lean: addressed algorithms: deterministic oracle algorithms whose queries bear addresses. Three ways to answer them:
lazyRun, the hash sampled as it is asked, by input; addrRun, labels sampled as they are asked, by address; labRun, labels drawn at once.
- lazy_addr: lazyRun and addrRun give the same average of anything that vanishes off Good logs. A log is Good if each query repeats an address
  with its input, or is new in both (its input isn't in the table).
No bound on programs.
-/
import HashCoreProof.ZK.Lazy

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open Prob VerifiableInference HashCore.ZK

variable {A α β : Type}

/-- An algorithm whose queries bear addresses. -/
inductive Addr (A α : Type) : Type
  | done (result : α)
  | query (address : A) (input : BitString) (next : Digest → Addr A α)

namespace Addr

def bind : Addr A α → (α → Addr A β) → Addr A β
  | done r, k => k r
  | query a x next, k => query a x fun d => (next d).bind k

instance : Monad (Addr A) where
  pure := done
  bind := bind

theorem bind_eq (p : Addr A α) (k : α → Addr A β) : p >>= k = p.bind k := rfl

theorem bind_assoc {γ : Type} (k : α → Addr A β) (k' : β → Addr A γ) : ∀ p : Addr A α, (p.bind k).bind k' = p.bind fun r => (k r).bind k'
  | done _ => rfl
  | query a x next => by simp only [bind, bind_assoc k k']

theorem bind_done : ∀ p : Addr A α, p.bind done = p
  | done _ => rfl
  | query a x next => by simp only [bind, bind_done]

/-- Without the addresses. -/
def forget : Addr A α → DeterministicOracleAlgorithm α
  | done r => .done r
  | query _ x next => .query x fun d => (next d).forget

/-- One query: address, input, answer. -/
abbrev Entry (A : Type) : Type := A × BitString × Digest
/-- The result and the log. -/
abbrev Out (A α : Type) : Type := α × List (Entry A)

def cons (e : Entry A) (o : Out A α) : Out A α := (o.1, e :: o.2)

/-- The table after a log. -/
def after (T : Ans) : List (Entry A) → Ans
  | [] => T
  | (_, x, d) :: l => after (Function.update T x (some d)) l

/-- The hash sampled as it is asked. -/
def lazyRun : Addr A α → Ans → PMF (Out A α)
  | done r, _ => PMF.pure (r, [])
  | query a x next, T => (askL T x).bind fun z => (lazyRun (next z.1) z.2).map (cons (a, x, z.1))

/-- One label: the known one, or a uniform one, which is kept. -/
def label (W : A → Option Digest) (a : A) : PMF (Digest × (A → Option Digest)) :=
  match W a with
  | some d => PMF.pure (d, W)
  | none => (unif Digest).map fun d => (d, Function.update W a (some d))

/-- Labels sampled as they are asked. -/
def addrRun : Addr A α → (A → Option Digest) → PMF (Out A α)
  | done r, _ => PMF.pure (r, [])
  | query a x next, W => (label W a).bind fun z => (addrRun (next z.1) z.2).map (cons (a, x, z.1))

/-- The run at given labels. -/
def labRun (ω : A → Digest) : Addr A α → Out A α
  | done r => (r, [])
  | query a x next => cons (a, x, ω a) (labRun ω (next (ω a)))

/-- Each query repeats an address with its input, or is new in both: its input isn't in the table. J holds the inputs known so far. -/
def Good (J : A → Option BitString) (T : Ans) : List (Entry A) → Prop
  | [] => True
  | (a, x, d) :: l => (J a = some x ∧ Good J T l) ∨
      (J a = none ∧ T x = none ∧ Good (Function.update J a (some x)) (Function.update T x (some d)) l)

/-- The table holds the known labels at the known inputs. -/
structure Inv (J : A → Option BitString) (T : Ans) (W : A → Option Digest) : Prop where
  some : ∀ a x, J a = .some x → ∃ d, T x = .some d ∧ W a = .some d
  none : ∀ a, J a = .none → W a = .none

theorem Inv.new {J : A → Option BitString} {T : Ans} {W : A → Option Digest} (h : Inv J T W) {a : A} {x : BitString} (hJ : J a = .none)
    (hT : T x = .none) (d : Digest) :
    Inv (Function.update J a (.some x)) (Function.update T x (.some d)) (Function.update W a (.some d)) := by
  refine ⟨fun b y e => ?_, fun b e => ?_⟩
  · by_cases hb : b = a
    · subst hb
      rw [Function.update_self] at e
      cases e
      exact ⟨d, Function.update_self .., Function.update_self ..⟩
    · rw [Function.update_of_ne hb] at e
      obtain ⟨d', h1, h2⟩ := h.some b y e
      have hy : y ≠ x := fun q => by rw [q, hT] at h1; cases h1
      exact ⟨d', by rw [Function.update_of_ne hy]; exact h1, by rw [Function.update_of_ne hb]; exact h2⟩
  · by_cases hb : b = a
    · subst hb; rw [Function.update_self] at e; cases e
    · rw [Function.update_of_ne hb] at e ⊢
      exact h.none b e

/-- **By input or by address: one average on good logs.** -/
theorem lazy_addr : ∀ (p : Addr A α) (J : A → Option BitString) (T : Ans) (W : A → Option Digest), Inv J T W →
    ∀ f : Out A α → ℝ≥0∞, (∀ o, f o ≠ 0 → Good J T o.2) → expect (lazyRun p T) f = expect (addrRun p W) f
  | done r, J, T, W, _, f, _ => rfl
  | query a x next, J, T, W, inv, f, hf => by
    simp only [lazyRun, addrRun, expect_bind, expect_map]
    cases hJ : J a with
    | some y =>
      by_cases hy : y = x
      · subst hy
        obtain ⟨d, h1, h2⟩ := inv.some a y hJ
        simp only [askL, label, h1, h2, expect_pure]
        refine lazy_addr (next d) J T W inv _ fun o ho => ?_
        rcases hf _ ho with ⟨-, g⟩ | ⟨g, -⟩
        · exact g
        · rw [hJ] at g; cases g
      · have z : ∀ d (o : Out A α), f (cons (a, x, d) o) = 0 := fun d o => by
          by_contra ne
          rcases hf _ ne with ⟨g, -⟩ | ⟨g, -⟩
          · rw [hJ] at g; exact hy (Option.some.inj g)
          · rw [hJ] at g; cases g
        simp only [z, expect_zero]
    | none =>
      cases hT : T x with
      | some d₀ =>
        have z : ∀ d (o : Out A α), f (cons (a, x, d) o) = 0 := fun d o => by
          by_contra ne
          rcases hf _ ne with ⟨g, -⟩ | ⟨-, g, -⟩
          · rw [hJ] at g; cases g
          · rw [hT] at g; cases g
        simp only [z, expect_zero]
      | none =>
        simp only [askL, label, hT, inv.none a hJ, expect_map]
        refine expect_congr _ fun d => lazy_addr (next d) _ _ _ (inv.new hJ hT d) _ fun o ho => ?_
        rcases hf _ ho with ⟨g, -⟩ | ⟨-, -, g⟩
        · rw [hJ] at g; cases g
        · exact g

/-! ## Labels drawn at once -/

/-- The labels ω but for the known ones. -/
def lay (W : A → Option Digest) (ω : A → Digest) : A → Digest := fun a => (W a).getD (ω a)

/-- A uniform label written over uniform labels. -/
theorem unif_update' {D : Type} [Fintype D] [Nonempty D] [Fintype A] (a : A) (F : D → (A → D) → ℝ≥0∞) :
    expect (unif D) (fun d => expect (unif (A → D)) fun ω => F d (Function.update ω a d)) =
      expect (unif (A → D)) fun ω => F (ω a) ω := by
  let e : D × (A → D) ≃ D × (A → D) :=
    { toFun := fun z => (z.2 a, Function.update z.2 a z.1)
      invFun := fun z => (z.2 a, Function.update z.2 a z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have s : ∑ z : D × (A → D), F z.1 (Function.update z.2 a z.1) = ∑ z : D × (A → D), F (z.2 a) z.2 :=
    Fintype.sum_equiv e _ _ fun z => by simp [e]
  have c0 : (Fintype.card D : ℝ≥0∞) ≠ 0 := by simp
  have c1 : (Fintype.card D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [expect_fintype, unif, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 1
  rw [Fintype.sum_prod_type] at s
  rw [s, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]

theorem unif_update [Fintype A] (a : A) (F : Digest → (A → Digest) → ℝ≥0∞) :
    expect (unif Digest) (fun d => expect (unif (A → Digest)) fun ω => F d (Function.update ω a d)) =
      expect (unif (A → Digest)) fun ω => F (ω a) ω := unif_update' a F

/-! ## Labels on a finite set of addresses -/

/-- Uniform labels on S, a fixed one elsewhere. -/
def labLaw (S : Finset A) : PMF (A → Digest) :=
  (unif (S → Digest)).map fun ω a => if h : a ∈ S then ω ⟨a, h⟩ else fun _ => false

theorem labLaw_update {S : Finset A} {a : A} (ha : a ∈ S) (F : Digest → (A → Digest) → ℝ≥0∞) :
    expect (unif Digest) (fun d => expect (labLaw S) fun ω => F d (Function.update ω a d)) =
      expect (labLaw S) fun ω => F (ω a) ω := by
  unfold labLaw
  simp only [expect_map]
  have e : ∀ (ω : S → Digest) (d : Digest), Function.update (fun b => if h : b ∈ S then ω ⟨b, h⟩ else fun _ => false) a d =
      fun b => if h : b ∈ S then Function.update ω ⟨a, ha⟩ d ⟨b, h⟩ else fun _ => false := fun ω d => by
    funext b
    by_cases hb : b = a
    · subst hb; simp [ha]
    · have hb' : ∀ h : b ∈ S, (⟨b, h⟩ : S) ≠ ⟨a, ha⟩ := fun h q => hb (congrArg Subtype.val q)
      by_cases h : b ∈ S
      · simp [Function.update_of_ne hb, h, Function.update_of_ne (hb' h)]
      · simp [Function.update_of_ne hb, h]
  simp only [e]
  have := unif_update' (⟨a, ha⟩ : S) fun d (ω : S → Digest) => F d fun b => if h : b ∈ S then ω ⟨b, h⟩ else fun _ => false
  simp only [dif_pos ha]
  convert this

/-- The log stays inside S and the known labels. -/
def Inside (S : Finset A) (W : A → Option Digest) (l : List (Entry A)) : Prop := ∀ e ∈ l, e.1 ∈ S ∨ W e.1 ≠ none

theorem addr_labS (S : Finset A) : ∀ (p : Addr A α) (W : A → Option Digest) (f : Out A α → ℝ≥0∞),
    (∀ o, f o ≠ 0 → Inside S W o.2) → expect (addrRun p W) f = expect (labLaw S) fun ω => f (labRun (lay W ω) p)
  | done r, W, f, _ => by simp only [addrRun, labRun, expect_pure, expect_const]
  | query a x next, W, f, hf => by
    simp only [addrRun, expect_bind, expect_map, labRun]
    unfold label
    cases hW : W a with
    | some d =>
      have e : ∀ ω, lay W ω a = d := fun ω => by simp [lay, hW]
      simp only [expect_pure, e]
      exact addr_labS S (next d) W _ fun o ho e' he' => hf _ ho e' (List.mem_cons_of_mem _ he')
    | none =>
      have e : ∀ ω, lay W ω a = ω a := fun ω => by simp [lay, hW]
      have u : ∀ d (ω : A → Digest), lay (Function.update W a (some d)) ω = lay W (Function.update ω a d) := fun d ω => by
        funext b
        by_cases hb : b = a
        · subst hb; simp [lay, hW]
        · simp [lay, Function.update_of_ne hb]
      by_cases ha : a ∈ S
      · have ih : ∀ d, expect (addrRun (next d) (Function.update W a (some d))) (fun o => f (cons (a, x, d) o)) =
            expect (labLaw S) fun ω => f (cons (a, x, d) (labRun (lay (Function.update W a (some d)) ω) (next d))) := fun d =>
          addr_labS S (next d) _ _ fun o ho e' he' => (hf _ ho e' (List.mem_cons_of_mem _ he')).imp id fun n q => by
            by_cases hb : e'.1 = a
            · rw [hb, Function.update_self] at q; cases q
            · rw [Function.update_of_ne hb] at q; exact n q
        simp only [expect_map, ih, e, u]
        exact labLaw_update ha fun d ω => f (cons (a, x, d) (labRun (lay W ω) (next d)))
      · have z : ∀ d (o : Out A α), f (cons (a, x, d) o) = 0 := fun d o => by
          by_contra ne
          rcases hf _ ne (a, x, d) List.mem_cons_self with h | h
          · exact ha h
          · exact h hW
        simp only [z, expect_zero]

/-- **A file written lazily against its rendering at uniform labels on S**, for anything that vanishes off good logs inside S. -/
theorem lazy_labS (S : Finset A) (p : Addr A α) {J : A → Option BitString} {T : Ans} {W : A → Option Digest} (inv : Inv J T W)
    (f : Out A α → ℝ≥0∞) (hf : ∀ o, f o ≠ 0 → Good J T o.2 ∧ Inside S W o.2) :
    expect (lazyRun p T) f = expect (labLaw S) fun ω => f (labRun (lay W ω) p) := by
  rw [lazy_addr p J T W inv f fun o ho => (hf o ho).1, addr_labS S p W f fun o ho => (hf o ho).2]

/-- The rendering, aborted off good logs inside S. -/
def rendered (S : Finset A) (J : A → Option BitString) (T : Ans) (W : A → Option Digest) (p : Addr A α) : PMF (Option (Out A α)) :=
  (labLaw S).map fun ω =>
    if Good J T (labRun (lay W ω) p).2 ∧ Inside S W (labRun (lay W ω) p).2 then some (labRun (lay W ω) p) else none

/-- **It lies under the lazy run.** -/
theorem rendered_under (S : Finset A) (p : Addr A α) {J : A → Option BitString} {T : Ans} {W : A → Option Digest} (inv : Inv J T W)
    (o : Out A α) : rendered S J T W p (some o) ≤ lazyRun p T o := by
  have pt : ∀ {γ : Type} (q : PMF γ) (x : γ), expect q (fun y => if y = x then 1 else 0) = q x := fun q x => by
    unfold expect
    rw [tsum_eq_single x fun y hy => by simp [hy]]
    simp
  rw [← pt (rendered S J T W p) (some o), rendered, expect_map]
  by_cases g : Good J T o.2 ∧ Inside S W o.2
  · rw [← pt (lazyRun p T) o, lazy_labS S p inv _ fun o' ho' => by
      have : o' = o := by by_contra n; exact ho' (if_neg n)
      rw [this]; exact g]
    refine expect_mono _ fun ω => ?_
    by_cases e : (if Good J T (labRun (lay W ω) p).2 ∧ Inside S W (labRun (lay W ω) p).2 then some (labRun (lay W ω) p) else none) = some o
    · have r : labRun (lay W ω) p = o := by
        split_ifs at e
        exact Option.some.inj e
      rw [if_pos r]
      split_ifs <;> simp
    · refine (le_of_eq (if_neg e)).trans bot_le
  · skip
    refine (le_of_eq ((expect_congr _ fun ω => ?_).trans (expect_zero _)) : _ ≤ (0 : ℝ≥0∞)).trans bot_le
    refine if_neg fun e => ?_
    split_ifs at e with h
    exact g (Option.some.inj e ▸ h)

end Addr
end HashCore.Hide.Twin2
