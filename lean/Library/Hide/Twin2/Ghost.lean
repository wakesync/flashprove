-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Ghost.lean: worlds whose files hide inputs. A marked world's start and batches give, beside what is shown and the next state, the inputs
that the file asked and a set of inputs that stay hidden; later steps don't read the hidden set. It aborts when a file does and when a question, of the adversary or of a
later file, hits a hidden input.
About definitions, not programs.
-/
import Hide.Twin2.Under
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {α β : Type} {I : Interface}

theorem obind_none (p : PMF (Option α)) (f : α → PMF (Option β)) : obind p f none = p none + ∑' a, p (some a) * f a none := by
  unfold obind
  rw [PMF.bind_apply, ← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

theorem map_none (p : PMF (Option α)) (f : α → β) : (p.map (Option.map f)) none = p none := by
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · intro o ho; cases o with
    | none => exact absurd rfl ho
    | some a => simp

/-- If no choice g of one x for each a gathers more than ε, neither do the suprema. -/
theorem tsum_iSup_le {A X : Type} [Nonempty X] {f : A → X → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ g : A → X, ∑' a, f a (g a) ≤ ε) : ∑' a, ⨆ x, f a x ≤ ε := by
  by_cases top : ε = ⊤
  · rw [top]; exact le_top
  have fin : ∀ a, ⨆ x, f a x ≠ ⊤ := fun a e => top (top_le_iff.1 (e ▸ iSup_le fun x => (ENNReal.le_tsum (f := fun b => f b x) a).trans (h fun _ => x)))
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hc : ((F.card : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have each : ∀ a, ∃ x, ⨆ x, f a x ≤ f a x + δ / (F.card + 1) := fun a => by
    by_cases hS : ⨆ x, f a x = 0
    · exact ⟨Classical.arbitrary X, by rw [hS]; exact bot_le⟩
    · have hpos : (δ : ℝ≥0∞) / (F.card + 1) ≠ 0 := (ENNReal.div_pos (by exact_mod_cast hδ.ne') hc).ne'
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self (fin a) hS hpos)
      exact ⟨x, tsub_le_iff_right.1 hx.le⟩
  choose g hg using each
  calc (∑ a ∈ F, ⨆ x, f a x) ≤ ∑ a ∈ F, (f a (g a) + δ / (F.card + 1)) := Finset.sum_le_sum fun a _ => hg a
    _ = (∑ a ∈ F, f a (g a)) + F.card * (δ / (F.card + 1)) := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε + δ := by
      refine add_le_add ((ENNReal.sum_le_tsum F).trans (h g)) ?_
      rw [← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]
      gcongr
      exact le_self_add

/-- A marked world. -/
structure Marked (I : Interface) where
  State : Type
  start : PMF (Option ((Commitment × I.Published × State) × Set BitString))
  query : State → BitString → PMF (Digest × State)
  batch : State → Batch I.Mode → PMF (Option ((Shown I × State) × List BitString × Set BitString))
  part : State → ℕ → I.Ask → PMF (Option I.Part × State)

/-- Its world: the state keeps all hidden inputs so far; a question that hits one aborts. -/
def Marked.world (W : Marked I) : World (OptionT PMF) I where
  State := W.State × Set BitString
  start := OptionT.mk (W.start.map (Option.map fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s input := OptionT.mk (if input ∈ s.2 then PMF.pure none else (W.query s.1 input).map fun x => some (x.1, x.2, s.2))
  batch s b := OptionT.mk ((W.batch s.1 b).map fun o => o.bind fun x => if ∃ input ∈ x.2.1, input ∈ s.2 then none else some (x.1.1, x.1.2, s.2 ∪ x.2.2))
  part s n ask := OptionT.mk ((W.part s.1 n ask).map fun x => some (x.1, x.2, s.2))

variable {W : Marked I} {inv : ℕ → W.State → Prop} {ok : Batch I.Mode → Prop} {each : ℕ} {ε₀ δ₀ ε δ : ℝ≥0∞}

theorem tsum_opt (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

theorem run_pure_none (v : α) : (pure v : OptionT PMF α).run none = 0 := by
  show (PMF.pure (some v)) none = 0
  simp

theorem sum_le_mul {A : Type} {p : PMF A} {f : A → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, p a ≠ 0 → f a ≤ c) : ∑' a, p a * f a ≤ c := by
  calc _ ≤ ∑' a, p a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases h0 : p a = 0
        · simp [h0]
        · exact mul_le_mul' le_rfl (h a h0)
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem less {ι : Type} (w : ι → ℝ≥0∞) (G : ι → Set BitString) (input : BitString) :
    (∑' i, w i * if input ∈ G i then 1 else 0) = ∑' i, if input ∈ G i then w i else 0 := tsum_congr fun i => by split <;> simp

end FlashProve.Compiler.Twin
