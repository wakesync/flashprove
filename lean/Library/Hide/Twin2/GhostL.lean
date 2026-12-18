-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/GhostL.lean: Hide/Twin2/GhostT for worlds with two kinds of turns, the second counted apart. About definitions, not programs.
-/
import Hide.Twin2.GhostT
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {I : Interface}

/-- Bounds at the states of inv n k t: n turns left, of which at most k are of the second kind, at most t inputs known. The start hides nothing. A turn of the second kind (a link) has
bounds of its own, beside the abort of a turn of the first kind, and uses one of the k up. -/
structure Marked.Kinds (W : Marked I) (inv : ℕ → ℕ → ℕ → W.State → Prop) (ok : Batch I.Mode → Prop) (each grow each' grow' k₀ t₀ : ℕ) (δ₀ ε δ ε' δ' : ℝ≥0∞) : Prop where
  start : W.start none ≤ δ₀
  dark : ∀ x, W.start (some x) ≠ 0 → x.2 = ∅
  started : ∀ n x, W.start (some x) ≠ 0 → inv n k₀ t₀ x.1.2.2
  queried : ∀ n k t s input x, inv n k t s → W.query s input x ≠ 0 → inv n k (t + 1) x.2
  parted : ∀ n k t s b ask x, inv n k t s → W.part s b ask x ≠ 0 → inv n k t x.2
  batch : ∀ n k t s b, inv (n + 1) k t s → ok b →
    Emits (W.batch s b) each ε (δ + t * ε) ∧ (∀ x, W.batch s b (some x) ≠ 0 → inv n k (t + grow) x.1.2) ∨
    ∃ k', k = k' + 1 ∧ Emits (W.batch s b) each' ε' (δ + δ' + t * ε') ∧ ∀ x, W.batch s b (some x) ≠ 0 → inv n k' (t + grow') x.1.2
  le : each ≤ grow
  le' : each' ≤ grow'

variable {W : Marked I} {inv : ℕ → ℕ → ℕ → W.State → Prop} {ok : Batch I.Mode → Prop} {each grow each' grow' k₀ t₀ all : ℕ} {δ₀ ε δ ε' δ' : ℝ≥0∞}

theorem Marked.Kinds.steps (h : W.Kinds inv ok each grow each' grow' k₀ t₀ δ₀ ε δ ε' δ') {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Adversary I) : ∀ (q parts seen n k t : ℕ) (view : ServiceView I) (s : W.State), inv n k t s → adversary.Bounded q parts seen → t + q + n * grow + k * grow' ≤ all →
      ∀ {ι : Type} (w : ι → ℝ≥0∞) (G : ι → Set BitString) (M : ℝ≥0∞), (∀ x, (∑' i, if x ∈ G i then w i else 0) ≤ M) →
      (∑' i, w i * (W.world.steps scheduler adversary n view (s, G i)).run none) ≤
        (∑' i, w i) * (n * δ + n * (all * ε) + k * (δ' + all * ε')) + (q + n * each + k * each' : ℕ) * (M + (∑' i, w i) * 0) := by
  induction adversary with
  | stop => intro q parts seen n k t view s _ _ _ ι w G M _; simp only [World.steps, run_pure_none, mul_zero, tsum_zero]; exact bot_le
  | query input next ih =>
    intro q parts seen n k t view s hs hb room ι w G M hM
    obtain ⟨hq, hb⟩ := hb
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hb
    set f : Digest × W.State → ι → ℝ≥0∞ := fun y i =>
      (W.world.steps scheduler (next y.1) n { view with queryLog := view.queryLog ++ [(input, y.1)] } (y.2, G i)).run none with hf
    have e : ∀ i, (W.world.steps scheduler (.query input next) n view (s, G i)).run none = if input ∈ G i then 1 else ∑' y, W.query s input y * f y i := fun i => by
      simp only [World.steps, run_bind]
      show obind (if input ∈ G i then PMF.pure none else (W.query s input).map fun x => some (x.1, x.2, G i)) _ none = _
      split
      · unfold obind; rw [PMF.pure_bind]; simp
      · unfold obind; rw [PMF.bind_map, PMF.bind_apply]; rfl
    set w' : ι → ℝ≥0∞ := fun i => if input ∈ G i then 0 else w i with hw'
    have w'le : ∀ i, w' i ≤ w i := fun i => by simp only [hw']; split <;> simp
    have W'le : ∑' i, w' i ≤ ∑' i, w i := ENNReal.tsum_le_tsum w'le
    have hM' : ∀ x, (∑' i, if x ∈ G i then w' i else 0) ≤ M := fun x =>
      (ENNReal.tsum_le_tsum fun i => by split <;> [exact w'le i; exact le_rfl]).trans (hM x)
    have step : ∀ y, W.query s input y ≠ 0 → (∑' i, w' i * f y i) ≤ (∑' i, w i) * (n * δ + n * (all * ε) + k * (δ' + all * ε')) + (q + n * each + k * each' : ℕ) * M := fun y hy =>
      (ih y.1 q parts seen n k (t + 1) _ y.2 (h.queried n k t s input y hs hy) (hb y.1) (by omega) w' G M hM').trans (by rw [mul_zero, add_zero]; gcongr)
    calc (∑' i, w i * (W.world.steps scheduler (.query input next) n view (s, G i)).run none)
        = (∑' i, if input ∈ G i then w i else 0) + ∑' i, ∑' y, W.query s input y * (w' i * f y i) := by
          rw [← ENNReal.tsum_add]
          refine tsum_congr fun i => ?_
          rw [e i]
          by_cases hi : input ∈ G i
          · simp [hi, hw']
          · simp only [hi, if_false, hw', zero_add, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ring
      _ ≤ M + ∑' y, W.query s input y * ∑' i, w' i * f y i := by
          refine add_le_add (hM input) ?_
          rw [ENNReal.tsum_comm]
          exact (tsum_congr fun y => ENNReal.tsum_mul_left).le
      _ ≤ M + ((∑' i, w i) * (n * δ + n * (all * ε) + k * (δ' + all * ε')) + (q + n * each + k * each' : ℕ) * M) := by gcongr; exact sum_le_mul step
      _ = _ := by push_cast; ring
  | sample bound next ih =>
    intro q parts seen n k t view s hs hb room ι w G M hM
    set f : Fin (bound + 1) → ι → ℝ≥0∞ := fun y i =>
      (W.world.steps scheduler (next y) n { view with randomSamples := view.randomSamples ++ [y.val] } (s, G i)).run none with hf
    have e : ∀ i, (W.world.steps scheduler (.sample bound next) n view (s, G i)).run none = ∑' y, PMF.uniformOfFintype (Fin (bound + 1)) y * f y i := fun i => by
      simp only [World.steps, run_bind]
      show obind ((PMF.uniformOfFintype (Fin (bound + 1))).map some) _ none = _
      unfold obind; rw [PMF.bind_map, PMF.bind_apply]; rfl
    calc _ = ∑' y, PMF.uniformOfFintype (Fin (bound + 1)) y * ∑' i, w i * f y i := by
          simp only [e, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun y => tsum_congr fun i => by ring
      _ ≤ _ := sum_le_mul fun y _ => ih y q parts seen n k t _ s hs (hb y) room w G M hM
  | askPart b ask next ih =>
    intro q parts seen n k t view s hs hb room ι w G M hM
    obtain ⟨-, -, hb⟩ := hb
    set f : Option I.Part × W.State → ι → ℝ≥0∞ := fun y i =>
      (W.world.steps scheduler (next y.1) n { view with parts := view.parts ++ [(b, ask, y.1)] } (y.2, G i)).run none with hf
    have e : ∀ i, (W.world.steps scheduler (.askPart b ask next) n view (s, G i)).run none = ∑' y, W.part s b ask y * f y i := fun i => by
      simp only [World.steps, run_bind]
      show obind ((W.part s b ask).map fun x => some (x.1, x.2, G i)) _ none = _
      unfold obind; rw [PMF.bind_map, PMF.bind_apply]; rfl
    calc _ = ∑' y, W.part s b ask y * ∑' i, w i * f y i := by
          simp only [e, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun y => tsum_congr fun i => by ring
      _ ≤ _ := sum_le_mul fun y hy => ih y.1 q (parts - 1) seen n k t _ y.2 (h.parted n k t s b ask y hs hy) (hb y.1) room w G M hM
  | nextBatch next ih =>
    intro q parts seen n k t view s hs hb room ι w G M hM
    cases n with
    | zero => simp only [World.steps, run_pure_none, mul_zero, tsum_zero]; exact bot_le
    | succ n =>
      cases hv : scheduler view with
      | none => simp only [World.steps, hv, run_pure_none, mul_zero, tsum_zero]; exact bot_le
      | some b =>
        have okb := fits view b hv
        set R : (Shown I × W.State) → Set BitString → ℝ≥0∞ := fun a g =>
          (W.world.steps scheduler (next a.1) n { view with batches := view.batches ++ [a.1] } (a.2, g)).run none with hR
        have e : ∀ i, (W.world.steps scheduler (.nextBatch next) (n + 1) view (s, G i)).run none =
            W.batch s b none + ∑' x, W.batch s b (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then 1 else R x.1 (G i ∪ x.2.2)) := fun i => by
          simp only [World.steps, hv, run_bind]
          exact haunt_none (W.batch s b) (G i) _
        simp only [e]
        have hle := h.le
        have hle' := h.le'
        have m1 : n * each ≤ n * grow := Nat.mul_le_mul_left _ hle
        have m3 : (n + 1) * grow = n * grow + grow := Nat.succ_mul _ _
        rcases h.batch n k t s b hs okb with ⟨emits, after⟩ | ⟨k, rfl, emits, after⟩
        · have m2 : k * each' ≤ k * grow' := Nat.mul_le_mul_left _ hle'
          refine (emits.step R (D := n * δ + n * (all * ε) + k * (δ' + all * ε')) (E := 0) (Q := (q + n * each + k * each' : ℕ))
            (fun a z hz ι w G M hM => ih a.1 q parts (seen + 1) n k (t + grow) _ a.2 (after _ hz) (hb a.1) (by omega) w G M hM) w G M hM).trans ?_
          have room' : ((t + (q + n * each + k * each') : ℕ) : ℝ≥0∞) ≤ all := by exact_mod_cast (by omega : t + (q + n * each + k * each') ≤ all)
          set Wt := ∑' i, w i
          calc Wt * (δ + t * ε + (n * δ + n * (all * ε) + k * (δ' + all * ε'))) + each * M + (q + n * each + k * each' : ℕ) * (M + Wt * (ε + 0))
              = Wt * ((n + 1 : ℕ) * δ + n * (all * ε) + k * (δ' + all * ε')) + Wt * (((t + (q + n * each + k * each') : ℕ) : ℝ≥0∞) * ε) +
                  (q + (n + 1) * each + k * each' : ℕ) * M := by push_cast; ring
            _ ≤ Wt * ((n + 1 : ℕ) * δ + n * (all * ε) + k * (δ' + all * ε')) + Wt * (all * ε) + (q + (n + 1) * each + k * each' : ℕ) * M := by gcongr
            _ = _ := by push_cast; ring
        · have m2 : k * each' ≤ k * grow' := Nat.mul_le_mul_left _ hle'
          have m4 : (k + 1) * grow' = k * grow' + grow' := Nat.succ_mul _ _
          refine (emits.step R (D := n * δ + n * (all * ε) + k * (δ' + all * ε')) (E := 0) (Q := (q + n * each + k * each' : ℕ))
            (fun a z hz ι w G M hM => ih a.1 q parts (seen + 1) n k (t + grow') _ a.2 (after _ hz) (hb a.1) (by omega) w G M hM) w G M hM).trans ?_
          have room' : ((t + (q + n * each + k * each') : ℕ) : ℝ≥0∞) ≤ all := by exact_mod_cast (by omega : t + (q + n * each + k * each') ≤ all)
          set Wt := ∑' i, w i
          calc Wt * (δ + δ' + t * ε' + (n * δ + n * (all * ε) + k * (δ' + all * ε'))) + each' * M + (q + n * each + k * each' : ℕ) * (M + Wt * (ε' + 0))
              = Wt * (n * δ + δ + n * (all * ε) + k * (δ' + all * ε') + δ') + Wt * (((t + (q + n * each + k * each') : ℕ) : ℝ≥0∞) * ε') +
                  (q + n * each + (k + 1) * each' : ℕ) * M := by push_cast; ring
            _ ≤ Wt * (n * δ + δ + n * (all * ε) + k * (δ' + all * ε') + δ') + Wt * (all * ε') + (q + n * each + (k + 1) * each' : ℕ) * M := by gcongr
            _ = Wt * ((n + 1 : ℕ) * δ + n * (all * ε) + (k + 1 : ℕ) * (δ' + all * ε')) + (q + n * each + (k + 1) * each' : ℕ) * (M + Wt * 0) := by push_cast; ring
            _ ≤ _ := by gcongr <;> exact Nat.le_succ n

/-- **How often a marked world with two kinds of turns aborts.** -/
theorem Marked.Kinds.abort (h : W.Kinds inv ok each grow each' grow' k₀ t₀ δ₀ ε δ ε' δ') {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → I.Published → Adversary I} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (room : t₀ + q + n * grow + k₀ * grow' ≤ all) :
    (W.world.experiment scheduler adversary n).run none ≤ δ₀ + (n * δ + n * (all * ε) + k₀ * (δ' + all * ε')) := by
  simp only [World.experiment, run_bind]
  show obind (W.start.map (Option.map fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2))) _ none ≤ _
  unfold obind
  rw [PMF.bind_map, PMF.bind_apply, tsum_opt]
  refine add_le_add (by simpa using h.start) ?_
  calc _ ≤ ∑' x, W.start (some x) * (n * δ + n * (all * ε) + k₀ * (δ' + all * ε')) := ENNReal.tsum_le_tsum fun x => by
        by_cases h0 : W.start (some x) = 0
        · simp [h0]
        · refine mul_le_mul' le_rfl ?_
          have := h.steps (all := all) fits (adversary x.1.1 x.1.2.1) q parts 0 n k₀ t₀ { commitment := x.1.1, published := x.1.2.1 } x.1.2.2 (h.started n x h0) (bounded _ _) room
            (fun _ : Unit => 1) (fun _ => x.2) 0 fun y => by simp [h.dark x h0]
          simpa using this
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left bot_le (le_trans le_add_self ((tsum_opt W.start).symm ▸ W.start.tsum_coe.le))

end FlashProve.Compiler.Twin
