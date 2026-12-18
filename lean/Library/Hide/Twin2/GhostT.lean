-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/GhostT.lean: Hide/Twin2/Ghost with one potential for the inputs known before a batch and the questions after it: if a batch aborts with δ and ε for each known input, and
a later question meets what it hides with ε, each pair of a batch and an input is paid once. About definitions, not programs.
-/
import Hide.Twin2.Ghost
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {α β : Type} {I : Interface}

/-- What a step gives under ghosts: it aborts if an input that it asked is hidden; else its hidden inputs join them. -/
def haunt {A S : Type} (G : Set BitString) (o : Option ((A × S) × List BitString × Set BitString)) : Option (A × S × Set BitString) :=
  o.bind fun x => if ∃ input ∈ x.2.1, input ∈ G then none else some (x.1.1, x.1.2, G ∪ x.2.2)

/-- A step's bounds: its abort, the inputs it asks, and how well its public outcome guesses what it hides. -/
structure Emits {A : Type} (law : PMF (Option (A × List BitString × Set BitString))) (each : ℕ) (ε δ : ℝ≥0∞) : Prop where
  abort : law none ≤ δ
  guess : ∀ guess : A → BitString, (∑' x, if guess x.1 ∈ x.2.2 then law (some x) else 0) ≤ ε
  asked : ∀ x, law (some x) ≠ 0 → x.2.1.length ≤ each

/-- One emitting step at ghosts that are drawn apart from it, from a bound on what follows. -/
theorem Emits.step {A S : Type} {law : PMF (Option ((A × S) × List BitString × Set BitString))} {each : ℕ} {ε δ : ℝ≥0∞} (h : Emits law each ε δ)
    (R : A × S → Set BitString → ℝ≥0∞) {D E Q : ℝ≥0∞}
    (later : ∀ a z, law (some (a, z)) ≠ 0 → ∀ {ι : Type} (w : ι → ℝ≥0∞) (G : ι → Set BitString) (M : ℝ≥0∞), (∀ x, (∑' i, if x ∈ G i then w i else 0) ≤ M) →
      (∑' i, w i * R a (G i)) ≤ (∑' i, w i) * D + Q * (M + (∑' i, w i) * E))
    {ι : Type} (w : ι → ℝ≥0∞) (G : ι → Set BitString) (M : ℝ≥0∞) (hM : ∀ x, (∑' i, if x ∈ G i then w i else 0) ≤ M) :
    (∑' i, w i * (law none + ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then 1 else R x.1 (G i ∪ x.2.2)))) ≤
      (∑' i, w i) * (δ + D) + each * M + Q * (M + (∑' i, w i) * (ε + E)) := by
  set Wt := ∑' i, w i with hWt
  have part1 : (∑' i, w i * law none) ≤ Wt * δ := by rw [ENNReal.tsum_mul_right]; gcongr; exact h.abort
  have part2 : (∑' i, w i * ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (1 : ℝ≥0∞) else 0)) ≤ each * M := by
    have inner : ∀ x, law (some x) ≠ 0 → (∑' i, w i * (if ∃ input ∈ x.2.1, input ∈ G i then (1 : ℝ≥0∞) else 0)) ≤ each * M := fun x hx => by
      have hlen := h.asked x hx
      have : ∀ l : List BitString, (∑' i, w i * (if ∃ input ∈ l, input ∈ G i then (1 : ℝ≥0∞) else 0)) ≤ l.length * M := fun l => by
        induction l with
        | nil => simp
        | cons a l il =>
          calc _ ≤ ∑' i, (w i * (if a ∈ G i then (1 : ℝ≥0∞) else 0) + w i * (if ∃ input ∈ l, input ∈ G i then (1 : ℝ≥0∞) else 0)) :=
                ENNReal.tsum_le_tsum fun i => by
                  rw [← mul_add]; gcongr
                  by_cases h1 : a ∈ G i <;> by_cases h2 : ∃ input ∈ l, input ∈ G i <;> simp [h1, h2]
            _ ≤ M + l.length * M := by rw [ENNReal.tsum_add, less]; exact add_le_add (hM a) il
            _ = _ := by push_cast [List.length_cons]; ring
      exact (this _).trans (by gcongr)
    calc _ = ∑' x, law (some x) * ∑' i, w i * (if ∃ input ∈ x.2.1, input ∈ G i then (1 : ℝ≥0∞) else 0) := by
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun x => tsum_congr fun i => by ring
      _ ≤ ∑' x, law (some x) * (each * M) := ENNReal.tsum_le_tsum fun x => by
          by_cases h0 : law (some x) = 0
          · simp [h0]
          · gcongr; exact inner x h0
      _ ≤ each * M := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left bot_le (le_trans le_add_self ((tsum_opt law).symm ▸ law.tsum_coe.le))
  have part3 : (∑' i, w i * ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (0 : ℝ≥0∞) else R x.1 (G i ∪ x.2.2))) ≤
      Wt * D + Q * (M + Wt * (ε + E)) := by
    set La : A × S → ℝ≥0∞ := fun a => ∑' z : List BitString × Set BitString, law (some (a, z)) with hLa
    set sup : A × S → ℝ≥0∞ := fun a => ⨆ x, ∑' z : List BitString × Set BitString, if x ∈ z.2 then law (some (a, z)) else 0 with hsup
    have sumLa : ∑' a, La a ≤ 1 := by
      rw [hLa, ← ENNReal.tsum_prod (f := fun a z => law (some (a, z)))]
      exact le_trans le_add_self ((tsum_opt law).symm ▸ law.tsum_coe.le)
    have sumSup : ∑' a, sup a ≤ ε := tsum_iSup_le fun guess => by
      refine le_trans (le_of_eq ?_) (h.guess guess)
      rw [← ENNReal.tsum_prod (f := fun a (z : List BitString × Set BitString) => if guess a ∈ z.2 then law (some (a, z)) else 0)]
    have each_a : ∀ a, (∑' j : ι × (List BitString × Set BitString), w j.1 * law (some (a, j.2)) * R a (G j.1 ∪ j.2.2)) ≤
        La a * (Wt * D) + Q * (La a * M + Wt * sup a + La a * (Wt * E)) := fun a => by
      by_cases hz : ∃ z, law (some (a, z)) ≠ 0
      · obtain ⟨z, hz⟩ := hz
        have hw : (∑' j : ι × (List BitString × Set BitString), w j.1 * law (some (a, j.2))) = La a * Wt := by
          rw [ENNReal.tsum_prod (f := fun i z => w i * law (some (a, z)))]
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hWt]
          ring
        refine (later a z hz (fun j : ι × (List BitString × Set BitString) => w j.1 * law (some (a, j.2)))
          (fun j => G j.1 ∪ j.2.2) (La a * M + Wt * sup a) fun x => ?_).trans (le_of_eq (by rw [hw]; ring))
        calc _ ≤ ∑' j : ι × (List BitString × Set BitString), ((if x ∈ G j.1 then w j.1 else 0) * law (some (a, j.2)) +
              w j.1 * (if x ∈ j.2.2 then law (some (a, j.2)) else 0)) := ENNReal.tsum_le_tsum fun j => by
                by_cases h1 : x ∈ G j.1 <;> by_cases h2 : x ∈ j.2.2 <;> simp [h1, h2]
          _ = (∑' i, if x ∈ G i then w i else 0) * La a + Wt * ∑' z : List BitString × Set BitString, (if x ∈ z.2 then law (some (a, z)) else 0) := by
                rw [ENNReal.tsum_add, ENNReal.tsum_prod (f := fun i z => (if x ∈ G i then w i else 0) * law (some (a, z))),
                  ENNReal.tsum_prod (f := fun i (z : List BitString × Set BitString) => w i * (if x ∈ z.2 then law (some (a, z)) else 0))]
                simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hWt, hLa]
          _ ≤ _ := by rw [mul_comm]; gcongr; exacts [hM x, le_iSup (fun x => ∑' z : List BitString × Set BitString, if x ∈ z.2 then law (some (a, z)) else 0) x]
      · push_neg at hz
        simp only [hz, mul_zero, zero_mul, tsum_zero]; exact bot_le
    calc _ ≤ ∑' i, w i * ∑' x, law (some x) * R x.1 (G i ∪ x.2.2) := by
          gcongr with i x; split <;> [exact bot_le; exact le_rfl]
      _ = ∑' a, ∑' j : ι × (List BitString × Set BitString), w j.1 * law (some (a, j.2)) * R a (G j.1 ∪ j.2.2) := by
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm, ENNReal.tsum_prod (f := fun a z => ∑' i, w i * (law (some (a, z)) * R a (G i ∪ z.2)))]
          refine tsum_congr fun a => ?_
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_prod (f := fun i z => w i * (law (some (a, z)) * R a (G i ∪ z.2)))]
          exact tsum_congr fun j => by ring
      _ ≤ ∑' a, (La a * (Wt * D) + Q * (La a * M + Wt * sup a + La a * (Wt * E))) := ENNReal.tsum_le_tsum each_a
      _ = (∑' a, La a) * (Wt * D) + Q * ((∑' a, La a) * M + Wt * (∑' a, sup a) + (∑' a, La a) * (Wt * E)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_right]
      _ ≤ 1 * (Wt * D) + Q * (1 * M + Wt * ε + 1 * (Wt * E)) := by gcongr
      _ = _ := by ring
  calc _ = (∑' i, w i * law none) + (∑' i, w i * ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (1 : ℝ≥0∞) else 0)) +
        ∑' i, w i * ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (0 : ℝ≥0∞) else R x.1 (G i ∪ x.2.2)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
        refine tsum_congr fun i => ?_
        have two : (∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then 1 else R x.1 (G i ∪ x.2.2))) =
            (∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (1 : ℝ≥0∞) else 0)) +
              ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G i then (0 : ℝ≥0∞) else R x.1 (G i ∪ x.2.2)) := by
          rw [← ENNReal.tsum_add]; exact tsum_congr fun x => by split <;> simp
        rw [two]; ring
    _ ≤ Wt * δ + each * M + (Wt * D + Q * (M + Wt * (ε + E))) := by gcongr
    _ = _ := by ring

/-- A haunted step's abort. -/
theorem haunt_none {A S B : Type} (law : PMF (Option ((A × S) × List BitString × Set BitString))) (G : Set BitString) (f : A × S × Set BitString → PMF (Option B)) :
    obind (law.map (haunt G)) f none = law none + ∑' x, law (some x) * (if ∃ input ∈ x.2.1, input ∈ G then 1 else f (x.1.1, x.1.2, G ∪ x.2.2) none) := by
  unfold obind
  rw [PMF.bind_map, PMF.bind_apply, tsum_opt]
  congr 1
  · simp [haunt]
  · refine tsum_congr fun x => ?_
    simp only [Function.comp, haunt, Option.bind_some]
    split
    · simp
    · rfl

/-- Bounds at the states of inv n t: n batches left, at most t inputs known (those that bit checks of the batches so far will add counted in). The start hides nothing. -/
structure Marked.Counted (W : Marked I) (inv : ℕ → ℕ → W.State → Prop) (ok : Batch I.Mode → Prop) (each grow t₀ : ℕ) (δ₀ ε δ : ℝ≥0∞) : Prop where
  start : W.start none ≤ δ₀
  dark : ∀ x, W.start (some x) ≠ 0 → x.2 = ∅
  started : ∀ n x, W.start (some x) ≠ 0 → inv n t₀ x.1.2.2
  queried : ∀ n t s input x, inv n t s → W.query s input x ≠ 0 → inv n (t + 1) x.2
  parted : ∀ n t s b ask x, inv n t s → W.part s b ask x ≠ 0 → inv n t x.2
  batch : ∀ n t s b, inv (n + 1) t s → ok b → Emits (W.batch s b) each ε (δ + t * ε)
  batched : ∀ n t s b, inv (n + 1) t s → ok b → ∀ x, W.batch s b (some x) ≠ 0 → inv n (t + grow) x.1.2
  le : each ≤ grow

variable {W : Marked I} {inv : ℕ → ℕ → W.State → Prop} {ok : Batch I.Mode → Prop} {each grow t₀ all : ℕ} {δ₀ ε δ : ℝ≥0∞}

theorem Marked.Counted.steps (h : W.Counted inv ok each grow t₀ δ₀ ε δ) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Adversary I) : ∀ (q parts seen n t : ℕ) (view : ServiceView I) (s : W.State), inv n t s → adversary.Bounded q parts seen → t + q + n * grow ≤ all →
      ∀ {ι : Type} (w : ι → ℝ≥0∞) (G : ι → Set BitString) (M : ℝ≥0∞), (∀ x, (∑' i, if x ∈ G i then w i else 0) ≤ M) →
      (∑' i, w i * (W.world.steps scheduler adversary n view (s, G i)).run none) ≤
        (∑' i, w i) * (n * δ + n * (all * ε)) + (q + n * each : ℕ) * (M + (∑' i, w i) * 0) := by
  induction adversary with
  | stop => intro q parts seen n t view s _ _ _ ι w G M _; simp only [World.steps, run_pure_none, mul_zero, tsum_zero]; exact bot_le
  | query input next ih =>
    intro q parts seen n t view s hs hb room ι w G M hM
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
    have step : ∀ y, W.query s input y ≠ 0 → (∑' i, w' i * f y i) ≤ (∑' i, w i) * (n * δ + n * (all * ε)) + (q + n * each : ℕ) * M := fun y hy =>
      (ih y.1 q parts seen n (t + 1) _ y.2 (h.queried n t s input y hs hy) (hb y.1) (by omega) w' G M hM').trans (by rw [mul_zero, add_zero]; gcongr)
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
      _ ≤ M + ((∑' i, w i) * (n * δ + n * (all * ε)) + (q + n * each : ℕ) * M) := by gcongr; exact sum_le_mul step
      _ = _ := by push_cast; ring
  | sample bound next ih =>
    intro q parts seen n t view s hs hb room ι w G M hM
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
      _ ≤ _ := sum_le_mul fun y _ => ih y q parts seen n t _ s hs (hb y) room w G M hM
  | askPart b ask next ih =>
    intro q parts seen n t view s hs hb room ι w G M hM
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
      _ ≤ _ := sum_le_mul fun y hy => ih y.1 q (parts - 1) seen n t _ y.2 (h.parted n t s b ask y hs hy) (hb y.1) room w G M hM
  | nextBatch next ih =>
    intro q parts seen n t view s hs hb room ι w G M hM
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
        refine ((h.batch n t s b hs okb).step R (D := n * δ + n * (all * ε)) (E := 0) (Q := (q + n * each : ℕ))
          (fun a z hz ι w G M hM => ih a.1 q parts (seen + 1) n (t + grow) _ a.2 (h.batched n t s b hs okb _ hz) (hb a.1) (by nlinarith) w G M hM) w G M hM).trans ?_
        have room' : ((t + (q + n * each) : ℕ) : ℝ≥0∞) ≤ all := by exact_mod_cast (by nlinarith : t + (q + n * each) ≤ all)
        set Wt := ∑' i, w i
        calc Wt * (δ + t * ε + (n * δ + n * (all * ε))) + each * M + (q + n * each : ℕ) * (M + Wt * (ε + 0))
            = Wt * ((n + 1 : ℕ) * δ + n * (all * ε)) + Wt * (((t + (q + n * each) : ℕ) : ℝ≥0∞) * ε) + (q + (n + 1) * each : ℕ) * M := by push_cast; ring
          _ ≤ Wt * ((n + 1 : ℕ) * δ + n * (all * ε)) + Wt * (all * ε) + (q + (n + 1) * each : ℕ) * M := by gcongr
          _ = _ := by push_cast; ring

/-- **How often a marked world aborts, each pair of a batch and an input paid once.** -/
theorem Marked.Counted.abort (h : W.Counted inv ok each grow t₀ δ₀ ε δ) {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → I.Published → Adversary I} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (room : t₀ + q + n * grow ≤ all) :
    (W.world.experiment scheduler adversary n).run none ≤ δ₀ + (n * δ + n * (all * ε)) := by
  simp only [World.experiment, run_bind]
  show obind (W.start.map (Option.map fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2))) _ none ≤ _
  unfold obind
  rw [PMF.bind_map, PMF.bind_apply, tsum_opt]
  refine add_le_add (by simpa using h.start) ?_
  calc _ ≤ ∑' x, W.start (some x) * (n * δ + n * (all * ε)) := ENNReal.tsum_le_tsum fun x => by
        by_cases h0 : W.start (some x) = 0
        · simp [h0]
        · refine mul_le_mul' le_rfl ?_
          have := h.steps (all := all) fits (adversary x.1.1 x.1.2.1) q parts 0 n t₀ { commitment := x.1.1, published := x.1.2.1 } x.1.2.2 (h.started n x h0) (bounded _ _) room
            (fun _ : Unit => 1) (fun _ => x.2) 0 fun y => by simp [h.dark x h0]
          simpa using this
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left bot_le (le_trans le_add_self ((tsum_opt W.start).symm ▸ W.start.tsum_coe.le))

end FlashProve.Compiler.Twin
