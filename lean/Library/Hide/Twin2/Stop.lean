-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Stop.lean: worlds with a ghost that no step changes. A world that aborts more often than another, by at most a share of each sub-law of ghosts that can arise,
aborts in a whole experiment at most by the sum of these shares more. With it: a key that isn't shown isn't read, so a question meets its input rarely.
About definitions, not programs.
-/
import Hide.Twin2.Fresh
import Hide.Twin2.Under
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference
variable {I : Interface} {P G K Z : Type}

/-- The steps of a world at a ghost g, over states P. -/
structure Steps (I : Interface) (P G : Type) where
  query : G → P → BitString → PMF (Option (Digest × P))
  batch : G → P → Batch I.Mode → PMF (Option (Shown I × P))
  part : G → P → ℕ → I.Ask → PMF (Option (Option I.Part × P))

/-- The world whose start draws the ghost. -/
def Steps.world (k : Steps I P G) (start : PMF (Option (Commitment × I.Published × P × G))) : World (OptionT PMF) I where
  State := P × G
  start := OptionT.mk start
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s x := OptionT.mk ((k.query s.2 s.1 x).map (Option.map fun z => (z.1, z.2, s.2)))
  batch s b := OptionT.mk ((k.batch s.2 s.1 b).map (Option.map fun z => (z.1, z.2, s.2)))
  part s n a := OptionT.mk ((k.part s.2 s.1 n a).map (Option.map fun z => (z.1, z.2, s.2)))

theorem tsum_option (f : Option Z → ℝ≥0∞) : ∑' o, f o = f none + ∑' z, f (some z) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} Z).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

theorem lost_bind {A B : Type} (p : PMF (Option Z)) (ψ : Z → A) (f : A → PMF (Option B)) :
    obind (p.map (Option.map ψ)) f none = p none + ∑' z, p (some z) * f (ψ z) none := by
  rw [obind, PMF.bind_map, PMF.bind_apply, tsum_option]
  simp

/-- On the sub-law m the step k loses at most the share δ more than k₀, gives nothing else, and k₀ hands Inv on. -/
structure More (Inv : P → (G → ℝ≥0∞) → Prop) (m : G → ℝ≥0∞) (k k₀ : G → PMF (Option (Z × P))) (δ : ℝ≥0∞) : Prop where
  le : ∀ g z, m g ≠ 0 → k g (some z) ≤ k₀ g (some z)
  lost : ∑' g, m g * k g none ≤ ∑' g, m g * k₀ g none + δ * ∑' g, m g
  next : ∀ z, Inv z.2 fun g => m g * k₀ g (some z)

theorem mass_le (m : G → ℝ≥0∞) (k : G → PMF (Option Z)) : ∑' z, ∑' g, m g * k g (some z) ≤ ∑' g, m g := by
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum fun g => by
    rw [ENNReal.tsum_mul_left]; exact mul_le_of_le_one_right' (le_self_add.trans (tsum_some (k g)).le)

theorem step_le {m : G → ℝ≥0∞} {k k₀ : G → PMF (Option Z)} {δ c : ℝ≥0∞} (le : ∀ g z, m g ≠ 0 → k g (some z) ≤ k₀ g (some z))
    (lost : ∑' g, m g * k g none ≤ ∑' g, m g * k₀ g none + δ * ∑' g, m g) {f f₀ : Z → G → ℝ≥0∞}
    (ih : ∀ z, ∑' g, m g * k₀ g (some z) * f z g ≤ ∑' g, m g * k₀ g (some z) * f₀ z g + c * ∑' g, m g * k₀ g (some z)) :
    ∑' g, m g * (k g none + ∑' z, k g (some z) * f z g) ≤ ∑' g, m g * (k₀ g none + ∑' z, k₀ g (some z) * f₀ z g) + (δ + c) * ∑' g, m g := by
  have e : ∀ (k : G → PMF (Option Z)) (f : Z → G → ℝ≥0∞), ∑' g, m g * (k g none + ∑' z, k g (some z) * f z g) =
      ∑' g, m g * k g none + ∑' z, ∑' g, m g * k g (some z) * f z g := fun k f => by
    simp only [mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left, mul_assoc]
    rw [ENNReal.tsum_comm]
  rw [e, e]
  calc _ ≤ (∑' g, m g * k₀ g none + δ * ∑' g, m g) + ∑' z, (∑' g, m g * k₀ g (some z) * f₀ z g + c * ∑' g, m g * k₀ g (some z)) :=
        add_le_add lost (ENNReal.tsum_le_tsum fun z => le_trans (ENNReal.tsum_le_tsum fun g => by
          by_cases o : m g = 0
          · simp [o]
          · gcongr; exact le g z o) (ih z))
    _ ≤ (∑' g, m g * k₀ g none + δ * ∑' g, m g) + (∑' z, ∑' g, m g * k₀ g (some z) * f₀ z g + c * ∑' g, m g) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]; gcongr; exact mass_le m k₀
    _ = _ := by ring

/-- B loses at most ε more than B₀ at a question, η at a batch, ζ at a part. -/
structure Stops (B B₀ : Steps I P G) (Inv : P → (G → ℝ≥0∞) → Prop) (ok : Batch I.Mode → Prop) (ε η ζ : ℝ≥0∞) : Prop where
  scale : ∀ p m (c : ℝ≥0∞), Inv p m → Inv p fun g => m g * c
  query : ∀ p m x, Inv p m → More Inv m (B.query · p x) (B₀.query · p x) ε
  batch : ∀ p m b, ok b → Inv p m → More Inv m (B.batch · p b) (B₀.batch · p b) η
  part : ∀ p m n a, Inv p m → More Inv m (B.part · p n a) (B₀.part · p n a) ζ

variable {B B₀ : Steps I P G} {Inv : P → (G → ℝ≥0∞) → Prop} {ok : Batch I.Mode → Prop} {ε η ζ : ℝ≥0∞} {s s₀ : PMF (Option (Commitment × I.Published × P × G))}
  {scheduler : ServiceView I → Option (Batch I.Mode)}

theorem lost_after {B : Type} (p : PMF (Option Z)) (f : Z → PMF (Option B)) : obind p f none = p none + ∑' z, p (some z) * f z none := by
  rw [obind, PMF.bind_apply, tsum_option]
  simp

/-- The probability that the rest of the experiment aborts. -/
def Steps.loss (k : Steps I P G) (s : PMF (Option (Commitment × I.Published × P × G))) (scheduler : ServiceView I → Option (Batch I.Mode))
    (a : Adversary I) (r : ℕ) (v : ServiceView I) (p : P) (g : G) : ℝ≥0∞ := ((k.world s).steps scheduler a r v (p, g)).run none

variable {r : ℕ} {v : ServiceView I} {p : P} {g : G}

theorem loss_query {x next} : B.loss s scheduler (.query x next) r v p g = B.query g p x none +
    ∑' z, B.query g p x (some z) * B.loss s scheduler (next z.1) r { v with queryLog := v.queryLog ++ [(x, z.1)] } z.2 g := by
  simp only [Steps.loss, World.steps, run_bind]; exact lost_bind ..
theorem loss_sample {n next} : B.loss s scheduler (.sample n next) r v p g = ((PMF.uniformOfFintype (Fin (n + 1))).map some) none +
    ∑' z, ((PMF.uniformOfFintype (Fin (n + 1))).map some) (some z) * B.loss s scheduler (next z) r { v with randomSamples := v.randomSamples ++ [z.val] } p g := by
  simp only [Steps.loss, World.steps, run_bind]; exact lost_after ..
theorem loss_batch {next b} (h : scheduler v = some b) : B.loss s scheduler (.nextBatch next) (r + 1) v p g = B.batch g p b none +
    ∑' z, B.batch g p b (some z) * B.loss s scheduler (next z.1) r { v with batches := v.batches ++ [z.1] } z.2 g := by
  simp only [Steps.loss, World.steps, h, run_bind]; exact lost_bind ..
theorem loss_end {next} (h : scheduler v = none) : B.loss s scheduler (.nextBatch next) (r + 1) v p g = B₀.loss s₀ scheduler (.nextBatch next) (r + 1) v p g := by
  simp only [Steps.loss, World.steps, h]
theorem loss_part {n a next} : B.loss s scheduler (.askPart n a next) r v p g = B.part g p n a none +
    ∑' z, B.part g p n a (some z) * B.loss s scheduler (next z.1) r { v with parts := v.parts ++ [(n, a, z.1)] } z.2 g := by
  simp only [Steps.loss, World.steps, run_bind]; exact lost_bind ..

theorem Stops.steps (h : Stops B B₀ Inv ok ε η ζ) (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (a : Adversary I) (q n seen r : ℕ) (v : ServiceView I) (p : P) (m : G → ℝ≥0∞), a.Bounded q n seen → Inv p m →
      ∑' g, m g * B.loss s scheduler a r v p g ≤ ∑' g, m g * B₀.loss s₀ scheduler a r v p g + (q * ε + r * η + n * ζ) * ∑' g, m g
  | .stop, _, _, _, _, v, p, m, _, _ => le_self_add
  | .nextBatch _, _, _, _, 0, v, p, m, _, _ => le_self_add
  | .query x next, q, n, seen, r, v, p, m, b, i => by
    have k := h.query p m x i
    simp only [loss_query]
    refine (step_le k.le k.lost fun z => h.steps fits (next z.1) (q - 1) n seen r _ z.2 _ (b.2 z.1) (k.next z)).trans (add_le_add le_rfl ?_)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    exact mul_le_mul' (le_of_eq (by simp; ring)) le_rfl
  | .sample bound next, q, n, seen, r, v, p, m, b, i => by
    simp only [loss_sample]
    exact (step_le (δ := 0) (k := fun _ => (PMF.uniformOfFintype (Fin (bound + 1))).map some) (fun _ _ _ => le_rfl) le_self_add fun z =>
      h.steps fits (next z) q n seen r _ p _ (b z) (h.scale p m _ i)).trans_eq (by rw [zero_add])
  | .nextBatch next, q, n, seen, r + 1, v, p, m, b, i => by
    cases hb : scheduler v with
    | none => simp only [loss_end (B := B) (B₀ := B₀) (s := s) (s₀ := s₀) hb]; exact le_self_add
    | some a =>
      have k := h.batch p m a (fits v a hb) i
      simp only [loss_batch hb]
      exact (step_le k.le k.lost fun z => h.steps fits (next z.1) q n (seen + 1) r _ z.2 _ (b z.1) (k.next z)).trans
        (add_le_add le_rfl (mul_le_mul' (le_of_eq (by push_cast; ring)) le_rfl))
  | .askPart j a next, q, n, seen, r, v, p, m, b, i => by
    have k := h.part p m j a i
    simp only [loss_part]
    refine (step_le k.le k.lost fun z => h.steps fits (next z.1) q (n - 1) seen r _ z.2 _ (b.2.2 z.1) (k.next z)).trans (add_le_add le_rfl ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    exact mul_le_mul' (le_of_eq (by simp; ring)) le_rfl

/-- **The whole experiment**, from one start whose ghosts meet Inv at each public outcome. -/
theorem Stops.experiment (h : Stops B B₀ Inv ok ε η ζ) (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (start : ∀ c u p, Inv p fun g => s (some (c, u, p, g)))
    {adversary : Commitment → I.Published → Adversary I} {q n : ℕ} (bounded : ∀ c u, (adversary c u).Bounded q n 0) (b : ℕ) :
    ((B.world s).experiment scheduler adversary b).run none ≤ ((B₀.world s).experiment scheduler adversary b).run none + (q * ε + b * η + n * ζ) := by
  have e : ∀ f : Commitment × I.Published × P × G → ℝ≥0∞, ∑' z, f z = ∑' y : Commitment × I.Published × P, ∑' g, f (y.1, y.2.1, y.2.2, g) := fun f => by
    simp only [ENNReal.tsum_prod']
  have l : ∀ k : Steps I P G, ((k.world s).experiment scheduler adversary b).run none = s none + ∑' y : Commitment × I.Published × P, ∑' g,
      s (some (y.1, y.2.1, y.2.2, g)) * k.loss s scheduler (adversary y.1 y.2.1) b { commitment := y.1, published := y.2.1 } y.2.2 g := fun k => by
    simp only [World.experiment, run_bind]
    exact (lost_after ..).trans (congrArg _ (e _))
  rw [l, l, add_assoc]
  refine add_le_add le_rfl ((ENNReal.tsum_le_tsum fun y : Commitment × I.Published × P =>
    h.steps (s₀ := s) fits (adversary y.1 y.2.1) q n 0 b _ y.2.2 _ (bounded ..) (start y.1 y.2.1 y.2.2)).trans ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← e fun z => s (some z)]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (le_self_add.trans (tsum_some s).le))

/-! ## Keys that aren't shown -/

/-- Resampling at any key that p doesn't show keeps m. -/
def Unread (shown : P → K → Prop) (res : K → G → PMF G) (p : P) (m : G → ℝ≥0∞) : Prop := ∀ κ, ¬ shown p κ → Stable m (res κ)

variable {shown : P → K → Prop} {res : K → G → PMF G} {p' : P} {m k : G → ℝ≥0∞}

theorem Unread.scale (h : Unread shown res p m) (c : ℝ≥0∞) : Unread shown res p fun g => m g * c := fun κ a => (h κ a).mul fun _ _ _ => rfl

/-- A step that aborts on the event E and is k₀ elsewhere. -/
theorem More.of_hit {k₀ : G → PMF (Option (Z × P))} {E : Set G} {δ : ℝ≥0∞} (hit : ∑' g, m g * E.indicator 1 g ≤ δ * ∑' g, m g)
    (next : ∀ z, Inv z.2 fun g => m g * k₀ g (some z)) : More Inv m (fun g => if g ∈ E then PMF.pure none else k₀ g) k₀ δ where
  le g z _ := by split <;> simp
  lost := le_trans (by
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun g => by by_cases a : g ∈ E <;> simp [a]) (add_le_add le_rfl hit)
  next := next

theorem More.same {k₀ : G → PMF (Option (Z × P))} (next : ∀ z, Inv z.2 fun g => m g * k₀ g (some z)) : More Inv m k₀ k₀ 0 := ⟨fun _ _ _ => le_rfl, le_self_add, next⟩

end FlashProve.Compiler.Twin
