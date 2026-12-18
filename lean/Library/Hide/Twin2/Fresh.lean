-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
Hide/Twin2/Fresh.lean: sub-laws that resampling a coordinate keeps, and the mass of the values at which a fixed string meets a hidden input.
About definitions, not programs. Shared with VCV-io (`tsum_bind`, after Prob/Count.lean of FlashProve 0.16.0): CREDITS.md, section 4.
-/
import Face.HidesForm
import Hide.Twin2.Addr
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference
variable {G K X Ω Out : Type}

/-- Resampling by res keeps the sub-law m. -/
def Stable (m : G → ℝ≥0∞) (res : G → PMF G) : Prop := ∀ f : G → ℝ≥0∞, ∑' g, m g * f g = ∑' g, m g * ∑' g', res g g' * f g'

/-- res doesn't change k. -/
def Keeps (res : G → PMF G) (k : G → X) : Prop := ∀ g g', res g g' ≠ 0 → k g' = k g

theorem Stable.mul {m k : G → ℝ≥0∞} {res : G → PMF G} (h : Stable m res) (hk : Keeps res k) : Stable (fun g => m g * k g) res := fun f => by
  simp only [mul_assoc]
  rw [h fun g => k g * f g]
  refine tsum_congr fun g => congrArg _ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun g' => ?_
  by_cases z : res g g' = 0
  · simp [z]
  · rw [hk g g' z, mul_left_comm]

theorem tsum_bind (p : PMF Ω) (k : Ω → PMF G) (f : G → ℝ≥0∞) : ∑' g, p.bind k g * f g = ∑' ω, p ω * ∑' g, k ω g * f g := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem tsum_map (p : PMF Ω) (v : Ω → G) (f : G → ℝ≥0∞) : ∑' g, p.map v g * f g = ∑' ω, p ω * f (v ω) := by
  rw [PMF.map, tsum_bind]
  refine tsum_congr fun ω => congrArg _ ?_
  rw [tsum_eq_single (v ω) fun g hg => by simp [hg]]
  simp

theorem stable_of_bind {p : PMF G} {res : G → PMF G} (h : p.bind res = p) : Stable p res := fun f => by
  rw [← tsum_bind, h]

/-- Another salt of n bytes. -/
def resalt (n : ℕ) (replace : Bytes → G → G) (g : G) : PMF G := (lawOf (drawBytes n)).map (replace · g)

theorem FreshIn.stable {law : PMF Ω} {value : Ω → G} {n : ℕ} {replace : Bytes → G → G} (h : FreshIn law value n replace) :
    Stable (law.map value) (resalt n replace) :=
  stable_of_bind (by rw [PMF.bind_map]; exact h.symm)

theorem event_eq (p : PMF G) (E : Set G) : eventProbability p E = ∑' g, p g * E.indicator 1 g := by
  rw [eventProbability, PMF.toOuterMeasure_apply]
  exact tsum_congr fun g => by by_cases h : g ∈ E <;> simp [h]

theorem littleEndian_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : littleEndian n a = littleEndian n b) : a = b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have c : ∀ x, littleEndian (n + 1) x = x.toUInt8 :: littleEndian n (x / 256) := fun x => by
      simp only [littleEndian, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, true_and]
      exact List.map_congr_left fun i _ => by rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 8]
    rw [c, c, List.cons.injEq] at e
    have q := ih (a := a / 256) (b := b / 256) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) e.2
    have r := congrArg UInt8.toNat e.1
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at r
    omega

theorem lawOf_drawBytes (n : ℕ) : lawOf (drawBytes n) = (PMF.uniformOfFintype (Fin (256 ^ n - 1 + 1))).map fun v => littleEndian n v.val := rfl

/-- A set that holds at most one string of n bytes is met by a drawn one with probability 256 ^ -n. -/
theorem drawBytes_le {n : ℕ} {E : Set Bytes} (one : ∀ s ∈ E, ∀ s' ∈ E, s.length = n → s'.length = n → s = s') :
    eventProbability (lawOf (drawBytes n)) E ≤ 1 / 256 ^ n := by
  have p : 256 ^ n - 1 + 1 = 256 ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  rw [lawOf_drawBytes, event_eq, tsum_map]
  by_cases h : ∃ v : Fin (256 ^ n - 1 + 1), littleEndian n v ∈ E
  · obtain ⟨v, hv⟩ := h
    rw [tsum_eq_single v fun u hu => by
      rw [Set.indicator_of_notMem fun m => hu (Fin.ext (littleEndian_inj (u.2.trans_eq p) (v.2.trans_eq p) (one _ m _ hv (by simp [littleEndian]) (by simp [littleEndian])))), mul_zero]]
    simp [hv, p]
  · simp [Set.indicator_of_notMem fun m => h ⟨_, m⟩]

/-- One resampling after another. -/
theorem Stable.then {m : G → ℝ≥0∞} {r r' : G → PMF G} (h : Stable m r) (h' : Stable m r') : Stable m fun g => (r g).bind r' := fun f => by
  simp only [tsum_bind]
  rw [h' f, h]

theorem Keeps.then {r r' : G → PMF G} {k : G → X} (h : Keeps r k) (h' : Keeps r' k) : Keeps (fun g => (r g).bind r') k := fun g g' z => by
  obtain ⟨u, a, b⟩ := (PMF.mem_support_bind_iff ..).1 (show g' ∈ ((r g).bind r').support from z)
  exact (h' u g' b).trans (h g u a)

/-- Two independent draws. -/
def both (p : PMF G) (q : PMF X) : PMF (G × X) := p.bind fun g => q.map (g, ·)

theorem Stable.fst {p : PMF G} {r : G → PMF G} (h : Stable p r) (q : PMF X) : Stable (both p q) fun z => (r z.1).map (·, z.2) := fun f => by
  simp only [both, tsum_bind, tsum_map]
  rw [h]
  refine tsum_congr fun g => congrArg _ ?_
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (r g _)]
  exact ENNReal.tsum_comm

theorem Stable.snd (p : PMF G) {q : PMF X} {r : X → PMF X} (h : Stable q r) : Stable (both p q) fun z => (r z.2).map (z.1, ·) := fun f => by
  simp only [both, tsum_bind, tsum_map]
  exact tsum_congr fun g => congrArg _ (h fun x => f (g, x))

theorem tsum_swap (p : G → ℝ≥0∞) (q : X → ℝ≥0∞) (f : G → X → ℝ≥0∞) : ∑' x, q x * ∑' g, p g * f g x = ∑' g, p g * ∑' x, q x * f g x := by
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (p _)]
  exact ENNReal.tsum_comm

/-- Another label at the address a. -/
def relabel (a : K) (ω : K → Digest) : PMF (K → Digest) := (PMF.uniformOfFintype Digest).map (Function.update ω a)

theorem labLaw_stable {S : Finset K} {a : K} (ha : a ∈ S) : Stable (HashCore.Hide.Twin2.Addr.labLaw S) (relabel a) := fun f => by
  simp only [relabel, tsum_map]
  refine (HashCore.Hide.Twin2.Addr.labLaw_update ha fun _ => f).symm.trans ?_
  unfold _root_.Prob.expect
  exact tsum_swap _ _ fun ω d => f (Function.update ω a d)

theorem Keeps.relabel {a : K} {k : (K → Digest) → X} (h : ∀ ω d, k (Function.update ω a d) = k ω) : Keeps (relabel a) k := fun g g' z => by
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show g' ∈ (Twin.relabel a g).support from z)
  exact h g s

/-- A fresh label is a given one with probability 2 ^ -256; what follows may depend on it. -/
theorem relabel_le {a : K} {ω : K → Digest} {r : (K → Digest) → PMF X} {E : Set X} (d : Digest) {δ : ℝ≥0∞}
    (off : ∀ e, e ≠ d → eventProbability (r (Function.update ω a e)) E = 0) (on : eventProbability (r (Function.update ω a d)) E ≤ δ) :
    eventProbability ((relabel a ω).bind r) E ≤ 1 / 2 ^ 256 * δ := by
  rw [event_eq, tsum_bind, relabel, tsum_map, tsum_eq_single d fun e he => by rw [← event_eq, off e he, mul_zero], ← event_eq]
  exact mul_le_mul' (by simp; norm_num) on

theorem event_pure (x : X) (E : Set X) : eventProbability (PMF.pure x) E = if x ∈ E then 1 else 0 := PMF.toOuterMeasure_pure_apply ..

/-- One label. -/
theorem relabel_one {a : K} {ω : K → Digest} {E : Set (K → Digest)} (d : Digest) (h : ∀ ω' ∈ E, ω' a = d) : eventProbability (relabel a ω) E ≤ 1 / 2 ^ 256 := by
  simpa using relabel_le (a := a) (ω := ω) (r := PMF.pure) (E := E) d (δ := 1)
    (fun e he => by rw [event_pure, if_neg fun m => he (by simpa using h _ m)]) (by rw [event_pure]; split <;> simp)

/-- Two labels. -/
theorem relabel_two {a b : K} (ab : a ≠ b) {ω : K → Digest} {E : Set (K → Digest)} (d d' : Digest) (h : ∀ ω' ∈ E, ω' a = d ∧ ω' b = d') :
    eventProbability ((relabel a ω).bind (relabel b)) E ≤ 1 / 2 ^ 512 := by
  refine (relabel_le d (fun e he => ?_) (relabel_one d' fun _ m => (h _ m).2)).trans_eq ?_
  · rw [eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro ω' s m
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 s
    exact he (by simpa [ab] using (h _ m).1)
  · simp only [one_div, ENNReal.inv_pow, ← pow_add]

/-- An event that each resampling meets with at most δ has at most that share of a stable sub-law. -/
theorem Stable.le {m : G → ℝ≥0∞} {res : G → PMF G} (h : Stable m res) {E : Set G} {δ : ℝ≥0∞} (hE : ∀ g, m g ≠ 0 → eventProbability (res g) E ≤ δ) :
    ∑' g, m g * E.indicator 1 g ≤ δ * ∑' g, m g := by
  rw [h, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases z : m g = 0
  · simp [z]
  · rw [← event_eq, mul_comm]; exact mul_le_mul' (hE g z) le_rfl

/-- **A fixed string meets a hidden input rarely**: the event E is covered by the events of the keys. -/
theorem hit_le {m : G → ℝ≥0∞} (keys : Finset K) {res : K → G → PMF G} (h : ∀ κ ∈ keys, Stable m (res κ)) {E : Set G} {At : K → Set G}
    (cover : ∀ g ∈ E, m g ≠ 0 → ∃ κ ∈ keys, g ∈ At κ) {δ : K → ℝ≥0∞} (hE : ∀ κ ∈ keys, ∀ g, m g ≠ 0 → eventProbability (res κ g) (At κ) ≤ δ κ) :
    ∑' g, m g * E.indicator 1 g ≤ (∑ κ ∈ keys, δ κ) * ∑' g, m g := by
  calc _ ≤ ∑' g, ∑ κ ∈ keys, m g * (At κ).indicator 1 g := ENNReal.tsum_le_tsum fun g => by
        by_cases z : g ∈ E ∧ m g ≠ 0
        · obtain ⟨κ, a, b⟩ := cover g z.1 z.2
          exact le_trans (by simp [z.1, b]) (Finset.single_le_sum (f := fun κ => m g * (At κ).indicator 1 g) (fun _ _ => zero_le) a)
        · rcases not_and_or.1 z with z | z
          · simp [z]
          · simp [not_not.1 z]
    _ = ∑ κ ∈ keys, ∑' g, m g * (At κ).indicator 1 g := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun κ a => (h κ a).le (hE κ a)

/-- **A guess from the view meets a hidden input rarely.** At each value o of the view, the keys that the guess may meet leave the event «view = o» unchanged. -/
theorem shut_le {p : PMF G} (view : G → Out) {res : K → G → PMF G} (h : ∀ κ, Stable p (res κ)) (keys : Out → Finset K)
    (same : ∀ o, ∀ κ ∈ keys o, Keeps (res κ) (view · = o)) {E : Set G} {At : Out → K → Set G} (cover : ∀ g ∈ E, p g ≠ 0 → ∃ κ ∈ keys (view g), g ∈ At (view g) κ)
    {δ : K → ℝ≥0∞} (hE : ∀ o, ∀ κ ∈ keys o, ∀ g, p g ≠ 0 → view g = o → eventProbability (res κ g) (At o κ) ≤ δ κ) {ε : ℝ≥0∞} (sum : ∀ o, ∑ κ ∈ keys o, δ κ ≤ ε) :
    eventProbability p E ≤ ε := by
  let m (o : Out) (g : G) : ℝ≥0∞ := p g * if view g = o then 1 else 0
  have one : ∀ f : G → ℝ≥0∞, ∑' o, ∑' g, m o g * f g = ∑' g, p g * f g := fun f => by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun g => ?_
    rw [tsum_eq_single (view g) fun o ho => by simp [m, Ne.symm ho]]
    simp [m]
  have nz : ∀ {o g}, m o g ≠ 0 → p g ≠ 0 ∧ view g = o := fun z => by simpa [m, and_comm] using z
  rw [event_eq, ← one]
  calc _ ≤ ∑' o, ε * ∑' g, m o g := ENNReal.tsum_le_tsum fun o =>
        (hit_le (keys o) (fun κ a => (h κ).mul fun g g' z => by simp only [show (view g' = o) = (view g = o) from same o κ a g g' z]) (fun g a z => (nz z).2 ▸ cover g a (nz z).1)
          fun κ a g z => hE o κ a g (nz z).1 (nz z).2).trans (mul_le_mul' (sum o) le_rfl)
    _ = ε := by simpa [ENNReal.tsum_mul_left] using congrArg (ε * ·) (one 1)

end FlashProve.Compiler.Twin
