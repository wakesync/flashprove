-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Cells.lean: the chance of an event on the answers to short inputs, given all answers
outside a set of inputs.
-/
import HashCoreProof.FS.Game
import HashCoreProof.FS.Bits
import HashCoreProof.Base.Chance
import HashCoreProof.FS.Cells_c
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Game

/-- The inputs of at most 64 bytes. Every cell has such an input. -/
abbrev Sh := {x : Bytes // x.length ≤ 64}

instance : Finite UInt8 := Finite.of_injective UInt8.toFin fun _ _ e => UInt8.toFin_inj.1 e
@[irreducible] instance : Fintype Sh := (List.finite_length_le UInt8 64).fintype

/-- Answers to short inputs as a function, 0 elsewhere. -/
def ext (a : Sh → Dig) : Fn := fun y => if h : y.length ≤ 64 then a ⟨y, h⟩ else 0

/-- f on short inputs, 0 elsewhere. -/
def short (f : Fn) : Fn := ext fun y => f y.1

theorem short_eq {f : Fn} {y : Bytes} (h : y.length ≤ 64) : short f y = f y := dif_pos h

/-- The hash function on byte strings that h stands for. -/
def fn (h : Hash) : Fn := fun b => digOfDigest (h (bitsOfBytes b))

/-- a on U, g elsewhere. -/
def mix (U : Set Bytes) (a g : Fn) : Fn := fun y => if y ∈ U then a y else g y

/-- E has chance at most B, whatever the answers outside U are. -/
def Ch (U : Set Bytes) (E : Set Fn) (B : ℝ≥0∞) : Prop :=
  ∀ g, avg (fun a : Sh → Dig => if mix U (ext a) g ∈ E then 1 else 0) ≤ B

theorem ind_mono {p q : Prop} (h : p → q) : (if p then (1 : ℝ≥0∞) else 0) ≤ if q then 1 else 0 := by
  by_cases a : p <;> simp [a, h]

namespace Ch
variable {U U' : Set Bytes} {E E' : Set Fn} {B B' : ℝ≥0∞}

theorem le (h : Ch U E B) (e : B ≤ B') : Ch U E B' := fun g => (h g).trans e

theorem sub (h : Ch U E' B) (e : E ⊆ E') : Ch U E B := fun g =>
  (avg_mono fun _ => ind_mono fun m => e m).trans (h g)

theorem empty : Ch U ∅ B := fun _ => avg_le fun _ => by simp

theorem union (h : Ch U E B) (h' : Ch U E' B') : Ch U (E ∪ E') (B + B') := fun g => by
  refine le_trans (avg_mono fun a => ?_) ((avg_add _ _).le.trans (add_le_add (h g) (h' g)))
  by_cases a : mix U (ext a) g ∈ E <;> simp [a]

theorem list {ι : Type} {F : ι → Set Fn} {b : ι → ℝ≥0∞} : ∀ l : List ι,
    (∀ i ∈ l, Ch U (F i) (b i)) → Ch U {g | ∃ i ∈ l, g ∈ F i} (l.map b).sum
  | [], _ => empty.sub fun _ ⟨_, m, _⟩ => nomatch m
  | i :: l, h => ((h i List.mem_cons_self).union
      (list l fun j m => h j (List.mem_cons_of_mem _ m))).sub fun _ ⟨j, m, q⟩ =>
        (List.mem_cons.1 m).elim (fun e => .inl (e ▸ q)) fun m => .inr ⟨j, m, q⟩

/-- Fewer answers given. -/
theorem mono (h : Ch U E B) (s : U ⊆ U') : Ch U' E B := fun g => by
  let sw : (Sh → Dig) × (Sh → Dig) → (Sh → Dig) × (Sh → Dig) := fun z =>
    (fun y => if y.1 ∈ U then z.1 y else z.2 y, fun y => if y.1 ∈ U then z.2 y else z.1 y)
  have inv : Function.Involutive sw := fun z => by
    ext y <;> by_cases m : y.1 ∈ U <;> simp [sw, m]
  let F : (Sh → Dig) → ℝ≥0∞ := fun a => if mix U' (ext a) g ∈ E then 1 else 0
  have e1 : avg F = avg fun z : (Sh → Dig) × (Sh → Dig) => F z.1 := by
    rw [avg_prod]; exact (avg_const _).symm
  show avg F ≤ B
  rw [e1, ← avg_equiv inv.toPerm, avg_prod]
  refine avg_le fun b => le_trans (le_of_eq (congrArg avg (funext fun a => ?_))) (h (mix U' (ext b) g))
  have : mix U' (ext (sw (a, b)).1) g = mix U (ext a) (mix U' (ext b) g) := by
    funext y
    by_cases m : y ∈ U
    · simp [mix, ext, sw, m, s m]
    · simp [mix, ext, sw, m]
  simp only [F, Function.Involutive.coe_toPerm, this]

end Ch

theorem avg_marginal {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (ι : I → J) (inj : Function.Injective ι)
    (F : (I → Dig) → ℝ≥0∞) : avg (fun a : J → Dig => F fun i => a (ι i)) = avg F := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range ι) fun _ => Dig).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective ι inj).symm (Equiv.refl Dig)) (Equiv.refl _))
  have : (fun a : J → Dig => F fun i => a (ι i)) = fun a => (fun z => F z.1) (e a) := rfl
  rw [this]
  refine (avg_equiv e fun z => F z.1).trans ?_
  exact (avg_prod _).trans (avg_const (ι := {x // x ∉ Set.range ι} → Dig) (avg F))

/-- An event on the answers to different short inputs has its chance under uniform digests. -/
theorem Ch.cells {I : Type} [Fintype I] [DecidableEq I] (ι : I → Bytes) (inj : Function.Injective ι)
    (sh : ∀ i, (ι i).length ≤ 64) (A : Set (I → Dig)) :
    Ch (Set.range ι) {g | (fun i => g (ι i)) ∈ A}
      (eventProbability (PMF.uniformOfFintype (I → Dig)) A) := fun g => by
  rw [prob_uniform, ← avg_marginal (J := Sh)
    (fun i => (⟨ι i, sh i⟩ : Sh)) (fun i j e => inj (congrArg Subtype.val e))]
  refine avg_mono fun a => le_of_eq ?_
  have : (fun i => mix (Set.range ι) (ext a) g (ι i)) = fun i => a ⟨ι i, sh i⟩ := by
    funext i; simp [mix, ext, sh i]
  simp only [Set.mem_setOf, this]

/-! ## From the law of the hash function -/

/-- A function that reads finitely many answers is measurable. -/
theorem measurable_of_local {S : Set BitString} (fin : S.Finite) {F : Hash → ℝ≥0∞}
    (h : ∀ a b : Hash, (∀ x ∈ S, a x = b x) → F a = F b) : Measurable F := by
  haveI := fin.to_subtype
  let G : (S → Digest) → ℝ≥0∞ := fun r => F fun x => if m : x ∈ S then r ⟨x, m⟩ else default
  have : F = G ∘ fun a (x : S) => a x.1 := funext fun a => h _ _ fun x m => by simp [m]
  rw [this]
  exact (measurable_of_countable G).comp (measurable_pi_lambda _ fun x => measurable_pi_apply x.1)

/-- The answers to short inputs are uniform. -/
theorem lintegral_short (F : (Sh → Dig) → ℝ≥0∞) :
    ∫⁻ h, F (fun y => fn h y.1) ∂μ = avg F := by
  have inj : Function.Injective fun y : Sh => bitsOfBytes y.1 :=
    bitsOfBytes_injective.comp Subtype.val_injective
  have one : ∀ a : Sh → Dig, μ {h | (fun y : Sh => fn h y.1) = a} = (Fintype.card (Sh → Dig) : ℝ≥0∞)⁻¹ :=
    fun a => by
    have : {h : Hash | (fun y : Sh => fn h y.1) = a} =
        Set.pi (Finset.univ.image fun y : Sh => bitsOfBytes y.1)
          fun x => {digestOfDig (ext a (bytesOfBits x))} := by
      ext h
      simp only [Set.mem_setOf, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.forall_mem_range, bytesOfBits_bitsOfBytes, Set.mem_singleton_iff, fn]
      rw [funext_iff]
      exact forall_congr' fun y => by
        rw [ext, dif_pos y.2]
        exact ⟨fun e => by rw [← e, digestOfDig_digOfDigest], fun e => by rw [e, digOfDigest_digestOfDig]⟩
    rw [this, μ, uniformRandomOracle, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    rw [Finset.prod_const, Finset.card_image_of_injective _ inj, Fintype.card_fun (α := Sh),
      Fintype.card_congr digEquiv, Nat.cast_pow, ENNReal.inv_pow, Finset.card_univ]
  have ms : ∀ a : Sh → Dig, MeasurableSet {h : Hash | (fun y : Sh => fn h y.1) = a} := fun a => by
    have := measurable_of_local (Set.finite_range fun y : Sh => bitsOfBytes y.1)
      (F := fun h => if (fun y : Sh => fn h y.1) = a then 1 else 0) fun h h' e => by
        beta_reduce
        rw [show (fun y : Sh => fn h y.1) = fun y : Sh => fn h' y.1 from
          funext fun y => congrArg digOfDigest (e _ ⟨y, rfl⟩)]
    convert this (measurableSet_singleton 1) using 1
    ext h; simp
  have : (fun h => F fun y => fn h y.1) = fun h => ∑ a : Sh → Dig,
      {h : Hash | (fun y : Sh => fn h y.1) = a}.indicator (fun _ => F a) h := by
    funext h; simp [Set.indicator_apply]
  rw [this, lintegral_finset_sum _ fun a _ => measurable_const.indicator (ms a), avg]
  exact Finset.sum_congr rfl fun a _ => by rw [lintegral_indicator_const (ms a), one, mul_comm]

/-- Given the queries xs, an event on short answers has the chance that Ch gives it on the inputs
that were not asked. -/
theorem Ch.given {xs : Qs} {E : Set Fn} {B : ℝ≥0∞} (c : Ch {y | bitsOfBytes y ∉ xs} E B) (h₀ : Hash) :
    ∫⁻ h, (if short (fn (ov xs h₀ h)) ∈ E then 1 else 0) ∂μ ≤ B := by
  refine le_trans (le_of_eq ?_) (c (short (fn h₀)))
  rw [← lintegral_short]
  refine congrArg _ (funext fun h => ?_)
  have : short (fn (ov xs h₀ h))
      = mix {y | bitsOfBytes y ∉ xs} (ext fun y => fn h y.1) (short (fn h₀)) := by
    funext y
    by_cases a : bitsOfBytes y ∈ xs <;> by_cases b : y.length ≤ 64 <;> simp [short, ext, mix, fn, ov, a, b]
  rw [this]

end HashCore.Game
