-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Average.lean: from the compiler's theorem on zero knowledge at each string that can be drawn to the theorem over a drawn string.
A string can be drawn if equal names have equal pieces (Drawn); Face's "mean" runs over these strings alone, so no condition on the names is needed.
- prob_mean: the random oracle is the string drawn first, then the oracle with the string's values prescribed.
- ideal_mean: the compiler's simulator from an empty table is the simulator from the values of a drawn string.
- average: ZeroKnowledgeAtValuesBy at every drawn string, with the abort of that string, gives ZeroKnowledgeBy with the mean abort (Hides.rare).
It proves nothing at a fixed string: that is the premise.
-/
import Hide.Twin2.Tags
import Hide.Twin2.Replay

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory

namespace FlashProve.Compiler.Twin2
open VerifiableInference

local notation "RA" => RandomizedOracleAlgorithm

variable {α β : Type}

/-! ## 1. Strings that can be drawn -/

/-- A string that drawString can give: equal names have equal pieces. -/
def Drawn (names string : List Bytes) : Prop := ∃ d : Bytes → Digest, string = names.map fun name => digestBytes (d name)

theorem Drawn.coins {names string : List Bytes} (drawn : Drawn names string) : Coins names.length string := by
  obtain ⟨d, rfl⟩ := drawn
  refine ⟨List.length_map _, fun coin mem => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
  exact Proof.digestBytes_length _

/-- The input at which a piece is drawn. -/
def pieceInput (name : Bytes) : BitString := HashCore.Hide.Twin2.bits (tagged 11 name)

theorem pieceInput_inj : Function.Injective pieceInput := fun _ _ e =>
  (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (HashCore.Hide.Twin2.bits_inj e)).2

theorem lookup_graph {κ γ ι : Type} [BEq κ] [LawfulBEq κ] {f : ι → κ} (inj : Function.Injective f) (g : ι → γ) {n : ι} :
    ∀ {l : List ι}, n ∈ l → (l.map fun a => (f a, g a)).lookup (f n) = some (g n)
  | a :: l, mem => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : f n = f a
    · rw [inj e, beq_self_eq_true]
    · rw [show (f n == f a) = false from beq_false_of_ne e]
      exact lookup_graph inj g ((List.mem_cons.1 mem).resolve_left fun q => e (q ▸ rfl))

/-- The values of a drawn string: at the input of a name its digest. -/
theorem stringValues_at (names : List Bytes) (d : Bytes → Digest) {name : Bytes} (mem : name ∈ names) :
    stringValues names (names.map fun name => digestBytes (d name)) (pieceInput name) = some (d name) := by
  have z : (stringInputs names).zip (names.map fun name => digestBytes (d name)) = names.map fun name => (pieceInput name, digestBytes (d name)) := by
    rw [show stringInputs names = names.map pieceInput from rfl, List.zip_map']
  rw [stringValues, z, lookup_graph pieceInput_inj _ mem, Option.map_some]
  exact congrArg some (Proof.pieceDigest_digestBytes (d name))

theorem stringValues_off (names string : List Bytes) {input : BitString} (off : input ∉ stringInputs names) : stringValues names string input = none := by
  rw [stringValues, Option.map_eq_none_iff, List.lookup_eq_none_iff]
  exact fun pair mem => bne_iff_ne.2 fun same => off (same ▸ (List.of_mem_zip mem).1)

/-- With its values prescribed, the string is drawn. -/
theorem drawString_at {names string : List Bytes} (drawn : Drawn names string) (h : Hash) :
    (drawString names).evaluate (hashWithValues (stringValues names string) h) = string := by
  obtain ⟨d, rfl⟩ := drawn
  rw [Proof.evaluate_drawString]
  refine List.map_congr_left fun name mem => ?_
  show digestBytes (hashWithValues _ h (pieceInput name)) = _
  rw [hashWithValues, stringValues_at names d mem, Option.getD_some]

theorem map_attach {γ δ : Type} (l : List γ) (g : γ → δ) : (l.attach.map fun x => g x.1) = l.map g := by
  conv_rhs => rw [← List.attach_map_subtype_val l, List.map_map]
  rfl

/-- The strings of "mean". -/
theorem drawn_attach (names : List Bytes) (digests : {name // name ∈ names} → Digest) :
    Drawn names (names.attach.map fun name => digestBytes (digests name)) := by
  refine ⟨fun name => if h : name ∈ names then digests ⟨name, h⟩ else default, ?_⟩
  rw [← map_attach names fun name => digestBytes (if h : name ∈ names then digests ⟨name, h⟩ else default)]
  exact List.map_congr_left fun name _ => by rw [dif_pos name.2]

theorem mean_congr_drawn {names : List Bytes} {f g : List Bytes → ℝ≥0∞} (same : ∀ string, Drawn names string → f string = g string) :
    mean names f = mean names g :=
  tsum_congr fun digests => by rw [same _ (drawn_attach names digests)]

theorem mean_mono_drawn {names : List Bytes} {f g : List Bytes → ℝ≥0∞} (le : ∀ string, Drawn names string → f string ≤ g string) :
    mean names f ≤ mean names g :=
  ENNReal.tsum_le_tsum fun digests => mul_le_mul_right (le _ (drawn_attach names digests)) _

theorem mean_const (names : List Bytes) (c : ℝ≥0∞) : mean names (fun _ => c) = c := by
  rw [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mean_add (names : List Bytes) (f g : List Bytes → ℝ≥0∞) : mean names (fun s => f s + g s) = mean names f + mean names g := by
  simp only [mean, mul_add, ENNReal.tsum_add]

theorem mean_mul (names : List Bytes) (c : ℝ≥0∞) (f : List Bytes → ℝ≥0∞) : mean names (fun s => c * f s) = c * mean names f := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-! ## 2. The real side -/

/-- Finitely many values of the random oracle, at distinct inputs, are uniform. -/
theorem lintegral_at {S : Type} [Fintype S] [all : Fintype (S → Digest)] (inp : S → BitString) (inj : Function.Injective inp) (G : (S → Digest) → ℝ≥0∞) :
    ∫⁻ h, G (fun s => h (inp s)) ∂uniformRandomOracle = ∑' f, PMF.uniformOfFintype (S → Digest) f * G f := by
  obtain rfl : all = Pi.instFintype := Subsingleton.elim _ _
  have hρ : Measurable (fun (h : Hash) (s : S) => h (inp s)) := measurable_pi_lambda _ fun s => measurable_pi_apply _
  rw [← lintegral_map (f := G) (.of_discrete) hρ, lintegral_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_comm]; congr 1
  rw [Measure.map_apply hρ (measurableSet_singleton f)]
  have e : (fun (h : Hash) (s : S) => h (inp s)) ⁻¹' {f} =
      Set.pi (Finset.univ.image inp : Finset BitString) (fun x => {d | ∀ s, inp s = x → f s = d}) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_setOf_eq, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro rfl s t q; rw [inj q]
    · intro all; funext s; exact (all s s rfl).symm
  rw [e, uniformRandomOracle, Measure.infinitePi_pi _ (fun _ _ => .of_discrete), Finset.prod_image (fun a _ b _ q => inj q)]
  have one : ∀ s, {d | ∀ t, inp t = inp s → f t = d} = ({f s} : Set Digest) := fun s => by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun all => (all s rfl).symm, fun q t r => by rw [inj r, q]⟩
  simp only [one, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  have c : Fintype.card (S → Digest) = Fintype.card Digest ^ Fintype.card S := Fintype.card_fun
  rw [Finset.prod_const, Finset.card_univ, c, Nat.cast_pow, ENNReal.inv_pow]

/-- **The string of a uniform hash function has the law of "mean".** -/
theorem string_mean (names : List Bytes) (value : List Bytes → ℝ≥0∞) :
    ∫⁻ h, value ((drawString names).evaluate h) ∂uniformRandomOracle = mean names value := by
  unfold mean
  have key := fun all => @lintegral_at {name // name ∈ names} inferInstance all (fun name => pieceInput name.1)
    (fun a b e => Subtype.ext (pieceInput_inj e)) fun digests => value (names.attach.map fun name => digestBytes (digests name))
  refine Eq.trans (lintegral_congr fun h => ?_) (key _)
  rw [Proof.evaluate_drawString, map_attach names fun name => digestBytes (h (pieceInput name))]
  rfl

/-- The values of a hash function's own string are its values at the inputs of the names, whatever the names. -/
theorem own_values (names : List Bytes) (fixed h : Hash) :
    hashWithValues (stringValues names ((drawString names).evaluate fixed)) h = HashCore.Game.ov (stringInputs names) fixed h := by
  funext input
  rw [Proof.evaluate_drawString]
  by_cases m : input ∈ stringInputs names
  · obtain ⟨name, mem, rfl⟩ := List.mem_map.1 m
    rw [HashCore.Game.ov, if_pos m, hashWithValues]
    show (stringValues names (names.map fun name => digestBytes (fixed (pieceInput name))) (pieceInput name)).getD _ = fixed (pieceInput name)
    rw [stringValues_at names (fun name => fixed (pieceInput name)) mem, Option.getD_some]
  · rw [hashWithValues, stringValues_off names _ m, HashCore.Game.ov, if_neg m]; rfl

/-- **The random oracle is the string drawn first, then the oracle with the string's values prescribed.** No condition on the names. -/
theorem prob_mean (names : List Bytes) (experiment : RA α) (event : Set α) :
    Prob experiment event = mean names fun string => ProbWithValues (stringValues names string) experiment event := by
  rw [← string_mean]
  unfold ProbWithValues
  simp only [own_values]
  exact (Proof.average_ov (FlashProve.Proof.measurable_run event experiment) (stringInputs names)).symm

/-! ## 3. Distances and the error -/

theorem mean_sub_le (names : List Bytes) (f g : List Bytes → ℝ≥0∞) : mean names f - mean names g ≤ mean names fun s => f s - g s := by
  rw [tsub_le_iff_left, ← mean_add]
  exact mean_mono_drawn fun s _ => le_add_tsub

theorem distance_mean (names : List Bytes) (p q : List Bytes → Set α → ℝ≥0∞) :
    statisticalDistance (fun event => mean names (p · event)) (fun event => mean names (q · event)) ≤
      mean names fun string => statisticalDistance (p string) (q string) := by
  refine iSup_le fun event => max_le ?_ ?_
  · exact (mean_sub_le names _ _).trans (mean_mono_drawn fun s _ => (le_max_left _ _).trans (le_iSup (fun event => max (p s event - q s event) (q s event - p s event)) event))
  · exact (mean_sub_le names _ _).trans (mean_mono_drawn fun s _ => (le_max_right _ _).trans (le_iSup (fun event => max (p s event - q s event) (q s event - p s event)) event))

/-- The error is affine in the probability of a dropped attempt. -/
theorem hidingError_mean (names : List Bytes) (bounds : HidingBounds) (sizes : ProverSizes) (copies b q : ℕ) (abort : List Bytes → ℝ≥0∞)
    (rare : mean names abort ≤ bounds.abort) :
    (mean names fun string => hidingError { bounds with abort := abort string } sizes copies b q) ≤ hidingError bounds sizes copies b q := by
  simp only [hidingError, add_assoc]
  rw [mean_mul, mean_add, mean_mul, mean_const]
  gcongr

/-! ## 4. A table that holds uniform values in advance -/

open Prob in
/-- The table that holds ω at the inputs of the members of A. -/
def tableOn {S : Type} (inp : S → BitString) (A : Finset S) (ω : S → Digest) : Table := fun x =>
  if h : ∃ s, inp s = x then (if h.choose ∈ A then some (ω h.choose) else none) else none

theorem tableOn_at {S : Type} {inp : S → BitString} (inj : Function.Injective inp) (A : Finset S) (ω : S → Digest) (s : S) :
    tableOn inp A ω (inp s) = if s ∈ A then some (ω s) else none := by
  have h : ∃ t, inp t = inp s := ⟨s, rfl⟩
  rw [tableOn, dif_pos h, inj h.choose_spec]

theorem tableOn_off {S : Type} {inp : S → BitString} (A : Finset S) (ω : S → Digest) {x : BitString} (off : ¬ ∃ s, inp s = x) :
    tableOn inp A ω x = none := dif_neg off

theorem tableOn_insert {S : Type} {inp : S → BitString} (inj : Function.Injective inp) {A : Finset S} {a : S} (new : a ∉ A) (ω : S → Digest) :
    tableOn inp (insert a A) ω = (tableOn inp A ω).program (inp a, ω a) := by
  funext x
  by_cases h : ∃ s, inp s = x
  · obtain ⟨s, rfl⟩ := h
    simp only [Table.program, tableOn_at inj, Finset.mem_insert]
    by_cases e : s = a
    · subst e; simp [new]
    · have ne : inp s ≠ inp a := fun q => e (inj q)
      simp [e, ne]
  · have ne : x ≠ inp a := fun q => h ⟨a, q.symm⟩
    simp [Table.program, tableOn_off _ _ h, ne]

theorem tableOn_update {S : Type} {inp : S → BitString} (inj : Function.Injective inp) {A : Finset S} {a : S} (new : a ∉ A) (ω : S → Digest) (d : Digest) :
    tableOn inp A (Function.update ω a d) = tableOn inp A ω := by
  funext x
  by_cases h : ∃ s, inp s = x
  · obtain ⟨s, rfl⟩ := h
    simp only [tableOn_at inj]
    split_ifs with m
    · rw [Function.update_of_ne (fun q : s = a => new (q ▸ m))]
    · rfl
  · rw [tableOn_off _ _ h, tableOn_off _ _ h]

open Prob in
/-- **If a value does not change when a uniform answer is laid at one more input, it does not change when uniform answers are laid at finitely many.** -/
theorem expect_tableOn {S : Type} [Fintype S] [all : Fintype (S → Digest)] {inp : S → BitString} (inj : Function.Injective inp) (Ψ : Table → ℝ≥0∞)
    (fills : ∀ T s, expect (unif Digest) (fun d => Ψ (T.program (inp s, d))) = Ψ T) (A : Finset S) :
    expect (unif (S → Digest)) (fun ω => Ψ (tableOn inp A ω)) = Ψ fun _ => none := by
  obtain rfl : all = Pi.instFintype := Subsingleton.elim _ _
  induction A using Finset.induction_on with
  | empty =>
    have e : ∀ ω, tableOn inp ∅ ω = fun _ => none := fun ω => by
      funext x; unfold tableOn; split_ifs <;> simp_all
    simp only [e, expect_const]
  | insert a A new ih =>
    simp only [tableOn_insert inj new]
    rw [← HashCore.Hide.Twin2.Addr.unif_update a fun d ω => Ψ ((tableOn inp A ω).program (inp a, d))]
    simp only [tableOn_update inj new]
    rw [expect_comm]
    simp only [fills, ih]

/-- The values of a string of "mean" as such a table. -/
theorem stringValues_attach (names : List Bytes) (digests : {name // name ∈ names} → Digest) :
    stringValues names (names.attach.map fun name => digestBytes (digests name)) = tableOn (fun name : {name // name ∈ names} => pieceInput name.1) Finset.univ digests := by
  have inj : Function.Injective fun name : {name // name ∈ names} => pieceInput name.1 := fun a b e => Subtype.ext (pieceInput_inj e)
  have e : (names.attach.map fun name => digestBytes (digests name)) =
      names.map fun name => digestBytes (if h : name ∈ names then digests ⟨name, h⟩ else default) := by
    rw [← map_attach names fun name => digestBytes (if h : name ∈ names then digests ⟨name, h⟩ else default)]
    exact List.map_congr_left fun name _ => by rw [dif_pos name.2]
  funext x
  rw [e]
  by_cases h : ∃ s : {name // name ∈ names}, pieceInput s.1 = x
  · obtain ⟨s, rfl⟩ := h
    rw [stringValues_at names _ s.2, tableOn_at inj Finset.univ digests s, if_pos (Finset.mem_univ s), dif_pos s.2]
  · rw [tableOn_off _ _ h, stringValues_off]
    intro mem
    obtain ⟨name, m, q⟩ := List.mem_map.1 mem
    exact h ⟨⟨name, m⟩, q⟩

open Prob in
/-- **The same for "mean" and the values of a string.** -/
theorem mean_stringValues (names : List Bytes) (Ψ : Table → ℝ≥0∞)
    (fills : ∀ T name, expect (unif Digest) (fun d => Ψ (T.program (pieceInput name, d))) = Ψ T) :
    (mean names fun string => Ψ (stringValues names string)) = Ψ fun _ => none := by
  unfold mean
  simp only [stringValues_attach]
  have key := fun all => @expect_tableOn {name // name ∈ names} inferInstance all (fun name => pieceInput name.1)
    (fun a b e => Subtype.ext (pieceInput_inj e)) Ψ (fun T s => fills T s.1) Finset.univ
  exact key _

/-! ## 5. Steps that do not notice an answer laid in advance -/

/-- A uniform answer laid at an input that has none yet. -/
def fill (x : BitString) (T : Table) : PMF Table := (PMF.uniformOfFintype Digest).map fun d => T.program (x, d)

/-- A step on a table gives the same whether a uniform answer is laid at x before it or after it. -/
def Lazy (x : BitString) (K : Table → PMF (β × Table)) : Prop :=
  ∀ T, (fill x T).bind K = (K T).bind fun r => (fill x r.2).map fun T' => (r.1, T')

theorem program_swap (T : Table) {x y : BitString} (ne : x ≠ y) (d e : Digest) : (T.program (x, d)).program (y, e) = (T.program (y, e)).program (x, d) := by
  funext z
  simp only [Table.program]
  cases T z with
  | some v => simp
  | none =>
    by_cases a : z = x
    · have b : z ≠ y := fun q => ne (a ▸ q)
      simp [a, b, ne]
    · simp [a]

theorem program_twice (T : Table) (x : BitString) (d e : Digest) : (T.program (x, d)).program (x, e) = T.program (x, d) := by
  funext z
  simp only [Table.program]
  cases T z with
  | some v => simp
  | none => by_cases a : z = x <;> simp [a]

theorem program_at (T : Table) (x : BitString) (d : Digest) : T.program (x, d) x = some ((T x).getD d) := by
  simp only [Table.program]
  cases T x <;> simp

theorem program_off (T : Table) {x y : BitString} (ne : y ≠ x) (d : Digest) : T.program (x, d) y = T y := by
  simp only [Table.program, ne, if_false, Option.or_none]

theorem lazy_pure (x : BitString) (b : β) : Lazy x fun T => PMF.pure (b, T) := fun T => by
  simp only [fill, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- A change of the table that commutes with laying an answer at x. -/
theorem lazy_change (x : BitString) (b : β) (g : Table → Table) (comm : ∀ T d, g (T.program (x, d)) = (g T).program (x, d)) :
    Lazy x fun T => PMF.pure (b, g T) := fun T => by
  simp only [fill, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, comm]

theorem lazy_bind {γ : Type} {x : BitString} {K : Table → PMF (β × Table)} {L : β → Table → PMF (γ × Table)} (first : Lazy x K) (then' : ∀ b, Lazy x (L b)) :
    Lazy x fun T => (K T).bind fun r => L r.1 r.2 := fun T => by
  rw [← PMF.bind_bind, first T, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext r
  rw [PMF.bind_map]
  exact then' r.1 r.2

theorem lazy_draw {γ : Type} {x : BitString} (p : PMF γ) {K : γ → Table → PMF (β × Table)} (each : ∀ c, Lazy x (K c)) :
    Lazy x fun T => p.bind fun c => K c T := fun T => by
  rw [PMF.bind_comm, PMF.bind_bind]
  congr 1; funext c
  exact each c T

theorem lazy_map {γ : Type} {x : BitString} {K : Table → PMF (β × Table)} (lazy : Lazy x K) (f : β → γ) :
    Lazy x fun T => (K T).map fun r => (f r.1, r.2) := fun T => by
  have e : (fun T => (K T).map fun r => (f r.1, r.2)) = fun T => (K T).bind fun r => PMF.pure (f r.1, r.2) := by
    funext T; rfl
  rw [e]
  exact lazy_bind lazy (fun b => lazy_pure x (f b)) T

theorem lazy_answer (x y : BitString) : Lazy x fun T => T.answer y := fun T => by
  simp only [fill, Table.answer, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  by_cases e : y = x
  · subst e
    simp only [program_at, program_twice, Option.getD_some]
  · rw [PMF.bind_comm]
    simp only [program_off T e, program_swap T (Ne.symm e)]

theorem lazy_answeredBy (x : BitString) : ∀ p : RA β, Lazy x fun T => p.answeredBy Table.answer T
  | .done b => lazy_pure x b
  | .query y next => lazy_bind (lazy_answer x y) fun d => lazy_answeredBy x (next d)
  | .sample _ next => lazy_draw _ fun d => lazy_answeredBy x (next d)

theorem programAll_comm {x : BitString} (d : Digest) : ∀ (points : List (Bytes × Digest)) (T : Table),
    (∀ point ∈ points, HashCore.Hide.Twin2.bits point.1 ≠ x) → programAll (T.program (x, d)) points = (programAll T points).program (x, d)
  | [], _, _ => rfl
  | point :: rest, T, off => by
    show programAll ((T.program (x, d)).program (HashCore.Hide.Twin2.bits point.1, point.2)) rest = _
    rw [program_swap T (off point List.mem_cons_self).symm]
    exact programAll_comm d rest _ fun p m => off p (List.mem_cons_of_mem _ m)

/-- **A world whose steps do not notice φ shows the same after φ.** -/
theorem steps_fill {I : Interface} (W : World PMF I) (φ : W.State → PMF W.State)
    (query : ∀ σ x, (φ σ).bind (W.query · x) = (W.query σ x).bind fun r => (φ r.2).map fun σ' => (r.1, σ'))
    (batch : ∀ σ b, (φ σ).bind (W.batch · b) = (W.batch σ b).bind fun r => (φ r.2).map fun σ' => (r.1, σ'))
    (part : ∀ σ i ask, (φ σ).bind (W.part · i ask) = (W.part σ i ask).bind fun r => (φ r.2).map fun σ' => (r.1, σ'))
    (scheduler : ServiceView I → Option (Batch I.Mode)) : ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (σ : W.State),
      (φ σ).bind (W.steps scheduler adversary remaining view) = W.steps scheduler adversary remaining view σ
  | .stop, _, _, σ => PMF.bind_const _ _
  | .query x next, n, view, σ => by
    show (φ σ).bind (fun σ => (W.query σ x).bind fun r => W.steps scheduler (next r.1) n _ r.2) = (W.query σ x).bind fun r => W.steps scheduler (next r.1) n _ r.2
    rw [← PMF.bind_bind, query, PMF.bind_bind]
    congr 1; funext r
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    exact steps_fill W φ query batch part scheduler (next r.1) n _ r.2
  | .sample b next, n, view, σ => by
    show (φ σ).bind (fun σ => (W.draw b).bind fun d => W.steps scheduler (next d) n _ σ) = (W.draw b).bind fun d => W.steps scheduler (next d) n _ σ
    rw [PMF.bind_comm]
    congr 1; funext d
    exact steps_fill W φ query batch part scheduler (next d) n _ σ
  | .nextBatch _, 0, _, σ => PMF.bind_const _ _
  | .nextBatch next, n + 1, view, σ => by
    cases h : scheduler view with
    | none =>
      have e : ∀ σ, W.steps scheduler (.nextBatch next) (n + 1) view σ = PMF.pure view := fun σ => by simp only [World.steps, h]; rfl
      show (φ σ).bind (fun σ => W.steps scheduler (.nextBatch next) (n + 1) view σ) = _
      simp only [e]
      exact PMF.bind_const _ _
    | some b =>
      have e : ∀ σ, W.steps scheduler (.nextBatch next) (n + 1) view σ =
          (W.batch σ b).bind fun r => W.steps scheduler (next r.1) n { view with batches := view.batches ++ [r.1] } r.2 := fun σ => by
        simp only [World.steps, h]; rfl
      show (φ σ).bind (fun σ => W.steps scheduler (.nextBatch next) (n + 1) view σ) = _
      simp only [e]
      rw [← PMF.bind_bind, batch, PMF.bind_bind]
      congr 1; funext r
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      exact steps_fill W φ query batch part scheduler (next r.1) n _ r.2
  | .askPart i ask next, n, view, σ => by
    show (φ σ).bind (fun σ => (W.part σ i ask).bind fun r => W.steps scheduler (next r.1) n _ r.2) = (W.part σ i ask).bind fun r => W.steps scheduler (next r.1) n _ r.2
    rw [← PMF.bind_bind, part, PMF.bind_bind]
    congr 1; funext r
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    exact steps_fill W φ query batch part scheduler (next r.1) n _ r.2

/-- The same with a property of the first program's result, for all answers and random choices. -/
theorem lazy_bind_always {γ : Type} {x : BitString} {P : β → Prop} {L : β → Table → PMF (γ × Table)} (then' : ∀ b, P b → Lazy x (L b)) :
    ∀ p : RA β, p.Always P → Lazy x fun T => (p.answeredBy Table.answer T).bind fun r => L r.1 r.2
  | .done b, always => fun T => by
    show (fill x T).bind (fun T => (PMF.pure (b, T)).bind fun r => L r.1 r.2) = ((PMF.pure (b, T)).bind fun r => L r.1 r.2).bind _
    simp only [PMF.pure_bind]
    exact then' b always T
  | .query y next, always => by
    have e : (fun T => ((RandomizedOracleAlgorithm.query y next).answeredBy Table.answer T).bind fun r => L r.1 r.2) =
        fun T => (T.answer y).bind fun s => ((next s.1).answeredBy Table.answer s.2).bind fun r => L r.1 r.2 := by
      funext T
      exact PMF.bind_bind _ _ _
    rw [e]
    exact lazy_bind (lazy_answer x y) fun d => lazy_bind_always then' (next d) (always d)
  | .sample bound next, always => by
    have e : (fun T => ((RandomizedOracleAlgorithm.sample bound next).answeredBy Table.answer T).bind fun r => L r.1 r.2) =
        fun T => (PMF.uniformOfFintype (Fin (bound + 1))).bind fun d => ((next d).answeredBy Table.answer T).bind fun r => L r.1 r.2 := by
      funext T
      exact PMF.bind_bind _ _ _
    rw [e]
    exact lazy_draw _ fun d => lazy_bind_always then' (next d) (always d)

theorem always_of_forall {P : β → Prop} (all : ∀ b, P b) : ∀ p : RA β, p.Always P
  | .done b => all b
  | .query _ next => fun d => always_of_forall all (next d)
  | .sample _ next => fun d => always_of_forall all (next d)

theorem always_bind {γ : Type} {P : γ → Prop} (f : β → RA γ) : ∀ p : RA β, p.Always (fun b => (f b).Always P) → (p >>= f).Always P
  | .done _, always => always
  | .query _ next, always => fun d => always_bind f (next d) (always d)
  | .sample _ next, always => fun d => always_bind f (next d) (always d)

/-- A uniform answer laid in the table of a state. -/
def fillState {R₁ R₂ : Type} (x : BitString) (σ : (Table × R₁) × R₂) : PMF ((Table × R₁) × R₂) := (fill x σ.1.1).map fun T => ((T, σ.1.2), σ.2)

theorem of_lazy {R₁ R₂ γ : Type} {x : BitString} (op : (Table × R₁) × R₂ → PMF (γ × ((Table × R₁) × R₂)))
    (lazy : ∀ ρ₁ ρ₂, Lazy x fun T => (op ((T, ρ₁), ρ₂)).map fun r => ((r.1, r.2.1.2, r.2.2), r.2.1.1)) (σ : (Table × R₁) × R₂) :
    (fillState x σ).bind op = (op σ).bind fun r => (fillState x r.2).map fun σ' => (r.1, σ') := by
  have key := congrArg (PMF.map fun r : (γ × R₁ × R₂) × Table => (r.1.1, ((r.2, r.1.2.1), r.1.2.2))) (lazy σ.1.2 σ.2 σ.1.1)
  simp only [fillState, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.mk.eta, PMF.bind_pure] at key ⊢
  exact key

/-- The steps of a world do not read its start. -/
theorem steps_start {I : Interface} (W : World PMF I) (start' : PMF (Commitment × I.Published × W.State)) (scheduler : ServiceView I → Option (Batch I.Mode)) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (σ : W.State),
      World.steps ({ W with start := start' } : World PMF I) scheduler adversary remaining view σ = W.steps scheduler adversary remaining view σ
  | .stop, _, _, _ => rfl
  | .query x next, n, view, σ => by
    show (W.query σ x).bind _ = (W.query σ x).bind _
    congr 1; funext r
    exact steps_start W start' scheduler (next r.1) n _ r.2
  | .sample b next, n, view, σ => by
    show (W.draw b).bind _ = (W.draw b).bind _
    congr 1; funext d
    exact steps_start W start' scheduler (next d) n _ σ
  | .nextBatch _, 0, _, _ => rfl
  | .nextBatch next, n + 1, view, σ => by
    simp only [World.steps]
    cases scheduler view with
    | none => rfl
    | some b =>
      show (W.batch σ b).bind _ = (W.batch σ b).bind _
      congr 1; funext r
      exact steps_start W start' scheduler (next r.1) n _ r.2
  | .askPart i ask next, n, view, σ => by
    show (W.part σ i ask).bind _ = (W.part σ i ask).bind _
    congr 1; funext r
    exact steps_start W start' scheduler (next r.1) n _ r.2

theorem Lazy.congr {x : BitString} {K K' : Table → PMF (β × Table)} (same : ∀ T, K T = K' T) (lazy : Lazy x K') : Lazy x K := by
  rw [show K = K' from funext same]; exact lazy

theorem lookup_mem {κ γ : Type} [BEq κ] [LawfulBEq κ] {k : κ} {v : γ} : ∀ {l : List (κ × γ)}, l.lookup k = some v → (k, v) ∈ l
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases e : k == a
    · rw [e] at h
      rw [eq_of_beq e, Option.some.inj h]
      exact List.mem_cons_self
    · rw [Bool.eq_false_of_not_eq_true e] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ### The core's steps as steps on its table -/

section core

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- What the core fits to the corrupted requests of a batch. -/
def batchFitted (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (leaked : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    List (ℕ × Option (Bytes × List (Bytes × Digest))) :=
  ((requests.zip leaked.1).zip leaked.2).map fun ((request, passes), slot) =>
    (slot.val, if passes then drafter.fit mode draft slot request.prompt request.output else none)

/-- The points that the core programs with a batch. -/
def corePoints (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (leaked : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    List (Bytes × Digest) :=
  (List.range slots).flatMap fun slot => (((batchFitted drafter slots mode requests leaked draft).lookup slot).join.map (·.2)).getD []

theorem fit_uses {mode : Mode} {draft : Draft Outcome} {slot : ℕ} {prompt output : List Token} {made : Bytes × List (Bytes × Digest)}
    (fit : drafter.fit mode draft slot prompt output = some made) : ∀ point ∈ made.2, ∃ use ∈ [23, 6], ∃ bytes, point.1 = tagged use bytes := by
  unfold Drafter.fit at fit
  cases h : drafter.masks mode draft.outcome slot prompt output with
  | none => simp [h] at fit
  | some masks =>
    simp only [h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at fit
    subst fit
    intro point mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨23, by simp, _, rfl⟩
    · exact ⟨6, by simp, _, rfl⟩

theorem corePoints_uses (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (leaked : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    ∀ point ∈ corePoints drafter slots mode requests leaked draft, ∃ use ∈ [23, 6], ∃ bytes, point.1 = tagged use bytes := by
  intro point mem
  obtain ⟨slot, -, mem⟩ := List.mem_flatMap.1 mem
  cases h : (batchFitted drafter slots mode requests leaked draft).lookup slot with
  | none => simp [h] at mem
  | some found =>
    cases found with
    | none => simp [h] at mem
    | some made =>
      simp only [h, Option.join_some, Option.map_some, Option.getD_some] at mem
      have inside : (slot, some made) ∈ batchFitted drafter slots mode requests leaked draft := lookup_mem h
      obtain ⟨⟨⟨request, passes⟩, seat⟩, -, e⟩ := List.mem_map.1 inside
      simp only [Prod.mk.injEq] at e
      cases passes with
      | false => simp at e
      | true => exact fit_uses drafter (by simpa using e.2) point mem

theorem core_batch (slots : ℕ) (kept : drafter.Kept) (drafts : List (Draft Outcome × Option (List Bytes))) (mode : Mode) (requests : List ClientRequest)
    (leaked : List Bool × List (Fin slots)) : ∃ out : Draft Outcome → (proofsOnly Mode Published Report).BatchFile × (ℕ → (proofsOnly Mode Published Report).Package),
    ∀ table, (drafter.simulator slots).batch (table, kept, drafts) mode requests leaked =
      ((drafter.draft kept mode).answeredBy Table.answer table).bind fun r =>
        PMF.pure ((out r.1).1, (out r.1).2, programAll r.2 (corePoints drafter slots mode requests leaked r.1), kept, drafts ++ [(r.1, none)]) :=
  ⟨fun draft => ((draft.files, draft.root, fun slot => ((draft.slot slot).requestSeal, (draft.slot slot).nameSeal, (draft.slot slot).verdictSeal)),
    fun i => ((batchFitted drafter slots mode requests leaked draft).getD i default).map id (·.map (·.1))), fun _ => rfl⟩

end core

section core

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- The core's batch does not notice an answer laid at an input of no use 23 or 6. -/
theorem lazy_core_batch {x : BitString} (off : ∀ use ∈ [23, 6], ∀ bytes, HashCore.Hide.Twin2.bits (tagged use bytes) ≠ x) (slots : ℕ) (kept : drafter.Kept)
    (drafts : List (Draft Outcome × Option (List Bytes))) (mode : Mode) (requests : List ClientRequest) (leaked : List Bool × List (Fin slots)) :
    Lazy x fun table => ((drafter.simulator slots).batch (table, kept, drafts) mode requests leaked).map fun r => ((r.1, r.2.1, r.2.2.2), r.2.2.1) := by
  obtain ⟨out, form⟩ := core_batch drafter slots kept drafts mode requests leaked
  refine Lazy.congr (fun table => ?_) (lazy_bind (lazy_answeredBy x (drafter.draft kept mode)) fun draft =>
    lazy_change x ((out draft).1, (out draft).2, kept, drafts ++ [(draft, none)]) (programAll · (corePoints drafter slots mode requests leaked draft))
      fun T d => programAll_comm d _ T fun point mem => ?_)
  · rw [form]
    refine (PMF.map_bind _ _ _).trans ?_
    congr 1; funext r
    exact PMF.pure_map _ _
  · obtain ⟨use, m, bytes, e⟩ := corePoints_uses drafter slots mode requests leaked draft point mem
    rw [e]
    exact off use m bytes

/-- The core's part does not notice an answer laid at an input of no use 24 that the drafter's salts do not program. -/
theorem lazy_core_part {x : BitString} (off : ∀ bytes, HashCore.Hide.Twin2.bits (tagged 24 bytes) ≠ x)
    (salts : ∀ draft, (drafter.salts draft).Always fun r => ∀ point ∈ r.2, HashCore.Hide.Twin2.bits point.1 ≠ x) (slots : ℕ) (kept : drafter.Kept)
    (drafts : List (Draft Outcome × Option (List Bytes))) (i : ℕ) (ask : Unit) (reports : List Report) :
    Lazy x fun table => ((drafter.simulator slots).part (table, kept, drafts) i ask reports).map fun r => ((r.1, r.2.2), r.2.1) := by
  cases h : drafts[i]? with
  | none =>
    refine Lazy.congr (fun table => ?_) (lazy_pure x (none, kept, drafts))
    simp only [Drafter.simulator, h]
    exact PMF.pure_map _ _
  | some entry =>
    obtain ⟨draft, files⟩ := entry
    cases files with
    | some files =>
      refine Lazy.congr (fun table => ?_) (lazy_pure x (some (draft.files, files, reports), kept, drafts))
      simp only [Drafter.simulator, h]
      exact PMF.pure_map _ _
    | none =>
      refine Lazy.congr (fun table => ?_) (lazy_bind_always (P := fun r => ∀ point ∈ r.2, HashCore.Hide.Twin2.bits point.1 ≠ x)
        (L := fun r table => PMF.pure ((some (draft.files, ((List.range (drafter.bitChecked draft.outcome)).map fun slot => drafter.open draft (r.1 slot) slot (reports[slot]?.bind verdictOf)).map (·.1), reports),
          kept, drafts.set i (draft, some (((List.range (drafter.bitChecked draft.outcome)).map fun slot => drafter.open draft (r.1 slot) slot (reports[slot]?.bind verdictOf)).map (·.1)))),
          programAll table (((List.range (drafter.bitChecked draft.outcome)).map fun slot => drafter.open draft (r.1 slot) slot (reports[slot]?.bind verdictOf)).map (·.2) ++ r.2)))
        (fun r good => lazy_change x _ (programAll · _) fun T d => programAll_comm d _ T fun point mem => ?_) (drafter.salts draft) (salts draft))
      · simp only [Drafter.simulator, h]
        refine (PMF.map_bind _ _ _).trans ?_
        congr 1; funext r
        exact PMF.pure_map _ _
      · rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨opened, m, rfl⟩ := List.mem_map.1 mem
          obtain ⟨slot, -, rfl⟩ := List.mem_map.1 m
          exact off _
        · exact good point mem

end core

/-! ## 6. The ideal side -/

theorem off_piece {use : ℕ} (lt : use < 128) (ne : use ≠ 11) (bytes name : Bytes) : HashCore.Hide.Twin2.bits (tagged use bytes) ≠ pieceInput name :=
  fun e => ne (HashCore.Hide.Twin2.tagged_use lt (by norm_num) (HashCore.Hide.Twin2.bits_inj e)).1

section honest

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (leak : Batch T.Mode → PMF ((List Bool × List ℕ) × List Report)) (count : ℕ)

/-- The ideal world whose simulator starts from a table. -/
abbrev ideal (table : Table) : World PMF (proofsOnly T.Mode (List ProofFiles) Report) := (honest.simulator table).world leak count

theorem ideal_query (name : Bytes) (σ : (ideal honest leak count fun _ => none).State) (input : BitString) :
    (fillState (pieceInput name) σ).bind ((ideal honest leak count fun _ => none).query · input) =
      ((ideal honest leak count fun _ => none).query σ input).bind fun r => (fillState (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy (fun σ => (ideal honest leak count fun _ => none).query σ input) (fun ρ₁ ρ₂ => ?_) σ
  refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_answer _ input) fun d => (d, ρ₁, ρ₂))
  show PMF.map _ (PMF.map _ (PMF.map _ (T'.answer input))) = _
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem ideal_batch (name : Bytes) (σ : (ideal honest leak count fun _ => none).State) (b : Batch T.Mode) :
    (fillState (pieceInput name) σ).bind ((ideal honest leak count fun _ => none).batch · b) =
      ((ideal honest leak count fun _ => none).batch σ b).bind fun r => (fillState (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy (fun σ => (ideal honest leak count fun _ => none).batch σ b) (fun ρ₁ ρ₂ => ?_) σ
  obtain ⟨kept, drafts⟩ := ρ₁
  have off : ∀ use ∈ [23, 6], ∀ bytes, HashCore.Hide.Twin2.bits (tagged use bytes) ≠ pieceInput name := fun use mem bytes => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact off_piece (by norm_num) (by norm_num) _ _
  refine Lazy.congr (fun T' => ?_) (lazy_draw (leak b) fun l => lazy_map
    (lazy_core_batch honest.drafter off (protocol b.mode).slots kept drafts b.mode b.corrupted
      (l.1.1, l.1.2.filterMap fun slot => if inside : slot < (protocol b.mode).slots then some ⟨slot, inside⟩ else none))
    fun r => ((b.mode, r.1, b.corrupted.zipIdx.map fun member => (member.1, r.2.1 member.2)), r.2.2, ρ₂ ++ [l.2]))
  refine (PMF.map_bind _ _ _).trans ?_
  congr 1; funext l
  refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  exact PMF.pure_map _ _

theorem salts_off (name : Bytes) (draft : Draft (Σ mode, (protocol mode).Outcome)) :
    (honest.drafter.salts draft).Always fun r => ∀ point ∈ r.2, HashCore.Hide.Twin2.bits point.1 ≠ pieceInput name := by
  refine always_bind _ _ (always_of_forall (fun salts => always_bind _ _ (always_of_forall (fun unshown => ?_) _)) _)
  intro point mem
  obtain ⟨slot, -, rfl⟩ := List.mem_map.1 mem
  exact off_piece (by norm_num) (by norm_num) _ _

theorem ideal_part (name : Bytes) (σ : (ideal honest leak count fun _ => none).State) (i : ℕ) (ask : Unit) :
    (fillState (pieceInput name) σ).bind ((ideal honest leak count fun _ => none).part · i ask) =
      ((ideal honest leak count fun _ => none).part σ i ask).bind fun r => (fillState (pieceInput name) r.2).map fun σ' => (r.1, σ') := by
  refine of_lazy (fun σ => (ideal honest leak count fun _ => none).part σ i ask) (fun ρ₁ ρ₂ => ?_) σ
  obtain ⟨kept, drafts⟩ := ρ₁
  cases h : ρ₂[i]? with
  | none =>
    refine Lazy.congr (fun T' => ?_) (lazy_pure _ (none, (kept, drafts), ρ₂))
    simp only [ServiceSimulator.world, h]
    exact PMF.pure_map _ _
  | some later =>
    refine Lazy.congr (fun T' => ?_) (lazy_map (lazy_core_part honest.drafter
      (fun bytes => off_piece (by norm_num) (by norm_num) bytes name) (salts_off honest name) (protocol honest.first).slots kept drafts i ask later)
      fun r => (r.1, r.2, ρ₂))
    simp only [ServiceSimulator.world, h]
    refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
    rfl

variable (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))
  (adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report))

/-- The ideal experiment from a table: the drafter's start on the table, then steps that do not read the table of the start. -/
theorem ideal_experiment (n : ℕ) (table : Table) :
    (ideal honest leak count table).experiment scheduler adversary n =
      (honest.drafter.start.answeredBy Table.answer table).bind fun r =>
        (ideal honest leak count fun _ => none).steps scheduler (adversary r.1.1 r.1.2.1) n { commitment := r.1.1, published := r.1.2.1 }
          ((r.2, r.1.2.2, []), []) := by
  show PMF.bind (PMF.map _ (PMF.bind (honest.drafter.start.answeredBy Table.answer table) _)) _ = _
  rw [PMF.bind_map, PMF.bind_bind]
  congr 1; funext r
  obtain ⟨⟨commitment, published, kept⟩, after⟩ := r
  refine (PMF.pure_bind _ _).trans ?_
  exact steps_start (ideal honest leak count fun _ => none) _ scheduler _ _ _ _

/-- **The ideal experiment does not notice a uniform answer laid at a piece's input before the start.** -/
theorem ideal_fill (n : ℕ) (name : Bytes) (table : Table) :
    (fill (pieceInput name) table).bind (fun table => (ideal honest leak count table).experiment scheduler adversary n) =
      (ideal honest leak count table).experiment scheduler adversary n := by
  simp only [ideal_experiment]
  rw [← PMF.bind_bind, lazy_answeredBy (pieceInput name) _ table, PMF.bind_bind]
  congr 1; funext r
  rw [PMF.bind_map]
  have key := steps_fill (ideal honest leak count fun _ => none) (fillState (pieceInput name)) (ideal_query honest leak count name)
    (ideal_batch honest leak count name) (ideal_part honest leak count name) scheduler (adversary r.1.1 r.1.2.1) n
    { commitment := r.1.1, published := r.1.2.1 } ((r.2, r.1.2.2, []), [])
  exact (PMF.bind_map (fill (pieceInput name) r.2) (fun T' => ((T', r.1.2.2, []), [])) _).symm.trans key

open Prob in
/-- **The simulator that starts from an empty table is the simulator that starts from a drawn string's values.** It programs only inputs of the uses 6, 23,
24, 26, so never a piece's input; at all else its table is lazy. -/
theorem ideal_mean (names : List Bytes) (event : Set (ServiceView (proofsOnly T.Mode (List ProofFiles) Report))) :
    eventProbability ((honest.simulator.world leak count).experiment scheduler adversary count) event =
      mean names fun string =>
        eventProbability (((honest.simulator (stringValues names string)).world leak count).experiment scheduler adversary count) event := by
  refine (mean_stringValues names (fun table => eventProbability ((ideal honest leak count table).experiment scheduler adversary count) event)
    fun table name => ?_).symm
  rw [← ideal_fill honest leak count scheduler adversary count name table]
  show _ = pr _ event
  rw [fill, PMF.bind_map, pr_bind]
  rfl

end honest

/-! ## 7. The average -/

section honest

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- **The average.** From zero knowledge at the values of every string that can be drawn, with the probability of a dropped attempt at that string, to zero
knowledge in the random oracle model, with the bound on its mean. For any service. -/
theorem average {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds : HidingBounds} {sizes : ProverSizes} (limits : Limits T.Mode)
    (hides : honest.Hides leak limits.admits bounds) (secrets : Secrets) (service : Service (proofsOnly T.Mode (List ProofFiles) Report))
    (each : ∀ string, Drawn (protocol honest.first).randomString string →
      let values := stringValues (protocol honest.first).randomString string
      ZeroKnowledgeAtValuesBy values (honest.simulator values) service (leak secrets) limits
        (hidingError { bounds with abort := hides.abort string } sizes (protocol honest.first).model.copies limits.batches limits.queries)) :
    ZeroKnowledgeBy honest.simulator service (leak secrets) limits
      (hidingError bounds sizes (protocol honest.first).model.copies limits.batches limits.queries) := by
  intro run
  have real := funext (prob_mean (protocol honest.first).randomString (service.world.experiment run.scheduler run.adversary run.batchCount))
  have made := funext (ideal_mean honest (leak secrets) run.batchCount run.scheduler run.adversary (protocol honest.first).randomString)
  refine ⟨?_, ?_⟩
  · rw [real, made]
    exact (distance_mean _ _ _).trans ((mean_mono_drawn fun string drawn => (each string drawn run).1).trans
      (hidingError_mean _ bounds sizes _ _ _ hides.abort hides.rare))
  · rw [made]
    exact (mean_congr_drawn fun string drawn => (each string drawn run).2).trans (mean_const _ 0)

end honest

end FlashProve.Compiler.Twin2
