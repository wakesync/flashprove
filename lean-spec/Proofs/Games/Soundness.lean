-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PathsTight
import Proofs.Games.RareMany

/-! The page's games for soundness are the implementation's, for verifiers that agree at every hash function.
Each game has `_of_src`, `src_.._of` and `_iff_src`. -/

noncomputable section
open scoped ENNReal
open Statements
namespace Proofs.Games
variable {α β C W G : Type} {ε : ℕ → ℝ≥0∞} {δ : ℕ → ℕ → ℝ≥0∞}

/-- An extractor of the implementation as one of the page. -/
def pull (e : α ≃ β) (E : C → Trace → Option β) : C → Trace → Option α := fun c log => (E c log).map e.symm

theorem pull_eq_some {e : α ≃ β} {E : C → Trace → Option β} {c log w} : pull e E c log = some w ↔ E c log = some (e w) := by
  simp [pull, Equiv.symm_apply_eq]

theorem exists_pull {e : α ≃ β} {E : C → Trace → Option β} {c log} {p : α → Prop} :
    (∃ w, pull e E c log = some w ∧ p w) ↔ ∃ w, E c log = some w ∧ p (e.symm w) := by
  simp only [pull_eq_some]; exact e.exists_congr (by simp)

@[simp] theorem pull_pull (e : α ≃ β) (E : C → Trace → Option α) : pull e (pull e.symm E) = E := by
  funext c log; simp [pull]

theorem pull_of {e : α ≃ β} {E : C → Trace → Option β} {c log} {p : α → Prop} {q : β → Prop} (le : ∀ w, q (e w) → p w) :
    (∃ w, E c log = some w ∧ q w) → ∃ w, pull e E c log = some w ∧ p w :=
  fun ⟨w, i, b⟩ => exists_pull.2 ⟨w, i, le _ (by simpa)⟩

/-- Whatever `E` finds, `E'` finds too. -/
def Lifts (E' : C → Trace → Option α) (u : β → α) (E : C → Trace → Option β) : Prop := ∀ c log v, E c log = some v → E' c log = some (u v)

theorem Lifts.of {E' : C → Trace → Option α} {u : β → α} {E} (h : Lifts E' u E) {c log} {p : α → Prop} {q : β → Prop} (le : ∀ v, q v → p (u v)) :
    (∃ v, E c log = some v ∧ q v) → ∃ w, E' c log = some w ∧ p w :=
  fun ⟨v, i, b⟩ => ⟨u v, h c log v i, le v b⟩

theorem lifts_pull (e : α ≃ β) (E : C → Trace → Option β) : Lifts (pull e E) e.symm E := fun _ _ _ h => congrArg (Option.map _) h

/-- The implementation's games try a proof at `variants prompt`. With these variants, a prompt codes any list of at most 42 prompts. -/
def anyPrompts (code : List Token) : List (List Token) := ((Encodable.decode (code.headD 0)).getD []).take 42

def promptCode (r : Submission) : List Token := [Encodable.encode r.prompts]

theorem anyPrompts_length (code) : (anyPrompts code).length ≤ 42 := List.length_take_le ..

@[simp] theorem anyPrompts_code (r : Submission) : anyPrompts (promptCode r) = r.prompts := by
  simp only [anyPrompts, promptCode, List.headD_cons, Encodable.encodek, Option.getD_some, List.take_of_length_le r.few]

/-- The entries marked true. -/
def marked (l : List (α × Bool)) : List α := (l.filter (·.2)).map (·.1)

theorem marked_map (l : List α) (p : α → Bool) : marked (l.map fun x => (x, p x)) = l.filter p := by
  simp [marked, List.filter_map, Function.comp_def]

theorem marked_zip (l : List α) (p : α → Bool) : marked (l.zip (l.map p)) = l.filter p := by
  rw [← List.map_prod_left_eq_zip, marked_map]

section
variable {P : HolographicProtocol} {S : VerifiableInference.ArgumentSystem} {claim : S.Weights → List Token → List Token → Prop}
  {E : Commitment → Trace → Option S.Weights} (e : P.Weights ≃ S.Weights) (f : P.Proof → S.Proof)
  (verify : ∀ h c x y π, (P.verify c x y π).evaluate h = (S.verify c x y (f π)).evaluate h)
include verify

theorem soundWith_of_lifts {F u} (lifts : Lifts F u E) (valid : ∀ w x y, claim w x y → P.ValidOutput (u w) x y) (src : VerifiableInference.SoundForWith S E claim ε) :
    SoundWith P F ε :=
  soundWith_iff_rare.2 <| (src_soundForWith_iff_rare.1 src).mono (fun o => (o.1, o.2.1, f o.2.2)) fun _ _ _ _ b =>
    ⟨(verify ..).symm.trans b.1, mt (lifts.of fun _ => valid _ _ _) b.2⟩

theorem soundForManyWith_of_lifts {F u} (lifts : Lifts F u E) (valid : ∀ w x y, claim w x y → P.ValidOutput (u w) x y)
    (src : VerifiableInference.SoundAdaptiveAtEachWith S E claim anyPrompts δ) : SoundForManyWith P F δ := by
  refine soundForManyWith_iff_rare.2 <| (src_soundAdaptive_iff_rare.1 src).mono (fun m => (promptCode m.1, m.1.output, f m.2))
    (fun m l => marked (m.1.prompts.zip l)) (fun h c m => ?_) ?_
  · simp only [promptsAt, anyPrompts_code, marked_zip, verify]
  · rintro h c log m ⟨x, i, b⟩
    obtain ⟨i, a⟩ := List.mem_filter.1 i
    exact ⟨x, by rwa [anyPrompts_code], (verify ..).symm.trans a, mt (lifts.of fun _ => valid _ _ _) b⟩

end

section
variable {R R' : Type} {commit : α → R → DeterministicAlgorithm Commitment} {commit' : β → R' → VerifiableInference.DeterministicOracleAlgorithm Commitment}
  {E : Commitment → Trace → Option β} (e : α ≃ β)

theorem nonempty_of_algorithm (a : RandomizedAlgorithm α) : Nonempty α :=
  let ⟨x, _⟩ := (a.run fun _ _ => false).support_nonempty; ⟨x⟩

/-- Each opening on the page is one in the implementation. -/
theorem bindsWith_of_src (same : ∀ w r, ∃ r', ∀ h, (commit w r).evaluate h = (commit' (e w) r').evaluate h)
    (src : VerifiableInference.Binds commit' E ε) : BindsWith commit (pull e E) ε := by
  choose f same using same
  intro n n' State committer opener
  obtain ⟨_, s⟩ := nonempty_of_algorithm committer
  obtain ⟨w, r⟩ := nonempty_of_algorithm (opener s)
  exact bindsWith_iff_rare.2 (((src_binds_iff_rare ⟨f w r⟩).1 src).mono (fun o => (e o.1, f o.1 o.2)) fun _ _ _ _ b =>
    ⟨(same ..).symm.trans b.1, mt pull_eq_some.2 b.2⟩) n n' State committer opener

theorem src_binds_of (same : ∀ w r', ∃ r, ∀ h, (commit w r).evaluate h = (commit' (e w) r').evaluate h)
    (page : BindsWith commit (pull e E) ε) : VerifiableInference.Binds commit' E ε := by
  choose f same using same
  refine fun _ => src_bindsWith_iff_rare.2 <| (bindsWith_iff_rare.1 page).mono (fun o => (e.symm o.1, f (e.symm o.1) o.2)) fun _ _ _ _ b => ?_
  simpa only [same, ne_eq, pull_eq_some, Equiv.apply_symm_apply] using b

end

/-- The page's client and bit check are the implementation's `bitCheck`, whose readings carry a `tag`. -/
structure BitCheckAgrees (P : HolographicProtocol) (bitCheck : VerifiableInference.BitCheck) (f : P.Proof → bitCheck.ClientFiles) (ev : List Bytes → bitCheck.Evidence)
    (tag : P.BatchLayout → ℕ → bitCheck.Reading) (all : Bool := true) : Prop where
  check : ∀ h c x y π, (bitCheck.check c x y (f π)).evaluate h = true ↔ (P.verify c.1 x y π).evaluate h = true ∧ π.2.2.safeguardCommitment = c.2
  slot : ∀ π, bitCheck.slot (f π) = number ((π.2.2.slotString.drop 1).take 4)
  read : ∀ h c π e slot, (bitCheck.read c (bitCheck.shared (f π)) (ev e)).evaluate h slot = ((P.readOpenings c π e all).evaluate h slot).map (tag π.1)
  injective : ∀ p, (tag p).Injective

/-- Some proof with the placement `p` is accepted for the text, at some hash function. -/
def Acceptable (P : HolographicProtocol) (p : P.BatchLayout) (x y : List Token) : Prop := ∃ h c files, (P.verify c x y (p, files)).evaluate h = true

section
variable {P : HolographicProtocol} {bitCheck : VerifiableInference.BitCheck} {f ev tag} (A : BitCheckAgrees P bitCheck f ev tag) (e : P.Weights ≃ W) (e' : P.Safeguard ≃ G)
  {E : Commitment → Trace → Option W} {E' : Commitment → Trace → Option G} {IsRight : W → G → List Token → List Token → bitCheck.Reading → Prop}
include A

omit A in
theorem BitCheckAgrees.prompts {all} (A : BitCheckAgrees P bitCheck f ev tag all) (h) (c : Commitment × Commitment) (r) (π : P.Proof) :
    (if π.2.2.safeguardCommitment = c.2 then promptsAt P h c.1 r π else []) =
      r.prompts.filter fun x => (bitCheck.check c x r.output (f π)).evaluate h := by
  split
  · next q => exact List.filter_congr fun k _ => Bool.eq_iff_iff.2 (by rw [A.check, and_iff_left q])
  · next q => exact (List.filter_eq_nil_iff.2 fun k _ a => q ((A.check ..).1 a).2).symm

omit A in
open Classical in
theorem BitCheckAgrees.both (A : BitCheckAgrees P bitCheck f ev tag false) (h) (c : Commitment × Commitment) (r) (π : P.Proof) (b) : bothAt P h c r π b =
    (r.prompts.filter fun x => (bitCheck.check c x r.output (f π)).evaluate h,
      decide ((bitCheck.read c (bitCheck.shared (f π)) (ev [b.opening])).evaluate h b.slot = some (tag π.1 b.bits))) :=
  Prod.ext (A.prompts h c r π) (decide_eq_decide.2 (by rw [A.read]; exact ((Option.map_injective (A.injective _)).eq_iff (b := some _)).symm))

omit A e' in
theorem soundOnRequests_of_lifts (A : BitCheckAgrees P bitCheck f ev tag false) (e' : P.Safeguard ≃ G) {F u Right} (lifts : Lifts F u E) (right : ∀ p x y, Acceptable P p x y → ∀ w g v, IsRight w (e' g) x y (tag p v) → Right p (u w) g x y v)
    (src : VerifiableInference.VerdictsSoundAdaptiveAtEach bitCheck anyPrompts E E' IsRight δ) : SoundOnRequests P F (pull e' E') δ Right := by
  classical
  refine soundOnRequests_iff_rare.2 <| (src_verdictsAdaptive_iff_rare.1 src).mono (fun m => (promptCode m.1, m.1.output, f m.2.1, ev [m.2.2.opening]))
    (fun m r => (marked r.1, decide (r.2 m.2.2.slot = some (tag m.2.1.1 m.2.2.bits)))) (fun h c m => ?_) ?_
  · simp only [A.both, anyPrompts_code, marked_map]
  · rintro h c log m ⟨i, s, x, j, b⟩
    rw [A.both] at i j
    obtain ⟨j, a⟩ := List.mem_filter.1 j
    refine ⟨x, by rwa [anyPrompts_code], a, tag m.2.1.1 m.2.2.bits, ?_,
      mt (lifts.of fun _ => pull_of fun _ => right _ _ _ ⟨_, _, _, ((A.check ..).1 a).1⟩ _ _ _) b⟩
    rw [A.slot]; exact (show _ = number _ from s) ▸ of_decide_eq_true i

end

section
variable {ε' : ℕ → ℝ≥0∞} {δ' : ℕ → ℕ → ℝ≥0∞} {P : HolographicProtocol}
theorem soundWith_weaken {E} (s : SoundWith P E ε) (le : ∀ n, ε n ≤ ε' n) : SoundWith P E ε' :=
  soundWith_iff_rare.2 ((soundWith_iff_rare.1 s).weaken le)
theorem bindsWith_weaken {commit : α → β → _} {E} (s : BindsWith commit E ε) (le : ∀ n, ε n ≤ ε' n) : BindsWith commit E ε' :=
  bindsWith_iff_rare.2 ((bindsWith_iff_rare.1 s).weaken le)
end

theorem soundnessErrorForMany_eq : soundnessErrorForMany = KL.Final.keyedErrorForMany := by
  funext n k
  simp only [soundnessErrorForMany, KL.Final.keyedErrorForMany, KL.setupError, FlashProve.Compiler.collisionError, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem reducedError_eq : reducedError = fun n k : ℕ => (n / 2 ^ 128 + 31 * k / 2 ^ 125 + 2 * FlashProve.Compiler.collisionError (n + k * 2 ^ 49) + 1 / 2 ^ 250 + KL.setupError : ℝ≥0∞) := by
  funext n k
  simp only [reducedError, KL.setupError, FlashProve.Compiler.collisionError, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem finalSoundnessError_eq : finalSoundnessError = KL.Final.indexedError := by
  funext n
  simp only [finalSoundnessError, KL.Final.indexedError, KL.setupError, FlashProve.Compiler.collisionError, div_eq_mul_inv]
  ring

theorem bindingError_eq : fixedBindingError = fun n => FlashProve.Compiler.collisionError (n + 2 ^ 49) + 1 / 2 ^ 250 := rfl

theorem collision_mono {a b : ℕ} (le : a ≤ b) : FlashProve.Compiler.collisionError a ≤ FlashProve.Compiler.collisionError b := by
  unfold FlashProve.Compiler.collisionError; gcongr

theorem keyed_le_final (n) : KL.Final.keyedError n ≤ finalSoundnessError n := by
  rw [finalSoundnessError_eq, KL.Final.keyedError, KL.Final.keyedErrorForMany, KL.Final.indexedError, Nat.cast_one, mul_one]
  gcongr
  exact collision_mono (by omega)

theorem binding_le_keyed (n) : fixedBindingError n ≤ KL.Final.keyedError n := by
  rw [bindingError_eq, KL.Final.keyedError, KL.Final.keyedErrorForMany, two_mul, one_mul]
  exact le_trans (add_le_add (le_add_self.trans le_add_self) le_rfl) le_self_add

theorem binding_le_final (n) : fixedBindingError n ≤ finalSoundnessError n := (binding_le_keyed n).trans (keyed_le_final n)

end Proofs.Games
