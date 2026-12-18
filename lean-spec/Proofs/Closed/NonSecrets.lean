-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Headline
import Proofs.Extra.CommitProofs
import Proofs.Extra.SpecDigest
import Proofs.Tie.Scales

/-! At constant labels: commit strings pass only on secrets, and the labels name the printed spec. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Steps Proofs.Iop Proofs.Extra.Sharp Proofs.Extra.Commits
open FlashProve.Compiler (preimage)

attribute [local irreducible] HolographicProtocol.makeKeys Encoding.passes RarelyFooledAfter PreprocessingArgument.RarelyFooled Statements.RarelyFooled Encoding.EncodesAs commitOf extractor in
theorem side_rejects (V : ParsedVerifierDescription) (g t) (side : Commitment × Commitment → Commitment) (own : ∀ C, side (C, C) = C) : let S := V.format g
    RarelyFooledAfter V.iop.makeKeys.toRandomized finalSoundnessError (fun c => S.encoding.passes g V.iop.drawString (side c)) (fun c Q _ => extractor S (side c) Q = none) →
    Statements.RarelyFooled (fun _ : Unit => V.iop.generateKeys) (2 * wide ·) (fun _ _ C => S.encoding.passesOn (codeOf S t) g V.iop.drawString C)
      fun _ C Q x => ¬ ∃ w ∈ extractor S C Q, w.1 = (inner S x.2.1).1 := by
  intro S one
  let I : KeyedIOP Unit := ⟨V.iop, fun _ _ => none, fun _ => {}, fun _ _ => {}, fun _ => 0, fun _ => 0, fun _ _ => ∅⟩
  let A := I.oldCompiled (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := fun _ : Unit => ⊤) () (pure true)
  let f (x : (IndexKey × IndexKey) × (V.iop.BatchLayout → CommittedIndex)) : A.Keys := (x.1, fun p => ((p, x.2 p), p, (x.2 p).key))
  have index : A.index.toRandomized = (fun x => some (f x)) <$> V.iop.makeKeys.toRandomized := Shared.toRandomized_bind (fun x => pure (some (f x))) V.iop.makeKeys
  have few := (Proved.indexerKeysPass V).1
  let X (F : CommitmentFormat) (_ : Unit) : A.Extractor := ⟨fun C Q => (extractor F C.1 Q).map (asTensors <| arrayOf ·.1), fun C Q => (extractor F C.1 Q).map (asTensors <| arrayOf ·.1)⟩
  have blind F C {Q Q'} (e : preimage Q = preimage Q') : extractor F C Q = extractor F C Q' := by simp only [extractor, found, e]
  let check (_ : Unit) (_ : A.Keys) (C C' : A.Commitment) x : DeterministicAlgorithm Bool := do pure (decide (C' = C) && (← S.encoding.passesOn (codeOf S t) g V.iop.drawString C.1 x))
  have parts {C C' x h} (y : (check () (f (V.iop.makeKeys.evaluate h)) C C' x).evaluate h = true) : C' = C ∧ (S.encoding.passesOn (codeOf S t) g V.iop.drawString C.1 x).evaluate h = true := by
    simpa only [check, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] using y
  have opened {C x M s h} := @opened_on S t g V.iop.randomString C x M s h V.iop.drawString rfl
  let W (_ : Unit) (m _ : Option Tensors) (x : (IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts) := asTensors (arrayOf (inner S x.2.1).1) ∉ m
  have k : PreprocessingArgument.RarelyFooled (X S) (2 * wide ·) check W := by
    refine fooled_add (E₁ := X S) (E₂ := X S.loose) (W₁ := fun _ m _ _ => m = none) (W₂ := W)
      (fooled_fixed (A := A) index few one final_le (fun _ _ _ _ e k => blind _ _ e ▸ k) (·.1) (fun _ _ _ x => x.1) fun h C C' Q ⟨x, M, s⟩ y no => ?_)
      (fooled_fixed (A := A) index few (after_of_binds few (loose_binds V g) (·.1)) binding_le (fun _ _ _ _ e k => blind _ _ e ▸ k) (·.1) (fun _ _ _ x => (inner S x.2.1, fun _ => x.2.1, x.2.2))
        fun h C C' Q ⟨x, M, s⟩ y no => ⟨(DeterministicAlgorithm.evaluate_bind ..).trans (decide_eq_true (opened (parts y).2)), fun m => no (Option.mem_map_of_mem _ m)⟩) fun _ C C' Q x no => ?_
    · obtain ⟨rfl, y⟩ := parts y
      dsimp only; rw [own]; exact ⟨(both y).1, Option.map_eq_none_iff.1 no⟩
    · by_contra! k
      obtain ⟨w, m⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 k.1)
      obtain ⟨a, u, e⟩ := Option.mem_map.1 (not_not.1 k.2)
      cases (mem_secretIn.1 ((secretIn_loose ..).trans m)).symm.trans u
      exact no (Option.mem_map.2 ⟨w, m, e⟩)
  refine Pair.blocks_via (fun _ => id) (fun _ => by simp only [Option.map_id_fun, id, bind_pure]; rfl) (fun C => ((C, []), (C, []))) (fun _ _ _ _ _ y => ?_) (fun _ C Q x no m => ?_) (Pair.as_blocks.1 k)
  · simp only [check, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, y, decide_true, Bool.and_self]
  · obtain ⟨w, u, e⟩ := Option.mem_map.1 m
    exact no ⟨w, u, Setup.arrayOf_injective (asTensors_inj e)⟩

/-- What the theorem says of an IOP, its codes and extractors. -/
def Rejects {D} (I : KeyedIOP D) (code : Bool → MatrixCode) (E : Bool → TensorExtractor) (ε : ℕ → ℝ≥0∞) : Prop := let P := I.iop
  (∀ string, (∀ w ρ, ∃ M, (code false).tensors M = I.weights w ∧ P.weights.EncodesAs (code false) string w ρ M) ∧
    ∀ g ρ, ∃ M, (code true).tensors M = I.safeguard g ∧ P.safeguard.EncodesAs (code true) string g ρ M) ∧
  Statements.RarelyFooled (fun _ : Unit => P.generateKeys) ε (fun _ _ C => P.weights.passesOn (code false) false P.drawString C)
    (fun _ C Q (_, M, _) => ¬ ((code false).tensors M ∈ E false C Q ∧ ∃ w ρ, (code false).tensors M = I.weights w ∧ ∀ string, P.weights.EncodesAs (code false) string w ρ M)) ∧
  Statements.RarelyFooled (fun _ : Unit => P.generateKeys) ε (fun _ _ C => P.safeguard.passesOn (code true) true P.drawString C)
    fun _ C Q (_, M, _) => ¬ ((code true).tensors M ∈ E true C Q ∧ ∃ g ρ, (code true).tensors M = I.safeguard g ∧ ∀ string, P.safeguard.EncodesAs (code true) string g ρ M)

variable (c : Closed)

def code (g : Bool) : MatrixCode := codeOf (c.V.format g) ((bif g then safeguardTensorsOf else tensorsOf) ((c.V.contents 0).layout.laid.headD []))
theorem code_eq (all : ℕ → Closed) (k) : @matrixCode (intake all) ((all k).files k) = (all k).code := by
  funext g; unfold matrixCode; rw [show Statements.chosen _ = some _ from chosen all k]; rfl

attribute [local irreducible] Statements.RarelyFooled RarelyFooledAfter Encoding.EncodesAs in
/-- **Commit proofs reject non-secrets.** -/
theorem rejectsNonSecrets : Rejects (c.protocol.toKeyed.under c.protocol.publishedSeparators) c.code c.tensors
    fun n => 2 * (n / 2 ^ 128 + 47 / 2 ^ 125 + (24 * (((n + 2 ^ 55 : ℕ) : ℝ≥0∞) + 1) * ((n + 2 ^ 55 : ℕ) + 2) / 2 ^ 256 + 1 / 2 ^ 250) + setupError) := by
  letI := intake fun _ => c
  obtain ⟨V, chose, -, _, _, _, _, e⟩ := stored_own (Pair.given (checked (fun _ => c) 0))
  obtain rfl : c.V = V := unique (is (fun _ => c) 0) chose.is
  rw [show c.protocol = _ from protocol_eq (fun _ => c) 0]
  refine (congrArg (Rejects · _ _ _) e).mpr ?_
  obtain ⟨⟨one, two, -⟩, -⟩ := Steps.named c.V
  simp only [secretIn_loose] at one two
  have right g {C Q M} : (∃ w ∈ extractor (c.V.format g) C Q, w.1 = (inner _ M).1) → (c.code g).tensors M ∈ c.tensors g C Q ∧ ∃ w ρ, (c.code g).tensors M =
      (bif g then safeguardTensorsOf else tensorsOf) ((c.V.contents 0).layout.laid.headD []) (arrayOf w.1) ∧ ∀ string, (c.V.format g).encoding.EncodesAs (c.code g) string w ρ M := fun ⟨w, m, k⟩ =>
    have t : (c.code g).tensors M = _ := congrArg ((bif g then safeguardTensorsOf else tensorsOf) _ <| arrayOf ·) k.symm
    ⟨t ▸ under_of m, w, fun _ => M, t, fun _ => encodes' k⟩
  exact ⟨fun s => ⟨fun w ρ => ⟨_, congrArg (tensorsOf _ <| arrayOf ·) (inner_matrix (c.V.format false) w (ρ s)), encodes (c.V.format false) _ s w ρ⟩,
      fun w ρ => ⟨_, congrArg (safeguardTensorsOf _ <| arrayOf ·) (inner_matrix (c.V.format true) w (ρ s)), encodes (c.V.format true) _ s w ρ⟩⟩,
    answers_via (fun _ => id) (fun _ _ _ _ _ _ y no => ⟨y, mt (right false) no⟩) (side_rejects c.V false _ (·.1) (fun _ => rfl) one),
    answers_via (fun _ => id) (fun _ _ _ _ _ _ y no => ⟨y, mt (right true) no⟩) (side_rejects c.V true _ (·.2) (fun _ => rfl) two)⟩

/-- **The labels name the printed spec.** -/
theorem namesTheSpec (i : Fin (c.V.last + 1)) : ∃ own ∈ printText c.spec.toSpec, ∃ key ∈ (c.parameters.value.field "keys").items,
    ∃ rest ∈ (KL.Dsl.protocolText (KL.Dsl.atKey c.parameters.value key).fields).toOption,
      c.protocol.publishedSeparators.specDigest i = fingerprint ("spec 3\n" ++ own ++ rest).toUTF8.toList := by
  obtain ⟨own, rest, a, b, e⟩ := Extra.SpecDigest.parts (KL.Dsl.ok_of (c.ties i).whole.1)
  refine ⟨own, congrArg Except.toOption a, _, (c.ties i).whole.2, rest, congrArg Except.toOption b, ?_⟩
  rw [← e, Surface.fingerprint_eq, ← (c.ties i).framed.1]
  exact congrArg (fun j => (c.V.contents j).schedules.states) (Fin.ofNat_val_eq_self i)

/-- The test on the word for scales, which can be decided on a given class. -/
def scalesAgree (s : Spec) : Bool := s.families.all fun family => let m := s.proves.elim family family.variant
  (m.field "scales" = .secret : Bool) = (m.field "constants").keys.any fun d => ((s.contents.lookup d).elim [] (·.fields)).any (.atom (.text "private") ∈ ·.2.parts)

theorem scalesArePrivate {s : Spec} (yes : scalesAgree s) : ∀ family ∈ s.families, let m := s.proves.elim family family.variant
    m.field "scales" = .secret ↔ ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧ ∃ name entries, s.contents.lookup d = some (.node name entries) ∧
      ∃ key x, (key, x) ∈ entries ∧ .atom (.text "private") ∈ x.parts := by
  intro family i m
  rw [← Tie.given_iff, ← decide_eq_true_iff (p := _ = _), of_decide_eq_true (List.all_eq_true.1 yes family i), List.any_flatMap]
  simp only [List.any_map, Function.comp_def, m]

end Proofs.Closed
