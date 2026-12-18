-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceAnyMet
import Proofs.Iop.Files

/-! The implementation's `anyFiles_bind`, for randomness that may depend on the random string, as the page's does. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Picked
open KL KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Proofs.Iop (later later_commit)

/-- The weights' commitment with no condition on the matrix. -/
def loose (x : KL.Final.Picked) : System HashCore.F128.p128 := { x.files.kernel.model with Format := ⊤ }

def weightsPart (x : KL.Final.Picked) : Committed ℕ (loose x).Weights := ((later (loose x).scheme).dress (loose x).schemeLayout).salted

def looseWeights (x : KL.Final.Picked) (C : Commitment) (Q : QueryLog) : Option (loose x).Weights :=
  if Bridge.Tie.Under x.files.schedules x.files.layout x.part false C Q x.modelPart
  then ((loose x).scheme.dress (loose x).schemeLayout).salted.extractor (loose x).scheme.extract C Q else none

/-- The matrix that a commitment holds under these files. -/
def rows (x : KL.Final.Picked) (C : Commitment) (Q : QueryLog) : Option (List ℕ → ZMod HashCore.F128.p128) := (looseWeights x C Q).map (·.1)

theorem mem_rows {x : KL.Final.Picked} {C Q} {v : x.files.Weights} : v.1 ∈ rows x C Q ↔ v ∈ x.weights C Q := by
  obtain ⟨y, k⟩ := Proofs.Iop.extractor_filters x.files.kernel.model C Q
  refine .trans (b := looseWeights x C Q = some ⟨v.1, v.2.1, trivial⟩)
    (Option.map_eq_some_iff.trans ⟨fun ⟨_, a, b⟩ => a.trans (congrArg some (Subtype.ext b)), fun a => ⟨_, a, rfl⟩⟩) ?_
  exact Option.ite_none_right_eq_some.trans (.trans (and_congr_right' ((k ⊤ ⟨v.1, v.2.1, trivial⟩).trans (k x.files.meaning.Format v).symm))
    Option.ite_none_right_eq_some.symm)

theorem under_of_rows {x : KL.Final.Picked} {C Q a} (m : a ∈ rows x C Q) : Bridge.Tie.Under x.files.schedules x.files.layout x.part false C Q x.modelPart :=
  let ⟨_, k, _⟩ := Option.map_eq_some_iff.1 m; (Option.ite_none_right_eq_some.1 k).1

theorem rows_agree {x y : KL.Final.Picked} {C Q a b} (m : a ∈ rows x C Q) (n : b ∈ rows y C Q) : x.frame = y.frame ∧
    Bridge.reading x.setup.schedules x.setup.layout false = Bridge.reading y.setup.schedules y.setup.layout false ∧ a = b := by
  have one := (under_of_rows m).one (under_of_rows n)
  refine ⟨one.1, one.2.1, ?_⟩
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Bridge.Layout.bytes_apart one.2.1
  rw [rows, looseWeights, if_pos (under_of_rows ‹_›)] at m n
  exact Option.mem_unique (System.extracted (S := loose x) (S' := loose y) one.1 c r t rfl rfl C Q ▸ m) n

def safeguardPart (x : KL.Final.Picked) : Committed ℕ x.files.Safeguard :=
  ((later x.files.kernel.indexScheme).dress x.files.kernel.guardLayout).salted

def fixedBindingError (queries : ℕ) : ℝ≥0∞ := 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250

theorem ruled_later {Secret} (s : FlashProve.Iop.Scheme ℕ Secret) (layout pieces w) (tape : List Bytes → s.Randomness) (salts h) :
    ((((later s).dress layout).salted.commit pieces w (tape, salts)).underRule endRule).evaluate h =
      (((s.dress layout).salted.commit pieces w (tape (Proofs.Iop.stringAt pieces h), salts)).underRule endRule).evaluate h :=
  (Statements.Src.evaluate_endRuled ..).trans ((later_commit ..).trans (Statements.Src.evaluate_endRuled ..).symm)

theorem later_bind :
    BindsAtTied Once.tie (fun x w r => ((weightsPart x).commit x.files.kernel.index.pieces w r).underRule endRule) looseWeights fixedBindingError ∧
    BindsAtTied Once.tie (fun x g r => ((safeguardPart x).commit x.files.kernel.index.pieces g r).underRule endRule) KL.Final.Picked.safeguard fixedBindingError := by
  have sizes (p : KL.Final.Picked) : let S := p.files.kernel
      41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
    intro S
    have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Final.Proof.renamed p).1.2
    have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _
    have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _
    have n := S.index.length_pieces
    omega
  have yes (p : KL.Final.Picked) := (Final.Proof.renamed p).1.1.passes
  have decodes {Secret} {s : FlashProve.Iop.Scheme ℕ Secret} (k : s.Decodes) : (later s).Decodes := fun string w r => k string w (r string)
  have brief (p : KL.Final.Picked) : Few (Once.tie p) 200 Any := few_le (Once.Brought.tie_few p) (by decide)
  unfold fixedBindingError
  exact ⟨Final.Proof.bindsBy (fun p : KL.Final.Picked => p.files.schedules) (·.files.layout) (·.part) (·.modelPart) Once.tie brief false (fun _ _ _ => Bridge.Tie.onceUnder) weightsPart _ (fun _ => id) _
      (fun p => Final.Proof.opened (decodes ((loose p).decodes (Guarded.sides (yes p)).1)) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted ((loose p).sizes (Guarded.sides (yes p)).1).1) rfl (Nat.zero_le _) ..) (sizes p).1,
    Final.Proof.bindsBy (fun p : KL.Final.Picked => p.files.schedules) (·.files.layout) (·.part) (·.modelPart) Once.tie brief true (fun _ _ _ => Bridge.Tie.onceUnder) safeguardPart _ (fun _ => id) _
      (fun p => Final.Proof.opened (decodes (Guarded.index_decodes (yes p))) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.files.kernel.safe.sizes (Guarded.sides (yes p)).2).1) rfl (Nat.zero_le _) ..) (sizes p).2⟩

end Proofs.Picked
