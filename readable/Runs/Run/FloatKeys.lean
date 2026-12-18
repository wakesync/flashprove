-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the runs of its programs to a key in bf16. -/
import Run.Floats
import Run.Keys
namespace Readable.Kernel
open Bfloat
def floatTexts (x : Inputs) (M : Bfloat) (batch : Text) : Texts :=
  ⟨stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile, batch, verdicts, Bfloat.laidOut (KL.Bf16.words M.frame) [] oracles⟩
/-- Keys on the same weights, or safeguards, share their one-time programs. -/
def Weighs (M N : Bfloat) : Prop := let bare (M : Bfloat) : Bfloat :=
    { M with slots := 0, spans := 0, atOnce := 0, unshown := [], packed := false, terms.rows := 0, terms.shut := 0, terms.prompted := none }
  bare M = bare N ∧ @supported M = @supported N
theorem Gives.floats {M N : Bfloat} {c p} (f : Frame → (ℕ → Text) → Text) (e : Weighs M N) (h : let _ := N; Gives (f stackFrame Bfloat.modelProof) c p) :
    let _ := M; Gives (f stackFrame Bfloat.modelProof) c p := by
  suffices (let _ := M; (stackFrame, Bfloat.modelProof)) = let _ := N; (stackFrame, Bfloat.modelProof) by simp only [Prod.mk.injEq] at this ⊢; rwa [this.1, this.2]
  obtain ⟨_, ⟨⟨⟩, _⟩, _⟩ := M; obtain ⟨_, ⟨⟨⟩, _⟩, _⟩ := N; obtain ⟨⟨⟩, s⟩ := e
  unfold Bfloat.modelProof Format.floats; dsimp only; rw [s]; clear * -; kern
@[reducible] def unseated (M : Bfloat) : Outline := { (inferInstance : Outline) with slots := 0, spans := 0, spanAxes := [], terms.rows := 0, terms.shut := 0 }
theorem Gives.guarded {M N : Bfloat} {c p} (f : Frame → (ℕ → Text) → Text) (e : unseated M = unseated N) (h : let _ := N; Gives (f guardFrame guardProof) c p) :
    let _ := M; Gives (f guardFrame guardProof) c p := by
  have k (M : Bfloat) : (guardFrame, guardProof) = (@guardFrame (unseated M), @guardProof (unseated M)) := by kern
  have := (k M).trans (e ▸ (k N).symm); simp only [Prod.mk.injEq] at this ⊢; rwa [this.1, this.2]
variable {x : Inputs} {M A B C D : Bfloat} {batch : Text}
theorem keyed_floats {p q r s t} (h : x.texts = .ok (floatTexts x M batch)) (a : Gives batch (x.choices "proof") p)
    (b : Gives (@Bfloat.modelProof A x.modelFile) (x.choices "ranges") q) (c : let _ := B; Gives (linkText stackFrame) (x.choices "link") r)
    (d : let _ := C; Gives (guardProof x.guardFile) (x.choices "guard") s) (e : let _ := D; Gives (linkText guardFrame) (x.choices "guard-link") t)
    (same : Weighs M A ∧ Weighs M B ∧ unseated M = unseated C ∧ unseated M = unseated D) (fast : (batch.expand (x.choices "proof")).isOk) :
    Keyed x (floatTexts x M batch) (p, q, r, s, t) :=
  keyed h a (Gives.floats (fun _ g => g _) same.1 b) (Gives.floats (fun f _ => linkText f) same.2.1 c) (Gives.guarded (fun _ g => g _) same.2.2.1 d)
    (Gives.guarded (fun f _ => linkText f) same.2.2.2 e) fast
theorem twin_floats {p n c q r} (least) (h : Keyed x (floatTexts x M batch) p) (a : let _ := A; Gives (twinText stackFrame n) (x.choices "twin") q)
    (b : let _ := B; Gives (linkText { stackFrame with n }) c r) (same : Weighs M A ∧ Weighs M B) : type_of% (h.twin (least := least)
      (Gives.floats (fun f _ => twinText f n) same.1 a) (Gives.floats (fun f _ => linkText { f with n }) same.2 b)) :=
  h.twin (Gives.floats (fun f _ => twinText f n) same.1 a) (Gives.floats (fun f _ => linkText { f with n }) same.2 b)
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``floatTexts]
end Readable.Kernel
