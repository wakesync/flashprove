-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the runs of its programs to a key of the function with all kinds. -/
import Run.FloatKeys
namespace Readable.Kernel
def mixedTexts (x : Inputs) (M : Mixed) : Texts :=
  ⟨Bfloat.stackFrame Mixed.oracles, guardFrame, Mixed.modelProof x.modelFile, guardProof x.guardFile, Mixed.batchText x.queryWork x.batchFile,
    verdicts, Bfloat.laidOut (M.sizes.plan M.frame).shapes [("all/tenants", [volume Mixed.tenants.rows])] Mixed.oracles⟩
def Shares (M N : Mixed) : Prop := let bare (M : Mixed) : Mixed :=
    { M with slots := 0, spans := 0, atOnce := 0, unshown := [], packed := false, terms.rows := 0, terms.shut := 0 }
  bare M = bare N ∧ @Mixed.supported M = @Mixed.supported N
theorem Shares.once {M N : Mixed} (e : Shares M N) (x : Inputs) : let T := mixedTexts x M; let U := mixedTexts x N
    T.modelFrame = U.modelFrame ∧ T.modelProof = U.modelProof ∧ T.guardFrame = U.guardFrame ∧ T.guardProof = U.guardProof := by
  suffices (let T := mixedTexts x M; (T.modelFrame, T.modelProof, T.guardFrame, T.guardProof)) =
    let U := mixedTexts x N; (U.modelFrame, U.modelProof, U.guardFrame, U.guardProof) by simpa only [Prod.mk.injEq] using this
  obtain @⟨⟨_, ⟨⟨⟩, _⟩, _⟩, _⟩ := M; obtain @⟨⟨_, ⟨⟨⟩, _⟩, _⟩, _⟩ := N; obtain ⟨⟨⟩, s⟩ := e
  unfold mixedTexts Mixed.modelProof Format.mixed; dsimp only; rw [s]; clear * -; kern
/-- Keys on the same weights and safeguards share their one-time programs. -/
theorem keyed_mixed {x : Inputs} {M A B C D : Mixed} {p q r s t} (h : x.texts = .ok (mixedTexts x M))
    (a : Gives (mixedTexts x M).batch (x.choices "proof") p) (b : Gives (mixedTexts x A).modelProof (x.choices "ranges") q)
    (c : Gives (linkText (mixedTexts x B).modelFrame) (x.choices "link") r) (d : Gives (mixedTexts x C).guardProof (x.choices "guard") s)
    (e : Gives (linkText (mixedTexts x D).guardFrame) (x.choices "guard-link") t)
    (same : Shares M A ∧ Shares M B ∧ Shares M C ∧ Shares M D) (fast : ((mixedTexts x M).batch.expand (x.choices "proof")).isOk) :
    Keyed x (mixedTexts x M) (p, q, r, s, t) :=
  keyed h a ((same.1.once x).2.1 ▸ b) ((same.2.1.once x).1 ▸ c) ((same.2.2.1.once x).2.2.2 ▸ d) ((same.2.2.2.once x).2.2.1 ▸ e) fast
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``mixedTexts]
end Readable.Kernel
