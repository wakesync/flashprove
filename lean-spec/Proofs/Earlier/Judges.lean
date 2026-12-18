-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.Judges
import Proofs.Earlier.BatchNames
import Proofs.Earlier.RenewalTheorems
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Objections of a judge model.** The judge model's weights give tensors (`tensorsOf`). The judge model _objects_ to a text if its model does (`SafeguardSettings.Objects`), with these tensors, the settings of its verifier description (`safeguardSettingsOf`) and its question (`Judge.detectors`). -/
def Judge.Objects (J : Judge) (w : J.parameters.weights.Secret)
    (g : J.parameters.safeguard.Secret) (text : List Token) : Prop :=
  let L := J.contents.layout
  let (w, g) : (List ℕ → ZMod HashCore.F128.p128) ×
    (List ℕ → ZMod HashCore.F128.p128) := (arrayOf w.1, arrayOf g.1)
  ∃ P ∈ (KL.Bridge.pair J.contents.schedules L)[L.branch w]?,
    let G := L.at .guard w g
    KL.Behind.Beats P.ends (P.logits (L.at .weight w w))
      (P.ends.withQuestion G
        (KL.Judge.prompt P.ends J.promptLength G ++ text))

/-! **The texts that a judge model takes.** It _takes_ a text if this consists of its model's tokens and, with $n$ more tokens, is no longer than its parameters allow. -/
def Judge.Takes (J : Judge) (text : List Token) : Prop :=
  (∀ token ∈ text, token < J.model.tokens) ∧
    J.promptLength + text.length ≤ J.parameters.longest

/-! **The bit of a judge model.** Let a judge model (`Judge`) have weights and a safeguard. Its _bit_ on a text is $1$ if it doesn't take the text or objects to its prompt followed by the text, and $0$ otherwise. -/
def Judge.Bit (J : Judge) (w : J.parameters.weights.Secret)
    (g : J.parameters.safeguard.Secret) (text : List Token) : Prop :=
  ¬ J.Takes text ∨ J.Objects w g text

/-! **Right bits of a judge model.** Let a judge model have weights and a safeguard. A number $v$ is _right_ for a decoded request (`DecodedRequest`) if the following holds whenever the tokens of its prompt are the blank (`Judge.blank`) and at least one more. The request fits the judge model's parameters (`DecodedRequest.Fits`). The number $v$ is the judge model's bit (`Judge.Bit`) on the part of the request's text after the blank, plus $2$ if the seed is $2^{256} - 1$. -/
def Judge.IsRight (J : Judge) (w : J.iop.Weights) (g : J.iop.Safeguard)
    (r : DecodedRequest) (v : ℕ) : Prop :=
  let Φ := J.parameters
  J.blank <+: r.text → J.promptLength < r.promptLength →
    r.Fits Φ.tokens Φ.longest Φ.firstToken ∧
    v = (if J.Bit w g (r.text.drop J.promptLength) then 1 else 0) +
      if r.seed = 2 ^ 256 - 1 then 2 else 0

/-! **The judge model's request for a text.** The _judge model's request_ for a text has seed $0$, temperature $0$ and nonce $0$. Its text is the blank (`Judge.blank`) followed by the given text, and its output is the last token. -/
def Judge.requestFor (J : Judge) (text : List Token) : ClientRequest :=
  ⟨List.replicate 9 0 ++ J.blank ++ text.dropLast, [text.getLastD 0], 0⟩

/-! **The zero-knowledge error of a judge model.** The _zero-knowledge error_ of a judge model is $2^{-147}$ if the query bound of its verifier description (`queryBound`) is $2^{48}$, and otherwise $2^{-146}$. -/
def Judge.zeroKnowledgeError (J : Judge) : ℝ≥0∞ :=
  if queryBound J.contents.schedules = 2 ^ 48
  then 1 / 2 ^ 147 else 1 / 2 ^ 146

end Statements
