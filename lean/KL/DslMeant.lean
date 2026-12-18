-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslMeant.lean: what a key's text says, and the parts that the frames name. -/
import KL.DslDigest
import KL.DslTranslate
namespace KL.Dsl
open StatementLanguage (Statement)
def tagged (text : Except String String) : String := text.toOption.elim "" ("spec 3\n" ++ ·)
/-- The canonical constraints. -/
def Spec.guardText (spec : Spec) : Except String String := String.join <$> spec.blocks.mapM (·.text)
/-- **What the frames hash**, of a key's text: the model block, and the constraints without a Judge. -/
def modelText (text : String) : String := tagged (readKey text >>= (·.1.modelAlone.text))
def guardText (text : String) : String := tagged (readKey text >>= (·.1.inner.guardText))
/-- **What a text says beside the model**: a key's text, blocks alone, or a model alone. -/
def meant (text : String) : Option Statement := match readKey text with
  | .ok (spec, parameters, key) => some (spec.inner.statement parameters key text)
  | .error _ => if text.startsWith "spec 3\nmodel " then some (blank text) else if text.startsWith "spec 3\n" then (readBlocks (text.drop 7).toString).toOption.map (joined · |>.statement text) else none
/-- The greatest base of a rotation in the text; without one, that of a table that no layer reads. -/
def baseIn (text : String) : Nat := (readKey text).toOption.elim 0 fun x => let n := ((x.1.families.flatMap (·.value.parts)).map fun y => match y.field "theta" with
  | .atom (.real d) => d.mantissa * 10 ^ d.exponent.toNat / 10 ^ (-d.exponent).toNat | other => other.number).foldl max 0; if n = 0 then 10000 else n

variable {text : String} {spec : Spec} {parameters key : Value} (read : readKey text = .ok (spec, parameters, key))
include read
theorem meant_key : meant text = some (spec.inner.statement parameters key text) := by rw [meant, read]
theorem modelText_key : modelText text = tagged spec.modelAlone.text := by rw [modelText, read]; rfl
theorem guardText_key : guardText text = tagged spec.inner.guardText := by rw [guardText, read]; rfl
omit read in
/-- A statement with a batch comes from a key's text. -/
theorem key_of_meant {S} (h : meant text = some S) (batch : S.batch.isSome) : ∃ spec parameters key, readKey text = .ok (spec, parameters, key) ∧ S = spec.inner.statement parameters key text := by
  unfold meant at h; split at h; · exact ⟨_, _, _, ‹_›, (Option.some.inj h).symm⟩
  split at h; · cases h; cases batch
  split at h; rotate_left; · cases h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; cases batch
omit read in
theorem meant_empty_tag {x S} (h : meant (tagged x) = some S) (none : (readKey "").toOption = none) : ∃ t, x = .ok t := by
  cases x; rotate_left; · exact ⟨_, rfl⟩
  change meant "" = _ at h; unfold meant at h; split at h; · rename_i e; rw [e] at none; cases none
  rw [if_neg (by decide), if_neg (by decide)] at h; cases h
end KL.Dsl
