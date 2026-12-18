-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SpecSources
set_option autoImplicit false
open KL
open KL.Dsl (Value)
namespace Statements

/-! **Parser and printer.** These are the implementation's parser of texts and its printer of canonical texts. -/
def parseTexts (texts : List String) : Option Dsl.Spec :=
  (Dsl.readWritten texts).toOption
def printText (s : Dsl.Spec) : Option String := s.text.toOption

/-! **The test of regularity.** This decides whether a model class is regular (`Spec.IsRegular`). A decoding rule is read off its item, written again and compared. -/
instance (x : Value) : Decidable (∃ D : Eval.Scored, D.written = x) :=
  let n key := (x.field key).number
  let levels key := (x.field key).items.map fun
    | .int a => some a.toNat
    | _ => none
  let D : Eval.Scored := ⟨n "clip", n "padding", n "outlier_interval",
    n "end_bound", n "max_temperature", levels "sum_levels",
    levels "outlier_levels"⟩
  decidable_of_iff (D.written = x) ⟨(⟨D, ·⟩), fun ⟨E, e⟩ => by
    have same (l : List (Option ℕ)) : ((l.map (·.elim (Value.word "any")
        (Value.int ·))).map fun | .int a => some a.toNat | _ => none) = l := by
      induction l with
      | nil => rfl
      | cons a l ih => cases a <;> exact congrArg _ ih
    subst e
    exact congrArg Eval.Scored.written (congrArg₂ _ (same _) (same _))⟩
instance isRegular (s : Spec) : Decidable s.IsRegular := by
  unfold Spec.IsRegular; dsimp only; infer_instance

/-! **Reading the files of a model class.** The contents are read off the files by the implementation (`KL.Dsl.readFiles`). The model text of a judge model is the file with the named digest, if it consists of a tag and a canonical text. Otherwise the judge model gets no model text, and this alone refuses nothing. The result is returned if the text can be printed, the model class is regular (`Spec.IsRegular`), every named file has contents, names of files stand for tables or for entries of the block's file of constants (`namesAt`), and each tokenizer is `none` or a file of text. -/
def attachFiles (text : Dsl.Spec) (files : List String) : Option Spec := do
  let models := text.judges.filterMap fun (_, judge) => do
    let file ← files.find? (Dsl.fileDigest · = judge.model)
    let own := (file.drop 7).toString
    guard (file = "spec 3\n" ++ own)
    let model ← parseTexts [own]
    guard (printText model = some own)
    pure (judge.model, model)
  let s : Spec := ⟨text, Dsl.readFiles files, models⟩
  guard ((printText text).isSome ∧ s.IsRegular ∧
    (∀ t ∈ text.inner :: models.map (·.2.modelAlone), ∀ d ∈ t.files,
      (s.contents.lookup d).isSome) ∧
    (∀ x ∈ text.families.flatMap (fun x =>
        (x.fields ++ x.variants.flatten).map (·.2)) ++
        text.blocks.map (·.tokenizer),
      ∀ d ∈ x.files, (s.contents.lookup d).isSome) ∧
    (∀ t ∈ text :: models.map (·.2), ∀ m ∈ t.families,
      ∀ x ∈ m.fields ++ m.variants.flatten, ∀ y ∈ namesAt "" x.2,
        ('/' ∉ y.1.toList ∧
          s.contents.lookup y.1 matches some (.list _) | some (.node ..)) ∨
        (namesAt "" (m.field "constants")).any fun d =>
          m.field "constants" = .atom (.file d.1) ∧ y.1 = d.1 ++ "/" ++ y.2) ∧
    ∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨
      (namesAt "" b.tokenizer).any fun d => b.tokenizer = .atom (.file d.1) ∧
        s.contents.lookup d.1 matches some (.atom (.text _)))
  pure s

end Statements
