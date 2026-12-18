-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Protocols

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The published model classes.** Each published model class ("The published model classes" of STATEMENTS.html) has a _class name_.

Its _class digest_ is a string.
For each role (`Role`), a class name has a _representative_, which is a class name. Protocols whose class names have the same representative for a role are meant for one commitment to the secret in this role. -/
inductive ClassName
  | fastest | fastestQuiet | fastestClassifier
  | bf16 | bf16Classifier | bf16Long | bf16Alone
  | hiddenBf16 | hidden | hiddenTo8K | hiddenTo128K
def ClassName.digest : ClassName → String
  | fastest =>
    "f94b188f0db9b382ba74218c1cfa3994e3a059dbeeba21a16ae3c58acd90bee7"
  | fastestQuiet =>
    "6d443c47035ac7749ab1606dc8c5396d29cf440aa8b21ebd4a3c7d0eb032444f"
  | fastestClassifier =>
    "babc046fe7f2312961f5703110ff42e7f3570cc5d40eeacb77d8ea308d8bcfaf"
  | bf16 =>
    "40d8fc27dbc4c9dcb12f1fd6c818a3406c39fc139adbe8e5683872b1a0d9970e"
  | bf16Classifier =>
    "f0d217d98ef6fb57ab8880ea65450cc1b0daa98f0f6b341ff9afd3ba3af56ec8"
  | bf16Long =>
    "917d22ec55e0660b944cd4e5336de0dac044a53b5921750e0015def8523ef36e"
  | bf16Alone =>
    "7cbd7356120fb2f0ba084c94f7b27d1775df999f51bffe8e58f84b406ed6b293"
  | hiddenBf16 =>
    "1113a054ed96f2c7bc3bcbc34b33120210e2be8654cdc9417aeab37913016a22"
  | hidden =>
    "27ebf8035bd046ab095ac66c70e8a2fd65fef87e6de89b632df5ac4533b18624"
  | hiddenTo8K =>
    "4cac5d4f5c2d94b7321c6f6d21d4c136a8e260b7d6ef0c7b7f1e729d46144506"
  | hiddenTo128K =>
    "7ac46a227144f406f60b43a3c6e8b26139f2bd93632008ad18ed14712a22a1ae"
def ClassName.sharing : Role → ClassName → ClassName
  | .weights, fastestQuiet | .weights, fastestClassifier => fastest
  | .weights, bf16Classifier | _, bf16Long => bf16
  | _, other => other

end Statements.Surface
