-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixed
import Statements.Code.Shared
import Statements.Code.Earlier.Explicit
import Sets.Bf16.Spec
import Sets.Bf1616K128K.Spec
import Sets.Bf16Alone.Spec
import Sets.Bf16Classifier.Spec
import Sets.Fastest.Spec
import Sets.FastestClassifier.Spec
import Sets.FastestQuiet.Spec
import Sets.Hidden.Spec
import Sets.Hidden128K.Spec
import Sets.Hidden8K.Spec
import Sets.HiddenBf16.Spec
set_option autoImplicit false
namespace Statements

/-! **The published class definitions.** For the name of a model class, this gives its parsed class definition and its file contents. -/
noncomputable def publishedClasses :
    String → KL.Dsl.Spec × List (String × KL.Dsl.Value)
  | "fastest" => (Sets.Fastest.spec, Sets.Fastest.contents)
  | "fastest-quiet" => (Sets.FastestQuiet.spec, Sets.FastestQuiet.contents)
  | "fastest-classifier" => (Sets.FastestClassifier.spec, Sets.FastestClassifier.contents)
  | "bf16" => (Sets.Bf16.spec, Sets.Bf16.contents)
  | "bf16-classifier" => (Sets.Bf16Classifier.spec, Sets.Bf16Classifier.contents)
  | "long-bf16" => (Sets.Bf1616K128K.spec, Sets.Bf1616K128K.contents)
  | "bf16-alone" => (Sets.Bf16Alone.spec, Sets.Bf16Alone.contents)
  | "hidden-bf16" => (Sets.HiddenBf16.spec, Sets.HiddenBf16.contents)
  | "hidden" => (Sets.Hidden.spec, Sets.Hidden.contents)
  | "hidden-8K" => (Sets.Hidden8K.spec, Sets.Hidden8K.contents)
  | "hidden-128K" => (Sets.Hidden128K.spec, Sets.Hidden128K.contents)
  | _ => ({ families := [] }, [])

end Statements
