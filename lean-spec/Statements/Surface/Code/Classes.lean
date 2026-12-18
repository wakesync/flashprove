-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.ClassNames
import Statements.Code.PublishedClasses
set_option autoImplicit false
namespace Statements.Surface

/-- The black box of the published model classes. -/
noncomputable def publishedClasses : ClassName → ModelClass
  | .fastest => ⟨Sets.Fastest.spec, Sets.Fastest.contents⟩
  | .fastestQuiet => ⟨Sets.FastestQuiet.spec, Sets.FastestQuiet.contents⟩
  | .fastestClassifier => ⟨Sets.FastestClassifier.spec, Sets.FastestClassifier.contents⟩
  | .bf16 => ⟨Sets.Bf16.spec, Sets.Bf16.contents⟩
  | .bf16Classifier => ⟨Sets.Bf16Classifier.spec, Sets.Bf16Classifier.contents⟩
  | .bf16Long => ⟨Sets.Bf1616K128K.spec, Sets.Bf1616K128K.contents⟩
  | .bf16Alone => ⟨Sets.Bf16Alone.spec, Sets.Bf16Alone.contents⟩
  | .hiddenBf16 => ⟨Sets.HiddenBf16.spec, Sets.HiddenBf16.contents⟩
  | .hidden => ⟨Sets.Hidden.spec, Sets.Hidden.contents⟩
  | .hiddenTo8K => ⟨Sets.Hidden8K.spec, Sets.Hidden8K.contents⟩
  | .hiddenTo128K => ⟨Sets.Hidden128K.spec, Sets.Hidden128K.contents⟩

end Statements.Surface
