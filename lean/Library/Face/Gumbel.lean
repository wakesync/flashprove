-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Gumbel.lean: the real function that plainNoise approximates.
At a temperature T = t / 256 (Face/Noise: temperedNoise; only a mode that says so, with classes, without price classes and without lists, takes one, Face/Reply: TakesTemperature) the
noise is T times the table's value, rounded down, and the logits stay as they are. For T > 0 the order of l + T · G over the words is the order
of l / T + G, and the table's offset 5 ln 2 is the same for every noised word and is scaled alike. So with independent
Gumbel variables G the first word with the largest l + T · G would be a sample of softmax (l / T), that is, sampling at the temperature T.
That last step is said here and not proved for the noise of a key (BLAKE2b, a fixed function), at any temperature.
Between the noise of a key and such a sample stand the terms of Face/Noise's header: a logit unit must be 2^-bits nat,
nothing states that the numbers of BLAKE2b are uniform or independent, and each value only approximates the real function. A
temperature adds one more rounding of less than one unit of 2^-bits, which in the scale of l / T + G is 256 / t
such units: at 16 bits and t = 1 it is 2^-8. Words without noise keep the place of the least noise at every temperature, and at the last position of the window no word has noise (Face/Reply: scores).
-/
import Face.Noise
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace FlashProve

/-- -ln (-ln (1 - u)) + 5 ln 2. For a uniform u in (0, 1) this is a Gumbel variable, moved up by a constant. -/
noncomputable def gumbelValue (u : ℝ) : ℝ := -Real.log (-Real.log (1 - u)) + 5 * Real.log 2

end FlashProve
