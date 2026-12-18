-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitment's parameters, and the sizes of the frames. -/
import Sets.Fastest.Terms
import Sets.FastestPacked.Terms
import Sets.FastestQuiet.Terms
import Sets.FastestClassifier.Terms
import Sets.Fastest8K.Terms
import Sets.Fastest8KPacked.Terms
import Sets.Fastest8KClassifier.Terms
import Sets.Fastest256K.Terms
import Sets.Fastest.Inputs
import Sets.FastestClassifier.Inputs
import Direct.KinRooms
open KL KL.Dsl Readable
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.Fastest
def mark : List UInt8 := "0c596c95d4362435ea492e8428a549dcc56b8db044e5b9766704c22a6bc7ca18".toUTF8.toList
theorem marked : Says.digest (tag ++ commitmentText parameters).toUTF8.toList = mark := by rw [digest_eq]; decide +kernel
theorem made : ∀ p ∈ [Fastest.parameters, FastestPacked.parameters, FastestQuiet.parameters, FastestClassifier.parameters, Fastest8K.parameters, Fastest8KPacked.parameters, Fastest8KClassifier.parameters, Fastest256K.parameters], p.field "commitment" = parameters.field "commitment" ∧
    ∀ k ∈ (p.field "keys").items, (atKey p k).fields.lookup "commitment" = some (parameters.field "commitment") := by kern
def sizes (g : Bool) : List ℕ := bif g then [2 ^ 28, 2 ^ 23, 2 ^ 20, 8] else [2 ^ 32, 2 ^ 28, 2 ^ 20, 2488]
theorem sized : (∀ g, ((inputs 0).once g).map (·.1.sizes) = .ok (sizes g)) ∧ ((FastestClassifier.inputs 0).once true).map (·.1.sizes) = .ok (sizes true) := ⟨Bool.rec (by kern) (by kern), by kern⟩
end Sets.Fastest
