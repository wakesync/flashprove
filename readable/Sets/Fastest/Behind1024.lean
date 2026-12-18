-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Told
import Sets.Fastest.Keys
open KL Readable.Roll Consts Fastest
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem behind1024 : let q := terms 1024 (some 96); let B := flat q 336 0; let D := ending.at B q.toManner
    ToldBehind Consts.classified D (honesty Z) q 96 (numbered q (ownShape D)) 512 ∧ Behinds D (honesty Z) q 96 ((Ends.Lineup.ten Z).large B) :=
  ⟨⟨by kern, by kern, by kern, by kern⟩, by kern, by kern, by kern, by kern⟩
end Fastest
