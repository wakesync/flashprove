-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Under
import Consts.Texts.Ties
open KL KL.Dsl
set_option maxHeartbeats 0
set_option maxRecDepth 100000
#lift readKey Spec.readsPlainly Spec.turnsFound Spec.offered Spec.keyed Spec.paired Texts.ofKey Texts.small Texts.even Texts.roped Texts.plainly Texts.unlaid
#lift_but readKey Says.baseOf Texts.fine Texts.meantBy Texts.memo
