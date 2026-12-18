-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Core.Opened

/-! The compiler's indexer, with all steps under one rule. -/

noncomputable section
namespace Proofs.Core
open Statements

theorem underRule_bind {α β} (rule) (f : α → DeterministicAlgorithm β) (a : DeterministicAlgorithm α) :
    (a >>= f).underOverride rule = a.underOverride rule >>= fun x => (f x).underOverride rule := by
  induction a with
  | done => rfl
  | query i n ih => exact (bind_congr (x := rule i) ih).trans (bind_assoc (m := DeterministicAlgorithm) ..).symm

theorem index_unfolded (I : KeyedIOP ProverDescription) (spec test) : (I.forSpec spec test).index = test >>= fun passed => bif passed then
    DeterministicAlgorithm.underOverride workFallback (I.iop.indexer >>= fun made => I.iop.weights.indexer >>= fun first => I.iop.safeguard.indexer >>= fun second =>
      pure (some ((first.key, second.key), fun p => ((p, made p), p, (made p).key)))) else pure none := by
  refine bind_congr (x := test) fun b => ?_
  cases b; · rfl
  change I.iop.makeKeys >>= _ = _
  simp only [HolographicProtocol.makeKeys, cond, underRule_bind, bind_assoc]
  rfl

theorem checked_eq {K} {T : Translator K} (pp : SeparatedParameters K T) : pp.checkedKeys = (oldArgument pp).index := bind_congr fun | false | true => rfl

end Proofs.Core
