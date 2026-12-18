-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_table.rs computes FV.Op.Table.eval. -/
import FV.Gen.Funs
import FV.Op.Table
import FV.Proof.Value
import FV.Proof.Halves
import FV.Proof.Points
open Aeneas Aeneas.Std Result Tie fv
namespace FV.OpTable

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_table.run code x w ⦃ v => v.abs = Op.Table.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_table.run
  ob o_assert _ => _ known
  simp only [Bool.or_eq_true, decide_eq_true_eq] at known
  split_ifs with h0 h1 h2 h3
  · subst h0; exact Points.run_spec x w
  · subst h1
    ob Value.get_spec _ _ => a ha; ob Value.fs_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.fs_spec _ => t ht
    ob Halves.halve_spec Halves.prime Nests.prime rfl (x := x.vals) (hs.trans (congrArg _ ha)) (ht.trans (congrArg _ hb)) _ => r hr; oend; exact hr
  · subst h2
    ob Value.get_spec _ _ => a ha; ob Value.es_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.es_spec _ => t ht
    ob Halves.halve_spec Halves.binary Nests.binary rfl (x := x.vals) (hs.trans (congrArg _ ha)) (ht.trans (congrArg _ hb)) _ => r hr; oend; exact hr
  · subst h3
    ob Value.get_spec _ _ => a ha; ob Value.fs_spec _ => s hs
    ob Halves.raise_spec Halves.prime (x := x.vals) (hs.trans (congrArg _ ha)) _ => r hr; oend; exact hr
  · obtain rfl : code = 4#usize := by tauto
    ob Value.get_spec _ _ => a ha; ob Value.es_spec _ => s hs
    ob Halves.raise_spec Halves.binary (x := x.vals) (hs.trans (congrArg _ ha)) _ => r hr; oend; exact hr
end FV.OpTable
