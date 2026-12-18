-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Whole
open KL KL.Spec KL.Menu
namespace Consts.Class
theorem among_cut {z more} {a b c d} (n m) (x : among z { zero := List.take n a } { zero := List.take m b } more) (y : among z ⟨a.drop n, [], c⟩ ⟨b.drop m, [], d⟩ more) : among z ⟨a, [], c⟩ ⟨b, [], d⟩ more := by
  rw [← List.take_append_drop n a, ← List.take_append_drop m b]
  simp only [among, Rules.claims, List.isSublist_iff_sublist, List.map_append, List.filter_append, List.flatMap_nil, List.map_nil, List.filter_nil, List.append_nil, List.nil_append, List.append_assoc] at x y ⊢
  exact x.append y
theorem among_less {z R S more} (h : among z R S) : among z R S more := by
  simp only [among, List.isSublist_iff_sublist] at h ⊢; exact (List.monotone_filter_right _ fun q k => decide_eq_true ⟨(of_decide_eq_true k).1, nofun⟩).trans h
end Consts.Class
