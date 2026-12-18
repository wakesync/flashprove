-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch with all kinds: its sizes and its stages. -/
import Floats.Kind
import Mixed.Booking
import Mixed.Blend
import Mixed.Stages
noncomputable section
namespace Readable.Mixed
open KL KL.Spec Direct Roll Model Bfloat
variable [M : Mixed]
@[reducible] instance (priority := high) stored : Stored := ⟨stackFrame oracles, 1024, 4, 3, true, 2048⟩
/-- Tests on sizes. -/
structure Suited : Prop where
  (fit : Fit ∧ guardFits) (even : Even) (ok : blend.ok ∧ blend.toWhole.ok ∧ M.sizes.ok M.frame Dy.batch) (terms : blend.ends.toTerms = M.terms)
  (longest : Dy.batch.longest = M.spans) (flat : M.packed = false) (all : M.unshown = [] ∧ M.terms.prompted = none)
  data : Coherent blend.late.data
  (supported : supported) (marks : volume mark = max M.spans 32)
theorem Suited.blends (s : Suited) : Dy.Blends := have y := s.ok.1.2.2.1; have z := of_decide_eq_true s.even.1.1
  { supported := s.even.1.1, frame := s.ok.2.1.2.1, cards := (of_decide_eq_true s.fit.2).2.1.1, slots := y.2.2.1, spans := y.2.2.2.1
    ok := s.ok.2.1, longest := s.longest, terms := s.terms, sizes := s.ok.2.2, mix := (List.append_eq_nil_iff.1 z.2.2.1).2, flat := s.flat
    pool := s.even.2.2.1, marks := s.marks }
end Readable.Mixed
