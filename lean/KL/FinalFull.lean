-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalFull.lean: behind the tests of curves, the finer bars on attention hold on tables past 1,024 rows. -/
import KL.FinalExit
import KL.NearTen
import KL.SaysFull
namespace KL.Final
/-- Behind the tests, integers with tables past 1,024 rows meet the finer bars (Says.Ints.Full.keeps) at all rows of the tables, so also in a room of 1,024 rows. -/
theorem longTablesAreFull {settings} (tests : Says.tenOk settings) (long : 1024 < settings.rows)
    (tensors) (layer) (within : layer < settings.layers.size) : Says.Ints.Full (Says.Ten.layer settings tensors layer).heads (settings.dims.heads * settings.dims.queries) settings.rows :=
  have k := (of_decide_eq_true (of_decide_eq_true tests _ within)).1.1; Says.full_of (Nat.mul_div_le ..) k.1 k.2 long
end KL.Final
