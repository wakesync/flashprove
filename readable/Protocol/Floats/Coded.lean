-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Coded tables, of which a binary root holds some forms (spec/PROTOCOL.md, section 2). -/
import Protocol.Table
namespace Readable
open KL List

/-- The table of these forms of each entry, if there are any. -/
def Table.words (t : Table) (forms := t.coded) : Table :=
  if forms.isEmpty then t else { t with width := forms.length, align := 4 }
/-- A coded table's forms stand for its rows, also in its copy: moves weights on the forms to the planes. -/
def Table.onPlanes (t : Table) (forms : List Form) (onForm : Leaf) : P Leaf := do
  let coefs ← given "numbers" [forms.length, t.width]
    (.dense (forms.flatMap fun f => (range t.width).map (f.coef · |>.num)).toArray)
  define "on planes" <| arr row < t.rows; sum slot < t.slots, form < forms.length, plane < t.width;
    same row (t.width * slot + plane) * onForm [forms.length * slot + form] * coefs [form, plane]
end Readable
