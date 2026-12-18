-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What only long requests in bf16 use: the meaning of the instructions of op_far.rs.
   Codes under 16 compute in G and the next 16 with its logarithms, numbered as in Op/Late.lean. The others go between the rings. -/
import FV.Op.Sum
import FV.Op.Halves
import FV.Op.Bits
namespace FV.Op.Far
open KL (Gf)

noncomputable def within (R : Base) (code : ℕ) (x : List Val) (w : List ℕ) : Val := match code with
  | 0 => Sum.constants R w
  | 1 => Sum.sum R x w
  | 2 => Table.halve R x w
  | 3 => Table.raise R x w
  | 4 => Bits.spread R (x.getD 0 .none) (w.getD 0 0) (w.getD 1 0)
  | 9 => Polys.eval R x w
  | _ => .none

/-- The table's entries at n places, from the first on. -/
noncomputable def taken (R : Base) (table places : Val) (n first size : ℕ) : Val := .table R n fun i => table.tab R (places.nat (first + i) % size)

/-- An additive map from G to E, by the images of the bits. -/
noncomputable def image (map : Val) (a : Gf) : KL.E := ∑ n ∈ Finset.range 128, if a.bit n then map.e n else 0

noncomputable def between (code : ℕ) (x : List Val) (w : List ℕ) : Val := let v := x.getD 0 .none; let n := w.getD 0 0
  match code with
  | 32 => .table .G n fun i => Gf.ofWords (v.f (2 * i)).val (v.f (2 * i + 1)).val
  | 33 => .table .E n fun i => Base.ofWord .E (Gf.toNat (v.tab .G i))
  | 34 => .table .F n fun i => ((Gf.toNat (v.tab .G (i / 2)) / 2 ^ (64 * (i % 2)) % 2 ^ 64 : ℕ) : Z)
  | 35 => .table .G n fun i => ((v.f i).valMinAbs : Gf)
  | 36 => .table .L n fun i => ((v.f i).valMinAbs : ZMod KL.ell)
  | 37 => .table .L n fun i => ((v.f (2 * i)).valMinAbs + 2 ^ 64 * (v.f (2 * i + 1)).valMinAbs : ZMod KL.ell)
  | 38 => .table .G n fun i => Gf.exp (v.tab .L i)
  | 39 => let q := w.getD 1 0; .numbers ((List.range n).map fun s => (s % (q - 1) + v.nat (s / (q - 1))) % q)
  | 40 => taken .F v (x.getD 1 .none) n (w.getD 1 0) (w.getD 2 0)
  | 41 => taken .G v (x.getD 1 .none) n (w.getD 1 0) (w.getD 2 0)
  | 42 => .numbers ((List.range n).map fun s => w.getD 2 0 + v.nat s % w.getD 1 0)
  | 43 => .table .E n fun i => image v ((x.getD 1 .none).tab .G i)
  | 44 => .table .E 128 fun k => ∑ i ∈ Finset.range n, (x.getD 2 .none).e i * image v ((x.getD 1 .none).tab .G i * Gf.T ^ k)
  | 45 => let m := w.getD 1 0; .table .G (n * m) fun i => Gf.exp (v.tab .L (i / m) * (x.getD 1 .none).tab .L (i / m % w.getD 2 0 * m + i % m))
  | 46 => .table .L n Nat.cast
  | _ => .none

noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val :=
  if code < 16 then within .G code x w else if code < 32 then within .L (code - 16) x w else between code x w
end FV.Op.Far
