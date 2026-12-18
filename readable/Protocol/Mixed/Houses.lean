-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables that share their places, as committed bits say (spec/MIXED.md, section 2). -/
import Protocol.Stage
namespace Readable
open KL List

/-- s(bit, 0) is the bit and s(bit, 1) is 1 - the bit. Where s(bit, side) = 0, each entry of the table has the idle planes. -/
structure Tenancy where
  (bit side : ℕ) (idle : List ℤ)
def Tenancy.other (x : Tenancy) : ℕ := 1 - x.side
/-- The virtual table s X + (1 - s) idle, whose chunks take the pages of its house X from this one on. -/
structure Tenant extends Table, Tenancy where
  page : ℕ := 0
/-- A table of shape (pages, A, 1). A page has outer equal parts, and a tenant the first places of each.
Coded tenants keep their own words. The copy of a house is hashed, and is the house of its tenants' copies. -/
structure House extends Table where
  (tenants : List Tenant) (outer : ℕ) (ownWords : Bool) (copies : List Copy := [])
def pagesFor (xs : List Tenant) (side : ℕ) : ℕ := ((xs.filter (·.side = side)).map (·.chunks)).sum
def houseShape (xs : List Tenant) (hashed := false) (id := 0) : Table :=
  { id, hashed, name := "house", J1 := max (pagesFor xs 0) (pagesFor xs 1), A := largest (xs.map (·.A)), J2 := 1,
    slots := largest (xs.map (·.rows)), width := 1 }
def newHouse (xs : List Tenant) (hashed ownWords : Bool) (outer := 1) : P House := do
  require (xs.all fun x => x.side < 2 ∧ x.bit = xs[0]?.elim 0 (·.bit) ∧ outer ∣ x.A ∧ x.idle.length = x.width ∧
    x.idle.all (· ∈ [0, 1]) ∧ 0 < outer * x.places * x.rows ∧ (x.hashed → hashed ∨ ownWords)) "tenants"
  pure ⟨houseShape xs hashed (← fresh), xs.mapIdx fun i x => { x with page := pagesFor (xs.take i) x.side }, outer, ownWords, []⟩
/-- Layout: of the tables of one bit and sort, those that save the most places share a house, or words if it is hashed. -/
def newHouses (xs : List Tenant) : P (List House) := do
  let sort (x : Tenant) := (x.bit, x.hashed, x.coded.isEmpty)
  (xs.map sort).eraseDups.filterMapM fun key@(_, hashed, plain) => do
    let size (words : Bool) (t : Table) : ℚ := t.places * if words then t.rows else 1
    let saved (words : Bool) (l : List Tenant) := (l.map (size words ·.toTable)).sum - size words (houseShape l)
    let best := (xs.filter (sort · = key)).sublists.argmax fun l => 2 ^ 64 * saved (hashed && plain) l + saved true l
    (best.filter (·.length > 1)).mapM (newHouse · (hashed && plain) !plain)

variable (X : House) (s : Secret)
def Tenant.entries (x : Tenant) (cards : ℕ) : Ex := .number (32 * cards * x.places)
/-- **Step 5.** The house and each tenant have a G. Batches in that the house has no more ones than the tenants that are there,
and the tenants' entry constraints. In a hashed house, a tenant's G has all rows. -/
def House.entryConstraints : P (List Secret) := do
  let coin ← coins; let G ← newSecret [X.rows, X.rows]; let c ← cards
  claim G fun G => sum i < X.rows; coin * G [i, i]
  return G :: (← X.tenants.mapM fun x => do
    let t := if X.hashed then { x.toTable with align := X.rows } else x.toTable
    let G ← Readable.entryConstraints t X.rows
    claim G fun G => -sum i < t.rows; coin * G [i, i]
    claim s fun s => coin * x.entries c * .number (x.slots * x.idle.sum) * s [x.bit, x.other]
    pure G)
/-- The tenants' row values become further ones of the house, which those of a side share. Returns these,
and the tenants' with their numbers from first on. -/
def House.takeClaims (first : ℕ) : S (List RowValues × List (List (RowValues × ℕ))) := do
  let own ← X.tenants.mapM fun x => return (x, ← takeRowValues x.toTable)
  let most (side : ℕ) := largest ((own.filter (·.1.side = side)).map (·.2.length))
  let shared ← (range (most 0 + most 1)).mapM fun _ => return { ← X.newRowValues 0 0 with late := true }
  (shared, ·) <$> own.mapM fun (x, claims) => (claims.zipIdx (x.side * most 0)).mapM fun (z, n) => do
    require (z.table.J2 = x.J2) "a tenant in pieces"; let θ ← define "weights on z" (← weightsOn z.z)
    claim shared[n]!.z fun Z => .overAll θ.shape fun i => θ i * Z [i[0]!, x.page + x.J2 * i[1]! + i[2]!, 0, i[3]!]
    pure (z, first + n)
/-- **Step 6.** A tenant's f is s x the house's + (1 - s) x that of the idle rows. The second part leaves terms on s at once.
The first leaves masked weights on u and its squares, whose terms on s follow at the points that open u. -/
def House.fold (t : Placed) (x : Tenant) (claims : List (RowValues × ℕ)) (r : Reduced) (f : Folded) (lanes : Reduced)
    (ofL onSquares onTotals : Ex) : P ((List Ix → Ex) → (List Ix → Ex) → Ex) := do
  let c ← cards; let rows := f.lambda.size; let count := r.weights[1]!.size; let planes ← constants x.idle
  let idle ← define "idle rows" <| arr row < rows;
    sum slot < x.slots, plane < x.width; same row (x.width * slot + plane) * planes [plane]
  let idle ← define "f of idle rows" (arr ; sum row < rows; f.lambda [row] * idle [row])
  let V ← define "weights of claims" <| arr k < count, a < x.A, lane < 32;
    total (claims.map fun (z, (n : ℕ)) => same k n * z.weight a lane)
  let v ← define "v" (arr a < x.A, lane < 32; sum k < count; r.eq 1 k * V [k, a, lane])
  let onPage (page : Ix) := r.coef * r.eq 2 page
  claim s fun s => s [x.bit, x.other] * idle [] * (x.entries c * (onSquares * idle [] + onTotals) +
    sum card < c, j < x.chunks, a < x.A, lane < 32; ofL * r.eq 0 card * onPage (x.page + j) * v [a, lane])
  let onA ← define "weights on a" (arr a < x.A; total (claims.map fun (z, (n : ℕ)) => r.eq 1 n * z.overLanes lanes a))
  let [pages, onPages] ← [1, onPage].mapM fun w =>
    define "on pages" (arr page < X.J1; sum j < x.chunks; same page (x.page + j) * w (x.page + j)) | throw "pages"
  let [places, onPlaces] ← [1, (onA [·])].mapM fun w => define "on a" <| arr a < t.blocks * block;
    sum part < X.outer, i < x.A / X.outer; same a (X.A / X.outer * part + i) * w (x.A / X.outer * part + i) | throw "places"
  let onSide (side : Ix) := sum card < f.onCard.size; f.onCard [card] * ofL * r.eq 0 (f.onCard.size * side + card)
  return fun squares u => lanes.coef * f.overWords t fun side page _ a i =>
    pages [page] * places [a] * (onSquares * squares i + onTotals * u i) + onSide side * onPages [page] * onPlaces [a] * u i
/-- The masked term s(bit, side) x form(the squares of u, u). It reads squares in the sheet's places under upTo. -/
structure Veiled where
  (bit side upTo : ℕ) (form : (List Ix → Ex) → (List Ix → Ex) → Ex)
/-- The point that the reduction q of a sheet has left, on its part u. -/
def pointOn (u : Secret) (q : Reduced) : List Ix → Ex := u.entry fun i => let n := q.weights[2]!.size
  sum row < q.weights[1]!.size, column < n; same (n * row + column) i[1]! * q.coef 1 * q.eq 0 i[0]! * q.eq 1 row * q.eq 2 column
/-- One sum-check takes the terms on s, which are on these bits, to a term on the bits b. -/
def settle (b : Secret) (bits : List ℕ) : O Unit := do
  let first : ℕ := bits.min?.get!; let n := largest bits + 1 - first; let w ← weightsOn s
  require (first + n ≤ b.shape.prod) "no such bit"
  let [r] := (← move [{ Summand.dense (← define "owed" (arr i < n, side < 2; w [first + i, side])) with byCard := false }]).left
    | throw "owed"
  claim b fun b => sum i < n; r.coef * r.eq 0 i * (r.eq 1 0 - r.eq 1 1) * b [first + i]
  addKnown (sum i < n; r.coef * r.eq 0 i * r.eq 1 1)
/-- **Step 7.** The strings that query the house query its tenants. A run of the copy holds m pages, where m divides each
tenant's chunks. -/
def House.copy (copy : Copy) : D (House × Copy) := do
  let d := copy.queried.head!; let q ← queriesOf d.stage
  let along := (← parameters).copyAlong; let pitch := d.table.blocks * block
  let cost (J1 : ℕ) : ℚ := let A := d.count / J1
    if 0 < along ∧ 4 * along < d.count then max (A / along : ℚ) (along / A) * if A % 64 > 0 then 2.718 else 1
    else (J1 * (400 + roundUp A block - A) + if d.count > 2 ^ 15 then A else 0 : ℕ)
  let m := X.J1 / (((divisors X.J1).filter fun n => X.tenants.all (X.J1 / n ∣ ·.chunks)).argmin cost).get!
  let copies ← X.tenants.mapM fun x => do
    require ((x.A = X.A ∨ q.g ∣ x.A ∧ !X.ownWords) ∧ m ∣ x.chunks ∧ !x.keepsChunks ∧ x.zeros = 0) "a group passes a tenant's end"
    let first := d.table.first + x.page * pitch
    let M ← made "draw from" q.drawn (.lot ⟨q.sides, x.J1, x.J2, x.A, q.g, 1, q.numbers / q.g, first / q.g, pitch / q.g, true⟩)
    modify fun z => { z with queries := z.queries.modify d.stage fun q => { q with picks := (x.id, M) :: q.picks } }
    newCopy x.name [⟨⟨{ x.toTable with A := X.A }, first⟩, 0, x.chunks * ceilDiv x.A q.g, d.stage⟩] (x.chunks / m) 1
      x.slots x.width (if X.ownWords then none else x.toTable) x.toTable
  let C ← newHouse (X.tenants.zipWith (fun x y => { x with toTable := y.whole }) copies) true X.ownWords m
  let C := { C with id := copy.whole.id, copies }; pure (C, ⟨C.toTable, C.toTable, X.toTable, [d], none⟩)
end Readable
