-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Parts a draft's instructions into stages of tasks that can run side by side. These are choices, which Compile.lean tests. -/
import FV.Lower.Monad
namespace FV.Low.Encode

/-- The products in the nests from word k on. An addition counts as a third. -/
def products (w : Array ℕ) : (nests k : ℕ) → (sum : ℕ := 0) → ℕ
  | 0, _, sum => sum
  | nests + 1, k, sum =>
    let width := w[k]! % 4 + 2; let loops := w[k]! / 4 % 64; let first := k + 1 + width / 4 * 2 + width
    let all := (List.range loops).foldl (fun n j => n * w[first + (width + 1) * j]!) 1
    products w nests (first + (width + 1) * loops) (sum + 4 + if width = 2 then all / 3 else all)

/-- A guess, in nanoseconds. -/
def cost (i : Instr) : ℕ :=
  let all := i.words.toArray; let w := (all.getD · 0)
  let ring (unit code : ℕ) := unit * match code with
    | 1 => w 0 / 4 + products all (w 1) 2 | 2 => 2 * w 0 * w 1 | 3 => w 0 * (if w 3 = 2 then 1 else 200) | 4 => w 1 | _ => all.size
  let picks := 2 * w 2 * w 3 + w 3 * (if i.code = 0 then 300 else w 4)
  100 + match i.group, i.code with
  | .sum, c => ring 5 (if c / 2 = 1 then 1 else 0)
  | .table, c => if c = 0 then 60 * w 1 else ring 5 ((c + 3) / 2)
  | .bits, c => if c < 2 then picks else w 1
  | .view, c => if c = 5 then 5 * w 0 * w 2 else if c = 6 then 0 else 2 * w 0
  | .coin, c => if c = 0 then 1000 + 15 * all.size else if c = 9 then 1000000 else if c = 12 then 100 * all.size else 300 + 60 * w 1
  | .step, c => match c with | 2 => all.foldl (fun n x => n + 600 + x / 2) 0 | 6 => w 5 * (w 1 / 2 + 80 * (w 0).log2) | 7 => w 0 | _ => 300
  | .client, c => if c = 0 then 1000000 else 0
  | .late, c => match c with | 5 => w 0 * (6 + 2 * w 2) | 6 | 11 => 3 * w 0 | 8 => 5000 | 10 => picks + 24 * w 2 | _ => ring 5 c
  | .far, c => match c with
    | 38 => 60000 + 8 * w 0 | 43 => 30000 + 16 * w 0 | 44 => 4000 * w 0 | 45 => 30000 + 6 * w 0 * (w 1 + 150)
    | _ => if c < 32 then ring 6 (c % 16) else 3 * w 0

/-- Roughly the entries of the result. -/
def size (i : Instr) : ℕ :=
  let w := (i.words.getD · 0)
  let ring : ℕ → ℕ | 0 | 9 => i.words.length / 2 | 2 => 2 * w 0 * w 1 | 4 => w 1 | 10 => w 2 | _ => w 0
  match i.group, i.code with
  | .sum, c => ring (if c / 2 = 1 then 1 else 0)
  | .table, c => ring (if c = 0 then 4 else (c + 3) / 2)
  | .bits, c => ring (if c < 2 then 10 else 4)
  | .view, 5 => w 0 * w 2 | .far, 45 => w 0 * w 1
  | .step, 2 | .coin, 12 => i.words.length | .view, 7 => w 0 / 16 | .step, 6 => w 5 * w 6 / 16
  | .coin, 0 | .coin, 9 | .step, _ | .far, 39 | .far, 44 => 0
  | .coin, c => if c / 2 = 2 then 2 * w 1 else w 1
  | .late, c => ring c | .far, c => ring (if c < 32 then c % 16 else 1)
  | _, _ => w 0

def large := 16384
def isDraw (i : Instr) : Bool := i.group = .coin ∧ i.code = 5

/-- Adds this much work to the first stage from s on that has less than room. -/
partial def seat (load : Array ℕ) (s work room : ℕ) : Array ℕ × ℕ :=
  if load.size ≤ s then seat (load.push 0) s work room else if load[s]! < room then (load.modify s (· + work), s) else seat load (s + 1) work room

/-- Cuts the list into pieces of about this much work, where a hash of the last instructions is least. So where the code repeats itself, the cuts soon do.
A long draw of digits isn't cut off from its readers, if they are near. -/
def pieces (d : Draft) (costs l : Array ℕ) (work : ℕ) : Array (Array ℕ) := Id.run do
  let own := l.map fun k => let i := d.code[k]!; hash (i.group, i.code, i.args.length, i.words.length, size i)
  let last := l.zipIdx.foldl (fun r q => d.code[q.1]!.args.foldl (·.set! · q.2) r) (Array.replicate (d.inputs + d.code.size) 0)
  let till := l.toList.scanl (fun m k => if isDraw d.code[k]! then max m last[d.inputs + k]! else m) 0 |>.toArray
  let mut (all, first, next, best, least, sum) := (#[], 0, 0, 0, 0, 0)
  while next < l.size do
    let h := hash (own.extract (next - 8) (next + 1))
    if (if till[next]! < next then 1 else 8) * work ≤ 2 * sum ∧ (best = first ∨ h < least) then (best, least) := (next, h)
    if 2 * sum < 3 * work ∨ best = first then (sum, next) := (sum + costs[l[next]!]!, next + 1)
    else (all, first, next, sum) := (all.push (l.extract first best), best, best, 0)
  return all.push (l.extract first)

/-- What the roots depend on, each as late as can be, but those named early right behind it. -/
def walk (args early : ℕ → List ℕ) (roots : List ℕ) (done : Array Bool) : List ℕ × Array Bool := Id.run do
  let mut done := done
  let mut order : List ℕ := []
  let mut todo := roots.map (·, false)
  repeat
    let (k, ready) :: rest := todo | break
    todo := rest
    if done[k]! then continue
    if !ready then todo := (args k).map (·, false) ++ (k, true) :: todo; continue
    done := done.set! k true
    order := k :: order
    todo := (early k).map (·, false) ++ todo
  return (order.reverse, done)

/-- Stages for tasks that read so many entries of others. A task that gives much more than it reads waits for its first reader. -/
def seated (reads : Array (List (ℕ × ℕ))) (length : Array ℕ) (ahead room : ℕ) : Array ℕ := Id.run do
  let n := reads.size
  let readers : Array (List (ℕ × ℕ)) := reads.zipIdx.foldr (fun q r => q.1.foldl (fun r x => r.modify x.1 ((q.2, x.2) :: ·)) r) (Array.replicate n [])
  let most (l : List (ℕ × ℕ)) := l.foldl (max · ·.2) 0
  let length := length.zipWith (· + 32 * most ·) readers  -- so that a stage doesn't fill the memory
  let mut (stage, load) := (Array.replicate n 0, (#[] : Array ℕ))
  for t in [0:n] do
    let (more, s) := seat load (reads[t]!.foldl (fun m x => max m (stage[x.1]! + 1)) 0) length[t]! room
    (stage, load) := (stage.set! t s, more)
  for t in (List.range' ahead (n - ahead)).reverse do
    if large + most reads[t]! ≤ most readers[t]! then
      let (s, last) := (stage[t]!, readers[t]!.foldl (fun m x => min m stage[x.1]!) n)
      let later := ((List.range' s (last - s)).reverse.find? (2 * load[·]! < 3 * room)).getD s
      (stage, load) := (stage.set! t later, (load.modify s (· - length[t]!)).modify later (· + length[t]!))
  return stage

/-- The same order, but a long draw of digits waits for its first reader, and then all its readers follow. So do shorter sums that are all that read a sum, if it is long or they are one. -/
def gathered (d : Draft) (args : ℕ → List ℕ) (l : Array ℕ) (ahead : Array Bool) : Array ℕ :=
  let readers : Array (List ℕ) := l.foldr (fun k r => (args k).foldl (·.modify · fun x => if x.head? = some k then x else k :: x) r) (.replicate d.code.size [])
  let isSum (i : Instr) : Bool := i.code % 16 = 1 ∧ (i.group = .late ∨ i.group = .far) ∨ i.group = .sum ∧ i.code / 2 = 1
  let early (k : ℕ) := let (i, l) := (d.code[k]!, readers[k]!)
    if isDraw i ∨ isSum i ∧ (if l.length = 1 then 4 else 2 ^ 17) < size i ∧ l.all fun u => let j := d.code[u]!; isSum j ∧ j.args.length ≤ 4 ∧ size j ≤ size i then l else []
  (walk args early (l.toList.filter (!isDraw d.code[·]!) ++ l.toList) ahead).1.toArray

/-- The tasks, each behind those that it reads, and their stages. The transcript, on which all else waits, runs ahead.
The rest of a piece is parted by the number of pieces on which it waits, in the same way as all pieces of its kind. A draw goes with its readers.
Then an instruction moves on to the only task that reads it, if that is short, and unless it shortens a large result. -/
def staged (d : Draft) (live : Array ℕ) (outputs : List Reg) : Array (Array ℕ) × Array ℕ := Id.run do
  let n := d.code.size
  let args (k : ℕ) := d.code[k]!.args.filterMap fun r => if r < d.inputs then none else some (r - d.inputs)
  let mut (costs, ahead) := (Array.replicate n 0, Array.replicate n false)
  for k in live do
    costs := costs.set! k (cost d.code[k]!)
    if d.code[k]!.group = .step ∧ d.code[k]!.code < 7 ∧ (d.code[k]!.code = 0 ∨ (args k).head?.any (ahead[·]!)) then ahead := ahead.set! k true
  for k in live.reverse do
    if ahead[k]! then for a in args k do ahead := ahead.set! a true
  let most := max 300000 (costs.sum / 1500)
  let (first, rest) := (pieces d costs (live.filter (ahead[·]!)) (max most (costs.sum / 170)), pieces d costs (gathered d args live ahead) most)
  let mut (place, depth, kinds, sums, count) := (Array.replicate n 0, Array.replicate n 0, #[], ({} : Std.HashMap UInt64 (Array ℕ)), 0)
  for (piece, j) in first.zipIdx do depth := piece.foldl (·.set! · j) depth
  for piece in rest do
    let mut kind : UInt64 := 0
    for (k, j) in piece.zipIdx (count + 1) do
      depth := depth.set! k ((args k).foldl (fun m a => max m (depth[a]! + if count < place[a]! then 0 else 1)) 0)
      kind := hash (kind, d.code[k]!.group, d.code[k]!.code, (args k).map (place[·]! - count))
      place := place.set! k j
    let drawn := piece.foldl (fun m k => if (args k).any fun a => count < place[a]! ∧ isDraw d.code[a]! then max m depth[k]! else m) 0
    for k in piece do depth := depth.set! k ((args k).foldl (max · depth[·]!) (max depth[k]! (if isDraw d.code[k]! then drawn else 0)))
    let mut (up, top, above) := (({} : Std.HashMap ℕ ℕ), 0, n + 2)
    for x in (Std.TreeSet.ofArray (piece.map (depth[·]!))).toArray.reverse do
      if x + 2 ≤ above then top := x
      (up, above) := (up.insert x top, x)
    for k in piece do depth := depth.modify k (up[·]!)
    (kinds, sums, count) := (kinds.push kind, sums.alter kind fun x => some (piece.zipWith (depth[·]! + ·) (x.getD (piece.map fun _ => 0))), count + piece.size)
  let mut (task, length) := (Array.replicate n 0, (#[] : Array ℕ))
  for (piece, like) in first.map (fun p => (p, p.map fun _ => 0)) ++ rest.zip (kinds.map (sums[·]!)) do
    let depths := (Std.TreeSet.ofArray like).toArray
    let begun := length.size
    length := length ++ depths.map fun _ => 0
    for (k, other) in piece.zip like do
      let t := begun + depths.idxOf other
      (task, length) := (task.set! k t, length.modify t (· + costs[k]!))
  let stays := live.foldl (fun s k => s.set! k (s[k]! ∨ (args k).any fun a => max (size d.code[k]!) (if s[a]! ∧ !ahead[a]! then 0 else large) < size d.code[a]!)) ahead
  let (nobody, many) := (length.size, length.size + 1)
  let mut reader := outputs.foldl (fun r x => r.setIfInBounds (x - d.inputs) many) (Array.replicate n nobody)
  let mut members : Array (List ℕ) := .replicate length.size []
  for k in (first ++ rest).flatten.reverse do
    let (t, u) := (task[k]!, reader[k]!)
    if u < nobody ∧ u ≠ t ∧ length[u]! < (if size d.code[k]! < large then 5 else 10) * most ∧ !stays[k]! then
      (task, length) := (task.set! k u, (length.modify t (· - costs[k]!)).modify u (· + costs[k]!))
    members := members.modify task[k]! (k :: ·)
    for a in args k do reader := reader.modify a fun r => if r = nobody ∨ r = task[k]! then task[k]! else many
  let inner (k : ℕ) := (args k).filter (task[·]! = task[k]!)
  let read := live.foldl (fun r k => (inner k).foldl (·.set! · true) r) (Array.replicate n false)
  let ordered := (members.foldl (fun (q : Array (Array ℕ) × Array Bool) l => let (o, done) := walk inner (fun _ => []) (l.filter (!read[·]!)) q.2; (q.1.push o.toArray, done)) (#[], .replicate n false)).1
  let reads : Array (Std.TreeMap ℕ ℕ) := members.mapIdx fun t (l : List ℕ) => ((Std.HashSet.ofList (l.flatMap args)).fold (fun (m : Std.TreeMap ℕ ℕ) a => m.alter task[a]! fun x => some (x.getD 0 + size d.code[a]!)) {}).erase t
  return ((ordered.zip (seated (reads.map (·.toList)) length first.size (max (10 * most) (costs.sum / 33)))).filter (!·.1.isEmpty)).unzip
end FV.Low.Encode
