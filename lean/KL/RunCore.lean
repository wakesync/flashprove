-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunCore.lean: the loops of the fast verifier. Imports nothing. -/
namespace KL.Run
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F]

@[specialize] def sumFrom (g : Nat → F) : (n lo : Nat) → F → F
  | 0, _, acc => acc
  | n + 1, lo, acc => sumFrom g n (lo + 1) (acc + g lo)
@[specialize] def addIf (c : Nat → Bool) (g : Nat → F) : Nat → F → F
  | 0, acc => acc
  | n + 1, acc => addIf c g n (if c n then acc + g n else acc)
@[specialize] def horner (b : F) (g : Nat → F) : Nat → F → F
  | 0, acc => acc
  | n + 1, acc => horner b g n (acc * b + g n)
@[specialize] def power (b : F) (n : Nat) : F :=
  if n = 0 then 1 else if n = 1 then b else let h := power (b * b) (n / 2); if n % 2 = 1 then b * h else h
decreasing_by omega
/-- Loops and tables that a field may run faster. -/
class Loops (F : Type) where
  sum : (Nat → F) → (n lo : Nat) → F
  dot : (Nat → F) → (Nat → F) → Nat → F
  some : (Nat → Bool) → (Nat → F) → Nat → F
  sum64 : (UInt64 → F) → UInt64 → F
  dot64 : (UInt64 → F) → (UInt64 → F) → UInt64 → F
  sign : UInt64 → F → F
  keep : Bool → F → F
  Tab : Type
  get : Tab → UInt64 → F
  make : Nat → (Nat → F) → Tab
  look : Tab → (UInt64 → UInt64) → UInt64 → F
class Loops.Ok (F : Type) [Add F] [Mul F] [Sub F] [Zero F] [Loops F] : Prop where
  sum : ∀ (g : Nat → F) n lo, Loops.sum g n lo = sumFrom g n lo 0
  dot : ∀ (g h : Nat → F) n, Loops.dot g h n = sumFrom (fun i => g i * h i) n 0 0
  some : ∀ c (g : Nat → F) n, Loops.some c g n = addIf c g n 0
  sum64 : ∀ (g : UInt64 → F) n, n.toNat < 2 ^ 27 → Loops.sum64 g n = sumFrom (g ·.toUInt64) n.toNat 0 0
  dot64 : ∀ (g h : UInt64 → F) n, n.toNat < 2 ^ 27 → Loops.dot64 g h n = sumFrom (fun i => g i.toUInt64 * h i.toUInt64) n.toNat 0 0
  sign : ∀ t (a : F), Loops.sign t a = if t.toNat % 2 = 1 then 0 - a else a
  keep : ∀ c (a : F), Loops.keep c a = if c then a else 0
  get : ∀ n (f : Nat → F) (i : UInt64), n < 2 ^ 28 → i.toNat < n → Loops.get (Loops.make n f) i = f i.toNat
  look : ∀ (t : Loops.Tab F) g n, n.toNat < 2 ^ 27 → Loops.look t g n = sumFrom (fun i => Loops.get t (g i.toUInt64)) n.toNat 0 0
instance (priority := low) Loops.plain : Loops F := ⟨(sumFrom · · · 0), fun g h n => sumFrom (fun i => g i * h i) n 0 0, (addIf · · · 0),
  fun g n => sumFrom (g ·.toUInt64) n.toNat 0 0, fun g h n => sumFrom (fun i => g i.toUInt64 * h i.toUInt64) n.toNat 0 0,
  fun t a => if t.toNat % 2 = 1 then 0 - a else a, fun c a => if c then a else 0, Array F, (·.getD ·.toNat 0), fun n f => (Array.range n).map f,
  fun t g n => sumFrom (fun i => t.getD (g i.toUInt64).toNat 0) n.toNat 0 0⟩
instance : @Loops.Ok F _ _ _ _ Loops.plain := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => by simp [Loops.get, Loops.make, h], fun _ _ _ _ => rfl⟩
variable [Loops F]
@[specialize] def pushAll (f : Nat → F) : (n i : Nat) → Array F → Array F
  | 0, _, acc => acc
  | n + 1, i, acc => pushAll f n (i + 1) (acc.push (f i))
theorem inside {j : UInt64} {n : Nat} (h : j < n.toUSize.toUInt64) : j.toUSize.toNat = j.toNat ∧ j.toNat < n := by
  have := UInt64.lt_iff_toNat_lt.1 h
  have := Nat.mod_le n (2 ^ System.Platform.numBits)
  have := Nat.mod_lt n (Nat.two_pow_pos System.Platform.numBits)
  simp only [USize.toNat_toUInt64, Nat.toUSize_eq, USize.toNat_ofNat'] at *
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]; omega
/-- Reads at a machine word, in arrays under 2 ^ 32. -/
@[inline] def rd {α : Type} (d : Array α) (j : UInt64) (z : α) : α := if h : j < d.usize.toUInt64 then d.uget j.toUSize (by have := inside h; omega) else z
@[inline] def rdB (d : ByteArray) (j : UInt64) : UInt64 := if h : j < d.usize.toUInt64 then (d.uget j.toUSize (by have := inside h; omega)).toUInt64 else 0
@[inline] def short (size x dx : Nat) : Bool := size < 4294967295 && x < 4294967295 && dx < 268435456
@[noinline] def slowly (g : Nat → F) (n : Nat) : F := sumFrom g n 0 0
/-- The sum of f at strides times e at a stride, if machine words hold the indices; s and t are the sizes of what f reads. -/
@[inline] def dotWith (f : UInt64 → UInt64 → F) (other : Unit → F) (s x dx t y dy : Nat) (e : Array F) (z dz n : Nat) : F :=
  if short s x dx && short t y dy && short e.size z dz && n < 134217728 then
    let x := x.toUInt64; let dx := dx.toUInt64; let y := y.toUInt64; let dy := dy.toUInt64; let z := z.toUInt64; let dz := dz.toUInt64
    Loops.dot64 (fun i => f (x + dx * i) (y + dy * i)) (fun i => rd e (z + dz * i) 0) n.toUInt64
  else other ()
@[noinline] def slowA (d : @& Array F) (x dx : Nat) (e : @& Array F) (z dz n : Nat) : F := slowly (fun i => d.getD (x + dx * i) 0 * e.getD (z + dz * i) 0) n
@[specialize] def dotA (d : @& Array F) (x dx : Nat) (e : @& Array F) (z dz n : Nat) : F := dotWith (fun x _ => rd d x 0) (fun _ => slowA d x dx e z dz n) d.size x dx 0 0 0 e z dz n
@[specialize] def geo (b : F) : Nat → F → Array F → Array F
  | 0, _, acc => acc
  | n + 1, x, acc => geo b n (x * b) (acc.push x)
/-- The sum of b ^ i e [z + dz i], in blocks of 256. -/
@[specialize] def powers (b : F) (e : Array F) (z dz n : Nat) : F :=
  if n < 1024 then horner b (fun i => e.getD (z + dz * i) 0) n 0 else
    let lo := geo b 256 1 #[]; let hi := geo (power b 256) (n / 256 + 1) 1 #[]
    Loops.dot (hi.getD · 0) (fun j => let o := 256 * j; dotA lo 0 1 e (z + dz * o) dz (min 256 (n - o))) (n / 256 + 1)
/-- For each 8 weights, their 256 subset sums. -/
@[specialize] def nibbles (w : Array F) (n : Nat) : Array F := pushAll (fun j => Loops.some (j % 16).testBit (fun q => w.getD (4 * (j / 16) + q) 0) 4) (32 * n) 0 #[]
@[inline] def subset (half : Array F) (j : Nat) : F := let o := 32 * (j / 256); half.getD (o + j % 16) 0 + half.getD (o + 16 + j / 16 % 16) 0
@[specialize] def subsets (w : Array F) (n : Nat) : Array F := let half := nibbles w n; pushAll (subset half) (256 * n) 0 #[]
/-- The products of one bit factor for each coin, the first coin on the highest bit. -/
@[specialize] def eqTable : List F → Array F
  | [] => #[1]
  | c :: cs => let t := eqTable cs; let hi := t.map (· * c); Array.zipWith (· - ·) t hi ++ hi

/-- A vector that is a product over the digits of its index. -/
inductive Tens (F : Type) | one | last (d : Array F) | step (L : Nat) (o : Tens F) (a : Nat) (t : Tens F) (b : Nat)
@[specialize] def Tens.at : @& Tens F → Nat → F
  | .one, _ => 1
  | .last d, x => d.getD x 0
  | .step L o a t b, x => o.at (a + x / L) * t.at (b + x % L)
@[specialize] def Tens.get : @& Tens F → Nat → F
  | .one, _ => 1
  | .last d, x => d.getD x 0
  | .step L (.last o) a (.last d) b, x => o.getD (a + x / L) 0 * d.getD (b + x % L) 0
  | .step L (.last o) a (.step M (.last p) c (.last d) e) b, x => let y := b + x % L; o.getD (a + x / L) 0 * (p.getD (c + y / M) 0 * d.getD (e + y % M) 0)
  | .step L (.step M (.last p) c (.last o) e) a (.last d) b, x => let y := a + x / L; p.getD (c + y / M) 0 * o.getD (e + y % M) 0 * d.getD (b + x % L) 0
  | .step L o a t b, x => o.get (a + x / L) * t.get (b + x % L)
@[csimp] theorem Tens.at_eq : @Tens.at = @Tens.get := by
  funext F _ _ _ t x
  induction t, x using Tens.get.induct <;> simp only [Tens.get, Tens.at, *]
/-- The indices x + d i, i < n, in runs with one quotient by L. -/
@[specialize] def cuts (L d : Nat) (k : (q r i n : Nat) → F) : (fuel x i n : Nat) → F → F
  | 0, _, _, _, acc => acc
  | fuel + 1, x, i, n, acc => if n = 0 then acc else
      let r := x % L; let m := if d = 0 ∨ L = 0 then n else min n ((L - r + d - 1) / d)
      cuts L d k fuel (x + d * m) (i + m) (n - m) (acc + k (x / L) r i m)
@[specialize] def Tens.runs (d : Nat) (f : Tens F → (x i n : Nat) → F) : Tens F → (x i n : Nat) → F
  | .step L o a t b, x, i, n => cuts L d (fun q r i m => o.at (a + q) * runs d f t (b + r) i m) n x i n 0
  | t, x, i, n => f t x i n
/-- The sum of c ^ i, i < n. -/
@[specialize] def series (c : F) (n : Nat) : F :=
  if n = 0 then 0 else let h := (1 + c) * series (c * c) (n / 2); if n % 2 = 1 then 1 + c * h else h
decreasing_by omega
/-- The sum of c ^ i t [x + i], i < n. -/
@[specialize] def Tens.pows : Tens F → F → (x n : Nat) → F
  | .one, c, _, n => series c n
  | .last d, c, x, n => powers c d x 1 n
  | .step L o a t b, c, x, n => let r := x % L; let q := a + x / L
      if n = 0 then 0 else if L = 0 ∨ r + n ≤ L then o.at q * t.pows c (b + r) n else
        let h := (L - r) % L; let q' := if r = 0 then q else q + 1; let m := (n - h) / L; let e := power c L
        o.at q * t.pows c (b + r) h + power c h * ((if m = 0 then 0 else o.pows e q' m * t.pows c b L) + power e m * (o.at (q' + m) * t.pows c b ((n - h) % L)))
/-- The sum of s [x + dx i] t [y + dy i], i < n. Low digits that come round with a common period are summed once. -/
@[specialize] def Tens.pair : Nat → (s : Tens F) → (x dx : Nat) → (t : Tens F) → (y dy n : Nat) → F
  | _, .one, _, _, .one, _, _, n => series 1 n
  | _, .last d, x, dx, .one, _, _, n => Loops.sum (fun i => d.getD (x + dx * i) 0) n 0
  | _, .last d, x, dx, .last e, y, dy, n => dotA d x dx e y dy n
  | 0, s, x, dx, t, y, dy, n => slowly (fun i => s.at (x + dx * i) * t.at (y + dy * i)) n
  | fuel + 1, .step L o a s b, x, dx, t, y, dy, n =>
    let runs (_ : Unit) := cuts L dx (fun q r i m => o.at (a + q) * pair fuel s (b + r) dx t (y + dy * i) dy m) n x 0 n 0
    match t with
    | .step M p c u d => let P := (L / L.gcd dx).lcm (M / M.gcd dy); let k := n / P
        if 0 < L ∧ 0 < M ∧ (4 ≤ k ∧ P ≤ 2048 * min (n * dx / L) (n * dy / M) + 262144) ∧ dx * P % L = 0 ∧ dy * P % M = 0 then
          cuts L dx (fun q r i m => cuts M dy (fun q' r' i' m' => pair fuel s (b + r + dx * i') dx u (d + r') dy m' *
            pair fuel o (a + q) (dx * P / L) p (c + q') (dy * P / M) k) m (y + dy * i) 0 m 0) P x 0 P 0 + pair fuel (.step L o a s b) (x + dx * (P * k)) dx t (y + dy * (P * k)) dy (n % P)
        else if M * dx ≤ L * dy then runs () else pair fuel t y dy (.step L o a s b) x dx n
    | .one => if 4 * L ≤ n then pair fuel (.step L o a s b) x dx (.step 1 .one 0 .one 0) 0 0 n else runs ()
    | t => if L ≤ 32 * dx ∧ 8 * L ≤ n then pair fuel (.step L o a s b) x dx (.step 1 t 0 .one 0) y dy n else runs ()
  | fuel + 1, s, x, dx, t, y, dy, n => pair fuel t y dy s x dx n
@[specialize] def eqTens : Nat → List F → Tens F
  | fuel + 1, cs => if cs.length ≤ 10 then .last (eqTable cs) else let h := cs.length - 10; .step 1024 (eqTens fuel (cs.take h)) 0 (.last (eqTable (cs.drop h))) 0
  | 0, cs => .last (eqTable cs)

/-- A vector that isn't laid out. -/
structure Vec (F : Type) [Add F] [Mul F] [Zero F] [One F] where
  get : Nat → F
  dot : (x dx : Nat) → Array F → (z dz n : Nat) → F
  lay : (x dx n : Nat) → Array F → Array F
  dots : (x dx ex : Nat) → Array F → (z dz ez n u : Nat) → Array F → Array F
  dot_ok : ∀ x dx e z dz n, dot x dx e z dz n = sumFrom (fun i => get (x + dx * i) * e.getD (z + dz * i) 0) n 0 0
  lay_ok : ∀ x dx n acc, lay x dx n acc = pushAll (fun i => get (x + dx * i)) n 0 acc
  dots_ok : ∀ x dx ex e z dz ez n u acc, dots x dx ex e z dz ez n u acc = pushAll (fun j => sumFrom (fun i => get (x + dx * j + ex * i) * e.getD (z + dz * j + ez * i) 0) n 0 0) u 0 acc
@[inline] def Vec.of (f : Nat → F) : Vec F := ⟨f, fun x dx e z dz n => sumFrom (fun i => f (x + dx * i) * e.getD (z + dz * i) 0) n 0 0,
  fun x dx n acc => pushAll (fun i => f (x + dx * i)) n 0 acc, fun x dx ex e z dz ez n u acc => pushAll (fun j => sumFrom (fun i => f (x + dx * j + ex * i) * e.getD (z + dz * j + ez * i) 0) n 0 0) u 0 acc,
  fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
/-- A vector made in a task started when first read; readers wait on the task, not on the thunk. -/
def Vec.lazy (t : Thunk (Task (Vec F))) : Vec F := ⟨fun i => t.get.get.get i, fun x dx e z dz n => t.get.get.dot x dx e z dz n, fun x dx n acc => t.get.get.lay x dx n acc,
  fun x dx ex e z dz ez n u acc => t.get.get.dots x dx ex e z dz ez n u acc, fun _ _ _ _ _ _ => t.get.get.dot_ok .., fun _ _ _ _ => t.get.get.lay_ok .., fun _ _ _ _ _ _ _ _ _ _ => t.get.get.dots_ok ..⟩
/-- A matrix with fast products by a vector, on either side. -/
structure Mat (F : Type) [Add F] [Mul F] [Zero F] [One F] where
  f : Nat → Nat → F
  size : Bool → Nat
  times : Bool → Array F → Vec F
  ok : ∀ left w i, (times left w).get i = sumFrom (fun t => (if left then f t i else f i t) * w.getD t 0) (size left) 0 0
  bits : Bool := false
  bits_ok : bits → ∀ k j, f k j = 0 ∨ f k j = 1 := by simp
  /-- The product on the right with so many rows as one. -/
  tile : Nat := 1
  tiled : Array F → Vec F := fun w => .of fun i => sumFrom (fun s => f (tile * i + s / size false) (s % size false) * w.getD s 0) (tile * size false) 0 0
  tiled_ok : ∀ w i, (tiled w).get i = sumFrom (fun s => f (tile * i + s / size false) (s % size false) * w.getD s 0) (tile * size false) 0 0 := by exact fun _ _ => rfl
def Mat.tiles (M : Mat F) : Mat F := let f i s := M.f (M.tile * i + s / M.size false) (s % M.size false)
  { f, size left := if left then 0 else M.tile * M.size false, times left w := if left then .of fun _ => 0 else M.tiled w, ok left w i := by cases left; exact M.tiled_ok w i; rfl }

inductive Kind (F : Type) [Add F] [Mul F] [Zero F] [One F] [Loops F]
  | look (d : Array F) | fn (f : Nat → F) | bits (d : ByteArray) | bit (c : F) (b : Nat) | tie (b : Nat) | pick (places : Array Nat)
  | pow (base : Nat → F) | mat (M : Mat F) | byte (d : ByteArray) (t : Loops.Tab F) | vec (u : Vec F) | tens (t : Tens F) | via (d : Array F) (places : Array Nat) (w : Nat) | vecs (us : Array (Vec F))
@[inline] def viaAt (d : @& Array F) (places : @& Array Nat) (w x y : Nat) : F := d.getD (x + w * places.getD y 0) 0
@[inline] def bitAt (d : ByteArray) (x : Nat) : Bool := (d.get! (x / 8)).toNat.testBit (x % 8)
@[inline] def byteAt (d : ByteArray) (t : Array F) (x y : Nat) : F := t.getD (256 * y + (d.get! x).toNat) 0
@[noinline] def slowB (d : @& ByteArray) (t : @& Array F) (x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  slowly (fun i => byteAt d t (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0) n
@[specialize] def dotB (d : @& ByteArray) (t : @& Array F) (x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  dotWith (fun x y => rd t (256 * y + rdB d x) 0) (fun _ => slowB d t x dx y dy e z dz n) d.size x dx t.size y dy e z dz n
@[inline] def byteT (d : @& ByteArray) (t : @& Loops.Tab F) (x y : Nat) : F := Loops.get t (256 * y + (d.get! x).toNat).toUInt64
@[noinline] def slowS (d : @& ByteArray) (t : @& Loops.Tab F) (x dx y dy n : Nat) : F := slowly (fun i => byteT d t (x + dx * i) (y + dy * i)) n
@[noinline] def slowC (d : @& ByteArray) (t : @& Loops.Tab F) (x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F := slowly (fun i => byteT d t (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0) n
@[specialize] def dotC (d : @& ByteArray) (t : @& Loops.Tab F) (x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  dotWith (fun x y => Loops.get t (256 * y + rdB d x)) (fun _ => slowC d t x dx y dy e z dz n) d.size x dx 0 y dy e z dz n
@[specialize] def sumB (d : @& ByteArray) (t : @& Loops.Tab F) (x dx y dy n : Nat) : F :=
  if short d.size x dx && short 0 y dy && n < 134217728 then let x := x.toUInt64; let dx := dx.toUInt64; let y := y.toUInt64; let dy := dy.toUInt64
    Loops.look t (fun i => 256 * (y + dy * i) + rdB d (x + dx * i)) n.toUInt64
  else slowS d t x dx y dy n
@[noinline] def slowV (d : @& Array F) (p : @& Array Nat) (w x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F := slowly (fun i => viaAt d p w (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0) n
@[noinline] def farAt (d : @& Array F) (x w : UInt64) (i : @& Nat) : F := d.getD (x.toNat + w.toNat * i) 0
@[specialize] def dotV (d : @& Array F) (p : @& Array Nat) (w x dx y dy : Nat) (e : @& Array F) (z dz n : Nat) : F := let u := w.toUInt64
  dotWith (fun x y => let i := rd p y 0; if i < 1073741824 then rd d (x + u * i.toUInt64) 0 else farAt d x u i) (fun _ => slowV d p w x dx y dy e z dz n) (d.size + w) x dx p.size y dy e z dz n
@[noinline] def slowK (d : @& ByteArray) (x dx : Nat) (e : @& Array F) (z dz n : Nat) : F := Loops.some (fun i => bitAt d (x + dx * i)) (fun i => e.getD (z + dz * i) 0) n
@[specialize] def sumK (d : @& ByteArray) (x dx : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  if short d.size x dx && short e.size z dz && n < 134217728 then let x := x.toUInt64; let dx := dx.toUInt64; let z := z.toUInt64; let dz := dz.toUInt64
    Loops.sum64 (fun i => let b := x + dx * i; Loops.keep (rdB d (b >>> 3) >>> (b &&& 7) &&& 1 = 1) (rd e (z + dz * i) 0)) n.toUInt64
  else slowK d x dx e z dz n
@[specialize] def Kind.at : @& Kind F → Nat → Nat → F
  | .look d, x, _ => d.getD x 0
  | .fn f, x, _ => f x
  | .bits d, x, _ => if bitAt d x then 1 else 0
  | .bit c b, x, _ => if x >>> b % 2 = 1 then c else 1 - c
  | .tie b, x, y => if x >>> b = y >>> b then 1 else 0
  | .pick places, x, y => if y = places.getD x 0 then 1 else 0
  | .pow base, x, y => power (base y) x
  | .mat M, x, y => M.f x y
  | .byte d t, x, y => byteT d t x y
  | .vec u, x, _ => u.get x
  | .tens t, x, _ => t.at x
  | .via d p w, x, y => viaAt d p w x y
  | .vecs us, x, y => (us.getD y (.of fun _ => 0)).get x

/-- A factor inside a nest of loops: its two arguments so far, and their strides in the loops that are left. -/
structure Cur (F : Type) [Add F] [Mul F] [Zero F] [One F] [Loops F] where
  k : Kind F
  (x y : Nat)
  st : List (Nat × Nat)
@[inline] def Cur.dx (c : Cur F) : Nat := (c.st.headD (0, 0)).1
@[inline] def Cur.dy (c : Cur F) : Nat := (c.st.headD (0, 0)).2
@[inline] def Cur.get (c : Cur F) (i : Nat) : F := c.k.at (c.x + c.dx * i) (c.y + c.dy * i)
@[inline] def Cur.at (i : Nat) (c : Cur F) : Cur F := ⟨c.k, c.x + c.dx * i, c.y + c.dy * i, c.st.tail⟩
@[specialize] def prodAt : @& List (Cur F) → Nat → F
  | [], _ => 1
  | [c], i => c.get i
  | c :: cs, i => c.get i * prodAt cs i
@[inline] def Cur.move (i : Nat) (c : Cur F) : Cur F := ⟨c.k, c.x + c.dx * i, c.y + c.dy * i, c.st⟩
@[inline] def Cur.still (c : Cur F) : Bool := c.st.tail.all (· = (0, 0))
/-- How far the later loops move the arguments. -/
def reach : List (Nat × Nat) → List Nat → Nat × Nat
  | s :: st, n :: ns => let r := reach st ns; (s.1 * n + r.1, s.2 * n + r.2)
  | _, _ => (0, 0)
@[inline] def meet (lo hi y ry d : Nat) (w : Nat × Nat) : Nat × Nat := (max w.1 ((lo - (y + ry) + d - 1) / d), min w.2 ((hi - y + d - 1) / d))
/-- The turns of a loop outside which a tie or a one-hot is 0. -/
@[inline] def Cur.span (c : Cur F) (ns : List Nat) (w : Nat × Nat) : Nat × Nat := match c.k with
    | .tie b => let r := reach c.st.tail ns
        if c.dx = 0 ∧ 0 < c.dy then meet (c.x >>> b <<< b) (((c.x + r.1) >>> b + 1) <<< b) c.y r.2 c.dy w
        else if c.dy = 0 ∧ 0 < c.dx then meet (c.y >>> b <<< b) (((c.y + r.2) >>> b + 1) <<< b) c.x r.1 c.dx w else w
    | .pick places => let r := reach c.st.tail ns
        if c.dx = 0 ∧ r.1 = 0 ∧ 0 < c.dy then let p := places.getD c.x 0; meet p (p + 1) c.y r.2 c.dy w else w
    | _ => w
def span (ns : List Nat) : List (Cur F) → Nat × Nat → Nat × Nat
  | [], w => w
  | c :: cs, w => span ns cs (c.span ns w)
def dead : @& List (Cur F) → Nat → Bool
  | [], _ => false
  | c :: cs, i => (match c.k with
    | .tie b => (c.x + c.dx * i) >>> b != (c.y + c.dy * i) >>> b
    | .pick places => c.y + c.dy * i != places.getD (c.x + c.dx * i) 0
    | .bits d => !bitAt d (c.x + c.dx * i)
    | _ => false) || dead cs i
@[noinline] def slowT (d : @& Array F) (x dx : Nat) (t : @& Array F) (y dy : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  slowly (fun i => d.getD (x + dx * i) 0 * t.getD (y + dy * i) 0 * e.getD (z + dz * i) 0) n
@[specialize] def dotT (d : @& Array F) (x dx : Nat) (t : @& Array F) (y dy : Nat) (e : @& Array F) (z dz n : Nat) : F :=
  dotWith (fun x y => rd d x 0 * rd t y 0) (fun _ => slowT d x dx t y dy e z dz n) d.size x dx t.size y dy e z dz n
/-- The last loop, for common kinds. -/
@[specialize] def inner (n : Nat) : List (Cur F) → F
  | [] => series 1 n
  | [⟨.look d, x, _, (dx, _) :: _⟩] => Loops.sum (fun i => d.getD (x + dx * i) 0) n 0
  | [⟨.look d, x, _, (dx, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => dotA d x dx e z dz n
  | [⟨.look d, x, _, (dx, _) :: _⟩, ⟨.look t, y, _, (dy, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => dotT d x dx t y dy e z dz n
  | [⟨.byte d t, x, y, (dx, dy) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => dotC d t x dx y dy e z dz n
  | [⟨.byte d t, x, y, (dx, dy) :: _⟩] => sumB d t x dx y dy n
  | [⟨.vec u, x, _, (dx, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => u.dot x dx e z dz n
  | [⟨.pow base, x, y, (dx, 0) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => let b := base y; power b x * powers (power b dx) e z dz n
  | [⟨.pow base, x, y, (dx, 0) :: _⟩] => let b := base y; power b x * series (power b dx) n
  | [⟨.bits d, x, _, (dx, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => sumK d x dx e z dz n
  | [⟨.bits d, x, _, (dx, _) :: _⟩, ⟨.look t, y, _, (dy, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] =>
      Loops.dot (fun i => Loops.keep (bitAt d (x + dx * i)) (t.getD (y + dy * i) 0)) (fun i => e.getD (z + dz * i) 0) n
  | [⟨.via d p w, x, y, (dx, dy) :: _⟩] => Loops.sum (fun i => viaAt d p w (x + dx * i) (y + dy * i)) n 0
  | [⟨.via d p w, x, y, (dx, dy) :: _⟩, ⟨.look e, z, _, (dz, _) :: _⟩] => dotV d p w x dx y dy e z dz n
  | cs => Loops.some (!dead cs ·) (prodAt cs) n
@[inline] def Cur.every (L i : Nat) (c : Cur F) : Cur F := ⟨c.k, c.x + c.dx * i, c.y + c.dy * i, [(c.dx * L, c.dy * L)]⟩
/-- The last loop. Products over digits are taken run by run, or digit by digit if runs are short; vectors among several factors are laid in blocks. -/
@[specialize] def line : Nat → (todo done : List (Cur F)) → Nat → F
  | 0, todo, done, n => inner n (todo ++ done)
  | _, [], done, n => inner n done
  | fuel + 1, c :: todo, done, n => match c.k with
    | .tens t =>
      let runs (_ : Unit) := t.runs c.dx (fun t x j m => let done := done.map (Cur.move j)
        line fuel (todo.map (Cur.move j)) (match t with | .one => done | .last d => done ++ [⟨.look d, x, 0, c.st⟩] | t => ⟨.tens t, x, 0, c.st⟩ :: done) m) c.x 0 n
      match t with
      | .step L o a t b => if 0 < L ∧ L ≤ 48 * c.dx ∧ 8 * L ≤ n then Loops.dot (fun w => t.at (b + (c.x + c.dx * w) % L))
          (fun w => line fuel (⟨.tens o, a + (c.x + c.dx * w) / L, 0, c.st⟩ :: todo.map (Cur.every L w)) (done.map (Cur.every L w)) ((n - w + L - 1) / L)) L else runs ()
      | _ => runs ()
    | .look _ => line fuel todo (done ++ [c]) n
    | .vec u => if todo.length + done.length = 1 ∧ (todo ++ done).all (·.k matches .look _ | .tens _) then line fuel todo (c :: done) n else
        cuts 1024 1 (fun _ _ j m => line fuel (todo.map (Cur.move j)) (done.map (Cur.move j) ++ [⟨.look (u.lay (c.x + c.dx * j) c.dx m #[]), 0, 0, [(1, 0)]⟩]) m) n 0 0 n 0
    | .vecs us => if c.dy = 0 then line fuel (⟨.vec (us.getD c.y (.of fun _ => 0)), c.x, 0, c.st⟩ :: todo) done n else line fuel todo (c :: done) n
    | _ => line fuel todo (c :: done) n
@[specialize] def long (i n : Nat) : List (Cur F) → F
  | [⟨.tens t, z, _, (dz, _) :: _⟩] => t.pair 64 (z + dz * i) dz .one 0 0 n
  | [⟨.tens s, x, _, (dx, _) :: _⟩, ⟨.tens t, z, _, (dz, _) :: _⟩] => s.pair 64 (x + dx * i) dx t (z + dz * i) dz n
  | [⟨.tens s, x, _, (dx, _) :: _⟩, ⟨.look d, z, _, (dz, _) :: _⟩] => s.pair 64 (x + dx * i) dx (.last d) (z + dz * i) dz n
  | [⟨.pow base, x, y, (dx, 0) :: _⟩, ⟨.tens t, z, _, (1, _) :: _⟩] => let b := base y; power b (x + dx * i) * t.pows (power b dx) (z + i) n
  | cs => line 99 (if i = 0 then cs else cs.map (Cur.move i)) [] n
@[specialize] def last (n : Nat) (cs : List (Cur F)) : F := let w := span [] cs (0, n); let m := w.2 - w.1
  if m = 0 then 0 else if m = 1 then prodAt cs w.1 else let q := cs.partition fun c => c.dx = 0 ∧ c.dy = 0; prodAt q.1 0 * long w.1 m q.2
/-- Two loops tied by x + i = y + j, as one. -/
@[specialize] def zip (n m x y : Nat) (cs : List (Cur F)) : F := let i := y - x; let j := x - y
  last (min (n + 1 - i) (m + 1 - j)) (cs.map fun c => let c' := (c.at i).move j; ⟨c.k, c'.x, c'.y, [(c.dx + c'.dx, c.dy + c'.dy)]⟩)
@[specialize] def prodTwo : @& List (Cur F) → Nat → Nat → F
  | [], _, _ => 1
  | [c], i, j => (c.at i).get j
  | c :: cs, i, j => (c.at i).get j * prodTwo cs i j
/-- Tops, and strides of a place and of two tables. -/
abbrev Digits := List (Nat × Nat × Nat × Nat)
def digitsOf : List Nat → (s a b : List (Nat × Nat)) → Option (Digits × Nat)
  | [], _, _, _ => some ([], 0)
  | n :: ns, (0, w) :: s, a, b => (digitsOf ns s a.tail b.tail).bind fun q => if q.2 < w then some ((n, w, (a.headD (0, 0)).1, (b.headD (0, 0)).1) :: q.1, w * n + q.2) else none
  | _, _, _, _ => none
/-- f at the digits of r, if it has such. -/
@[specialize] def decode {α : Type} (f : Nat → Nat → α) (z : α) : @& Digits → (r a b : Nat) → α
  | [], r, a, b => if r = 0 then f a b else z
  | (n, w, da, db) :: l, r, a, b => let q := if w = 1 then r else r / w; if q ≤ n then decode f z l (r - w * q) (a + da * q) (b + db * q) else z
@[inline] def decodes {α : Type} (f : Nat → Nat → α) (z : α) (l : Digits) (p : Array Nat) (x dx y a b n : Nat) (acc : Array α) : Array α :=
  pushAll (fun i => let r := p.getD (x + dx * i) 0; if y ≤ r then decode f z l (r - y) a b else z) n 0 acc
def alike (c : @& Array Nat) (a : Nat) : (n j : Nat) → Nat
  | 0, j => j
  | n + 1, j => if c.getD j 0 / 16777216 = a then alike c a n (j + 1) else j
/-- A code has an entry of d and one of e. Neighbours with the same entry of d take it once. -/
@[specialize] def grouped (d e u : @& Array F) (c : @& Array Nat) (dx : Nat) : (fuel x j n : Nat) → F → F
  | 0, _, _, _, acc => acc
  | fuel + 1, x, j, n, acc => if n = 0 then acc else let a := c.getD j 0 / 16777216; let m := alike c a n j - j
    grouped d e u c dx fuel (x + dx * m) (j + m) (n - m) (acc + Loops.dot (fun _ => Loops.dot (fun i => u.getD (x + dx * i) 0) (fun i => e.getD (c.getD (j + i) 0 % 16777216) 0) m) (fun _ => d.getD a 0) 1)
@[specialize] def drawn (ns : List Nat) (n : Nat) : List (Cur F) → Option F
  | [⟨.pick p, x, y, (dx, 0) :: s⟩, ⟨.look d, a, _, (0, _) :: sa⟩, ⟨.look e, b, _, (0, _) :: sb⟩, ⟨k, z, _, (dz, _) :: sz⟩] =>
    (match k with | .tens t => some t | .look u => some (.last u) | _ => none : Option (Tens F)).bind fun t => (digitsOf ns s sa sb).bind fun q => if e.size < 16777216 ∧ sz.all (· = (0, 0)) then
      let c := decodes (fun a b => 16777216 * a + min b e.size) (16777216 * d.size) q.1 p x dx y a b n (.mkEmpty n)
      some (t.runs dz (fun t x j m => grouped d e (match t with | .last u => u | t => pushAll t.at (x + dz * m + 1) 0 #[]) c dz m x j m 0) z 0 n) else none
  | _ => none
@[specialize] def fast : List Nat → List (Cur F) → F
  | [], cs => prodAt cs 0
  | [n], cs => last (n + 1) cs
  | [n, m], ⟨.tie 0, x, y, [(1, 0), (0, 1)]⟩ :: cs => zip n m x y cs
  | [n, m], ⟨.tie 0, x, y, [(0, 1), (1, 0)]⟩ :: cs => zip n m y x cs
  | [n, m], ⟨.pick places, x, y, [(d, 0), (0, 1)]⟩ :: cs =>
      Loops.some (fun i => let p := places.getD (x + d * i) 0; y ≤ p ∧ p ≤ y + m) (fun i => prodTwo cs i (places.getD (x + d * i) 0 - y)) (n + 1)
  | n :: m :: ns, cs => match drawn (m :: ns) (n + 1) cs with
    | some a => a
    | none => let w := span (m :: ns) cs (0, n + 1); let q := cs.partition Cur.still
      Loops.sum (fun i => if dead q.1 i then 0 else prodAt q.1 i * fast (m :: ns) (q.2.map (Cur.at i))) (w.2 - w.1) w.1
/-- The products along one loop, with what doesn't move taken once. -/
@[specialize] def row (n : Nat) (cs : List (Cur F)) (acc : Array F) : Array F := let q := cs.partition fun c => c.dx = 0 ∧ c.dy = 0
  if q.1.isEmpty ∧ cs.all (!·.k matches .pow _) then pushAll (prodAt cs) n 0 acc else let w := prodAt q.1 0; match q.2 with
  | [⟨.pow base, x, y, (dx, 0) :: _⟩] => let b := base y; geo (power b dx) n (w * power b x) acc
  | [⟨.look d, x, _, (dx, _) :: _⟩] => pushAll (fun i => w * d.getD (x + dx * i) 0) n 0 acc
  | [⟨.look d, x, _, (dx, _) :: _⟩, ⟨.look e, y, _, (dy, _) :: _⟩] => pushAll (fun i => w * (d.getD (x + dx * i) 0 * e.getD (y + dy * i) 0)) n 0 acc
  | ms => pushAll (w * prodAt ms ·) n 0 acc
@[specialize] def atPlaces (ns : List Nat) (n : Nat) (acc : Array F) : List (Cur F) → Option (Array F)
  | [⟨.pick p, x, y, (dx, 0) :: s⟩, ⟨.look d, a, _, (0, _) :: sa⟩] => (digitsOf ns s sa []).map fun q => decodes (fun a _ => d.getD a 0) 0 q.1 p x dx y a 0 n acc
  | [⟨.pick p, x, y, (dx, 0) :: s⟩, ⟨.look d, a, _, (0, _) :: sa⟩, ⟨.look e, b, _, (0, _) :: sb⟩] => (digitsOf ns s sa sb).map fun q => decodes (fun a b => d.getD a 0 * e.getD b 0) 0 q.1 p x dx y a b n acc
  | _ => none
/-- The sums of the entries, which are multiplied by the steps again and again. -/
@[specialize] def growing (step : @& Array F) (n : Nat) : Nat → Array F → Array F → Array F
  | 0, _, acc => acc
  | u + 1, now, acc => growing step n u (pushAll (fun j => now.getD j 0 * step.getD j 0) n 0 (.mkEmpty n)) (acc.push (Loops.sum (now.getD · 0) n 0))
/-- The table, over the first loops, of the sums over the second. Short sums of common kinds run in one loop with the last of the first. -/
@[specialize] def fill : (ns us : List Nat) → List (Cur F) → Array F → Array F
  | ns, [], cs, acc => acc.push (fast ns cs)
  | [], [u], [⟨.look d, x, _, (dx, _) :: _⟩, ⟨.look e, y, _, (dy, _) :: _⟩], acc => pushAll (fun i => d.getD (x + dx * i) 0 * e.getD (y + dy * i) 0) (u + 1) 0 acc
  | [], [u], [⟨.vec w, x, _, (dx, _) :: _⟩], acc => w.lay x dx (u + 1) acc
  | [], [u], cs, acc => row (u + 1) cs acc
  | [n], [u], [⟨.look d, x, _, (dx, _) :: (ex, _) :: _⟩, ⟨.look e, y, _, (dy, _) :: (ey, _) :: _⟩], acc =>
      pushAll (fun i => dotA d (x + dx * i) ex e (y + dy * i) ey (n + 1)) (u + 1) 0 acc
  | [n], [u], [⟨.vec w, x, _, (dx, _) :: (ex, _) :: _⟩, ⟨.look e, y, _, (dy, _) :: (ey, _) :: _⟩], acc => w.dots x dx ex e y dy ey (n + 1) (u + 1) acc
  | [n], [u], [⟨.byte d t, x, y, (dx, dy) :: (ex, ey) :: _⟩], acc => pushAll (fun i => sumB d t (x + dx * i) ex (y + dy * i) ey (n + 1)) (u + 1) 0 acc
  | [n], [u], [⟨.via d p w, x, y, (dx, dy) :: (ex, ey) :: _⟩], acc => pushAll (fun i => let x := x + dx * i; let y := y + dy * i; Loops.sum (fun j => viaAt d p w (x + ex * j) (y + ey * j)) (n + 1) 0) (u + 1) 0 acc
  | [n], [u], [⟨.via d p w, x, y, (dx, dy) :: (ex, ey) :: _⟩, ⟨.look e, z, _, (dz, _) :: (ez, _) :: _⟩], acc => pushAll (fun i => dotV d p w (x + dx * i) ex (y + dy * i) ey e (z + dz * i) ez (n + 1)) (u + 1) 0 acc
  | [n], [u], [⟨.byte d t, x, y, (dx, dy) :: (ex, ey) :: _⟩, ⟨.look e, z, _, (dz, _) :: (ez, _) :: _⟩], acc => pushAll (fun i => dotC d t (x + dx * i) ex (y + dy * i) ey e (z + dz * i) ez (n + 1)) (u + 1) 0 acc
  | [n], [u], [⟨.pow base, x, y, (dx, 0) :: (0, ey) :: _⟩, ⟨.look e, z, _, (0, _) :: (ez, _) :: _⟩], acc =>
      growing (pushAll (fun j => power (base (y + ey * j)) dx) (n + 1) 0 #[]) (n + 1) (u + 1) (pushAll (fun j => power (base (y + ey * j)) x * e.getD (z + ez * j) 0) (n + 1) 0 #[]) acc
  | [n], [u], [⟨.bits d, x, _, (dx, _) :: (ex, _) :: _⟩, ⟨.look e, z, _, (dz, _) :: (ez, _) :: _⟩], acc => pushAll (fun i => sumK d (x + dx * i) ex e (z + dz * i) ez (n + 1)) (u + 1) 0 acc
  | ns, u :: us, cs, acc => match if us.isEmpty then atPlaces ns (u + 1) #[] cs else none with
    | some a => acc ++ a
    | none => Nat.fold (u + 1) (fun i _ acc => fill ns us (cs.map (Cur.at i)) acc) acc
/-- f on the pieces (start, top) of a loop, a task each. -/
@[inline] def pieces {α : Type} (n : Nat) (f : Nat → Nat → α) : List (Task α) := let m := n / 48 + 1
  (List.range (n / m + 1)).map fun j => Task.spawn (prio := .max) fun _ => f (j * m) (min (m - 1) (n - j * m))
@[specialize] def team : (ns us : List Nat) → List (Cur F) → Array F → Array F
  | [], [], cs, acc => fill [] [] cs acc
  | n :: ns, [], cs, acc => acc.push ((pieces n fun lo top => fast (top :: ns) (cs.map (Cur.move lo))).foldl (· + ·.get) 0)
  | ns, u :: us, cs, acc => (pieces u fun lo top => fill ns (top :: us) (cs.map (Cur.move lo)) #[]).foldl (· ++ ·.get) acc
@[specialize] def turns {α : Type} (f : Nat → α → α) : (n i : Nat) → α → α
  | 0, _, acc => acc
  | n + 1, i, acc => turns f n (i + 1) (f i acc)
/-- Adds w times the product to the entry o, which moves by the strides os. -/
@[specialize] def strew : (ns os : List Nat) → List (Cur F) → Nat → F → Array F → Array F
  | [], _, cs, o, w, acc => acc.modify o (· + w * prodAt cs 0)
  | n :: ns, os, cs, o, w, acc => if os.all (· = 0) then acc.modify o (· + w * fast (n :: ns) cs) else
      let s := span ns cs (0, n + 1); let q := cs.partition Cur.still; let d := os.headD 0
      if ns.isEmpty then turns (fun i acc => acc.modify (o + d * i) (· + w * prodAt cs i)) (s.2 - s.1) s.1 acc
      else turns (fun i acc => if dead q.1 i then acc else strew ns os.tail (q.2.map (Cur.at i)) (o + d * i) (w * prodAt q.1 i) acc) (s.2 - s.1) s.1 acc
end KL.Run
