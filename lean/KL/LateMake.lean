-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LateMake.lean: residues compiled to routines, by the products of KL/Tape*. -/
import KL.TapeGridOk
import KL.LateRun
import KL.ExactUnder
set_option linter.unusedSectionVars false
namespace KL.Fuse
open KL.Tape KL.Word KL.Run HashCore.F128 Routine
open KL.Late (intOf intOf_eq)

section
variable (S : Seats)
def lit (n : ℕ) : Ex := S.seat (.add (.const (ofNat n)) (.const 0) (mix 7 n.toUInt64 1) (mix 8 n.toUInt64 2))
def minus (x y : Ex) : Ex := S.seat (.add x (.mul (.const (0 - 1)) y 0 0) (mix 9 x.h y.k) (mix 10 x.k y.h))
def large (n : ℕ) : Ex := if n < 2 ^ 62 then lit S n else let hi := times S (lit S (2 ^ 60)) (large (n / 2 ^ 60)); if n % 2 ^ 60 = 0 then hi else plus S hi (lit S (n % 2 ^ 60))
decreasing_by omega
def signed (n : ℤ) : Ex := if 0 ≤ n then large S n.natAbs else minus S (lit S 0) (large S n.natAbs)
def whole (n : ℤ) : Ex := if n.natAbs < 2 ^ 126 then .const n else signed S n
def laid : Ex → Ex | .const a => signed S (intOf a) | x => x
def by' (a : W) (x : Ex) : Ex := if a = 0 then .const 0 else if a = 1 then x else if a = 0 - 1 then minus S (lit S 0) x else times S (signed S (intOf a)) x
/-- Constants are integers. -/
def ops : Ops where
  input := S.input
  int := whole S
  prod | .const a, .const b => whole S (intOf a * intOf b) | .const a, x | x, .const a => by' S a x | x, y => times S x y
  sum | .const a, .const b => whole S (intOf a + intOf b) | x, y => if x.nil then y else if y.nil then x else plus S (laid S x) (laid S y)
  less | .const a, .const b => whole S (intOf a - intOf b) | x, y => if y.nil then x else minus S (laid S x) (laid S y)
  same := S.same
  thrift := 0
def alg : Alg := .of fun _ => ops S
end
/-- Node i, whose cell is c, computes the expression. -/
def fits (a : @& ByteArray) (i c : ℕ) : @& Ex → Bool
  | .mul (.cell x ..) (.cell y ..) .. => kind a i = 0 ∧ left a i = x ∧ right a i = y ∧ x < c ∧ y < c
  | .add (.cell x ..) (.cell y ..) .. => kind a i = 1 ∧ left a i = x ∧ right a i = y ∧ x < c ∧ y < c
  | .add (.cell x ..) (.mul (.const m) (.cell y ..) ..) .. => kind a i = 2 ∧ left a i = x ∧ right a i = y ∧ x < c ∧ y < c ∧ m = 0 - 1
  | .add (.const w) (.const z) .. => kind a i = 3 ∧ (intOf w : ℤ) = (4294967296 * left a i + right a i : ℕ) ∧ z = 0
  | _ => false
/-- Nodes that no output needs follow in idle. -/
def seats (R : Routine) (idle : ByteArray) (first : ℕ) (hint : Ex → ℕ) : Seats := ⟨id, fun e => let i := hint e
  if if i < R.nodes then fits R.code i (first + i) e else i - R.nodes < idle.size ∧ fits idle (i - R.nodes) (first + i) e then .cell (first + i) e.h e.k else e, Ex.like 12, 0⟩
/-- A residue: its leaf, parameters and terms. -/
abbrev Line := ℕ × List Var × List Term
def places : List (ℕ × List ℕ) → ℕ → Std.HashMap ℕ (ℕ × List ℕ) | [], _ => {} | q :: l, o => (places l (o + volume q.2)).insert q.1 (o, q.2)
variable (S : Alg) (data : ℕ → Option (Rep W)) (at' : Std.HashMap ℕ (ℕ × List ℕ))
/-- Two, a half, an input, or public numbers. -/
def given (i : ℕ) : Option Leaf := match at'[i]? with
  | some q => some (q.2, .table fun l => S.input (q.1 + flat q.2 l))
  | none => if 2 ^ 50 ≤ i then none else if i % 8 = 5 then some (none, .table fun _ => S.int 2) else if i % 8 = 6 then some (none, .table fun _ => S.input 0) else (data (i / 8)).bind fun r => if i % 8 = 0 then some (match r with | .picks [a, b] places => ([a, b], .picks places) | r => (none, .table fun l => S.int (intOf (r.val l))))
      else if i % 8 = 2 then some (none, .table fun l => (S.int (∑ j ∈ .range (l.dropLast.getLastD 0), intOf (r.val (l.dropLast.dropLast ++ [j])) * 2 ^ (64 * j))).prod S (raised S (S.input 0) (l.getLastD 0))) else none
def define (m : @& Std.HashMap ℕ Leaf) (ps : List Var) (ts : List Term) : Option (List Mono) :=
  if ¬∀ i ∈ ids ts, i < 2 ^ 50 then none else Scene.define S (find S) ⟨fun i => m[i]?.or (given S data at' i), fun k => at'[k.2]?.bind fun | (o, [n]) => if k.2 < 2 ^ 50 then some (o, n + 1) else none | _ => none, high, fun _ => none, fun _ => none⟩ ps (briefs (data · |>.isSome) ts)
def defines : List Line → Std.HashMap ℕ Leaf → Std.HashMap ℕ Leaf
  | [], m => m
  | d :: ds, m => match define S data at' m d.2.1 d.2.2 with | some x => if 8 * d.1 < 2 ^ 50 then defines ds (m.insert (8 * d.1) (tops d.2.1, .sum x)) else m | none => dbgTrace s!"no value for {d.1}" fun _ => m
def entriesOf (shape : List ℕ) (ps : List Mono) : Option (List Ex) := ((flatten S (place shape 0) ps).1.mapM fun p : Mono => if p.win = .nil then p.head S 0 else none).bind fun l =>
  let b := bins (fun x => flat shape ((List.range shape.length).map (x.get · |>.toNat))) (volume shape) l.flatten
  (box shape).mapM fun l => let es := b.getD (flat shape l) []; let x := place l 0; if es.all (·.1 = x) then some (total S 8 (es.map (·.2))) else none
def values (ins : List (ℕ × List ℕ)) (ds : List Line) (ps : List Var) (ts : List Term) : Option (List Ex) × Std.HashMap ℕ Leaf := let at' := places ins 1; let m := defines S data at' ds {}
  ((define S data at' m ps ts).bind (entriesOf S (tops ps)), m)

/-! ## The writer, untrusted -/
structure Pad where
  code : ByteArray := .empty
  seen : Std.HashMap (UInt64 × UInt64) ℕ := {}
  last : ℕ := 0
deriving Inhabited
def put (a : ByteArray) (n : ℕ) : ByteArray := let v := n.toUInt32; (((a.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8
partial def Pad.take (first : ℕ) (g : Pad) (e : @& Ex) : Pad := match e, g.seen[(e.h, e.k)]? with
  | .cell a .., _ => { g with last := a }
  | _, some i => { g with last := first + i }
  | e, none => let push (g : Pad) (x y : ℕ) : Pad := let ⟨code, seen, _⟩ := g; let i := seen.size; ⟨put (put code x) y, seen.insert (e.h, e.k) i, first + i⟩
    let two (k : ℕ) (x y : Ex) := let g := g.take first x; let a := g.last; let g := g.take first y; let b := g.last; push g (k * 1073741824 + a) b
    match e with
    | .add (.const w) .. => push g (3221225472 + w.val / 4294967296) (w.val % 4294967296)
    | .add x (.mul (.const _) y ..) .. => two 2 x y | .add x y .. => two 1 x y | .mul x y .. => two 0 x y | _ => g
def loose : Seats := ⟨id, id, fun | .const a, .const b => a = b | x, y => x.h = y.h ∧ x.k = y.k, 0⟩
def isCell (c : ℕ) : Ex → Bool | .cell a .. => a = c | _ => false
def checked (R : Routine) (idle : ByteArray) (hint : Ex → ℕ) (ds : List Line) (ps : List Var) (ts : List Term) : Bool := let first := 1 + (R.ins.map (volume ·.2)).sum; let S := seats R idle first hint
  ps.Nodup ∧ R.shape = tops ps ∧ (values (alg S) data R.ins ds ps ts).1.any (·.zipIdx.all fun x => R.out x.2 < first + R.nodes ∧ isCell (R.out x.2) (laid S x.1))
/-- **A routine for the residue with these parameters and terms.** It is written in a first run and checked in a second. -/
def compile (q : ℕ) (ins : List (ℕ × List ℕ)) (ds : List Line) (ps : List Var) (ts : List Term) : Option Routine := let first := 1 + (ins.map (volume ·.2)).sum
  let (es, m) := values (alg loose) data ins ds ps ts; es.bind fun es =>
    let (g, outs) := es.foldl (fun (s : Pad × ByteArray) e => let g := s.1.take first (laid loose e); let i := g.last; (g, put s.2 i)) ({}, .empty)
    let R : Routine := ⟨q, ins, g.seen.size, tops ps, g.code ++ outs⟩
    let g := m.fold (init := { g with code := .empty }) fun g _ l => match l.2 with
      | .sum x => x.foldl (init := g) fun g p => p.fs.foldl (fun g f => match f.body with | .list es => es.foldl (·.take first ·.2) g | _ => g) ((g.take first p.scale).take first p.extra)
      | _ => g
    if checked data R g.code (fun e => g.seen.getD (e.h, e.k) 0) ds ps ts then some R else dbgTrace "second run fails" fun _ => none

/-! ## Proofs -/
section
variable {Z : Type} [CommRing Z] {w : ℕ → Z} [Big p128]
def worthOf (w : ℕ → Z) : Ex → Z | .const a => (intOf a : ℤ) | .cell a .. => w a | .mul x y .. => worthOf w x * worthOf w y | .add x y .. => worthOf w x + worthOf w y
theorem int_cast {n : ℤ} (h : n.natAbs < 2 ^ 126) : (intOf (n : W) : ℤ) = n := by rw [intOf_eq, Int.cast_id]; erw [toZ_int]; exact RulesKit.least_cast (by omega) (by omega)
theorem int_less : (intOf (0 - 1) : ℤ) = -1 := by decide +kernel
theorem alg_ok {S : Seats} (seat : ∀ e, worthOf w (S.seat e) = worthOf w e) (same : ∀ x y, S.same x y → worthOf w x = worthOf w y) : Hom (alg S) (worthOf w) ∧ ∀ x, worthOf w (laid S x) = worthOf w x := by
  have z : (intOf 0 : ℤ) = 0 := rfl
  have o : (intOf 1 : ℤ) = 1 := rfl
  have times x y : worthOf w (times S x y) = worthOf w x * worthOf w y := by rw [Tape.times, seat]; split <;> simp [worthOf, mul_comm]
  have plus x y : worthOf w (plus S x y) = worthOf w x + worthOf w y := by rw [Tape.plus, seat]; split <;> simp [worthOf, add_comm]
  have minus x y : worthOf w (minus S x y) = worthOf w x - worthOf w y := by simp only [Fuse.minus, seat, worthOf, int_less]; push_cast; ring
  have lit n (h : n < 2 ^ 62) : worthOf w (lit S n) = n := by rw [Fuse.lit, seat, worthOf, worthOf, worthOf, z, show ofNat n = ((n : ℤ) : W) from W.ext (by erw [val_ofNat, val_ofNat]; omega), int_cast (by omega)]; simp
  have large n : worthOf w (large S n) = n := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    rw [Fuse.large]; split; · exact lit _ ‹_›
    conv_rhs => rw [← Nat.div_add_mod n (2 ^ 60)]
    dsimp only; split <;> simp only [*, ih (n / 2 ^ 60) (by omega), lit (2 ^ 60) (by omega), lit (n % 2 ^ 60) (by omega), Nat.cast_add, Nat.cast_mul, add_zero]
  have signed n : worthOf w (signed S n) = n := by
    unfold Fuse.signed; split <;> simp only [minus, large, lit 0 (by omega), ← Int.cast_natCast (R := Z), ← Int.cast_sub] <;> congr <;> omega
  have whole n : worthOf w (whole S n) = n := by unfold Fuse.whole; split; exacts [congrArg _ (int_cast ‹_›), signed n]
  have laid x : worthOf w (laid S x) = worthOf w x := by cases x <;> first | rfl | exact signed _
  have by' a x : worthOf w (by' S a x) = (intOf a : ℤ) * worthOf w x := by unfold Fuse.by'; split_ifs <;> simp only [*, worthOf, int_less, lit 0 (by omega)] <;> simp
  have nil {x : Ex} (h : x.nil) : worthOf w x = 0 := by cases x <;> simp_all [Ex.nil, worthOf]
  refine ⟨⟨Int.cast_zero, Int.cast_one, whole, fun x y => ?_, fun x y => ?_, fun x y => ?_, same⟩, laid⟩ <;> simp only [Ex.prod, Ex.sum, Ex.less, alg, Alg.of, ops] <;> (repeat' split) <;>
    first | simp only [*, worthOf, Int.cast_mul, Int.cast_add, Int.cast_sub, mul_comm]; done | simp only [nil ‹_›, zero_add, add_zero, sub_zero]
theorem like_ok {n x y} (h : Ex.like n x y) : worthOf w x = worthOf w y := by fun_induction Ex.like n x y <;> simp_all [worthOf]
variable {τ : Leaves Z}
theorem fits_ok {a n i e} {c : Array Z} (lt : i < n) (fit : fits a i (c.size + i) e) (old : ∀ j < c.size + n, w j = (Routine.run Nat.cast a n 0 c).getD j 0) : w (c.size + i) = worthOf w e := by
  have := run_node Nat.cast a _ 0 c _ lt
  rw [old _ (by omega)]
  unfold fits at fit; split at fit <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at fit <;> simp only [zero_add, node, fit, worthOf, int_less] at this ⊢ <;> rw [this (by simp)] <;>
    simp (disch := omega) [sub_eq_add_neg, show (intOf 0 : ℤ) = 0 from rfl, old]
theorem seats_ok {R : Routine} (idle hint) : let first := 1 + (R.ins.map (volume ·.2)).sum
    ∃ w, (∀ j < first + R.nodes, w j = R.cells τ j) ∧ ∀ e, worthOf w ((seats R idle first hint).seat e) = worthOf w e := by
  have size : (start τ R.ins).toArray.size = 1 + (R.ins.map (volume ·.2)).sum := by simp [start, List.length_flatMap, box_length, add_comm]
  have old j (h : j < _) := run_old Nat.cast idle idle.size 0 _ j (h.trans_eq (run_size Nat.cast R.code R.nodes 0 (start τ R.ins).toArray).symm)
  refine ⟨_, size ▸ old, fun e => ?_⟩
  simp only [seats, ← size]; generalize hint e = i; split_ifs with a b b <;> try rfl
  · exact fits_ok a b old
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [decide_eq_true_eq, Nat.add_sub_cancel_left, ← add_assoc, ← run_size Nat.cast R.code _ 0] at b
    rw [← add_assoc, ← run_size Nat.cast R.code _ 0]; exact fits_ok b.1 b.2 fun _ _ => rfl
theorem places_ok : ∀ (ins : List (ℕ × List ℕ)) (c : List Z) i, ∀ q ∈ (places ins c.length)[i]?, ∀ l, In l q.2 → (c ++ ins.flatMap fun q => (box q.2).map (τ q.1))[q.1 + flat q.2 l]? = some (τ i l)
  | [], _ => by simp [places]
  | q :: ins, c => inserted (by simpa [box_length] using places_ok ins (c ++ (box q.2).map (τ q.1))) fun l h => by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.flatMap_cons, List.getElem?_append_left (by simpa [box_length] using flat_lt h), List.getElem?_map, box_flat h]; rfl
variable {S data at'} {φ : Ex → Z} (h : Hom S φ)
include h
theorem entriesOf_ok {shape ps es l} (e : entriesOf S shape ps = some es) (hl : In l shape) : ∃ y ∈ es[flat shape l]?, φ y = worth φ (spot l) ps := by
  obtain ⟨es, c, d⟩ := Option.bind_eq_some_iff.1 e
  have lt := flat_lt hl
  replace d := mapM_forall₂ d
  have d := (List.forall₂_iff_get.1 d).2 _ (by simpa [box_length] using lt) (by rw [← d.length_eq, box_length]; exact lt)
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.1 (box_flat hl)).2, Option.ite_none_right_eq_some, Option.some.injEq, List.all_eq_true, decide_eq_true_eq] at d
  refine ⟨_, List.getElem?_eq_some_iff.2 ⟨_, d.2.symm⟩, ?_⟩
  rw [h.total, ← (flatten S (place shape 0) ps).2 φ h _ fun x => by
    rw [place_get, shifted_zero]; refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
    clear * - hl; induction hl generalizing x <;> cases x <;> simp_all]
  have : worth φ (spot l) (flatten S (place shape 0) ps).1 = weigh φ es.flatten (inside .nil <| -spot l + ·) := by
    replace c := mapM_forall₂ c
    generalize Subtype.val _ = qs at c; clear * - c h
    induction c with
    | nil => rfl
    | @cons p _ _ _ u _ ih =>
      obtain ⟨w, u⟩ := Option.ite_none_right_eq_some.1 u
      have := gather_ok (l := spot l) h (k := 0) (ps := [p]) (by simp [gather, u]; rfl)
      rw [Mono.val, Mono.den_times h, Mono.times_win, Body.all, weigh_collect h, w] at this
      rw [List.flatten_cons, weigh_append, ← ih]
      exact congrArg (· + _) (((add_zero _).symm.trans this.symm).trans (weigh_congr fun x _ => (unit_den h ..).trans (congrArg _ (zero_add _))))
  refine .trans ?_ (((weigh_bin (key := fun x => flat shape ((List.range shape.length).map (x.get · |>.toNat))) _ lt).trans (weigh_filter _ fun x _ u => ?_)).trans this.symm)
  · rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun x m => by simp [d.1 x m, place_get, shifted_zero, inside_nil])
  · rw [inside_nil, if_neg fun y => u (decide_eq_true (congrArg _ ?_)), mul_zero]
    rw [← neg_add_eq_zero.1 y, ← hl.length_eq]; exact List.ext_getElem (by simp) fun i a b => by simp [spot, b]
variable {σ : Leaves (ZMod p128)} {half : Z} (one : φ (S.input 0) = half) (inp : ∀ i, ∀ q ∈ at'[i]?, ∀ l, In l q.2 → φ (S.input (q.1 + flat q.2 l)) = reads (ints σ half) i l)
  (hd : ∀ i, ∀ r ∈ data i, σ i = fun l => toZ (Rep.val r l))
include one inp hd
theorem define_ok {m : Std.HashMap ℕ Leaf} (g : ∀ i, ∀ q ∈ m[i]?, Leaf.Is φ (reads (ints σ half)) i q) {ps ts x e} (c : define S data at' m ps ts = some x) (he : Ok e) :
    worth φ (spot (ps.map e)) x = sumT (ints σ half) e ts (coinsAt (ints σ half)) := by
  obtain ⟨low, c⟩ := Option.ite_none_left_eq_some.1 c
  refine (Scene.define_ok h ⟨fun i q v l hl => ?_, fun k q v j lt => ?_, by simp, by simp⟩ he c).trans (briefs_ok (of_not_not low))
  · obtain v | ⟨-, v⟩ := Option.or_eq_some_iff.1 v; · exact g i q v l hl
    unfold given at v; split at v; · cases v; exact inp _ _ ‹_› l (hl _ rfl)
    obtain ⟨lt, v⟩ := Option.ite_none_left_eq_some.1 v
    rw [reads, if_pos (by omega)]; (repeat' split at v) <;> try cases v
    · simp [Held.val, ints, h.int, *]
    · simp [Held.val, ints, *]
    all_goals
      obtain ⟨r, a, v⟩ := Option.bind_eq_some_iff.1 v
      (repeat' split at v) <;> cases v <;> simp only [Held.val, ints, h.int, h.prod, h.raised, hd _ _ a, limbed, intOf_eq, Int.cast_id, *]
    obtain ⟨x, -, y, -, rfl⟩ := In.two (hl _ rfl)
    classical
    rw [← intOf_eq, Rep.val, if_pos (inB_iff.2 (hl _ rfl)), apply_ite intOf]
    exact if_congr (by simp [flat, volume]) Int.cast_one.symm Int.cast_zero.symm
  · obtain ⟨⟨o, s⟩, a, v⟩ := Option.bind_eq_some_iff.1 v
    (repeat' split at v) <;> cases v
    cases ‹(_, _) = _›
    simpa [flat, volume, coinsAt] using (inp _ _ a [j] (.cons (Nat.le_of_lt_succ lt) .nil)).trans (if_pos ‹_›)
theorem defines_ok : ∀ (ds : List Line) (m : Std.HashMap ℕ Leaf), (∀ d ∈ ds, Defines (ints σ half) (coinsAt (ints σ half)) (8 * d.1) d.2.1 d.2.2) → (∀ i, ∀ q ∈ m[i]?, Leaf.Is φ (reads (ints σ half)) i q) →
    ∀ i, ∀ q ∈ (defines S data at' ds m)[i]?, Leaf.Is φ (reads (ints σ half)) i q
  | [], _, _, g => g
  | d :: ds, m, k, g => by
    unfold defines; (repeat' split) <;> try exact g
    refine defines_ok ds _ (fun d m => k d (.tail _ m)) (inserted g fun l u => ?_)
    obtain ⟨e, he, rfl, -⟩ := (u _ rfl).exists_env (k d (.head _)).1 ok_zero
    exact (define_ok h one inp hd g ‹_› he).trans (((k d (.head _)).2 e he).symm.trans (if_pos ‹_›).symm)
omit h one inp in
theorem compile_ok {q ins ds ps ts R} (e : compile data q ins ds ps ts = some R) (k : ∀ d ∈ ds, d.2.1.Nodup ∧ (∀ t ∈ d.2.2, t.free ⊆ d.2.1) ∧ σ d.1 = (Ghost.residue q d.2.1 d.2.2).val σ) : R.val σ = (Ghost.residue q ps ts).val σ := by
  obtain ⟨rfl, idle, hint, e⟩ : R.q = q ∧ ∃ idle hint, checked data R idle hint ds ps ts := by
    simp only [compile, dbgTrace, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨_, -, c, rfl⟩ := e; exact ⟨rfl, _, _, c⟩
  simp only [checked, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true] at e
  obtain ⟨apart, s, es, e, all⟩ := e
  let τ := reads (residues σ (oddPart (σ R.q [0])))
  obtain ⟨w, old, seat⟩ := seats_ok (τ := τ) (R := R) idle hint
  obtain ⟨h, laid⟩ := alg_ok seat fun _ _ => like_ok
  have cell {j x} (a : (start τ R.ins)[j]? = some x) : w j = x := have lt := (List.getElem?_eq_some_iff.1 a).1
    (old j (by simp [start, List.length_flatMap, box_length] at lt; omega)).trans ((run_old _ _ _ _ _ _ lt).trans (by rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]; exact congrArg (·.getD 0) a))
  obtain ⟨x, c, e⟩ := Option.bind_eq_some_iff.1 e
  rw [Routine.val, s]
  refine clip_congr fun l hl => congrArg (fun b : ZMod _ => (b.val : ZMod p128)) ?_
  obtain ⟨y, a, b⟩ := entriesOf_ok h e hl
  obtain ⟨k1, -, k3⟩ := envAt_ok apart hl
  have inp i q (m : q ∈ (places R.ins 1)[i]?) l u := cell (places_ok R.ins [τ 6 []] i q m l u)
  have := define_ok h (cell rfl) inp hd (defines_ok h (cell rfl) inp hd ds {} (fun d m => ⟨(k d m).1, fun e he => residue_back ?_⟩) (by simp)) c k1
  · rw [bodyVal, clip, if_pos hl, cube_nil]
    rw [k3] at this; refine .trans ?_ (b.trans this)
    obtain ⟨lt, this⟩ := all (y, _) (List.mem_zipIdx_iff_getElem?.2 a)
    rw [← laid y, ← old _ lt]; unfold isCell at this; split at this; swap; · cases this
    simp_all [worthOf, τ]
  · rw [(k d m).2.2, Ghost.val, Ghost.shape, RulesKit.clip_inside (In.env he _), bodyVal_env (k d m).2.1 he]; rfl
end
end KL.Fuse
