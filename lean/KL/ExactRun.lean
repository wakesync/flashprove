-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactRun.lean: the leaves of residues and of digits, from leaves that are held in words. -/
import KL.BinRun
import KL.MontMat
set_option linter.unusedSectionVars false
namespace KL.Late
open HashCore Function Run Word F128

def oddW (a : W) : ℕ := 2 * (a.val % 2 ^ 126 / 2) + 1
section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [IntCast F] [DecidableEq F] [Loops F]
@[inline] def intOf (a : W) : F := IntCast.intCast (if a.hi < 0x4000000000000000 then a.val else (toZ a).valMinAbs)
@[specialize] def limbs (f : ℕ → F) (b : F) : ℕ → F → F | 0, x => x | n + 1, x => limbs f b n (x * b + f n)
@[specialize] def intRep (cast : W → F) (own : Rep W → Option (Rep F)) (half : F) (r : Rep W) : ℕ → Rep F
  | 1 => .fn fun l => IntCast.intCast (oddW (r.val l))
  | 2 => let b : F := IntCast.intCast (2 ^ 64); .fn fun l => let x := l.dropLast.dropLast; limbs (fun j => cast (r.val (x ++ [j]))) b (l.dropLast.getLastD 0) 0 * power half (l.getLastD 0)
  | 5 => .fn fun _ => 1 + 1
  | 6 => .fn fun _ => half
  | _ => match r with
    | .pick t n p => .pick t n p | .picks shape p => .picks shape p | .bits shape d => .bits shape d | .tab shape d => .tab shape (d.map cast)
    | .form f => .tab (tops f.params) (f.t.get.get.map cast) | _ => (own r).getD (.fn (cast <| r.val ·))
def plainly (body : List Term) : List Term := body.map fun t => ⟨t.coef, t.bound, t.fs.map (plain ⟨0, 0⟩)⟩
@[specialize] def intView (cast : W → F) (own : Rep W → Option (Rep F)) (half : F) (s : View W) (ts : List Term) : View F :=
  let f (i : ℕ) := intRep cast own half (s.rep (i / 8)) (i % 8); let kept := (Std.HashSet.ofList (ids ts)).toList.map fun k => (⟨k, .pure (f k), rfl⟩ : Kept f)
  let rep (i : ℕ) := match kept.find? (·.key = i) with | some c => c.v.get | none => f i
  ⟨rep, fun k => (#[], (rep k.2).val [0])⟩
@[specialize] def intTable (half : F) (s : View W) (params : List Var) (body : List Term) : Array F := let ts := plainly body; (intView intOf (fun _ => none) half s ts).table params ts
end
/-- Numbers modulo m + 1. -/
def Res (m : ℕ) := Fin (m + 1)
section
variable {m : ℕ}
instance : Add (Res m) := ⟨Fin.add⟩
instance : Mul (Res m) := ⟨Fin.mul⟩
instance : Sub (Res m) := ⟨Fin.sub⟩
instance : Zero (Res m) := ⟨Fin.ofNat _ 0⟩
instance : One (Res m) := ⟨Fin.ofNat _ 1⟩
instance : IntCast (Res m) := ⟨Fin.intCast⟩
instance : DecidableEq (Res m) := inferInstanceAs (DecidableEq (Fin _))
end
@[inline] def montOf (c : Modulus) (a : W) : Mont c := if a.hi < 0x4000000000000000 then .ofWord c a else if (0 - a).hi < 0x4000000000000000 then 0 - .ofWord c (0 - a) else intOf a
def lateOf (c : Modulus) : Rep W → Option (Rep (Mont c))
  | .late c' f _ => some (if h : c' = c then .form (h ▸ f) else .tab (tops f.params) (f.t.get.get.map (montOf c ·.out)))
  | .mat M => if h : _ then some (.mat (Mont.mat c M h)) else none | _ => none
def outOf {c : Modulus} : Rep (Mont c) → Rep W | .form f => .late c f rfl | .tab shape d => .tab shape (d.map (·.out)) | r => .fn fun l => (r.val l).out
/-- A large leaf of residues is laid out only if a reader needs that. -/
def residueW (s : View W) (q : ℕ) (params : List Var) (body : List Term) : Rep W := let m := 2 * ((s.σ q [0]).val % 2 ^ 126 / 2)
  match Modulus.of (m + 1) with
  | some c => let ts := plainly body; outOf ((intView (montOf c) (lateOf c) (IntCast.intCast ((m + 1) / 2 + 1 : ℕ)) s ts).define params ts)
  | none => .tab (tops params) ((intTable (F := Res m) (Fin.ofNat _ ((m + 1) / 2 + 1)) s params body).map fun x => ofNat x.val)
/-- The bits of x from o on, so many that they stay in one word. -/
@[inline] def slice (x : W) (o width : ℕ) : W := ⟨((if o < 64 then x.lo else x.hi) >>> (o % 64).toUInt64) &&& (0xFFFFFFFFFFFFFFFF >>> (64 - width).toUInt64), 0, (UInt64.toNat_lt _).trans (by decide)⟩
def inWords : Rep W → Rep W | .late _ f _ => .tab (tops f.params) (f.t.get.get.map (·.out)) | r => r
/-- A leaf of numbers under 2 ^ 126, if the body is one and its digits lie within words. -/
def oneLeaf (s : View W) (params : List Var) (shift width k : ℕ) (base : ℤ) : List Term → Option (Array W)
  | [⟨1, [], [(.leaf i, as)]⟩] => if i % 8 = 0 ∧ shift = 0 ∧ width ∣ 64 ∧ width * k ≤ 128 ∧ 0 ≤ base ∧ base < 5 * 2 ^ 125 then
      let r := inWords (s.rep (i / 8)); let a := View.table ⟨fun _ => r, s.coin⟩ params [⟨1, [], [(.leaf (i / 8), as)]⟩]; if a.all (·.hi < 0x4000000000000000) ∧ a.size < 2 ^ 28 then some a else none else none
  | _ => none
@[inline] def vecOf (f : ℕ → W) : Vec W := let dot x dx e z dz n := Loops.dot (fun i => f (x + dx * i)) (fun i => Array.getD e (z + dz * i) 0) n
  { Vec.of f with dot, dots x dx ex e z dz ez n u := pushAll (fun j => dot (x + dx * j) ex e (z + dz * j) ez n) u 0
                  dot_ok _ _ _ _ _ _ := Loops.Ok.dot .., dots_ok _ _ _ _ _ _ _ _ _ _ := by simp only [dot, Loops.Ok.dot]; rfl }
def digitsNow (s : View W) (params : List Var) (body : List Term) (shift width count : ℕ) (signed : Bool) : Rep W :=
  let base := digitBase width count signed; let off := digitOff width signed; let k := count - 1 + 1
  match oneLeaf s params shift width k base body with
  | some a => let b : W := IntCast.intCast base; let off : W := IntCast.intCast off; let t := Loops.make a.size fun i => a.getD i 0 + b
    .vec (tops params ++ [count - 1]) (vecOf fun i => slice (Loops.get t (i / k).toUInt64) (width * (i % k)) width - off)
  | none => let a := (intTable (1 / 2 : ℚ) s params body).map fun x => (x * 2 ^ shift).floor + base
    let f (x : ℤ) (j : ℕ) : W := IntCast.intCast (x / 2 ^ (width * j) % 2 ^ width - off); let up := base + 1; let z := pushAll (f base) k 0 #[]; let u := pushAll (f up) k 0 #[]
    .tab (tops params ++ [count - 1]) (pushAll (fun i => let x := a.getD (i / k) 0; if x = base then z.getD (i % k) 0 else if x = up then u.getD (i % k) 0 else f x (i % k)) (a.size * k) 0 #[])

/-- The same, made when first read if it has 2^20 entries or more. -/
def digitsW (s : View W) (params : List Var) (body : List Term) (shift width count : ℕ) (signed : Bool) : Rep W :=
  let shape := tops params ++ [count - 1]
  if 2 ^ 20 ≤ volume shape then .vec shape (Vec.lazy (.mk fun _ => Task.spawn (prio := .max) fun _ => match digitsNow s params body shift width count signed with
    | .vec _ u => u | .tab _ d => Vec.of (d.getD · 0) | _ => Vec.of fun _ => 0)) else digitsNow s params body shift width count signed

variable [Big p128] {F : Type} [CommRing F] [DecidableEq F] [Loops F] [Loops.Ok F]
omit [Loops F] [Loops.Ok F] in
theorem intOf_eq (a : W) : (intOf a : F) = (toZ a).valMinAbs := by
  unfold intOf; split; swap; rfl
  have : NeZero p128 := ⟨p128_prime.ne_zero⟩
  have := a.lo.toNat_lt
  have : a.hi.toNat < 2 ^ 62 := ‹_›
  rw [ZMod.valMinAbs_def_pos, toZ_val, if_pos (by rw [p128_eq, W.val]; omega)]
theorem montOf_eq (c : Modulus) : montOf c = intOf := funext fun a => Mont.meant_inj (by
  have small (a : W) (h : a.hi < 0x4000000000000000) : (Mont.ofWord c a).meant = (toZ a).valMinAbs := by rw [Mont.meant_word, ← intOf_eq, intOf, if_pos h]; exact (Int.cast_natCast _).symm
  rw [montOf, intOf_eq (F := Mont c), apply_ite Mont.meant, apply_ite Mont.meant, Mont.meant_int]; split_ifs with h g
  exacts [small a h, by rw [Mont.meant_sub, small _ g, toZ_sub, show Word.toZ 0 = 0 from Nat.cast_zero, zero_sub, ZMod.valMinAbs_neg_of_ne_half (by have := p128_eq; omega),
    show Mont.meant 0 = 0 from map_zero Mont.same, Int.cast_neg, zero_sub, neg_neg], rfl])
theorem slice_val (x : W) {o width} (h : o % 64 + width ≤ 64) (ho : o < 128) (w : 0 < width) : (slice x o width).val = x.val / 2 ^ o % 2 ^ width := by
  have m : (0xFFFFFFFFFFFFFFFF >>> (64 - width).toUInt64).toNat = 2 ^ width - 1 := by have : width ≤ 64 := by omega
                                                                                      clear h; interval_cases width <;> rfl
  simp only [slice, W.val, UInt64.toNat_and, m, UInt64.toNat_shiftRight, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_zero, mul_zero, add_zero, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, add_comm x.lo.toNat, Nat.testBit_two_pow_mul_add _ x.lo.toNat_lt]
  by_cases j < width <;> simp only [*, decide_true, decide_false, Bool.true_and, Bool.false_and]
  split_ifs <;> first | omega | (congr 1; omega)
theorem mapped {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (d : Array α) (j) : (d.map f).getD j 0 = f (d.getD j 0) := by by_cases q : j < d.size <;> simp [q, h]
theorem out_zero {c} : (0 : Mont c).out = 0 := W.ext ((Mont.out_val _).trans (by rw [show Mont.meant 0 = 0 from map_zero Mont.same]; exact ZMod.val_zero))
theorem int_out {c} (a : Mont c) : intOf a.out = a := Mont.meant_inj (by
  have := c.ok.1; have := a.meant.val_lt; have e := a.out_val
  rw [intOf, if_pos (UInt64.lt_iff_toNat_lt.2 (show _ < 2 ^ 62 by unfold W.val at *; omega)), e]; exact Mont.meant_back _)
theorem outOf_val {c} (r : Rep (Mont c)) (l) : (outOf r).val l = (r.val l).out := by
  unfold outOf; split <;> simp only [Rep.val, apply_ite Mont.out, out_zero, cast_eq, mapped (f := fun x : Mont c => x.out) out_zero]
theorem inWords_val (r l) : (inWords r).val l = r.val l := by
  unfold inWords; split; swap; · rfl
  rename_i c _ _; simp only [Rep.val, cast_eq, mapped (f := fun x : Mont c => x.out) out_zero]
theorem lateOf_val (c r) : ∀ x ∈ lateOf c r, ∀ l, x.val l = intOf (r.val l) := fun x e l => by
  have p0 : (intOf 0 : Mont c) = 0 := Int.cast_zero
  unfold lateOf at e; split at e <;> try cases e
  swap
  · obtain ⟨h, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 e
    simp only [Rep.val, Mont.mat, apply_ite intOf, p0]
    exact if_congr .rfl (by rcases Mat.bits_ok _ h.1 (l.headD 0) (l.getD 1 0) with z | z <;> simp only [z, p0, zero_ne_one, if_false, if_true]; exact Int.cast_one.symm) rfl
  split
  · subst c; simp only [Rep.val, apply_ite intOf, p0, cast_eq, int_out]
  · simp only [Rep.val, apply_ite intOf, p0, cast_eq, montOf_eq]; rw [mapped (out_zero ▸ p0)]
theorem limbs_eq (f : ℕ → F) (b n x) : limbs f b n x = x * b ^ n + ∑ j ∈ .range n, f j * b ^ j := by induction n generalizing x <;> simp [limbs, Finset.sum_range_succ, *]; ring
variable {own : Rep W → Option (Rep F)} (ho : ∀ r, ∀ x ∈ own r, ∀ l, x.val l = intOf (r.val l))
include ho in
theorem intRep_val (half : F) (s : View W) (i l) : (intRep intOf own half (s.rep (i / 8)) (i % 8)).val l = ints (σW s) half i l := by
  unfold σW View.σ ints
  dsimp only
  generalize s.rep (i / 8) = r, i % 8 = v
  have p0 : (intOf 0 : F) = 0 := Int.cast_zero
  have p1 : (intOf 1 : F) = 1 := Int.cast_one
  unfold intRep
  split
  · simp only [Rep.val, oddPart, toZ_val]; exact Int.cast_natCast _
  · simp only [Rep.val, limbed, intOf_eq, power_eq, limbs_eq, zero_mul, zero_add, Int.cast_sum, Int.cast_mul, pow_mul, Int.cast_pow _ (_ : ℕ)]
  · exact one_add_one_eq_two
  · rfl
  · refine Eq.trans ?_ (Eq.trans (intOf_eq (r.val l)) (by split <;> first | contradiction | rfl))
    split
    iterate 5 simp only [Rep.val, apply_ite intOf, p0, p1, mapped p0]
    cases e : own _; exacts [rfl, ho _ _ e l]
include ho in
theorem intView_val (half : F) (s : View W) (body e) : let v := intView intOf own half s (plainly body)
    sumT v.σ e (plainly body) v.ρ = sumT (ints (σW s) half) e body (coinsAt (ints (σW s) half)) := by
  unfold intView
  extract_lets f kept rep v
  have same : (fun i => (rep i).val) = ints (σW s) half := funext₂ fun i l => by
    rw [← intRep_val ho]
    simp only [rep]
    split; swap; rfl
    rename_i c h
    rw [c.ok, show c.key = i by simpa using List.find?_some h]
  rw [← same]
  refine sumT_map _ _ fun t _ => congrArg (_ * sumOver _ · _) (funext fun e => ?_)
  simp only [prodF, List.map_map, comp_def]
  refine congrArg _ (List.map_congr_left fun f _ => ?_)
  unfold plain
  split
  · rename_i as _; cases as <;> simp [Head.val, coinsAt, View.σ, v]
  · split <;> simp [eq_comm]
  · obtain ⟨h, as⟩ := f
    cases h <;> first | rfl | simp_all
theorem intTable_get (half : F) (s : View W) {params} (hn : params.Nodup) (body) {l} (hl : In l (tops params)) :
    (intTable half s params body)[flat (tops params) l]? = some (bodyVal (ints (σW s) half) (coinsAt (ints (σW s) half)) params [] body l) := by
  obtain ⟨k1, k2, k3⟩ := envAt_ok hn hl
  conv_lhs => rw [← k3]
  rw [intTable, View.table_env k1 k2, bodyVal, KL.clip, if_pos (by exact hl), cube_nil, intView_val fun _ _ h => by cases h]
theorem residueW_eq (s : View W) {params} (hn : params.Nodup) (q body) : (fun l => toZ ((residueW s q params body).val l)) = (Ghost.residue q params body).val (σW s) := by
  funext l
  simp only [residueW, Ghost.val, Ghost.shape, KL.clip]
  rw [show oddPart (σW s q [0]) = 2 * ((s.σ q [0]).val % 2 ^ 126 / 2) + 1 by rw [oddPart, σW, toZ_val]]
  have lt : 2 * ((s.σ q [0]).val % 2 ^ 126 / 2) + 1 < 2 ^ 126 := by omega
  let m := 2 * ((s.σ q [0]).val % 2 ^ 126 / 2)
  split
  · rename_i c e
    have : 2 * ((s.σ q [0]).val % 2 ^ 126 / 2) + 1 = c.q.val := by simp only [Modulus.of, Option.dite_none_right_eq_some, Option.some.injEq] at e; obtain ⟨_, rfl⟩ := e; exact (val_ofNat _ |>.trans (Nat.mod_eq_of_lt (by omega))).symm
    rw [this, montOf_eq, outOf_val]; erw [View.define_val _ hn]
    simp only [bodyVal, KL.clip, cube_nil]
    split; swap; · exact (congrArg _ out_zero).trans Nat.cast_zero
    have same (i l) : Mont.same.toRingHom (ints (σW s) (((c.q.val / 2 + 1 : ℕ) : ℤ) : Mont c) i l) = residues (σW s) _ i l := by unfold residues ints; split <;> simp only [map_ofNat, map_mul, map_pow, map_intCast, map_natCast, Int.cast_natCast]
    exact congrArg Nat.cast ((Mont.out_val _).trans (congrArg ZMod.val ((congrArg _ (intView_val (lateOf_val c) ..)).trans
      ((map_sumT Mont.same.toRingHom ..).trans (congrArg₂ (sumT · _ _ ·) (funext₂ same) (funext₂ fun _ _ => same ..))))))
  · simp only [Rep.val, inB_iff, apply_ite toZ]
    refine if_ctx_congr .rfl (fun hl => ?_) fun _ => Nat.cast_zero
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    erw [intTable_get (((m + 1) / 2 + 1 : ℕ) : ZMod (m + 1)) s hn body hl]
    exact toZ_ofNat _
theorem digitsNow_eq (s : View W) {params} (hn : params.Nodup) (body shift width count signed) :
    (fun l => toZ ((digitsNow s params body shift width count signed).val l)) = (Ghost.digits params body shift width count signed).val (σW s) := by
  funext l
  simp only [digitsNow, Ghost.val, Ghost.shape, KL.clip]
  by_cases q : In l (tops params ++ [count - 1]); swap; · split <;> exact (congrArg _ (if_neg (mt inB_iff.1 q))).trans (Nat.cast_zero.trans (if_neg q).symm)
  obtain ⟨l, i, rfl⟩ : ∃ l' i, l = l' ++ [i] := by
    rcases l.eq_nil_or_concat with rfl | ⟨l', i, rfl⟩
    · simpa using q.length_eq
    · exact ⟨l', i, List.concat_eq_append⟩
  obtain ⟨q1, q2⟩ : i ≤ count - 1 ∧ In l (tops params) := by rw [In, ← List.forall₂_reverse_iff] at q; simpa using q
  split <;> rw [Rep.val, if_pos (inB_iff.2 q), if_pos q]
  · rename_i a e
    unfold oneLeaf at e; split at e; swap; · cases e
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨h8, rfl, ⟨d, hd⟩, fit, b0, b1⟩, ⟨low, few⟩, rfl⟩ := e
    obtain ⟨k1, k2, k3⟩ := envAt_ok hn q2
    rename_i j as
    have := View.table_env k1 k2 ⟨fun _ => inWords (s.rep (j / 8)), s.coin⟩ [⟨1, [], [(.leaf (j / 8), as)]⟩]
    rw [k3] at this
    obtain ⟨lt, get⟩ := Array.getElem?_eq_some_iff.1 this
    have low := of_decide_eq_true (Array.all_eq_true.1 low _ lt)
    have w : 0 < width := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := Nat.mul_le_mul_left width (show i + 1 ≤ count - 1 + 1 by omega)
    have := Nat.mul_le_mul_left width (Nat.mod_lt i (show 0 < d from Nat.pos_of_ne_zero (by rintro rfl; omega)))
    have u := to64 (n := flat (tops params) l) (by omega)
    simp only [vecOf, Vec.of]
    rw [flat_last _ _ q2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (a := i) (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
      add_zero, Loops.Ok.get _ _ _ few (u.symm ▸ lt), u, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt, List.dropLast_concat, List.getLastD_concat, Option.getD_some, toZ_sub, Word.toZ,
      slice_val _ (by rw [hd, Nat.mul_mod_mul_left]; exact this) (by simp only [mul_add] at *; omega) w, bodyVal, KL.clip, if_pos q2, cube_nil, val_add, digitOf]
    rw [get] at low ⊢
    simp only [sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, Head.val, Int.cast_one, one_mul, mul_one, add_zero, ints, h8, pow_zero, Int.floor_intCast, σW, View.σ, inWords_val] at low ⊢
    generalize (s.rep _).val _ = x, digitBase .. = b at *
    lift b to ℕ using b0
    have := x.lo.toNat_lt; have : x.hi.toNat < 2 ^ 62 := low
    rw [← show (x.val : ℤ) = (Word.toZ x).valMinAbs from (if_pos low).symm.trans (intOf_eq (F := ℤ) x), show W.val (IntCast.intCast (b : ℤ)) = b from (val_ofNat _).trans (by omega), Nat.mod_eq_of_lt (a := _ + b) (by unfold W.val; omega),
      Int.cast_sub, ← Int.cast_natCast]
    exact congrArg₂ (· - ·) (by push_cast; rfl) (toZ_int _)
  have := intTable_get (1 / 2 : ℚ) s hn body q2
  have lt := (Array.getElem?_eq_some_iff.1 this).1
  rw [flat_last _ _ q2, pushAll_get _ (by rw [Array.size_map]; nlinarith), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
    Array.getD_eq_getD_getElem?, Array.getElem?_map, add_zero, this, List.dropLast_concat, List.getLastD_concat, one_div, pushAll_get _ (by omega), pushAll_get _ (by omega)]
  refine .trans (congrArg _ ?_) (map_intCast words _)
  split_ifs with a a <;> first | rfl | exact a ▸ rfl
theorem digitsW_val (s : View W) (params body shift width count signed l) : (digitsW s params body shift width count signed).val l = (digitsNow s params body shift width count signed).val l := by
  by_cases big : 2 ^ 20 ≤ volume (tops params ++ [count - 1]) <;> simp only [digitsW, big, if_true, if_false, ite_true, ite_false]
  obtain ⟨u, e⟩ | ⟨d, e⟩ : (∃ u, digitsNow s params body shift width count signed = .vec (tops params ++ [count - 1]) u) ∨
      ∃ d, digitsNow s params body shift width count signed = .tab (tops params ++ [count - 1]) d := by
    unfold digitsNow; dsimp only; split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  all_goals rw [e]; simp [Rep.val, Vec.lazy, Vec.of, inB_iff, Task.spawn]
theorem digitsW_eq (s : View W) {params} (hn : params.Nodup) (body shift width count signed) :
    (fun l => toZ ((digitsW s params body shift width count signed).val l)) = (Ghost.digits params body shift width count signed).val (σW s) := by
  rw [← digitsNow_eq s hn]; funext l; rw [digitsW_val]
end KL.Late
