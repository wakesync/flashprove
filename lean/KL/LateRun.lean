-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LateRun.lean: a routine on words. -/
import KL.ExactRun
import KL.LateCode
set_option linter.unusedSectionVars false
namespace KL.Fuse
open Routine
/-- A long number that isn't fixed is read as one input. -/
def brief (fixed : ℕ → Bool) : Factor → Factor
  | (.leaf i, as) => let n := (as.dropLast.getLastD (num 0)).c; let g := (as.getLastD (num 0)).c; let pre := as.dropLast.dropLast
    if i % 8 = 2 ∧ !fixed (i / 8) ∧ 0 < n ∧ n < 1024 ∧ as = pre ++ [num n, num g] then (.leaf (i + 2 ^ 50 * (n + 1024 * g)), pre) else (.leaf i, as)
  | f => f
def briefs (fixed : ℕ → Bool) (ts : List Term) : List Term := ts.map fun t => ⟨t.coef, t.bound, t.fs.map (brief fixed)⟩
theorem briefs_ok {Z : Type} [CommRing Z] {τ : Leaves Z} {fixed ts e ρ} (h : ∀ i ∈ ids ts, i < 2 ^ 50) : sumT (reads τ) e (briefs fixed ts) ρ = sumT τ e ts ρ := by
  rw [← sumT_congr (σ := reads τ) ts (fun i m => funext fun _ => if_pos (h i m)) (fun _ _ => rfl) fun _ _ _ _ => rfl]
  refine sumT_map _ _ fun t m => congrArg (_ * sumOver _ · _) (funext fun e => ?_)
  simp only [prodF, List.map_map]
  refine congrArg _ (List.map_congr_left fun f k => ?_)
  simp only [Function.comp, brief]; (repeat' split) <;> try rfl
  rename_i i as c
  have := h i (List.mem_flatMap.2 ⟨t, m, List.mem_flatMap.2 ⟨_, k, .head _⟩⟩)
  conv_rhs => rw [c.2.2.2.2]
  simp only [Head.val, reads, List.map_append, List.map_cons, List.map_nil, val_num, if_pos this]
  rw [if_neg (by omega)]; congr <;> omega
end KL.Fuse
namespace KL.Late
open HashCore Function Run Word F128
section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [IntCast F] [DecidableEq F] [Loops F]
@[specialize] def entries (r : Rep F) (shape : List ℕ) : Array F := let any (_ : Unit) := ((box shape).map r.val).toArray
  match r with | .tab s d => if s = shape ∧ d.size = volume shape then d else any () | _ => any ()
@[specialize] def topped (cast : W → F) (d : @& Array W) (o : ℕ) (b : F) : ℕ → F
  | 0 => 0 | n + 1 => if d.getD (o + n) 0 = 0 then topped cast d o b n else limbs (fun j => cast (d.getD (o + j) 0)) b n (cast (d.getD (o + n) 0))
@[specialize] def loaded (cast : W → F) (own : Rep W → Option (Rep F)) (half : F) (s : View W) (i : ℕ) (shape : List ℕ) : Array F :=
  if i < 2 ^ 50 then entries (intRep cast own half (s.rep (i / 8)) (i % 8)) shape else let j := i % 2 ^ 50; let n := i / 2 ^ 50 % 1024; let g := i / 2 ^ 60
    let any (_ : Unit) := let r := intRep cast own half (s.rep (j / 8)) (j % 8); ((box shape).map fun l => r.val (l ++ [n, g])).toArray
    match s.rep (j / 8) with
    | .tab u d => if j % 8 = 2 ∧ 0 < n ∧ u = shape ++ [n - 1] then let b : F := IntCast.intCast (2 ^ 64); let h := power half g; pushAll (fun t => topped cast d (n * t) b n * h) (volume shape) 0 #[] else any ()
    | _ => any ()
@[specialize] def outs (cast : W → F) (own : Rep W → Option (Rep F)) (half : F) (run : Array F → ℕ → Array W) (s : View W) (R : Routine) : Rep W :=
  .tab R.shape (run (R.ins.foldl (fun c q => c ++ loaded cast own half s q.1 q.2) #[half]) (volume R.shape))
/-- The leaves of v, and under large names the long numbers of tables, laid out once. -/
@[specialize] def longView (cast : W → F) (own : Rep W → Option (Rep F)) (half : F) (s : View W) (v : View F) (ts : List Term) : View F :=
  let f (i : ℕ) : Rep F := if i < 2 ^ 50 then v.rep i else let any := .fn (Routine.reads v.σ i); match s.rep (i % 2 ^ 50 / 8) with
    | .tab u _ => if i % 2 ^ 50 % 8 = 2 then .tab u.dropLast (loaded cast own half s i u.dropLast) else any | _ => any
  let kept := (((ids ts).filter (2 ^ 50 ≤ ·)).eraseDups).map fun k => (⟨k, .pure (f k), rfl⟩ : Kept f)
  ⟨fun i => match kept.find? (·.key = i) with | some c => c.v.get | none => f i, v.coin⟩
@[inline] def boxed (lit : ℕ → F) (back : F → W) (R : Routine) (c : Array F) (n : ℕ) : Array W := let c := Routine.run lit R.code R.nodes 0 c; pushAll (fun j => back (c.getD (R.out j) 0)) n 0 #[]
end
section
variable {c : Modulus}
@[noinline] def literal (c : @& Modulus) (n : ℕ) : Mont c := if n < 2 ^ 64 then .ofWord c (Word.low n.toUInt64 0 0) else IntCast.intCast (n : ℤ)
/-- Cells as pairs of numbers under 2 ^ 63. -/
def Split (a : Array ℕ) (d : Array (Mont c)) : Prop := a.size = 2 * d.size ∧ ∀ j, a.getD (j + j) 0 = (d.getD j 0).1.val % 2 ^ 63 ∧ a.getD (j + j + 1) 0 = (d.getD j 0).1.val / 2 ^ 63
theorem Split.join {a} {d : Array (Mont c)} (h : Split a d) (j) : let y := (a.getD (j + j + 1) 0).toUInt64
    ((a.getD (j + j) 0).toUInt64 + y <<< (63 : UInt64)).toNat + 2 ^ 64 * (y >>> (1 : UInt64)).toNat = (d.getD j 0).1.val := by
  have := (d.getD j 0).2; have := c.ok.1
  simp only [h.2, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod]; omega
theorem Split.push {a} {d : Array (Mont c)} (h : Split a d) (x : Mont c) : Split ((a.push (x.1.lo &&& 0x7FFFFFFFFFFFFFFF).toNat).push (x.1.lo >>> 63 + x.1.hi <<< 1).toNat) (d.push x) := by
  refine ⟨by simp [h.1]; omega, fun j => ?_⟩
  have := h.2 j; have := x.2; have := c.ok.1; have := x.1.lo.toNat_lt
  have : (x.1.lo &&& 0x7FFFFFFFFFFFFFFF).toNat = x.1.lo.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push, h.1] at *
  split_ifs <;> try first | omega | assumption
  simp only [*, W.val, Option.getD_some, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod] at *; omega
def Cells (c : Modulus) := {a : Array ℕ // ∃ d : Array (Mont c), Split a d}
@[inline] def Cells.at (b : @& Cells c) (j : ℕ) : Mont c := let y := (b.1.getD (j + j + 1) 0).toUInt64
  have lt := b.2.elim fun d h => (h.join j).trans_lt (d.getD j 0).2; ⟨⟨(b.1.getD (j + j) 0).toUInt64 + y <<< (63 : UInt64), y >>> (1 : UInt64), lt.trans c.q.ok⟩, lt⟩
@[inline] def Cells.put (b : Cells c) (x : Mont c) : Cells c := ⟨_, b.2.elim fun _ h => ⟨_, h.push x⟩⟩
def Cells.run (a : @& ByteArray) : (n i : ℕ) → Cells c → Cells c
  | 0, _, b => b
  | n + 1, i, b => let w := Routine.eight a i; let k := w >>> 30 &&& 3; let x := b.at (w &&& 1073741823).toNat; let y := b.at (w >>> 32).toNat
    if k = 0 then run a n (i + 1) (b.put (x * y)) else if k = 1 then run a n (i + 1) (b.put (x + y))
    else if k = 2 then run a n (i + 1) (b.put (x - y)) else run a n (i + 1) (b.put (literal c (4294967296 * Routine.left a i + Routine.right a i)))
theorem Split.nil (n) : Split (.mkEmpty n) (#[] : Array (Mont c)) := ⟨rfl, fun _ => ⟨rfl, (Nat.zero_div _).symm⟩⟩
def unboxed (c : Modulus) (R : Routine) (d : Array (Mont c)) (n : ℕ) : Array W :=
  let b := Cells.run R.code R.nodes 0 (d.foldl .put ⟨_, _, .nil (2 * (d.size + R.nodes))⟩); pushAll (fun j => (b.at (R.out j)).out) n 0 #[]
theorem Cells.at_eq {b : Cells c} {d} (h : Split b.1 d) (j) : b.at j = d.getD j 0 := Subtype.ext (W.ext (h.join j))
theorem Cells.run_eq (a) : ∀ n i (b : Cells c) d, Split b.1 d → Split (run a n i b).1 (Routine.run (literal c) a n i d)
  | 0, _, _, _, e => e
  | n + 1, i, b, d, e => by
    simp only [run, Routine.run, Routine.node, Routine.kind, at_eq e]
    split_ifs <;> exact run_eq a n _ _ _ (e.push _)
theorem unboxed_eq (c R) : unboxed c R = boxed (literal c) (·.out) R := funext₂ fun d n => by
  have (l : List (Mont c)) (b : Cells c) (e) (h : Split b.1 e) : Split (l.foldl .put b).1 (e ++ l.toArray) := by
    induction l generalizing b e with | nil => simpa | cons x l ih => simpa using ih (b.put x) _ (h.push x)
  refine congrArg (pushAll · n 0 #[]) (funext fun j => congrArg _ (Cells.at_eq (Cells.run_eq _ _ _ _ _ ?_) _))
  simpa using this d.toList ⟨_, _, .nil 0⟩ _ (.nil 0)
end
def routineW (s : View W) (R : Routine) : Rep W := let m := 2 * ((s.σ R.q [0]).val % 2 ^ 126 / 2)
  match Modulus.of (m + 1) with
  | some c => outs (montOf c) (lateOf c) (IntCast.intCast ((m + 1) / 2 + 1 : ℕ)) (unboxed c R) s R
  | none => outs (F := Res m) intOf (fun _ => none) (Fin.ofNat _ ((m + 1) / 2 + 1)) (boxed (Fin.ofNat _) (fun x => ofNat x.val) R) s R
/-- Untrusted: large tables of long numbers that are read nearly whole. -/
def longs (s : View W) (ts : List Term) : List ℕ := ts.flatMap (·.fs.filterMap fun
  | (.leaf i, as) => if i % 8 ≠ 2 then none else match s.rep (i / 8) with | .tab u d => if 4096 ≤ d.size ∧ volume u.dropLast ≤ 8 * vol (as.flatMap (·.vars)).eraseDups then some (i / 8) else none | _ => none
  | _ => none)
def residueV (s : View W) (q : ℕ) (params : List Var) (body : List Term) : Rep W := let long := longs s body; let m := 2 * ((s.σ q [0]).val % 2 ^ 126 / 2)
  if long.isEmpty then residueW s q params body else let ts := plainly body; match (Modulus.of (m + 1)).filter fun _ => ∀ i ∈ ids ts, i < 2 ^ 50 with
  | some c => let half := IntCast.intCast ((m + 1) / 2 + 1 : ℕ); let us := Fuse.briefs (· ∉ long) ts
    outOf ((longView (montOf c) (lateOf c) half s (intView (montOf c) (lateOf c) half s ts) us).define params us)
  | none => residueW s q params body
variable [Big p128] {F : Type} [CommRing F] [DecidableEq F] [Loops F] [Loops.Ok F]
theorem entries_eq (r : Rep F) (shape) : entries r shape = ((box shape).map r.val).toArray := by
  unfold entries; split; swap; rfl
  dsimp only; split; swap; rfl
  obtain ⟨rfl, h⟩ := ‹_ ∧ _›
  refine Array.ext (by simp [h, box_length]) fun j a b => ?_
  obtain ⟨x, y⟩ := flat_unflat (h ▸ a)
  have := box_flat x
  rw [y] at this
  simp [(List.getElem?_eq_some_iff.1 this).2, Rep.val, x, y, a]
theorem loaded_eq {own} (ho : ∀ r, ∀ x ∈ own r, ∀ l, x.val l = intOf (r.val l)) (half : F) (s i shape) : loaded intOf own half s i shape = ((box shape).map (Routine.reads (ints (σW s) half) i)).toArray := by
  unfold loaded Routine.reads; split; · rw [entries_eq, funext (intRep_val ho half s i)]
  simp only [← intRep_val ho half s]; split; swap; rfl
  split; swap; rfl
  obtain ⟨two, pos, rfl⟩ := ‹_ ∧ _›
  rename_i d e _
  generalize i / 2 ^ 50 % 1024 = n at *
  have top (o b k) : topped intOf d o b k = limbs (fun j => (intOf (d.getD (o + j) 0) : F)) b k 0 := by
    induction k with | zero => rfl | succ k ih => rw [topped, limbs, zero_mul, zero_add]; split; exacts [by rw [ih, ‹d.getD _ _ = _›]; exact congrArg _ Int.cast_zero.symm, rfl]
  rw [← Array.toList_inj, pushAll_eq]
  refine List.ext_getElem (by simp [box_length]) fun j a _ => ?_
  obtain ⟨x, y⟩ := flat_unflat (shape := shape) (j := j) (by simpa using a)
  have := box_flat x
  rw [y] at this
  simp only [List.nil_append, List.getElem_map, List.getElem_range, (List.getElem?_eq_some_iff.1 this).2, two, e, intRep, Rep.val, top, zero_add, limbs_eq]
  simp only [show ∀ l : List ℕ, ∀ a b, l ++ [a, b] = l ++ [a] ++ [b] by simp, List.dropLast_concat, List.getLastD_concat]
  refine congrArg (· * _) (congrArg _ (Finset.sum_congr rfl fun k m => ?_))
  rw [if_pos (inB_iff.2 (List.rel_append x (.cons (Nat.le_sub_one_of_lt (Finset.mem_range.1 m)) .nil))), flat_last _ _ x, y, Nat.sub_add_cancel pos]
theorem longView_σ {own} (ho : ∀ r, ∀ x ∈ own r, ∀ l, x.val l = intOf (r.val l)) (half : F) (s ts us) : let v := intView intOf own half s ts; (longView intOf own half s v us).σ = Routine.reads v.σ := by
  intro v
  have same : v.σ = ints (σW s) half := funext₂ fun i l => by
    rw [← intRep_val ho]; simp only [v, intView, View.σ]
    split; swap; rfl
    rename_i c h; rw [c.ok, show c.key = i by simpa using List.find?_some h]
  unfold longView; extract_lets f kept
  have this i l : (f i).val l = Routine.reads v.σ i l := by
    simp only [f]; split; · exact (if_pos ‹_›).symm
    (repeat' split) <;> try rfl
    rename_i far _ u d e two
    rw [loaded_eq ho, same, Rep.val]; split <;> rename_i h <;> rw [inB_iff] at h
    · simp [Array.getD_eq_getD_getElem?, box_flat h]
    · simp only [Routine.reads, if_neg far, ints, two, limbed, σW, View.σ, e, Rep.val, inB_iff, show ∀ l : List ℕ, ∀ a b, l ++ [a, b] = l ++ [a] ++ [b] by simp, List.dropLast_concat]
      rw [Finset.sum_eq_zero fun j _ => ?_, Int.cast_zero, zero_mul]
      rw [if_neg fun k => h (by simpa [← k.length_eq, List.dropLast_eq_take] using List.forall₂_take l.length k)]; simp [show Word.toZ 0 = 0 from Nat.cast_zero]
  funext i l; rw [← this]; simp only [View.σ]
  split; swap; rfl
  rename_i c h; rw [c.ok, show c.key = i by simpa using List.find?_some h]
theorem residueV_eq (s : View W) {params} (hn : params.Nodup) (q body) : (fun l => toZ ((residueV s q params body).val l)) = (Ghost.residue q params body).val (σW s) := by
  rw [← residueW_eq s hn]; funext l
  simp only [residueV]; (repeat' split) <;> try rfl
  rename_i c e
  obtain ⟨e, low⟩ := Option.filter_eq_some_iff.1 e
  simp only [residueW, e, montOf_eq, outOf_val]; erw [View.define_val _ hn, View.define_val _ hn, longView_σ (lateOf_val c)]
  simp only [bodyVal, cube_nil, Fuse.briefs_ok (of_decide_eq_true low)]; rfl
theorem outs_val {own} (ho : ∀ r, ∀ x ∈ own r, ∀ l, x.val l = intOf (r.val l)) (half : F) (back s R l) :
    (outs intOf own half (boxed Nat.cast back R) s R).val l = if In l R.shape then back (R.cells (Routine.reads (ints (σW s) half)) (R.out (flat R.shape l))) else 0 := by
  refine if_ctx_congr inB_iff (fun h => (pushAll_get _ (flat_lt h)).trans ?_) fun _ => rfl
  have (l : List (ℕ × List ℕ)) (c : List F) : l.foldl (fun c q => c ++ loaded intOf own half s q.1 q.2) c.toArray = (c ++ l.flatMap fun q => (box q.2).map (Routine.reads (ints (σW s) half) q.1)).toArray := by
    induction l generalizing c with
    | nil => simp
    | cons q l ih => rw [List.foldl_cons, loaded_eq ho, List.append_toArray, ih, List.flatMap_cons, List.append_assoc]
  exact congrArg (fun c => back (Array.getD (Routine.run _ _ _ _ c) _ _)) (this R.ins [half])
theorem routineW_eq (s : View W) (R) : (fun l => toZ ((routineW s R).val l)) = R.val (σW s) := by
  funext l
  simp only [routineW, Routine.val, KL.clip]
  rw [show oddPart (σW s R.q [0]) = 2 * ((s.σ R.q [0]).val % 2 ^ 126 / 2) + 1 by rw [oddPart, σW, toZ_val]]
  have lt : 2 * ((s.σ R.q [0]).val % 2 ^ 126 / 2) + 1 < 2 ^ 126 := by omega
  let m := 2 * ((s.σ R.q [0]).val % 2 ^ 126 / 2)
  split
  · rename_i c e
    have : 2 * ((s.σ R.q [0]).val % 2 ^ 126 / 2) + 1 = c.q.val := by simp only [Modulus.of, Option.dite_none_right_eq_some, Option.some.injEq] at e; obtain ⟨_, rfl⟩ := e; exact (val_ofNat _ |>.trans (Nat.mod_eq_of_lt (by omega))).symm
    have lit : literal c = Nat.cast := funext fun n => by
      unfold literal; split; swap; · exact Int.cast_natCast n
      refine Mont.meant_inj ((Mont.meant_word ..).trans (.trans (congrArg _ ?_) (Mont.meant_back _).symm))
      rw [low_val]; simp; omega
    rw [this, montOf_eq, unboxed_eq, lit]; erw [outs_val (lateOf_val c)]
    split; swap; · exact Nat.cast_zero
    have same (i l) : Mont.same.toRingHom (ints (σW s) (((c.q.val / 2 + 1 : ℕ) : ℤ) : Mont c) i l) = residues (σW s) _ i l := by unfold residues ints; split <;> simp only [map_ofNat, map_mul, map_pow, map_intCast, map_natCast, Int.cast_natCast]
    refine congrArg Nat.cast ((Mont.out_val _).trans (congrArg ZMod.val ((mapped (f := Mont.same.toRingHom) (map_zero _) ..).symm.trans ?_)))
    simp only [Routine.run_map, Routine.cells, Routine.start, List.map_toArray, List.map_cons, List.map_flatMap, List.map_map, comp_def, Routine.reads, apply_ite Mont.same.toRingHom, same]; rfl
  · erw [outs_val (F := ZMod (m + 1)) (fun _ _ h => by cases h)]
    split; exacts [toZ_ofNat _, Nat.cast_zero]
end KL.Late
