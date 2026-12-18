-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tests on summands, on their numbers alone. -/
import Run.Numbers
import Run.Forms
import Protocol.Descent
noncomputable section
namespace Readable.Kernel
open List Quick
variable {α β : Type}
/-- Tests on axes without proofs. -/
def quick.same (a b : Axis) : Bool := Axis.rec (fun n s c k m => Axis.rec (fun n' s' c' k' m' =>
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (List.rec (List.rec true (fun _ _ _ => false) m') (fun _ _ _ => decide (m = m')) m)
    (Bool.rec (Bool.rec true false c') c' c)) (n.code.beq n'.code)) (k.beq k')) (s.beq s')) b) a
theorem same_axis (a b : Axis) [Decidable (a = b)] : decide (a = b) = quick.same a b := by
  have this b p h : @decide _ (Decidable.byTest (a := p) b h) = b := by cases b <;> rfl
  exact (decide_eq_decide.2 .rfl).trans (this ..: @decide _ (instDecidableEqAxis.quick a b) = _)
#derive quick.lookup := (fun {α : Type} (a : Axis) (l : List (Axis × α)) => @List.lookup _ _ ⟨quick.same⟩ a l)
theorem lookup_axis (a : Axis) (l : List (Axis × α)) : l.lookup a = quick.lookup a l := by
  rw [← quick.lookup.eq]; exact congrArg (@List.lookup _ _ ⟨·⟩ a l) (funext₂ fun _ _ => same_axis ..)
def quick.once (p : α → α → Bool) (l : List α) : Bool := List.rec true (fun a l r => Bool.rec r false (Consts.Rec.some' l (p a))) l
theorem nodup_test [DecidableEq α] (l : List α) [Decidable l.Nodup] : decide l.Nodup = quick.once (decide <| · = ·) l := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; clear ‹Decidable _›
  induction l with | nil => simp [quick.once] | cons a l ih =>
    rw [nodup_cons, ih]; show _ ↔ Bool.rec (quick.once ..) false (Consts.Rec.some' ..) = true; rw [← Consts.Rec.some'.eq]
    cases e : l.any _ <;> simp_all [← Bool.not_eq_true]
theorem dups_axis (l : List Axis) : l.eraseDups = l.eraseDupsBy quick.same := congrArg (eraseDupsBy · l) (funext₂ fun _ _ => same_axis ..)
theorem place_axis (a : Axis) (l : List Axis) : l.idxOf a = l.findIdx (quick.same · a) := congrArg (findIdx · l) (funext fun _ => same_axis ..)
def each (f : α → (α → β) → β) (l : List α) : (List α → β) → β := List.rec (· []) (fun a _ r k => f a fun a => r fun l => k (a :: l)) l
theorem each_eq {f : α → (α → β) → β} (h : ∀ a k, f a k = k a) (l k) : each f l k = k l := by induction l generalizing k <;> simp_all [each]
def settled (l : List ℕ) : (List ℕ → β) → β := each (fun n k => force k n) l
def outlined (dims : List Dim) (known : List (List ℕ)) (unknown : List (List ℕ × ℕ)) (kept : Bool) (lanes : Option ℕ) : Summand :=
  { dims, known := known.map (·, fun _ => 0), unknown, kept, lanes }
/-- Summands with the same numbers ask the kernel the same question. -/
def numbered (s : Summand) (k : Summand → β) : β := each (fun d k => force (fun a => force (fun b => k ⟨a, b⟩) d.first) d.size) s.dims fun d =>
  each settled (s.known.map (·.1)) fun a => each (fun q k => settled q.1 fun x => force (fun y => k (x, y)) q.2) s.unknown fun b =>
    let k c := Option.rec (k (outlined d a b c none)) (force fun n => k (outlined d a b c n)) s.lanes; Bool.rec (k false) (k true) s.kept
theorem numbered_eq (s) (k : Summand → β) : numbered s k = k (outlined s.dims (s.known.map (·.1)) s.unknown s.kept s.lanes) := by
  have (l) (k : _ → β) : settled l k = k l := each_eq (fun _ _ => force_eq ..) ..
  rw [numbered, each_eq (by simp [force_eq]), each_eq this, each_eq (by simp [force_eq, this])]; cases s.kept <;> cases s.lanes <;> simp [force_eq]
def spanned (s : Summand) (axes : List ℕ) : ℕ := axes.foldr (fun i m => let d := s.dims[i]!; ((2 ^ log2 d.size - 1) <<< d.first) ||| m) 0
def spans (s : Summand) (axes : List ℕ) (a : ℕ) : Bool := ((spanned s axes >>> a) % 2).beq 1
theorem spans_eq : Summand.has = spans := by
  funext s l a; rw [spans, ← eq_test, ← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  induction l with | nil => simp [Summand.has, spanned] | cons i l ih =>
    rw [Summand.has, any_cons, spanned, foldr_cons, Nat.testBit_or, ← spanned, ← ih]; congr 1
    simp [Dim.rounds, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]; omega
def roomy := delta% Summand.fits
def fits (s : Summand) (g : Degrees) (padded : Bool) : Bool := numbered s fun s => force (fun a => force (fun b => force (fun c => force (fun d =>
  Bool.rec (Bool.rec false true (roomy s ⟨a, b, c, d⟩ false)) (Bool.rec false true (roomy s ⟨a, b, c, d⟩ true)) padded) g.last) g.E) g.D) g.rounds
theorem fits_eq : Summand.fits = fits := by
  funext s g p; simp only [fits, numbered_eq, force_eq, both, Bool.and_true]
  suffices ∀ p, roomy (outlined s.dims (s.known.map (·.1)) s.unknown s.kept s.lanes) g p = s.fits g p by cases p <;> exact (this _).symm
  intro; unfold roomy Summand.fits Summand.degree Summand.operands outlined; simp only [map_map]; rfl
def highest (s : Summand) (n : ℕ) : ℕ := ((range n).map s.degreeAt).foldl max 0
def highestOf (rounds : ℕ) (summands : List Summand) (bare : Bool) : Degrees := force (n := rounds - 1) fun n =>
  force (n := summands.foldl (fun m s => max m (numbered s (highest · n + 0))) 1) fun D =>
  force (n := max D ((summands.map (·.lastDegree n !bare)).foldl max 1)) fun last =>
  let D := if bare then last else D; ⟨rounds, D, if summands.any (·.lanes.isSome) then steepDegree else D, last⟩
theorem degrees_eq : degrees = highestOf := by
  funext r l b; simp only [highestOf, force_eq, numbered_eq, degrees, foldl_flatMap]
  have (m) (s : Summand) : foldl max m ((range (r - 1)).map s.degreeAt) = max m (highest (outlined s.dims (s.known.map (·.1)) s.unknown s.kept s.lanes) (r - 1) + 0) := by
    rw [Nat.add_zero, highest, ← foldl_assoc (op := max), Nat.max_zero]; unfold Summand.degreeAt Summand.operands outlined; simp only [map_map]; rfl
  simp only [this]
def beyond (l : List α) : ℕ → Bool := List.rec (fun _ => false) (fun _ _ r n => Nat.rec true (fun m _ => r m) n) l
theorem beyond_eq (l : List α) (i) : beyond l i = decide (i < l.length) := by induction l generalizing i <;> cases i <;> simp_all [beyond]
def taking (places : List ℕ) : F (List Term) := do
  require (places.Nodup ∧ places.all (beyond (← get).waiting)) "no such term"
  modifyGet fun s => (places.map (s.waiting[·]!), { s with waiting := without s.waiting (places.foldr (1 <<< · ||| ·) 0) })
theorem taking_eq : takeTerms = taking := by funext; simp only [taking, funext (beyond_eq _), ← without_test]; rfl
def sizing := delta% sizedBy
def sizedIn (fs : List Factor) (v : Axis) : Axis := sizing (fs.filter fun f => !f.1.masks.all (·.isEmpty)) v
theorem sized_eq : sizedBy = sizedIn := by
  funext l v; unfold sizedIn sizing sizedBy; dsimp only; congr 3; induction l with | nil => rfl | cons f l ih =>
    rw [filter_cons, flatMap_cons, ih]; cases h : f.1.masks.all (·.isEmpty); · rfl
    refine append_left_eq_self.2 (ite_eq_left_iff.2 fun _ => ?_); cases e : (f.2.zip f.1.masks).lookup v with | none => rfl | some m =>
      obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 e
      exact isEmpty_iff.1 (all_eq_true.1 h m (of_mem_zip (e ▸ mem_append_right _ (.head _))).2)
/-- The sizes of a form's coefficients follow from those that are listed. -/
def entriesBy (few : List ℚ) (shape : List ℕ) (values : List ℚ) : P (List Ix → Ex) := do
  let g := (few.map (·.den.log2)).foldl max 0; let whole := values.map fun x => (x * 2 ^ g).num
  let bits : ℕ := (few.map fun x => (x * 2 ^ g).num.natAbs.size).foldl max 0
  require (few.all (·.den.isPowerOfTwo)) "a number isn't dyadic"
  if g = 0 ∧ bits ≤ 126 then return (← dense shape whole)
  let n : ℕ := (bits + 2) / 64 + 1
  asLimbs (← dense (shape ++ [n]) (whole.flatMap fun x => (range n).map (KL.digitOf x 64 n (whole.any (· < 0))))) n g
theorem entries_by {few values : List ℚ} (h : ∀ x, x ∈ 0 :: few ↔ x ∈ 0 :: values) (shape) : exactEntries shape values = entriesBy few shape values := by
  have top (f : ℚ → ℕ) (z : f 0 = 0) : (values.map f).foldl max 0 = (few.map f).foldl max 0 := by
    have (l : List ℚ) k : (l.map f).foldl max 0 ≤ k ↔ ∀ x ∈ 0 :: l, f x ≤ k := by
      rw [← z]; generalize (0 : ℚ) = a; rw [forall_mem_cons]; generalize f a = b; induction l generalizing b <;> simp [*, and_assoc]
    exact eq_of_forall_ge_iff fun k => by simp only [this, h]
  have all : values.all (·.den.isPowerOfTwo) = few.all (·.den.isPowerOfTwo) := by
    have (l : List ℚ) : l.all (·.den.isPowerOfTwo) ↔ ∀ x ∈ 0 :: l, x.den.isPowerOfTwo := by simp [Nat.isPowerOfTwo_one]
    rw [Bool.eq_iff_iff, this, this]; simp only [h]
  unfold exactEntries entriesBy; simp only [map_map, Function.comp_def]; rw [top _ rfl, top _ (by simp), all]
def exactly := @exactEntries
theorem form_entries (f : Form) (n) (e : ℤ) : exactEntries [n] ((range n).map (f.coef · / e)) = let all := (range n).map (f.coef · / e)
    cond (ascends n f.coefs 0) (entriesBy (f.coefs.map (·.2 / e)) [n] all) (exactly [n] all) := by
  cases h : ascends ..; · rfl
  refine entries_by (fun x => ?_) _; have k := congrArg (fun l : Coefs => x ∈ l.map (·.2 / (e : ℚ))) (listed n 0 _ (zero_add _) h)
  by_cases z : x = 0; · simp [z]
  have u {a : ℚ} : a / e = x ↔ ¬a = 0 ∧ a / e = x := ⟨fun c => ⟨fun b => z (by simp [← c, b]), c⟩, (·.2)⟩
  simpa [z, ← range_eq_range', Form.coef, ← coef_eq h, and_assoc, ← u] using k.symm
end Readable.Kernel
