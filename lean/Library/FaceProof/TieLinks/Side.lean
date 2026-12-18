-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/TieLinks/Side.lean: one commitment that may be checked through a link, at any family that starts its three first steps as their spots say: what an accepted check shows, and what a check costs, refused or accepted.
-/
import FaceProof.TieIop.Costs
import FaceProof.LinkedSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {h : Hash} {H : Log} {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret}

theorem second_costs {W : Bytes → ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) (c : Commitment) (names : Bytes) (r : Bytes × Bytes × Bytes) :
    Check.Costs h H W (part.second c names r) 0 := by
  obtain ⟨head, root', index'⟩ := r
  refine Check.costs_whole (Reading.costs_hush (Q := fun _ => True) ?_ quiet)
  refine HushR.bind' (HushR.read' _) fun copy _ => HushR.bind' (HushR.read' _) fun root _ => HushR.bind' (HushR.guard' _) fun _ _ => ?_
  refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun d hd => ?_
  refine HushR.bind' (HushR.paths' (by simpa using hd)) fun _ _ => HushR.bind' (HushR.read' _) fun values _ =>
    HushR.bind' (HushR.guard' _) fun _ _ => ?_
  refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => ?_
  exact HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => HushR.pure' trivial

/-- At a kept digest no proof is read. -/
theorem kept_costs {W : Bytes → ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) (string : List Bytes) (c : Commitment) (file names : Bytes) (d : Digest) :
    Check.Costs h H W (part.check string c file names (some d)) 0 := by
  rw [check_split]
  refine Check.costs_last (Check.costs_whole ?_) fun r _ => second_costs quiet c names r
  refine Reading.costs_read fun options _ _ _ => Reading.costs_read fun anchor _ _ _ => Reading.costs_read fun copies _ _ _ =>
    Reading.costs_read fun index _ _ _ => Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ =>
      Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_
  simp only [reduceCtorEq, if_false]
  exact Reading.costs_last (Reading.costs_silent quiet (silent_keep _) fun _ => Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl)
    fun _ _ _ => Reading.costs_pure

theorem guard_costs {β : Type} {W : Bytes → ℝ≥0∞} {B : ℝ≥0∞} {p : Prop} [Decidable p] {f : Unit → Check β} (hf : Check.Costs h H W (f ()) B) :
    Check.Costs h H W (guard p >>= f) B :=
  (Check.costs_bind (B := 0) (fun _ => by rw [show Check.asked h (guard p : Check Unit) = [] by unfold guard; split <;> rfl]; exact le_rfl) fun _ _ _ => hf).mono (zero_add _).le

/-- The three first steps of a commitment at a family. The one-time proof establishes est, and a link ties where the weaker est' holds. -/
structure Sided (Z : Family Name) (h : Hash) (part : Committed Name Secret) (link : LinkProof Name) (string : List Bytes) (sampleError : ℝ≥0∞) (Sep : Oracle → Bytes → Prop)
    (errors linkErrors : Bytes → List ℝ≥0∞) (est est' : Oracle → Prop) (tied : Oracle → Bytes × Bytes → Oracle → Prop) : Prop where
  regular : part.Regular Z.bound errors
  regular' : (part.via link).Regular Z.bound linkErrors
  small : sampleError ≤ Z.bound
  sample : part.Samples Sep sampleError
  weaker : ∀ a, est a → est' a
  start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
    part.spotOf string errors (fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) ((firstInput part.label st, d) :: L) (firstInput part.label st)
  later : ∀ st d L, Z.start (short (fn h)) ((firstInput link.label st, d) :: L) =
    (part.via link).spotOf string linkErrors (part.tiesClaim fun a data copy => est' a → tied a data copy) ((firstInput link.label st, d) :: L) (firstInput link.label st)
  point : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
    part.pointSpot Sep sampleError ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st)
  places : ∀ asked st, digAt (firstInput (part.via link asked).label st) ((part.via link asked).at + 2) ∈ Z.X (firstInput (part.via link asked).label st) ∧
    digAt (firstInput (part.via link asked).label st) ((part.via link asked).at + 34) ∈ Z.X (firstInput (part.via link asked).label st)
  place : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st)

namespace Sided
variable {Z : Family Name} {link : LinkProof Name} {string : List Bytes} {sampleError : ℝ≥0∞} {Sep : Oracle → Bytes → Prop} {errors linkErrors : Bytes → List ℝ≥0∞}
  {est est' : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop} (s : Sided Z h part link string sampleError Sep errors linkErrors est est' tied) (good : Good Z.X H)
include s good

section shows
variable (of : Of (fn h) H) (own : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p → part.EstablishesAt string errors est tied a p)
include of own

variable (ties : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p → (part.via link).TiesAt string linkErrors (fun a data copy => est' a → tied a data copy) a p)
include ties

/-- **An accepted check, through a link or not, ties the named copy.** -/
theorem formVia {asked c setup f names found q0 q1} (r0 : Check.Does h (part.before string c setup asked) () q0) (l0 : Logged h H q0)
    (r1 : Check.Does h ((part.via link asked).check string c f names none) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  have mine := fun {file r q} => first_sound (part := part) (weights := file) (r := r) (qs := q) (c := c) Z good of s.regular s.small s.sample
    (claim := fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) own s.start (s.places false) s.point s.place
  rw [check_split, Check.does_bind] at r1
  obtain ⟨⟨head, root, index⟩, q2, q3, r1, r2, rfl⟩ := r1
  obtain ⟨l1, l2⟩ := logged_append.1 l1
  have fin : (∃ a : Bytes, a.length = 66 ∧ head = a ++ index) → ∀ y, (y, digOfDigest c) ∈ H → use y = 7 → index.length = part.indexLength →
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → part.tiesClaim tied (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes root)) index) →
      LinkForm Z h H part tied c found := by
    rintro ⟨a, la, rfl⟩ y my uy li sound
    obtain ⟨-, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named (part := part) good la r2 l2
    exact ⟨hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => by rw [e5, ← e6]; exact sound nb li copy values one le linked⟩
  cases asked
  · obtain ⟨-, form, li, y, my, uy, sound⟩ := mine r1 l1
    exact fin form y my uy li fun nb => (sound nb).2
  · rw [Committed.before, if_pos rfl, Check.does_bind] at r0
    obtain ⟨r, q, _, r0, -, rfl⟩ := r0
    obtain ⟨-, -, -, y, my, -, shown⟩ := mine r0 (logged_append.1 l0).1
    obtain ⟨-, form, li, y', my', uy', sound⟩ := first_sound (part := part.via link) Z good of s.regular' s.small s.sample
      (claim := part.tiesClaim fun a data copy => est' a → tied a data copy) ties s.later (s.places true) s.point s.place r1 l1
    obtain rfl : y = y' := good.inj my my'
    exact fin form y my uy' li fun nb a copy values b c d => sound nb a copy values b c d (s.weaker _ (shown nb).1)

theorem form {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (part.resolve link string c setup none linkFile none) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  obtain ⟨p, q, r0, r1, sub, -⟩ := resolve_via r0 r1
  obtain ⟨l0, l1⟩ := logged_append.1 (show Logged h H (p ++ q) from fun y m => logged_append.2 ⟨l0, l1⟩ y (sub m))
  exact s.formVia good of own ties r0 l0 r1 l1
end shows

end Sided

end FlashProve.Compiler
