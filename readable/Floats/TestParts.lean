-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The residues of a page, read modulo q. -/
import Floats.TestTwins
import Floats.Runs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
local notation "c" => cardCount
theorem least_val {a : F} (h : a.val < 2 ^ 126) : a.valMinAbs = a.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast, RulesKit.least_cast (by omega) (by omega)]
section
variable [Setting] {R : Type} [CommRing R] {s : Section.V} {r : Run.V} {q card row i j p lane : ℕ} {x : Page.V}
theorem _root_.Readable.Section.V.Laid.pick (h : s.Laid q) (m : r ∈ s.runs) (a : row < r.rows) (b : i < r.n) (g : Run.V → ℕ → ℕ
    → R) :
    (s.runs.map fun y => ∑ u ∈ range y.rows, ∑ v ∈ range y.n, (if Run.place.V r row i = Run.place.V y u v then 1 else 0) * g y u
        v).sum =
      g r row i := by
  have p := place_lt a b; have le := le_pitch r.rows r.n
  obtain ⟨u, v, e⟩ := List.append_of_mem m
  have apart := h.apart; rw [e, List.pairwise_append, List.pairwise_cons] at apart
  have one row' i' (b' : i' < r.n) (e : Run.place.V r row i = Run.place.V r row' i') : row' = row ∧ i' = i := by
    unfold Run.place.V at e; generalize pitch .. = p at *
    obtain rfl : row' = row := le_antisymm (by nlinarith) (by nlinarith)
    omega
  rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.sum_eq_zero, List.sum_eq_zero (l := v.map _),
    sum_eq_single_of_mem row (mem_range.2 a) fun y _ n => sum_eq_zero fun z m =>
        by rw [if_neg (n <| one y z (mem_range.1 m) · |>.1), zero_mul],
    sum_eq_single_of_mem i (mem_range.2 b) fun z m n => by rw [if_neg (n <| one _ z (mem_range.1 m) · |>.2), zero_mul]]
  · simp
  all_goals
    refine List.forall_mem_map.2 fun y n => sum_eq_zero fun _ f => sum_eq_zero fun _ g => ?_
    have := place_lt (mem_range.1 f) (mem_range.1 g)
    first | have := apart.2.1.1 y n | have := apart.2.2 y n r (.head _)
    rw [if_neg (by omega), zero_mul]
theorem offset_cast : ((((Page.firsts.V x).filter (·.1.signed)).map fun y => ∑ k ∈ range (Section.chunks.V y.1),
    (byteOffset : R) * if j = y.2 + k then 1 else 0).sum) = (x.res card j p lane).2 := by
  unfold Page.V.res; induction Page.firsts.V x with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, Prod.snd_add, Nat.cast_add, ← ih, List.filter_cons]
    simp only [Section.V.offset, apply_ite Prod.snd]; cases y.1.signed; · simp
    simp only [if_true, List.map_cons, List.sum_cons, mul_comm (byteOffset : R), sum_shift]
    split <;> simp [byteOffset]
theorem _root_.Readable.Page.V.Made.small (h : x.Made) : (x.res card j p lane).1 < x.modulus ∧ (x.res card j p lane).2 < 2 ^ 120
    := by
  have pos : 0 < x.modulus := lt_of_lt_of_le (by omega) h.q.2.1
  have all s m := (h.sections s m).1; unfold Page.V.res Page.firsts.V; generalize x.sections = l at all ⊢; generalize (0 : ℕ) = n
  suffices ∀ y : ℕ × ℕ, y = _ → (j < n → y = 0) ∧ y.1 < x.modulus ∧ y.2 < 2 ^ 120 from (this _ rfl).2
  induction l generalizing n with
  | nil => rintro _ rfl; simpa
  | cons s l ih =>
    rintro _ rfl
    obtain ⟨a, b⟩ := ih (fun t m => all t (.tail _ m)) (n + Section.chunks.V s) _ rfl
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.sum_cons]; split
    · rw [a (by omega), add_zero]
      exact ⟨by omega, (all s (.head _)).res_lt pos .., by dsimp only [Section.V.offset]; split <;> decide⟩
    · rw [zero_add]; exact ⟨fun _ => a (by omega), b⟩
end
namespace Mod
variable [Setting] {s : Section.V} {card j p lane : ℕ} {x : Page.V}
theorem numbered_of {y : Direct.LeafV} (h : y.Under Setting.q) : Leaf.numbered.V (.of y) j = y.res j := by
  obtain ⟨u, a, -⟩ := Direct.overAll_digits y.shape
  have one {R} [CommRing R] (f : List ℕ → R) : overAll y.shape (fun l => (if j = digits.V (l.zip y.shape) then 1 else 0) * f l) =
      if InBox (u j) y.shape then if j = digits.V ((u j).zip y.shape) then f (u j) else 0 else 0 := by
    rw [← overAll_tied fun l => if j = digits.V (l.zip y.shape) then f l else 0]
    refine overAll_congr fun l m => ?_
    split; · subst j; simp [a l m]
    simp
  refine (one _).trans ?_
  rw [Direct.LeafV.res, show Readable.Leaf.numbered.V y j = _ from one _]
  split_ifs <;> simp [LeafV.of, least_val ((h _).trans q_odd.2), -ZMod.natCast_val]
theorem residue_of (h : s.Laid Setting.q) (lt : j < s.size) : Section.residue.V s c card j = s.res card j := by
  by_cases k : ∃ r ∈ s.runs, ∃ row < r.rows, ∃ i < r.n, j = Run.place.V r row i
  · obtain ⟨r, m, _, a, _, b, rfl⟩ := k
    rw [(h.res_place m a b).2, ← numbered_of (h.runs r m).1]; exact h.pick m a b fun r u v => Leaf.numbered.V (.of r.x)
        (Run.number.V r c card u v)
  rw [Section.V.res, if_pos lt, Section.residue.V, Readable.Section.residue.V, List.sum_eq_zero, List.sum_eq_zero (M :=
      Direct.F)]; · simp
  all_goals exact List.forall_mem_map.2 fun r m => sum_eq_zero fun _ f => sum_eq_zero fun _ g => by
              rw [if_neg (k ⟨r, m, _, mem_range.1 f, _, mem_range.1 g, ·⟩), zero_mul]
theorem residues_of (h : ∀ s ∈ x.sections, s.Laid Setting.q) (a : p < 1024) (b : lane < 32) : ((Page.firsts.V x).map fun y =>
    ∑ k ∈ range y.1.size, (if chunk * j + 32 * p + lane = chunk * y.2 + k then 1 else 0) * Section.residue.V y.1 c card k).sum =
    (x.res card j p lane).1 := by
  replace h y (m : y ∈ Page.firsts.V x) := h y.1 (List.of_mem_zip m).1
  unfold Page.V.res; generalize Page.firsts.V x = l at h; induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Prod.fst_add, Nat.cast_add, ih fun y m => h y (.tail _ m),
        sum_shift]
    have : Section.chunks.V y.1 = (y.1.size + 32767) / 32768 := rfl
    simp only [chunk]; congr 1
    refine iteInduction (motive := (· = _)) (fun u => ?_) fun u => ?_
    · rw [if_pos (by omega), residue_of (h y (.head _)) (by omega)]; congr 2; omega
    split; · rw [Section.V.res, if_neg (by omega), Nat.cast_zero]
    simp
end Mod
end Readable.Direct
