-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A faster test that suffices for a stage of long requests. -/
import Run.FloatCopies
noncomputable section
namespace Readable.Kernel
open List Bfloat Readable.Chain
def fitting (x : Chain.Step) (all : List Site) (integers numbers : List ℕ) : Bool :=
  now (bits numbers) fun N => now (bits (numbers.removeAll (x.pairs.toList.map (·.2.1.number)))) fun O =>
  now (bits (integers ++ x.closing.map (·.table.id) ++ x.stays)) fun I => reading x.due (has I) ∧ reading x.exact (!has O ·) ∧
  x.sites.all (fun y => now (if y.table.table.hashed then O else N) fun U => reading (y.S :: y.mask.toList) (!has U ·)) ∧
  x.pairs.all fun (_, r, values) => r.reads ⊆ x.stays ∧ blind (all.filter (!·.table.table.hashed)) 8 values.terms ∧ values.reads ⊆ x.stays ++ x.loose
theorem avoids {l m} (h : reading l (!has (bits m) ·)) : (l.flatMap (·.reads)).all (· ∉ m) := all_eq_true.2 fun i u =>
  let ⟨a, b, c⟩ := mem_flatMap.1 u; by simpa [← has_bits] using all_eq_true.1 (all_eq_true.1 h a b) i (mem_raw.1 c)
theorem blind_of {all : List Site} : ∀ {fuel terms}, blind (all.filter (!·.table.table.hashed)) fuel terms → blind all fuel terms
  | 0, _, h => h
  | _ + 1, _, h => by
    simp only [blind, all_eq_true, any_eq_true (l := filter _ _), any_eq_true (l := all), Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact fun t m q k => (h t m q k).imp (.imp (fun a y u => or_iff_not_imp_left.2 fun n => (a y (mem_filter.2 ⟨u, by simpa using n⟩)).resolve_left n)
      (.imp fun _ => .imp_left mem_of_mem_filter)) (.imp_right blind_of)
theorem fitting_ok {x all integers numbers} (h : fitting x all integers numbers) : x.fits all integers numbers := by
  simp only [fitting, now_eq, Step.fits, decide_eq_true_eq, ← apply_ite bits] at h ⊢
  refine ⟨reading_ok h.1 fun _ => has_bits.1, avoids h.2.1, all_eq_true.2 fun y m => avoids (all_eq_true.1 h.2.2.1 y m), ?_⟩
  have := h.2.2.2; simp only [Option.all_eq_true, decide_eq_true_eq] at this ⊢
  exact fun y m => (this y m).imp_right (.imp_left blind_of)
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``fitting]
end Readable.Kernel
open Readable
def Readable.Chain.Step.fits.quick : type_of% @Chain.Step.fits := fun x a i n => Bool.rec (x.fits a i n) true (Kernel.fitting.quick x a i n)
theorem Readable.Chain.Step.fits.quick_eq : @Chain.Step.fits = @fits.quick := by
  funext x a i n; unfold quick; rw [← Kernel.fitting.quick_eq]; cases h : Kernel.fitting x a i n; exacts [rfl, Kernel.fitting_ok h]
end
