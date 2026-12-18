-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The held tables' bits at a place. -/
import Chain.Held
import Direct.Shape
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [M : Far] (f : Framed) {η : Place}
theorem spot_range {l} : InRange (spot l) := fun v p => by
  obtain e | m := lookup_cases _ v 0; · exact e.1.trans_lt p
  obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, _, e⟩ := List.mem_mapIdx.1 m
  obtain ⟨rfl, e⟩ := Prod.mk.inj e; exact e.ge.trans_lt (Nat.mod_lt _ p)
theorem spot_index [Setting] {l : List Axes} (n : l.flatten.Nodup) (r : InRange η) (p : ∀ v ∈ l.flatten, 0 < v.size) :
    ∀ v ∈ l.flatten, spot (l.map fun A => (A, index A η)) v = η v := fun v m => by
  have one : ∀ (A : Axes) k, (∀ v ∈ A, 0 < v.size) →
      A.mapIdx (fun i a => (a, (volume A * k + index A η) / volume (A.drop (i + 1)) % a.size)) = A.map fun a => (a, η a) := by
    intro A; induction A with
    | nil => simp
    | cons a A ih =>
      intro k p; rw [List.forall_mem_cons] at p; have q : 0 < volume A := List.prod_pos (List.forall_mem_map.2 p.2)
      rw [show volume (a :: A) * k + index (a :: A) η = volume A * (a.size * k + η a) + index A η by simp only [volume_cons, index]; ring]
      simp only [List.mapIdx_cons, List.drop_succ_cons, ih _ p.2, List.drop_zero, zero_add, Nat.mul_add_div q, Nat.div_eq_of_lt (index_lt r q),
        add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (r a p.1), List.map_cons]
  rw [spot, List.flatMap_map, List.flatMap_congr (g := List.map fun a => (a, η a)) fun A k => by
    simpa using one A 0 fun v u => p v (List.mem_flatten.2 ⟨A, k, u⟩), List.flatMap_def, ← List.map_flatten, List.map_prod_left_eq_zip]
  exact assign_zip_map m
include f
theorem framed_volumes : volume tokens = 2 ^ 17 ∧ positions = 8192 ∧ volume heads = M.frame.heads ∧ volume coordinates = 128 ∧
    strips * stripLength = 8192 ∧ bands * g = 2 ^ 17 :=
  ⟨f.sizes.1, f.sizes.2, volume_splitAxis (by simp), by decide +kernel, by rcases strip_sizes f with e | e <;> simp [e],
    by rcases band_sizes f with e | e <;> simp [e]⟩
theorem framed_proper : Proper (tokens ++ heads ++ source :: coordinates) := by
  refine ⟨.of_map (·.name) ?_, ?_, fun v m => Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem m)) (show 0 < volume _ by
    simp [framed_volumes f, f.heads, source, axis, f.sources])⟩
  · exact show ["card", "slot", "span", "pos", s!"{"h"}{0}", s!"{"h"}{1}", s!"{"h"}{2}", "source"] ++ coordinates.map (·.name) |>.Nodup by decide +kernel
  · rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) <;> exact ⟨rfl, rfl⟩
variable [Setting] {r : Region.V} (fine : r.Fine) (θ : Tabs 𝔽) (i : InRange η)
include fine i
theorem bits_at : let B := r.bits θ; let t := index tokens η; let h := index heads η; let c := index coordinates η
    B.q h t c = r.q.at θ η ∧ B.k (η source) t c = r.k.at θ η ∧ B.rows h t = r.rows.at θ η ∧ B.on (η card) h (η source) = r.picked.val θ η ∧
    B.far (η card) = r.far.val θ η ∧ B.live (η card) h = r.live.val θ η ∧ cardOf t = η card := by
  have p := framed_proper f
  have at' (l : List Axes) (s : l.flatten.Sublist _) {η} (i : InRange η) := spot_index (p.1.sublist s) i fun v m => p.2.2 v (s.subset m)
  have grid {t A n ξ} (h : Laid t A n) (e : ∀ v ∈ A, ξ v = η v) : t.at θ ξ = t.at θ η :=
    congrArg (t.bit θ) (List.map_congr_left fun v m => e v (h.1.subset m))
  have on {η} (i : InRange η) : (r.bits θ).on (η card) (index heads η) (η source) = r.picked.val θ η := val_congr fun v m => by
    simpa using at' [[card], heads, [source]] (by simp [tokens, List.sublist_append_of_sublist_right]) i v (by have := fine.picked.2 m; simp at this ⊢; tauto)
  refine ⟨grid fine.q (by simpa using at' [tokens, heads, coordinates] (by simp) i), grid fine.k (by simpa using at' [tokens, [source], coordinates] (by simp) i),
    grid fine.rows (by simpa using at' [tokens, heads] (by simp) i), on i,
    val_congr fun v m => by simpa using at' [[card]] (by simp [tokens]) i v (fine.far.2 m), ?_, ?_⟩
  · have n := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 p.1)).1
    rw [(fine.live.2 θ).2 η i]
    refine sum_congr rfl fun s m => Eq.trans ?_ (on (i.update (mem_range.1 m)))
    have u v (m : v ∈ tokens ++ heads ++ coordinates) : Function.update η source s v = η v := Function.update_of_ne (by rintro rfl; exact n m) ..
    rw [u _ (by simp [tokens]), Function.update_self, index_congr fun v m => u v (by simp [m])]
  · have q : 0 < volume (slot :: position) := (p.of_sub (p.1.sublist (by simp [tokens])) (by simp +contextual [tokens, List.subset_def])).volume_pos
    exact (Nat.mul_add_div q ..).trans (by rw [Nat.div_eq_of_lt (index_lt i q)]; rfl)
omit f i in
theorem bits_reads {θ'} (e : ∀ i ∈ [r.q.table.id, r.k.table.id, r.rows.table.id] ++ Tensor.reads.V r.picked ++ Tensor.reads.V r.far, θ i = θ' i) :
    r.bits θ = r.bits θ' := by
  simp only [List.forall_mem_append, List.forall_mem_cons] at e
  unfold Region.V.bits Grid.V.at Grid.V.bit
  simp only [e.1.1, fine.picked.1.val_reads e.1.2, fine.far.1.val_reads e.2]
end Readable.Chain
