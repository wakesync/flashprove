-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same weights under other names. -/
import Modular.Twins.Late
import Modular.DescentHand
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open List TermOf
variable [Setting] {s t : TermV} {u v : Axes}
def nameless (z : TagV × List ℕ) : Bool × Values × List ℕ := (z.1.number.isSome, if z.1.number.isSome then z.1.meant 0 else 0, z.2)
def unnamed (s : TermV) (u : Axes) := (s.factors.map fun f => (f.1.tag, f.2.map (live u).idxOf)).map nameless
def spreadOn (ns : List ℕ) (f : Values) (i : ℕ) : F :=
  if ns.length = 1 then f [i] else overAll ns fun is => (if i = digits.V (is.zip ns) then 1 else 0) * f is
theorem vector_unnamed (g : s.Good ∧ AllShown s.factors) (n : u.Nodup) (pos : 0 < volume u)
    (h : ∀ z ∈ unnamed s u, z.1 ∧ ∀ j ∈ z.2.2, j < (live u).length) (i) : vector.V s u i false =
    spreadOn (sizes (live u)) (fun is => s.coef * ((unnamed s u).map fun z => z.2.1 (z.2.2.map (is.getD · 0))).prod) i := by
  simp only [unnamed, forall_mem_map, nameless, idxOf_lt_length_iff] at h
  have val o {A} (sub : live u ⊆ A) η : value.V ⟨s.coef, s.factors.sortBy o⟩ (A.zip (A.map η)) false =
      s.coef * ((unnamed s u).map fun z => z.2.1 (z.2.2.map (((live u).map η).getD · 0))).prod := by
    have p := sortBy_perm s.factors o
    rw [value_zip (θ := 0) (g.1.sub g.1.coef p.subset) fun f m => g.2 f (p.subset m), val_perm p, val_eq, eq_nil_iff_forall_not_mem.2
      fun x m => let ⟨f, a, b⟩ := mem_varsV.1 (mem_remove.1 m).1; (mem_remove.1 m).2 (sub ((h f a).2 x b)), sumOn, prodVal_eq]
    simp only [unnamed, map_map]; refine congrArg (_ * List.prod ·) (map_congr_left fun f m => ?_)
    simp only [Function.comp, nameless, (h f m).1, if_true, (g.1.atoms f m).fine.tagged (Option.isSome_iff_ne_none.1 (h f m).1), map_map]
    rw [map_congr_left (f := _ ∘ _) (g := η) fun x k => by simp [idxOf_lt_length_iff.2 ((h f m).2 x k)], Atom.V.core]
    obtain ⟨_, e⟩ | ⟨_, _, e⟩ := g.2 f m <;> rw [e] <;> rfl
  unfold vector.V spreadOn; extract_lets order x
  have all : (overAll (sizes u) fun is => (if i = flat.V u is then 1 else 0) * value.V x (u.zip is) false) = overAll (sizes (live u)) fun is =>
      (if i = flat.V (live u) is then 1 else 0) * (s.coef * ((unnamed s u).map fun z => z.2.1 (z.2.2.map (is.getD · 0))).prod) := by
    rw [overAll_sizes (η := 0) n, overAll_sizes (η := 0) (A := live u) (n.filter _), live, sumOn_filter .zero _ fun a m k => by
      have := size_pos_of_volume pos a m; simp at k; omega]
    exact sumOn_congr .zero fun ξ r _ => by rw [val _ filter_sublist.subset, flat_map', flat_map', ← (index_live pos r).1]; rfl
  have one := val (fun a b => order a ≤ order b) (Subset.refl _) fun _ => i
  generalize unnamed s u = l, live u = A at all one ⊢
  obtain _ | ⟨a, _ | _⟩ := A; exacts [all, one, all.trans (if_neg (by simp [sizes])).symm]
theorem vector_same (g : s.Good ∧ AllShown s.factors) (k : t.Good ∧ AllShown t.factors)
    (e : sameWeights.V s t u v) (i) : vector.V s u i false = vector.V t v i false := by
  replace e := of_decide_eq_true e
  obtain ⟨c, ⟨rfl, e⟩ | ⟨size, n, n', pos, all, e⟩⟩ := e; · rw [vector_alike g k ⟨c, e⟩]
  have p : unnamed s u ~ unnamed t v := perm_of_isPerm (P := ⊤) (.prod (fun (x : TagV) y e => have e : x.Same y := of_decide_eq_true e
    .inl (decide_eq_true ⟨e.1.symm, fun n => (e.2 (e.1 ▸ n)).symm⟩)) .lawful) (fun x y _ _ e => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 e; replace a : x.1.Same y.1 := of_decide_eq_true a
      simp +contextual only [nameless, ← a.1, eq_of_beq b, Option.isSome_iff_ne_none, a.2, ne_eq, not_false_eq_true])
    (fun _ _ => trivial) (fun _ _ => trivial) e
  have h : ∀ z ∈ unnamed s u, z.1 ∧ ∀ j ∈ z.2.2, j < (live u).length := by
    simp only [unnamed, forall_mem_map, nameless, idxOf_lt_length_iff]; simpa [within] using all
  rw [volume_append] at pos
  rw [vector_unnamed g n (Nat.pos_of_mul_pos_right pos) h, vector_unnamed k n' (Nat.pos_of_mul_pos_left pos) fun z m => ?_, size, c]
  · simp only [(p.map _).prod_eq]
  · simpa [show (live u).length = _ by simpa [sizes] using congrArg length size] using h z (p.symm.subset m)
end Readable.Direct.Mod
