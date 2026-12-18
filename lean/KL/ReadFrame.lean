-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadFrame.lean: what the three families of a frame share on the way to Opens. -/
import KL.ReadOpens
import KL.DslWalkClass
import KL.NarrowSound
import KL.CcLeverOk
namespace KL.Eval
open KL.Menu (Depth)
attribute [-instance] KL.Menu.Depth.plain
theorem le_fold {l : List ℕ} {x} (m : x ∈ l) : x ≤ l.foldl max 0 := by
  have k (l : List ℕ) (a) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => simp
    | cons y l ih => exact ⟨(le_max_left ..).trans (ih _).1, List.forall_mem_cons.2 ⟨(le_max_right ..).trans (ih _).1, (ih _).2⟩⟩
  exact (k l 0).2 x m
variable {spec : Dsl.Spec} {P : Depth} {D : Llama.Dial}
/-- The frame has the text's sizes. -/
theorem framed_sizes (h : spec.framed = .ok (.menu P D)) : (Menu.tokens = spec.vocab ∧ Depth.context = spec.context ∧ Menu.layers = spec.depth) ∧ (Depth.far = spec.far ∧ D.cells.isSome) ∧
    ∀ family ∈ spec.families, family.width matches .int _ | .size .. := by
  obtain ⟨b, t, l, e, ok, -⟩ := Dsl.Spec.framed_ok h; cases e
  obtain ⟨⟨v, -⟩, d, f⟩ := Dsl.Spec.hosted_ok ok
  refine ⟨?_, ⟨by unfold Depth.far Dsl.Spec.graded; cases spec.far <;> rfl, rfl⟩, fun family m => (f family m).2.2.1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at v
  unfold Menu.tokens Depth.blocks Depth.context Menu.layers Dsl.Spec.graded; cases spec.far <;> simp [Dsl.Spec.host] <;> omega
theorem framed_short (h : spec.framed = .ok (.menu P D)) (near : Depth.far = false) : Depth.context = 1024 ∨ Depth.context = 8191 := by
  obtain ⟨⟨-, c, -⟩, ⟨far, -⟩, -⟩ := framed_sizes h; obtain ⟨_, _, _, -, ok, -⟩ := Dsl.Spec.framed_ok h; have v := (Dsl.Spec.hosted_ok ok).1.2
  have := of_decide_eq_false (far.symm.trans near); simp only [List.mem_cons, List.not_mem_nil, or_false] at v; omega
theorem framed_parted (h : spec.framed = .ok (.menu P D)) : Depth.parted := by
  obtain ⟨_, _, _, e, -⟩ := Dsl.Spec.framed_ok h; cases e; unfold Depth.parted Dsl.Spec.graded; cases spec.far <;> rfl
/-- **A network that a host of the frame reads instantiates a family**, and has the spec's ends. -/
theorem framed {S : Scheme} {N : Network S} (h : spec.framed = .ok (.menu P D)) {B q w} (F : ((Menu.lined D Ends.oneSlot).at B q).Format w) {H held} (m : H ∈ Menu.Views.hosts D) (name : H.scheme = S.numerics)
    (keys : H.ends.map (·.1) ⊆ (S.endFields N.ends).map (·.1)) (is : H.Is (Menu.levers D) w held (N.layers.map (.list <| ·.map S.written)) (S.endFields N.ends)) (flat : ∀ b, S.modelFields b = [])
    (wide : ("d_model", .int (S.d_model N.ends)) ∈ S.endFields N.ends) (ends : S.vocab N.ends = Menu.tokens ∧ S.context N.ends = Depth.context ∧ N.layers.length ≤ Menu.layers) :
    (∃ family ∈ spec.families, N.Instantiates family) ∧ let R := N.run spec.depth
      R.vocab = spec.vocab ∧ R.context = spec.context ∧ R.depth ≤ spec.depth ∧ R.d_model ≤ (spec.families.map (·.width.most)).foldl max 0 := by
  obtain ⟨⟨a, b, d⟩, -, form⟩ := framed_sizes h
  obtain ⟨_, _, l, e, -, -, made, back⟩ := Dsl.Spec.framed_ok h; cases e
  obtain ⟨family, u, ⟨scheme, own⟩, σ, layers, all⟩ := Narrow.admitted (@Menu.Levers.sound (_) _) made (@Menu.more_passes (_) _ _ _ back F.1.2).1 m is
  refine ⟨⟨family, u, ⟨scheme.trans name, List.Subset.trans own (List.cons_subset_cons _ keys)⟩, σ, layers, fun x k => all x k _, fun _ _ b _ x k => by rw [flat] at k; cases k⟩, ends.1.trans a, ends.2.1.trans b, ends.2.2.trans_eq d,
    .trans ?_ (le_fold (List.mem_map_of_mem u))⟩
  have k := all _ wide 0; have f := form family u; unfold Dsl.Model.width at f ⊢; generalize family.field "d_model" = x at k f
  split at f
  · have : _ = _ := isAll_int.1 k; show S.d_model N.ends ≤ Int.toNat _; omega
  · obtain ⟨n, -, e, -, le, -⟩ := k; exact (Int.natCast_inj.1 (isAll_int.1 e)).trans_le le
  cases f
end KL.Eval
