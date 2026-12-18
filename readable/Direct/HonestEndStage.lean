-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From root C to the copies, for the honest prover. -/
import Direct.HonestStageEnd
import Direct.EndStage
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
attribute [local irreducible] Readable.prime
namespace Readable.Direct
open KL hiding State
open List
variable [Setting] {A : Aim} {a a' : Spot'} {g g' : Aside} {r : Hid → F}
/-- P holds of the prover's tables, whatever later ones are. -/
def Spot'.Knows (a : Spot') (P : Tabs F → Prop) : Prop := ∀ h, a.L.path h → ∀ θ, (∀ i < a.s.count, θ i = a.θ h i) → P θ
theorem Spot'.Knows.on {P} (h : a.Knows P) (k : a.On g a' g') : a'.Knows P := fun z p θ e =>
  h z (k.grown.le.path p) θ fun i lt => (e i (lt.trans_le k.count)).trans (k.tables i lt z)
/-- A copy that keeps its constraints. -/
def Spot'.Keeps (a : Spot') (z : Ruled.V) : Prop :=
  (∃ q k y, CopyOf q k y z) ∧ a.Knows fun θ => ∀ η, InRange η → z.toGrid.live η → z.Met θ true η
theorem Spot'.Keeps.on {z} (h : a.Keeps z) (k : a.On g a' g') : a'.Keeps z := h.imp_right (·.on k)
theorem hp_constants (l : List F) (st : a.Stands g fun h => r h + l.sum) :
    Treads A (l.forM fun x => liftO (.lift (V.addKnown x))) a g (fun _ => r) fun _ a' _ => a'.w.1 = a.w.1 ∧ a.Same a' := by
  obtain ⟨⟨S, B, q, i, o, s⟩, L, ν⟩ := a
  induction l generalizing s with
  | nil => exact letI := A.judge; hp_pure ⟨ν, g, .refl st.1.toBase, by simpa using st, rfl, .refl⟩
  | cons x l ih =>
    let _ := A.judge; obtain ⟨_, _, f⟩ := st.1.sure.shape
    refine hp_bind ?_; hp_sure wp_addKnown f.state.1; intro _ s' gains
    have e h : r h + (x :: l).sum = r h + l.sum + x := by rw [sum_cons]; ring
    obtain ⟨on, t⟩ := st.gains (ν := ν) gains (fun _ _ _ => rfl) fun h _ _ _ _ _ => e h
    refine hp_mono (ih s' t) ?_; rintro _ _ _ ⟨ν, g, k, e⟩; exact ⟨ν, g, on.trans k, e⟩
attribute [local irreducible] beginRootC.V Stage.rootC.V Stage.fold.V Stage.query.V in
theorem hp_endStage {x closing l} (st : a.Stands g fun h => r h + l.sum) (h : a.Begun g x) (last : x.plain = none) (rows : a.w.1.Open (x.opens g))
    (free : x.Free (closing.map (·.toGrid.table))) (once : (ids closing).Nodup)
    (good : ∀ y ∈ closing, y.Good ∧ y.InPlace ∧ a.Knows fun θ => ∀ η, InRange η → y.toGrid.live η → y.At θ true η) :
    Treads A (endStage.V x closing l) a g (fun _ => r) fun zs a' g' => a'.Idle g' ∧ ∀ z ∈ zs, a'.Keeps z := by
  let _ := A.judge; unfold endStage.V
  refine hp_then (hp_beginRootC st) fun _ _ _ ⟨_, _, k₁, s₁, same, e₁⟩ => hp_then (hp_rootC s₁ (h.on k₁ same.1)) fun y _ _ ⟨_, _, k₂, s₂, rooted, r₂⟩ =>
    hp_then (hp_constants l s₂) fun _ _ _ ⟨_, g₃, k₃, s₃, e₃, same⟩ => ?_
  replace k₃ := And.intro (k₁.trans (k₂.trans k₃)) (rooted.on k₃ same.1 (e₃ ▸ rooted.closed))
  refine hp_then (hp_fold s₃ k₃.2 fun i z m => (r₂ i z (e₃ ▸ m)).elim (fun m => (rows i z (by rwa [Stages.V.Has, ← e₁])).imp_left (k₃.1.base ▸ ·))
    (.inr ∘ .inl)) ?_
  rintro f _ _ ⟨_, _, k₄, s₄, rolled, -⟩
  refine hp_then (hp_stageQuery s₄ rolled) ?_
  rintro ks w₅ L₅ ⟨ν₅, g₅, k₅, s₅, idle, before, size, is, -⟩
  replace k₅ := k₃.1.trans (k₄.trans k₅); obtain ⟨ls, rfl, hands⟩ := is last; dsimp only at size
  have ok : w₅.last.Ok := s₅.1.d.1.1 _ (get_mem (by dsimp only; omega))
  have of k (m : k ∈ w₅.1.copies) : w₅.last.toFolded.tables = x.tables ∧ k.Of w₅.last.toFolded.tables w₅.last.g (w₅.2.d.queries.size - 1) :=
    let K := idle.copies k m; K.last ▸ ⟨before ▸ rolled.fold.2.1, K.of⟩
  refine hp_of (wp_copyAll s₅.1.d.1 (by omega) once (fun y m => ⟨(good y m).1, (good y m).2.1⟩) (forall_mem_flatten.2 fun l m => ?_)) ?_
  · obtain ⟨k, a, H⟩ := mate_of hands m; rw [mem_filter] at a
    exact H.owns h.lodged.1 ok free (good · · |>.1) (of k a.1).1 (of k a.1).2 a.2
  rintro zs _ ⟨links, n, sub, le, rfl, ok', all⟩
  obtain ⟨on, st'⟩ := s₅.linked sub le ok'
  refine ⟨ν₅, g₅, k₅.trans on, st', idle.on on .refl fun _ y m => .inr ⟨y, m⟩, fun z m => Spot'.Keeps.on ?_ on⟩
  obtain ⟨u, b, y, d, -, src, C⟩ := mate_of all m; obtain ⟨l, j, b⟩ := mem_flatten.1 b
  obtain ⟨k, j, H⟩ := mate_of hands j; obtain ⟨j, some⟩ := mem_filter.1 j; obtain ⟨tables, O⟩ := of k j; have K := idle.copies k j
  refine ⟨⟨_, _, _, C⟩, fun v p θ same => (C.honest θ true ((good y d).2.2.on k₅ v p θ same) ?_).2⟩
  obtain ⟨t, src'⟩ := Option.isSome_iff_exists.1 some
  rw [Stage.V.Hands, src', Option.get!_some] at H
  cases e : Stage.region.V x t <;> rw [e] at H
  · obtain rfl := mem_singleton.1 (H ▸ b); obtain ⟨s, i, its⟩ := (source_queried O src).1
    exact mirrors_congr ((O.mirrors src (O.plain ok src)).2 ((O.is_iff ok src (padding_of_clean O fun d m =>
      (K.sources d m).imp_right fun e => (e.2 v p).2)).1 (K.is v)).1) (same _ ((pieces_shape O).1 ▸ K.right.2.1)) (same _ (its ▸ K.sources s i).2.1)
  obtain ⟨w, rfl⟩ := h.lodged.1.region (tables ▸ O.source_mem src') e; obtain ⟨Z, e, lt⟩ := h.lodged.1.each _ w; obtain ⟨t, i, e⟩ := mem_map.1 e
  obtain ⟨clean, -⟩ := (h.lodged.2 _ w).on k₅ Z (forall_mem_cons.2 ⟨(e ▸ h.tables t i).2.1, lt⟩) v p
  refine mirrors_congr (Copies.mirrors Z H.1 O (idle.named _ H.2).1 ok clean.1 (idle.lodged.2 _ H.2 v p).2 (K.is v) b _ src)
    (same _ ((idle.named _ H.2).2 _ (.tail _ (mem_map_of_mem (mem_map_of_mem b))))) (same _ ((lt _ (mem_map_of_mem ?_)).trans_le k₅.count))
  obtain ⟨i, lt, _, rfl, -⟩ := Copies.each H.1 b; exact Option.some.inj src ▸ member_mem lt
end Readable.Direct
