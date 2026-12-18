-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tenancies of a planned stage. -/
import Floats.Taken
import Mixed.RunTwins
import Mixed.Resting
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Ho
open List Bfloat Direct.Ho
variable [Setting] [Unclassed] [Bfloat] {d : Descent.V} {w : All} {x z : Plan.V} {rooted loose : List ℕ} {X : Bill} (R : X.Ready) [Judge]
/-- The tenancies of the stage z, whose first tables are those of x. -/
structure Letting (X : Bill) (x z : Plan.V) (all : List Site.V) (l : Lodging.V) : Prop where
  fits : l.Fits (· < X.lo) (z.closing.map (·.toGrid.table))
  each : ∀ t ∈ z.closing, l.bits.isSome → ∀ τ ∈ l.tenancies.lookup t.id, τ.idle = idlePlanes all t ∧ Lined all t ∧ ∃ q : String × ℕ × ℕ, q.2 = (τ.bit, τ.side) ∧
    (t ∈ x.closing ∧ l.sides.find? (·.1 = t.toGrid.table.name) = some q ∨
      t ∉ x.closing ∧ Site.on.V all t.toGrid ≠ [] ∧ l.sides.find? (·.1 ++ "/copy/second" = t.toGrid.table.name) = some q)
  named : ∀ t ∈ x.closing, l.bits.isSome → (l.sides.find? (·.1 = t.toGrid.table.name)).isSome →
    ∀ some ⊆ all, Tenanted some t
include R
theorem wp_tenancies {all more} {f : Floats.V} {l : Lodging.V} (T : X.Staged rooted loose x) (e : z.closing = x.closing ++ more) (high : ∀ t ∈ more, X.lo ≤ t.id)
    (once : (ids more).Nodup) : wp (either (pure ()) (Plan.tenancies.V z all x.closing.length)) ((f, l), d, w) fun _ p =>
      ∃ tenancies, p = ((f, { l with tenancies }), d, w) ∧ Letting X x z all { l with tenancies } := by
  refine wp_either (fun none => wp_pure ⟨_, rfl, ⟨fun _ k => by simp [Lodging.V.Lets, none] at k, fun _ _ _ k => by simp [Lodging.V.Lets, none] at k⟩,
    by simp [none], by simp [none]⟩) fun _ => ?_
  unfold Plan.tenancies.V; rw [e, map_append, splitAt_eq, take_left' (length_map _), drop_left' (length_map _)]
  simp only [String.append_empty]
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_require fun a =>
    wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_require fun b => wp_modifyGet ⟨_, rfl, ?_⟩))))))))))))))))))
  generalize u : filterMap _ (map _ x.closing) = own, v : filterMap _ (filter _ _) = far at a b ⊢
  have low t (m : t ∈ x.closing) := R.low.2.1 t (T.closes m)
  have inj : ∀ t ∈ x.closing ++ more, ∀ y ∈ x.closing ++ more, t.id = y.id → t = y := fun t m y k c =>
    (mem_append.1 m).elim (fun m => (mem_append.1 k).elim (fun k => inj_on_of_nodup_map R.plated.nodup (T.closes m) (T.closes k) c)
      fun k => absurd (c ▸ low t m) (high y k).not_gt) fun m => (mem_append.1 k).elim (fun k => absurd (c ▸ low y k) (high t m).not_gt)
      (inj_on_of_nodup_map once m · c)
  have mine p : p ∈ own ↔ ∃ t ∈ x.closing, ∃ q, l.sides.find? (·.1 = t.toGrid.table.name) = some q ∧ (t.toGrid, q.2) = p := by
    simp only [← u, mem_filterMap, mem_map, exists_exists_and_eq_and, Option.map_eq_some_iff]
  have theirs p : p ∈ far ↔ ∃ t ∈ more, Site.on.V all t.toGrid ≠ [] ∧
      ∃ q, l.sides.find? (·.1 ++ "/copy/second" = t.toGrid.table.name) = some q ∧ (t.toGrid, q.2) = p := by
    simp only [← v, mem_filterMap, mem_filter, mem_map, and_assoc, Option.map_eq_some_iff, decide_eq_true_eq,
      ← exists_and_right]
    exact ⟨fun ⟨_, t, m, e, k⟩ => ⟨t, m, e ▸ k⟩, fun ⟨t, m, k⟩ => ⟨_, t, m, rfl, k⟩⟩
  have table p (m : p ∈ own ++ far) : ∃ t ∈ x.closing ++ more, t.toGrid = p.1 := (mem_append.1 m).elim
    (fun m => let ⟨t, k, _, _, c⟩ := (mine p).1 m; ⟨t, mem_append_left _ k, congrArg (·.1) c⟩)
    fun m => let ⟨t, k, _, _, _, c⟩ := (theirs p).1 m; ⟨t, mem_append_right _ k, congrArg (·.1) c⟩
  have found {i τ} (k : τ ∈ ((own ++ far).map fun p => (p.1.table.id, (⟨p.2.1, p.2.2, (Site.on.V all p.1).flatMap (·.entry.idle)⟩ : Tenancy))).lookup i) :
      ∃ p ∈ own ++ far, p.1.table.id = i ∧ τ = ⟨p.2.1, p.2.2, (Site.on.V all p.1).flatMap (·.entry.idle)⟩ := by
    obtain ⟨_, _, c, -⟩ := lookup_eq_some_iff.1 k; obtain ⟨p, m, c⟩ := mem_map.1 (c ▸ mem_append_right _ (.head _) :)
    exact ⟨p, m, congrArg (·.1) c, (congrArg (·.2) c).symm⟩
  simp only [all_eq_true, decide_eq_true_eq] at a b
  refine ⟨⟨fun i k => ?_, e ▸ forall_mem_map.2 fun t m lt k h => ?_⟩, e ▸ fun t m _ τ k => ?_, fun t m _ k _ c => ?_⟩
  · obtain ⟨τ, k⟩ := Option.isSome_iff_exists.1 k.2; obtain ⟨p, m, rfl, -⟩ := found k; obtain ⟨t, m, c⟩ := table p m
    exact ⟨_, e ▸ mem_map_of_mem m, c ▸ rfl⟩
  · obtain ⟨τ, k⟩ := Option.isSome_iff_exists.1 k.2; obtain ⟨p, n, i, -⟩ := found k
    obtain n | n := mem_append.1 n
    · obtain ⟨y, c, _, _, rfl⟩ := (mine p).1 n; obtain rfl := inj y (mem_append_left _ c) t m i
      simpa [h] using (a _ n).1
    · obtain ⟨y, c, _, _, _, rfl⟩ := (theirs p).1 n; exact absurd (i.trans_lt lt) (high y c).not_gt
  · obtain ⟨p, n, i, rfl⟩ := found k; have B := b p n
    obtain n | n := mem_append.1 n
    · obtain ⟨y, c, q, s, rfl⟩ := (mine p).1 n; obtain rfl := inj y (mem_append_left _ c) t m i
      exact ⟨rfl, B, q, rfl, .inl ⟨c, s⟩⟩
    · obtain ⟨y, c, o, q, s, rfl⟩ := (theirs p).1 n; obtain rfl := inj y (mem_append_right _ c) t m i
      exact ⟨rfl, B, q, rfl, .inr ⟨fun k => (low y k).not_ge (high y c), o, s⟩⟩
  · obtain ⟨q, k⟩ := Option.isSome_iff_exists.1 k; have n := (mine _).2 ⟨t, m, q, k, rfl⟩
    exact Lined.owns (b _ (mem_append_left _ n)) (a _ n).2 c
end Readable.Direct.Dy.Ho
