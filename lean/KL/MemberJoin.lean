-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberJoin.lean: a family's tensors, joined with the common words, are in the class's format. -/
import KL.MemberEnds
namespace KL.Menu
open Finset Spec Allow.ClassFormat Allow.ClassPositions
attribute [local instance] Depth.reach
variable [Depth] (D : Llama.Dial)
def familyOf : Owner → Family | .super => Menu.super | .wide => broad | _ => ints D
def Owner.Present : Owner → Prop | .all => False | .ints => Depth.ints | .super => Depth.super | .wide => Depth.broad
def Owner.word : Owner → String | .super => "super" | .wide => "wide" | _ => "ints"
variable {D} {B : Batch} {who : Owner} {w own : Tensors} {O : Outer}
theorem mem_present (y : Depth.parted) {F} : F ∈ nearby D ↔ ∃ o : Owner, o.Present ∧ familyOf D o = F := by
  rw [mem_nearby, or_iff_left fun x => x.1 y, and_iff_right y]
  exact ⟨fun | .inl ⟨a, b⟩ => ⟨.ints, a, b.symm⟩ | .inr (.inl ⟨a, b⟩) => ⟨.super, a, b.symm⟩ | .inr (.inr ⟨a, b⟩) => ⟨.wide, a, b.symm⟩,
    fun | ⟨.ints, a, b⟩ => .inl ⟨a, b.symm⟩ | ⟨.super, a, b⟩ => .inr (.inl ⟨a, b.symm⟩) | ⟨.wide, a, b⟩ => .inr (.inr ⟨a, b.symm⟩)⟩
theorem name_of (o) : (familyOf D o).name = o.word := by cases o <;> rfl
/-- Masks lie in their own layer, under these keys. -/
def Family.Keeps (F : Family) (P : String → Prop) : Prop := (∀ i, ∀ m ∈ F.masks i, m.layer ≤ i ∧ P m.key) ∧ ∀ i, ∀ q ∈ F.needs i, q.1 ∈ F.whole :: F.parts.flatMap (·.2)
theorem Family.Keeps.inParts {F : Family} {P} {K : Parts} {a b} (h : F.Keeps P) (k : ∀ x, P x → x = K.mask → P (K.mask ++ "_groups")) : (F.inParts K a b).Keeps P := by
  refine ⟨fun i m u => ?_, fun i q u => ?_⟩
  · obtain ⟨x, v, u⟩ := List.mem_flatMap.1 u; have := h.1 i x v; unfold Mask.inParts at u; split at u
    · have e : x.key = K.mask := by simpa [Parts.split, Mask.name] using ‹K.split x.name = true›
      rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [⟨this.1, show P K.mask from e ▸ this.2⟩, ⟨this.1, k _ this.2 e⟩]
    · cases List.mem_singleton.1 u; exact this
  obtain ⟨x, v, u⟩ := List.mem_flatMap.1 u; obtain ⟨y, -, rfl⟩ := List.mem_map.1 u; exact h.2 i x v
theorem keeps (n : who ≠ .all) : let F := familyOf D who; F.Keeps (fun k => ownerOf k = who ∧ ownerOf (k ++ "*") = who) ∧ (∀ k ∈ F.parts.map (·.1), k ∈ F.whole :: F.parts.flatMap (·.2)) ∧ ∀ k ∈ "family" :: F.whole :: F.parts.flatMap (·.2), ownerOf (F.key k) = who := by
  have one {o i} {a b : List Mask} (h : ∀ k ∈ (a ++ b).map (·.key), ownerOf k = o ∧ ownerOf (k ++ "*") = o) (x : ∀ m ∈ a ++ b, m.layer ≤ i) : ∀ m ∈ (if i = 0 then a else b), m.layer ≤ i ∧ ownerOf m.key = o ∧ ownerOf (m.key ++ "*") = o := fun m u =>
    have : m ∈ a ++ b := by split at u <;> simp [u]
    ⟨x m this, h _ (List.mem_map_of_mem this)⟩
  have none (x) (a : ownerOf x = .super ∧ ownerOf (x ++ "*") = .super) (b : x = "") : False := by subst b; revert a; decide +kernel
  cases who; · exact absurd rfl n
  · refine ⟨.inParts ⟨fun i => one (of_decide_eq_true (by computes)) (by simp [Sized.queryMask, Sized.headMask, Sized.groupMask, Sized.expertMask, Sized.denseMask]), fun i => ?_⟩ fun _ _ _ => of_decide_eq_true (by computes), of_decide_eq_true (by computes)⟩
    exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => .head _, by simp [Sized.family]⟩
  · refine ⟨.inParts (.inParts ⟨fun i => one (of_decide_eq_true (by computes)) (by simp [Super.Hybrid.masks, Super.Hybrid.grained]), fun i q m => ?_⟩ fun _ a b => (none _ a b).elim) fun _ a b => (none _ a b).elim, of_decide_eq_true (by computes)⟩
    have := (List.of_mem_zip m).1; revert this; generalize q.1 = x; revert x; exact of_decide_eq_true (by computes)
  · refine ⟨.inParts ⟨fun i => one (of_decide_eq_true (by computes)) (by simp [Broad.headMask, Broad.groupMask, Broad.expertMask, Broad.denseMask, Broad.chosenMask]), fun i => ?_⟩ fun _ _ _ => of_decide_eq_true (by computes), of_decide_eq_true (by computes)⟩
    exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => .head _, List.forall_mem_map.2 fun _ _ => .tail _ (.tail _ (.head _))⟩
theorem plain_nearby (c : suited D B) (y : Depth.parted) : Plain (nearby D) := by
  have k := of_decide_eq_true c
  refine ⟨k.2.1, Bool.eq_false_iff.2 k.2.2.2.2.2.2.1, ?_, fun F m => ?_, fun F m => ?_⟩
  · refine List.Nodup.sublist (l₂ := [ints D, Menu.super, broad].map Family.name) (.map _ ?_) (of_decide_eq_true (by computes))
    unfold nearby; rw [if_pos y]; split_ifs <;> simp
  all_goals obtain ⟨o, a, rfl⟩ := (mem_present y).1 m
  · have := keeps (D := D) (who := o) (by rintro rfl; exact a)
    exact List.forall_mem_append.2 ⟨this.2.1, List.forall_mem_flatMap.2 fun i _ => List.forall_mem_map.2 (this.1.2 _)⟩
  refine ⟨by cases o <;> simp only [familyOf, squares_eq D] <;> rfl, fun w g => ?_⟩
  obtain ⟨p, q, r⟩ := squares_are D g
  cases o; exacts [a.elim, p.ge.trans' (by positivity), q.ge.trans' (mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _)), r.ge.trans' (by positivity)]
theorem lit_off (n : who ≠ .all) (h : Has w who 0) {yes d} (no : ¬yes) : Lit (familyOf D who) w yes d := by
  obtain ⟨⟨a, b⟩, c, k⟩ := keeps (D := D) n; have := layers_le
  have z (i) (hi : i ≤ layers) (x m) : (familyOf D who).on i w x = 0 := congrFun (h _ _ ((owner_low (by omega) _).trans (k x m))) _
  refine ⟨fun i hi m u => ⟨0, Nat.zero_le _, dvd_zero _, fun j _ => ?_⟩, fun _ _ x => (no x.1).elim, fun i hi _ => z i hi _ (by unfold Family.lead; split <;> simp), fun i hi q m => ?_, fun i hi q m x => ?_⟩
  · have := a i m u; rw [h _ _ ((owner_low (by omega) _).trans this.2.1), h _ _ ((owner_low (by omega) _).trans this.2.2)]; exact ⟨rfl, rfl⟩
  · have s (x) (u : x ∈ q.2) := z _ hi x (.tail _ (.tail _ (List.mem_flatMap.2 ⟨q, m, u⟩)))
    exact ⟨by rw [z _ hi _ (.tail _ (c _ (List.mem_map_of_mem m))), List.sum_eq_zero (List.forall_mem_map.2 s)], fun x u => .inl (s x u)⟩
  rw [z _ hi _ (.tail _ (b _ q m))] at x; cases x
omit [Depth] in
theorem evenly_congr {h l m} (e : ∀ k ∈ ["", "within_", "step_", "span_"], ∀ c ∈ ["cos", "sin"], w 0 (h ++ k ++ c) = own 0 (h ++ k ++ c)) : Conditions.TurnsEvenly own h l m → Conditions.TurnsEvenly w h l m := by
  simp only [List.forall_mem_cons, String.append_empty] at e; simp only [Conditions.TurnsEvenly, Conditions.pairOfTable, e]; exact id
omit [Depth] in
theorem evenly_zero (h l m) : Conditions.TurnsEvenly 0 h l m := by simp [Conditions.TurnsEvenly, Conditions.pairOfTable, Conditions.roundedProduct, Conditions.rounded, Zsqrtd.ext_iff, Zsqrtd.norm_def]
theorem regular_join (n : who ≠ .all) (k : Conditions.HasRegularPositions (who = .ints) (who = .wide) (who = .wide) layers own (32 * Reach.spans) Depth.least) : Regular (join O who own) := by
  obtain ⟨-, a, b⟩ := has_join (O := O) (own := own) n; have := layers_le
  have u : ∀ k ∈ ["", "within_", "step_", "span_"], ∀ c ∈ ["cos", "sin"], owner 0 ("words/" ++ k ++ c) = .ints ∧ owner 0 ("wide/words/" ++ k ++ c) = .wide := by decide +kernel
  refine ⟨fun c hc => ⟨fun _ => ?_, fun _ x hx y hy => ?_⟩, fun _ i hi => ?_⟩
  · by_cases e : who = .ints
    exacts [evenly_congr (fun k m c v => a _ _ (e ▸ (u k m c v).1)) ((k.1 c hc).1 e), evenly_congr (fun k m c v => b .ints nofun (Ne.symm e) _ _ (u k m c v).1) (evenly_zero ..)]
  · by_cases e : who = .wide
    exacts [evenly_congr (fun k m c v => a _ _ (e ▸ (u k m c v).2)) ((k.1 c hc).2 e x hx y hy), evenly_congr (fun k m c v => b .wide nofun (Ne.symm e) _ _ (u k m c v).2) (evenly_zero ..)]
  have f : owner (i + 1) "wide/words/far" = .wide := (owner_low (by omega) _).trans (by decide +kernel)
  unfold Conditions.Wide.HasWindow; by_cases e : who = .wide
  · rw [a _ _ (e ▸ f)]; exact k.2 e i hi
  rw [b .wide nofun (Ne.symm e) _ _ f]; exact ⟨_, min_le_right .., fun x hx y hy => (if_neg (by omega)).symm⟩
variable (c : suited D B) (y : Depth.parted) (p : who.Present) (owed : Owed O (familyOf D who) who own)
include p in
theorem Owner.Present.ne : who ≠ .all := by rintro rfl; exact p
include p owed in
theorem Owed.tiny : Tiny (join O who own) := fun i k l => by
  unfold join; split_ifs; exacts [Outer.tiny (owed.fits _ (has_join (own := own) p.ne).1) .., owed.small .., by simp [prime_val]]
include c y p owed
theorem Owed.common : Common (nearby D) (join O who own) (familyOf D who) O.depth O.width := by
  obtain ⟨a, b, z⟩ := has_join (O := O) (own := own) p.ne; have f := owed.fits _ a; have m := (mem_present (D := D) y).2 ⟨who, p, rfl⟩
  have lb : O.bytes ≤ 3 := owed.bytes ▸ (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (plain_nearby c y).ok).2.2.2 _ m)).1.2.1.1
  refine ⟨m, fun G g => ?_, ⟨f.depth.1, f.depth.2, fun _ => a.skip⟩, ⟨f.width.1, a.wide f.width.2⟩, owed.bytes ▸ gives_run one_pos lb (one_dvd _) ((a 0 "mask/head_byte*" (by decide +kernel)).trans (by simp [Outer.tensors]))
    ((a 0 "mask/head_byte" (by decide +kernel)).trans (by simp [Outer.tensors, Menu.bytes])), owed.bytes ▸ a.allows f lb⟩
  obtain ⟨o, q, rfl⟩ := (mem_present y).1 g
  by_cases e : o = who; · subst e; rw [eq_self]; exact owed.lit _ a b
  refine lit_off q.ne (z o q.ne e) ?_
  rw [name_of, name_of]; have := p.ne; have := q.ne; revert o who; rintro (_ | _ | _ | _) <;> intros <;> rename_i o _ _ _ _ _ <;> cases o <;> first | contradiction | decide
/-- **A member's tensors are in the class's format.** -/
theorem Owed.joined (off : ∀ o : Owner, o.Present → Off (familyOf D o) o) : (model (nearby D) ⟨8, 1, 32, false⟩).Format (join O who own) := by
  obtain ⟨a, b, z⟩ := has_join (O := O) (own := own) p.ne; have t := owed.tiny p
  refine format_of (plain_nearby c y) t (owed.common c y p) (fun f => regular_join p.ne (owed.turns f)) fun G g T => ?_
  obtain ⟨o, q, rfl⟩ := (mem_present y).1 g
  by_cases e : o = who; exacts [by subst e; exact owed.format _ t a b T, off o q _ t (z o q.ne e) T]
end KL.Menu
