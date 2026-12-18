-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcBackWide.lean: weights that hold a member of an int_general family meet its lines. -/
import KL.CcBackHost
import KL.CcViewWide
import KL.MemberWithin
namespace KL.Menu.Views.Wide
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Spec Narrow Levers Eval
open Dsl (Value)
open Broad (headMask denseMask groupMask expertMask chosenMask family shape)
open Allow.WideEq (seen_own seen_spot Moves)
variable [Depth] {D : Llama.Dial} {w : Tensors} {X : Scope} {σ : String → Value} {o : Value} {i : ℕ} {S : Spot} {p : Place} {lead : List Mask} {key : String}
omit [Depth] in
/-- The word of a gate's scale that divides 96. -/
def Canon (t : ℤ) : Prop := let y := 96 / (1 + t); 0 < y → y ∣ 96 → t = 96 / y - 1
/-- **What the lines ask beside the format.** Layer i doesn't take the other table than pick i. -/
structure More (pick : ℕ → Bool) (w : Tensors) : Prop where
  pick : ∀ i < depth w, w (i + 1) "wide/words/pick" [(!pick i).toNat] = 0
  quiet : ∀ i < layers, depth w ≤ i → ∀ k ∈ ["q", "k", "o", "down"], w (i + 1) ("mask/wide/" ++ k) [0] = 0
  masks : w 0 "mask/wide_expert" [0] = 1 ∧ w 0 "mask/wide_group" [0] = 1
  rule : ∀ i < depth w, ∀ r < 8, w (i + 1) "wide/words/rule" [7, r] = 0
  times : let v := broadParts.seen w; ∀ i < depth w, (∀ g < (denseMask (i + 1)).live v, Canon (v (i + 1) "words/times" [g])) ∧ ∀ g < groupMask.live v, Canon (v (i + 1) "words/routed_times" [g])
local notation "Sh" => Narrow.Shows (tools D) w X σ
local notation "V" => broadParts.seen w
local macro "two_masks" : tactic => `(tactic| exact ⟨by with_unfolding_all rfl, rfl⟩)
section
variable (a : spotAt (kit D) p = some S) (k : (S.keys = [key] ∧ S.dealt = false) ∧ S.limbs = false)
include a k
theorem row_shows {n} {f : ℕ → ℤ} (h : Lit w S ∧ shapeOf S (real w) = [n] ∧ ∀ x < n, f x = entryAt w S key [x]) (first : First w σ o S .parts := by one_mask) (l : Leads w lead := by exact nofun) : Sh o (arrayed (kit D) p lead) (array n f) :=
  array_shows a h.1.1 (covers k.1) (h.2.1 ▸ array_congr (shape := [n]) (f := (f <| ·.headD 0)) fun | _, .cons x .nil => h.2.2 _ x) first l (by simp [k]) k.2
theorem rows_shows {n m} {f : Mat ℤ} (h : Lit w S ∧ shapeOf S (real w) = [n, m] ∧ ∀ x < n, ∀ y < m, f x y = entryAt w S key [x, y]) (first : First w σ o S .parts := by one_mask) : Sh o (arrayed (kit D) p) (array₂ n m f) :=
  array_shows a h.1.1 (covers k.1) (h.2.1 ▸ array_congr (shape := [n, m]) (f := fun T => f (T.headD 0) (T.getD 1 0)) fun | _, .cons x (.cons y .nil) => h.2.2 _ x _ y) first nofun (by simp [k]) k.2
theorem cube_shows {n m r} {f : Cube ℤ} (h : Lit w S ∧ shapeOf S (real w) = [n, m, r] ∧ ∀ x < n, ∀ y < m, ∀ z < r, f x y z = entryAt w S key [x, y, z]) (first : First w σ o S .parts := by one_mask) (l : Leads w lead := by exact nofun) :
    Sh o (arrayed (kit D) p lead) (array₃ n m r f) :=
  array_shows a h.1.1 (covers k.1) (h.2.1 ▸ array_congr (shape := [n, m, r]) (f := fun T => f (T.headD 0) (T.getD 1 0) (T.getD 2 0)) fun | _, .cons x (.cons y (.cons z .nil)) => h.2.2 _ x _ y _ z) first l (by simp [k]) k.2
omit k in
theorem scale_shows {n} {f : ℕ → ℤ} (h : Lit w S ∧ shapeOf S (real w) = [n] ∧ ∀ x < n, f x = entryAt w S (S.keys.headD "") [x]) (c : ∀ j < n, Canon (f j)) (first : First w σ o S .parts := by one_mask) (l : Leads w lead := by exact nofun)
    (k : S.keys = [S.keys.headD ""] ∧ S.limbs = false ∧ S.least = 0 ∧ S.dealt = false := by exact ⟨rfl, rfl, rfl, rfl⟩) : Sh o (scaled (kit D) p lead) (array n fun j => 96 / (1 + f j)) :=
  scaled_shows a h.1.1 (covers ⟨k.1, k.2.2.2⟩) h.2.1 (array_congr (shape := [n]) (f := fun T => 96 / (1 + f (T.headD 0))) fun | _, .cons x .nil => congrArg (fun y : ℤ => 96 / (1 + y)) (h.2.2 _ x)) (fun j x => (h.2.2 j x ▸ c j x :)) first l k.2
end
theorem word_shows {bits} (a : spotAt (kit D) (at' i key) = some (oneWord i ("wide/ints/" ++ key) bits)) (s : Conditions.IsSingle (V i) key bits)
    (k : Allow.WideEq.Still ("ints/" ++ key) ∧ Allow.WideEq.Still ("ints/" ++ (key ++ "/low")) ∧ Allow.WideEq.Still ("ints/" ++ (key ++ "/high")) := by decide +kernel) : Sh o (one (kit D) i key) (.int (KL.Ints.word (V i) ("words/" ++ key))) := one_shows a (by
  rw [Allow.WideShared.single_word s]; have := s.2.2; rw [seen_own _ _ _ k.1, seen_own _ _ _ k.2.1, seen_own _ _ _ k.2.2] at this
  have j (x : String) : "wide/" ++ ("ints/" ++ x) = "wide/ints/" ++ x := by rw [← String.append_assoc]; rfl
  simpa only [j, ← String.append_assoc] using this)
theorem atLeast_shows {m : Mask} {n : ℕ} (k : Kept w m) (g : 0 < m.grain ∧ m.grain ≤ m.axis.top + 1) (e : n = if m.live w = 0 then m.grain else m.live w) : Sh o (atLeast m) (.int n) := by
  have := atLeast_is (D := D) (held := default) k g e; generalize z : Value.int n = t at this; cases this; exact .count ‹_› rfl
theorem rule_shows {f : List ℕ → ℤ} (a : spotAt (kit D) p = some { layer := i, keys := [key], least := 0, most := 2 ^ 38 - 1, axes := [Levers.masked [] [KL.Ints.eight], Levers.masked [] [Broad.rank]] }) (h : ∀ l, f l = w i key l) (z : ∀ r < 8, w i key [7, r] = 0) :
    Sh o (pinned (kit D) p (some .parts) [] ruled) (array₂ 7 8 ⟨7, fun k => ⟨8, (f [k, ·])⟩⟩) := pinned_shows a nofun fun _ s _ b c => by
  obtain rfl : f = w i key := funext h; change Admits σ s (.array [7, 8] (w i key)) at c
  by_cases e : (s.spread [7, 8]).items = []
  · unfold valueOf ruled; rw [e]; dsimp only; rw [if_neg]; rfl; exact fun k => absurd (congrArg (fun x : Value => x.items.length) k.2.2.2) (show ¬(1 = 8) by decide)
  have rows : List.Forall₂ (Admits σ) (s.spread [7, 8]).items (Value.array [7, 8] (w i key)).items := by
    unfold Value.spread at e ⊢; split
    · rw [← array_congr (array_all c)]; exact List.forall₂_same.2 (List.forall_mem_map.2 fun _ _ => admits_array)
    cases s <;> try exact absurd rfl e
    exacts [by cases ‹Dsl.Atom› <;> first | exact absurd rfl e | simp_all, by rw [Admits] at c; obtain ⟨_, y, c⟩ := c; rw [y]; exact items_admit c]
  refine value_good (List.forall_mem_nil _) (covers ⟨rfl, rfl⟩) nofun rfl (by one_mask) b nofun fun _ _ _ _ _ => ?_
  refine (show Value.array [8, 8] (w i key) = _ from array_congr fun | _, .cons _ (.cons _ .nil) => rfl) ▸ ?_
  refine of_items (List.rel_append rows (.cons ?_ .nil) : List.Forall₂ _ _ (_ ++ [.array [8] fun T => w i key (7 :: T)]))
  rw [← array_congr (shape := [8]) (f := fun T => w i key (7 :: T)) (g := 0) fun | _, .cons x .nil => z _ x]; exact admits_array
theorem mask_shows {n} (pos : 0 < shortest) (far : ∀ d < Reach.spans, ∀ e < 64, w i "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0) :
    Sh o (mask i) (if min n (32 * Reach.spans) = 32 * Reach.spans then .word "causal" else .node "window" [("length", .int (min n (32 * Reach.spans) : ℕ))]) := by
  have at' {u g d k} (c : Cousins u w) (hd : d < 32 * Reach.spans) (e : (k : ℕ) = if n ≤ d then beyond.toNat else 0) : (loses i g d k).Met (tools D) u := .inr (by
    simp only [Size.val, List.map, List.prod_cons, List.prod_nil, Nat.cast_one, one_mul, mul_one]
    rw [show ((lost i).at d).val u = u i "wide/words/far" [d / 32, 32 + d % 32] from rfl, c _ _ (by decide +kernel), far _ (by omega) _ (by omega), e]; unfold beyond; split_ifs <;> omega)
  have within {g path a b} (r : a ≤ n ∧ n ≤ b) : match window i g path a b with | .error e => e.1 = true | .ok l => ∀ u, Cousins u w → On u g → ∀ x ∈ l, x.Met (tools D) u := by
    unfold window; by_cases k : shortest ≤ a ∧ a ≤ b ∧ b < 32 * Reach.spans; swap; · rw [if_neg k]; rfl
    rw [if_pos k]; refine fun u c _ => List.forall_mem_append.2 ⟨?_, List.forall_mem_singleton.2 (at' c k.2.2 (if_pos r.2).symm)⟩
    split; exacts [List.forall_mem_singleton.2 (at' c (by omega) (if_neg (by omega)).symm), nofun]
  refine .free fun _ s g path _ a => ?_
  by_cases k : s = .choice (.word "causal") (.node "window" [("length", .upTo shortest (32 * Reach.spans - 1) 1)]); · rw [if_pos k]; exact fun _ _ _ => nofun
  rw [if_neg k]; clear k; revert a; refine fun a => ?_
  suffices ∀ r : Tried, r = _ → (match r with | .error e => e.1 = true | .ok l => ∀ u, Cousins u w → On u g → ∀ x ∈ l, Line.Met (tools D) u x : Prop) from this _ rfl
  intro r e; split at e <;> subst e <;> (try rfl) <;> split_ifs at a with y <;> simp only [Admits, FieldsAdmit, reduceCtorEq, false_and, exists_false, Value.node.injEq, true_and, exists_eq_left', List.cons.injEq, Prod.mk.injEq] at a
  · refine fun u c _ => ?_; split; exacts [List.forall_mem_singleton.2 (at' c (by omega) (if_neg (by omega)).symm), nofun]
  · obtain ⟨_, _, ⟨rfl, -⟩, a, -⟩ := a; have := int_of_isAll a; exact within (by omega)
  · obtain ⟨_, _, ⟨rfl, -⟩, ⟨_, a, r⟩, -⟩ := a; have := int_of_isAll a; exact within (by omega)
theorem biased_shows {k : ℕ} (a : w 0 "mask/d0" [k] = 1) (b : w 0 "wide/words/last" [k] = 1) : Sh o biased (.int k) := .free fun _ s g _ _ c => by
  split <;> rename_i e <;> split at e <;> (try split at e) <;> cases e <;> try first | rfl | exact fun _ _ _ => List.forall_mem_nil _
  obtain rfl := Int.natCast_inj.1 (int_of_isAll c)
  refine fun u y _ => List.forall_mem_cons.2 ⟨.last ?_, List.forall_mem_singleton.2 (.last ?_)⟩ <;> rw [val_not, sub_eq_zero]
  exacts [a.symm.trans (congrFun (y 0 _ (by decide +kernel)) _).symm, b.symm.trans (congrFun (y 0 _ (by decide +kernel)) _).symm]
theorem outer_shows (s : Allow.WideEq.Singles (V i) i) : Sh o (norm (kit D) i "outer") (General.normOf (V i) "outer" true).written := by
  have s q (m : q ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)]) := s q (List.mem_append_left _ m)
  cases i <;> shows
  exacts [word_shows rfl (s _ (.head _)), word_shows rfl (s ("outer_floor", 34) (by simp)), word_shows rfl (s ("gain", 44) (by simp)),
    word_shows (spot_at _) (s _ (.head _)), word_shows (spot_at _) (s ("outer_floor", 34) (by simp)), word_shows (spot_at _) (s ("gain", 44) (by simp))]
variable (L : Live w (i + 1))
include L
theorem Live.word' {q} (m : q ∈ Broad.singles 1) : Sh o (one (kit D) (i + 1) q.1) (.int (KL.Ints.word (V (i + 1)) ("words/" ++ q.1))) :=
  have k : ∀ q ∈ Broad.singles 1, (Allow.WideEq.Still ("ints/" ++ q.1) ∧ Allow.WideEq.Still ("ints/" ++ (q.1 ++ "/low")) ∧ Allow.WideEq.Still ("ints/" ++ (q.1 ++ "/high"))) ∧ (Broad.singles 1).lookup q.1 = some q.2 := by decide +kernel
  word_shows ((spot_at _).trans (by
    have (l : List (String × ℕ)) : (l.map fun q => (q.1, oneWord (i + 1) ("wide/ints/" ++ q.1) q.2)).lookup q.1 = (l.lookup q.1).map (oneWord (i + 1) ("wide/ints/" ++ q.1) ·) := by
      induction l with | nil => rfl | cons a l ih => cases a; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rename_i z; exacts [by rw [beq_iff_eq.1 z]; rfl, rfl]
    simp only [wideSpots, List.lookup_append, this, (k q m).2]; rfl)) (L.words q m) (k q m).1
theorem Live.factor' {x name more ts} (m : x ∈ Broad.normedKinds) (a : ∀ {o}, List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Sh o q.2 r.2) more ts)
    (k : ∀ q ∈ more, Narrow.Still (tools D) w True q.2 := by still (nofun : True → ∀ k ∈ ([] : List String), _)) : let n k := Value.int (KL.Ints.word (V (i + 1)) k)
    Sh o (Wide.factor (kit D) (i + 1) x name more) (if Broad.lit (V (i + 1)) x = 1 then .node name (("eps", n ("words/" ++ x ++ "_eps")) :: ("target", n ("words/" ++ x ++ "_target")) :: ts) else .node "Scale" [("by", n ("words/" ++ "plain_" ++ x))]) := by
  have z := L.switches x (.tail _ m); have y := (letI := shape (i + 1) V; L.facts.normed x m)
  have n {q} (k : q ∈ [("plain_" ++ x, 20), (x ++ "_eps", 90), (x ++ "_target", 60), (x ++ "_root", 46), (x ++ "_factor", 20)]) o := L.word' (D := D) (X := X) (σ := σ) (o := o) (q := q) (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, k⟩)))
  have a1 := n (.head _); have a2 := n (.tail _ (.head _)); have a3 := n (.tail _ (.tail _ (.head _))); dsimp only at a1 a2 a3 ⊢; rw [← String.append_assoc] at a1 a2 a3
  split <;> rename_i u
  · exact left_shows (z.trans u) (node_shows (.cons ⟨rfl, a2 _⟩ (.cons ⟨rfl, a3 _⟩ a))) (by rw [val_not, z, u, sub_self]) (.inr (node_still (List.forall_mem_singleton.2 pinned_still)))
  have u := z.trans (y.resolve_right (u ·.1))
  exact right_shows (by rw [val_not, u, sub_zero]) (node_shows (.cons ⟨rfl, a1 _⟩ .nil)) u (.inr (node_still (List.forall_mem_cons.2 ⟨pinned_still, List.forall_mem_cons.2 ⟨pinned_still, k⟩⟩)))
theorem attention_shows {n} (far : shortest ≤ n ∧ 0 < shortest ∧ ∀ d < Reach.spans, ∀ e < 64, w (i + 1) "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0) {b : Bool} (other' : w (i + 1) "wide/words/pick" [(!b).toNat] = 0)
    (homes : ∀ x h, X.roles.lookup x = some (.home h) → h ≠ General.table b → σ x = .list []) : Sh o (attention (kit D) (i + 1)) (@General.attentionOf (shape (i + 1) V) (V 0) (V (i + 1)) _).written := by
  letI := shape (i + 1) V; have H : General.heads = headMask.live w * 2 := congrArg (· * 2) L.heads.2
  have lit {S : Spot} (u : S.masks = [headMask] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_singleton.2 L.heads.1, by rw [u.2]; nofun⟩
  have count {o} : Sh o Wide.heads (.int General.heads) := count_shows (List.forall_mem_singleton.2 L.heads.1) (by simp [H, mul_comm]) (Nat.mul_pos (Nat.succ_pos _) two_pos)
  have other : Kept w { headMask with axis := @Broad.hB Broad.rooms } := by have k := L.heads.1; exact ⟨by have := k.counts; unfold Counts Mask.live at *; exact this, by have := k.runs; unfold Mask.Runs Mask.live at *; exact this, by have := k.bits; unfold Mask.live at *; exact this⟩
  have see (k) (h : Allow.WideEq.Still k := by decide +kernel) (l) := congrFun (seen_own w (i + 1) k h) l
  have live : ({ headMask with axis := @Broad.hB Broad.rooms } : Mask).live w = headMask.live w := by unfold Mask.live; rfl
  have scale {o x} (m : x ∈ ["q", "k"]) : Sh o (headNorm (kit D) (i + 1) x) ((General.headScale (V (i + 1)) x).written General.heads) ∧ Sh o (arrayed (kit D) (at' (i + 1) x)) (array₂ General.heads 64 (General.byHead 64 (V (i + 1) ("words/" ++ x) [·, ·, ·]))) := by
    rw [General.headScale, apply_ite (General.HeadScale.written _)]
    rcases List.mem_pair.1 m with rfl | rfl <;> refine ⟨L.factor' (by simp) (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)), ?_⟩ <;> refine rows_shows ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ ?_
    exacts [⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/q_weights" (l := _)⟩, ⟨⟨List.forall_mem_cons.2 ⟨L.heads.1, List.forall_mem_singleton.2 other⟩, nofun⟩, by rw [H]; simp [shapeOf, Levers.masked, real, live], fun _ _ _ _ => by simpa [entryAt, spread, digits, index, Levers.masked, real, General.byHead] using see "words/q_together" (l := _)⟩,
      ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/q" (l := _)⟩, ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/k_weights" (l := _)⟩,
      ⟨⟨List.forall_mem_cons.2 ⟨L.heads.1, List.forall_mem_singleton.2 other⟩, nofun⟩, by rw [H]; simp [shapeOf, Levers.masked, real, live], fun _ _ _ _ => by simpa [entryAt, spread, digits, index, Levers.masked, real, General.byHead] using see "words/k_together" (l := _)⟩, ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/k" (l := _)⟩]
  have rope {o j} (e : s!"angles{j}" = General.table b) : Sh o (rope j) (General.rope (V 0) j).written := .once (fun x h r n _ => homes x h r (e ▸ n) ▸ nofun) (by shows <;> exact hidden_shows)
  have no (_ : True) : Shuts w "" 0 [] := nofun
  shows
  · exact count
  · exact count
  · exact (scale (.head _)).1
  · exact (scale (.tail _ (.head _))).1
  · have pick (a) : ((picked (i + 1)).at a).val w = V (i + 1) "words/pick" [a] := (see "words/pick" (l := _)).symm
    have bit (a) (ha : a < 2) : 0 ≤ V (i + 1) "words/pick" [a] ∧ V (i + 1) "words/pick" [a] ≤ 1 := by have := L.facts.ranges (Broad.words "pick" [Broad.angles] 1) (by simp [Broad.ranges]) [a] (by simp [Broad.words]; omega); simpa [Broad.words] using this
    have := bit 0 two_pos; have := bit 1 one_lt_two; have p := L.facts.pick; have s := L.words ("still", 1) (by simp [Broad.singles])
    have e : V (i + 1) "ints/still" [0] = KL.Ints.word (V (i + 1)) "words/still" := s.2.2.trans (Allow.WideShared.single_word s).symm
    rw [seen_own _ _ _ (by decide +kernel)] at e; replace e : (still (i + 1)).val w = _ := e; have := (L.facts.words ("still", 1) (by simp [Broad.singles])).1; change 0 ≤ KL.Ints.word _ "words/still" at this
    have dead j : Narrow.Dead w (Wide.rope j) := Narrow.Still.dead (levers := tools D) (by still no); have none : Narrow.Dead w ("none" : Narrow.View) := Narrow.Still.dead (levers := tools D) atom_still
    replace other' : V (i + 1) "words/pick" [(!b).toNat] = 0 := (see "words/pick" (l := _)).trans other'
    generalize Value.node _ _ = up; show Sh up _ (Option.elim (ite ..) ..); split_ifs with u v
    · obtain rfl : b = false := by cases b; rfl; exact absurd (u.symm.trans other') one_ne_zero
      exact .cases (a := [_]) ((pick 0).trans u) (rope rfl) (List.forall_mem_cons.2 ⟨⟨e.trans (by omega), .inr none⟩, List.forall_mem_singleton.2 ⟨(pick 1).trans (by omega), .inr (dead 1)⟩⟩)
    · obtain rfl : b = true := by cases b; exact absurd (v.symm.trans other') one_ne_zero; rfl
      exact .cases (a := [_, _]) (b := []) ((pick 1).trans v) (rope rfl) (List.forall_mem_cons.2 ⟨⟨e.trans (by omega), .inr none⟩, List.forall_mem_singleton.2 ⟨(pick 0).trans (by omega), .inr (dead 0)⟩⟩)
    exact .cases (a := []) (e.trans (by omega)) .atom (List.forall_mem_cons.2 ⟨⟨(pick 0).trans (by omega), .inr (dead 0)⟩, List.forall_mem_singleton.2 ⟨(pick 1).trans (by omega), .inr (dead 1)⟩⟩)
  · exact (scale (.head _)).2
  · exact (scale (.tail _ (.head _))).2
  · refine rows_shows ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ ?_; exact ⟨lit ⟨rfl, rfl⟩, (congrArg ([·, 2]) H).symm, fun _ _ _ _ => see "words/join" (l := _)⟩
  · have this o := mask_shows (D := D) (X := X) (σ := σ) (o := o) far.2.1 far.2.2
    rw [← General.reach_eq (w := V (i + 1)) (seen_own w (i + 1) "words/far" (by decide +kernel) ▸ far.2.2)] at this
    generalize Value.node _ _ = up; show Sh up _ (Option.elim (ite ..) ..); split_ifs with u <;> simp only [u, if_true, if_false] at this <;> exact this _
  · refine row_shows ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ ?_; exact ⟨lit ⟨rfl, rfl⟩, (congrArg ([·]) H).symm, fun _ _ => see "words/o" (l := _)⟩
  · generalize Value.node _ _ = up; show Sh up _ (.int (ite .. : ℕ)); cases Reach.long <;> exact .atom
  · generalize Value.node _ _ = up; show Sh up _ (General.OutScale.written 10 (ite ..)); rw [apply_ite (General.OutScale.written _)]; exact L.factor' (by simp) (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, L.word' (q := ("aside", 22)) (by decide)⟩ .nil))
  · shows; exacts [L.word' (q := ("inner_eps", 90)) (by decide), L.word' (q := ("inner_floor", 34)) (by decide)]
theorem tiles_shows (lx : Leads w [expertMask]) (lg : Leads w [groupMask]) (least : Least w (broadParts.parts (i + 1)) (broadParts.groups (i + 1))) (rule : ∀ r < 8, w (i + 1) "wide/words/rule" [7, r] = 0)
    (times : (∀ g < (denseMask (i + 1)).live V, Canon (V (i + 1) "words/times" [g])) ∧ ∀ g < groupMask.live V, Canon (V (i + 1) "words/routed_times" [g])) (pos : 0 < (denseMask (i + 1)).live V) : Sh o (tiles (kit D) (i + 1)) (@General.tiledOf (shape (i + 1) V) (V (i + 1))).written := by
  letI := shape (i + 1) V; have gr := L.others _ (.head _); have ex := L.others _ (.tail _ (.head _)); have ch := L.others _ (.tail _ (.tail _ (.head _)))
  have see (k) (h : Allow.WideEq.Still k := by decide +kernel) (l) := congrFun (seen_own w (i + 1) k h) l
  have some {m : Mask} (k : Kept w m) (u : Leads w [m]) : 0 < m.live w := by_contra fun n => one_ne_zero ((u m (.head _)).2.symm.trans ((k.bits 0 (Nat.zero_le _)).trans (if_neg n)))
  have raw' : raw (kit D).broad (denseMask (i + 1)) = [broadParts.parts (i + 1), broadParts.groups (i + 1)] := if_pos L.parted
  have G : Sized.Shape.r + 1 = groupMask.live w := (Nat.sub_add_cancel (gr.2 ▸ some gr.1 lg)).trans gr.2.symm
  have eight : 8 ∣ expertMask.live w := ex.1.counts.2
  have E : General.experts = if expertMask.live w = 0 then 8 else expertMask.live w := by show ite (expertMask.live V - 1 = 0) 8 (expertMask.live V - 1 + 1) = _; rw [← ex.2]; split <;> split <;> omega
  have lit {S : Spot} {m} (k : Kept w m) (u : S.masks = [m] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_singleton.2 k, by rw [u.2]; nofun⟩
  have spot (key : String) (least most) (more : List Var) (m : (key, least, most, more) ∈ [("times", (0 : ℤ), (95 : ℤ), []), ("loudness", 0, 2 ^ 11 - 1, []), ("silu", -2 ^ 24, 2 ^ 24 - 1, [KL.Ints.three, KL.Ints.planeAxis])]) : spotAt (kit D) (at' (i + 1) key) =
      .some { layer := i + 1, keys := ["wide/words/" ++ key], least, most, axes := Levers.masked [broadParts.parts (i + 1), broadParts.groups (i + 1)] :: more.map (Levers.masked [] [·]), joined := true } := by
    rw [spot_at, wideSpots, raw']; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  have both {S : Spot} (u : S.masks = [broadParts.parts (i + 1), broadParts.groups (i + 1)] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_cons.2 ⟨L.tiles.1.1, List.forall_mem_singleton.2 L.tiles.1.2⟩, by rw [u.2]; nofun⟩
  have moved (k) (h : Moves k 0) {g} (lt : g < Sized.Shape.n + 1) (l) : V (i + 1) k (g :: l) = w (i + 1) ("wide/" ++ k) ((64 * (g / (broadParts.groups (i + 1)).live w) + g % (broadParts.groups (i + 1)).live w) :: l) := by
    rw [seen_spot w _ k 0 h (g :: l) (lt.trans_le L.facts.ok.2.1)]; exact congrArg (fun x => w _ _ (x :: l)) (if_pos (lt.trans_eq L.tiles.2))
  have dealt {o} (key : String) (bits : ℕ) (a : spotAt (kit D) (at' (i + 1) key) = .some { layer := i + 1, keys := ["wide/words/" ++ key], least := 0, most := 2 ^ bits - 1, axes := [Levers.masked [expertMask]], dealt := true }) (s : Allow.WideEq.Still ("words/" ++ key)) :
      Sh o (arrayed (kit D) (at' (i + 1) key) [expertMask]) (array General.experts (V (i + 1) ("words/" ++ key) [General.place ·])) := by
    have p := some ex.1 lx; have e : General.experts = expertMask.live w := E.trans (if_neg p.ne'); have z : Broad.Shape.e + 1 = expertMask.live w := (Nat.sub_add_cancel (ex.2 ▸ p)).trans ex.2.symm
    refine array_shows (f := fun T => V (i + 1) ("words/" ++ key) [General.place (T.headD 0)]) a (List.forall_mem_singleton.2 ex.1) (fun T hT => ?_) (by rw [e, ← mul_one (expertMask.live w)]; rfl) (First.few (Nat.le_refl 1)) (l := lx) (deal := fun _ => eight.imp fun _ => congrArg ([·]))
    obtain _ | ⟨x, ⟨⟩⟩ : List.Forall₂ (· < ·) T [expertMask.live w * 1] := hT
    have y := General.place_lt (z ▸ eight) (z ▸ mul_one (expertMask.live w) ▸ x); rw [z] at y
    refine ⟨[_], .cons y.1 .nil, (_, 0), .head _, ?_, (see _ s _).trans (by rw [← String.append_assoc]; rfl)⟩
    simp [Spot.order, Spot.place, shapeOf, Levers.masked, real, General.place, e]; rename_i a; have := Nat.div_add_mod a (expertMask.live w / 8)
    rw [Nat.mod_eq_of_lt y.2.1, show (a % (expertMask.live w / 8) * 8 + a / (expertMask.live w / 8)) / 8 = a % (expertMask.live w / 8) by have := y.2.1; generalize a / _ = q at *; omega, mul_comm]; exact this
  shows
  · exact count_shows (raw' ▸ List.forall_mem_cons.2 ⟨L.tiles.1.1, List.forall_mem_singleton.2 L.tiles.1.2⟩) (L.tiles.2.trans (by rw [raw']; simp)) (Nat.succ_pos _)
  · exact atLeast_shows ex.1 (by decide) E
  · exact atLeast_shows gr.1 (by decide) (by show groupMask.live V - 1 + 1 = ite _ 1 _; rw [← gr.2]; split <;> omega)
  · have z := L.switches _ (.head _); have c : (1 : ℕ) * (grains (chosenMask (i + 1))).val w = _ := ch.1.counts.1; have le : (chosenMask (i + 1)).live w ≤ 8 := Super.Hybrid.live_le _
    refine .count ⟨?_, ⟨Nat.zero_le _, ?_⟩, nofun⟩ rfl <;> show _ <;> simp only [Size.val, List.map, List.prod_cons, List.prod_nil, z, General.tiledOf]
    · rcases L.facts.kind with ⟨-, k⟩ | ⟨-, k⟩ <;> simp only [k]; · simp
      have := L.chosen k; rw [if_true, show Broad.Shape.k + 1 = (chosenMask (i + 1)).live w from (Nat.sub_add_cancel this).trans ch.2.symm, ← c]; simp
    · split; exacts [L.facts.ok.2.2.2.2.2, Nat.zero_le _]
  · have e j (x : j < Sized.Shape.n + 1) := (moved "words/times" (by decide +kernel) x [])
    refine scale_shows (f := (V (i + 1) "words/times" [·])) (spot _ _ _ _ (.head _)) ⟨both ⟨rfl, rfl⟩, (congrArg ([·]) (L.tiles.2.trans (by simp [Levers.masked, real]))).symm, fun _ x => ?_⟩ (fun j x => times.1 j (x.trans_eq (Nat.sub_add_cancel pos))) (least.first (by two_masks))
    exact (e _ x).trans (by simp [entryAt, index, spread, digits, Levers.masked, real, Spot.vars, Parts.groups, Parts.group])
  · refine scale_shows (f := (V (i + 1) "words/routed_times" [·])) ((spot_at _).trans rfl) ?_ (fun j x => times.2 j (x.trans_eq (G.trans gr.2))) (l := lg)
    exact ⟨lit gr.1 ⟨rfl, rfl⟩, (congrArg ([·]) (G.trans (mul_one _).symm)).symm, fun _ _ => see "words/routed_times" (l := _)⟩
  · shows; refine cube_shows (spot _ _ _ _ (.tail _ (.tail _ (.head _)))) ⟨⟨rfl, rfl⟩, rfl⟩ ⟨both ⟨rfl, rfl⟩, (congrArg ([·, 3, 43]) (L.tiles.2.trans (by simp [Levers.masked, real]))).symm, fun _ x _ _ _ _ => ?_⟩ (least.first (by two_masks))
    exact (moved "words/silu" (by decide +kernel) x _).trans (by simp [entryAt, index, spread, digits, Levers.masked, real, Spot.vars, Parts.groups, Parts.group])
  · shows; refine cube_shows ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ ?_ (l := lg)
    exact ⟨lit gr.1 ⟨rfl, rfl⟩, (congrArg ([·, 3, 43]) (G.trans (mul_one _).symm)).symm, fun _ _ _ _ _ _ => see "words/routed_silu" (l := _)⟩
  · refine row_shows (spot _ _ _ _ (.tail _ (.head _))) ⟨⟨rfl, rfl⟩, rfl⟩ ⟨both ⟨rfl, rfl⟩, (congrArg ([·]) (L.tiles.2.trans (by simp [Levers.masked, real]))).symm, fun _ x => ?_⟩ (least.first (by two_masks))
    exact (moved "words/loudness" (by decide +kernel) x _).trans (by simp [entryAt, index, spread, digits, Levers.masked, real, Spot.vars, Parts.groups, Parts.group])
  · refine row_shows ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ ?_ (l := lg)
    exact ⟨lit gr.1 ⟨rfl, rfl⟩, (congrArg ([·]) (G.trans (mul_one _).symm)).symm, fun _ _ => see "words/routed_loudness" (l := _)⟩
  · generalize Value.node _ _ = up; show Sh up _ (General.OutScale.written 8 (ite ..)); rw [apply_ite (General.OutScale.written _)]; exact L.factor' (by simp) (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))
  · shows
    exacts [dealt "bias" 46 ((spot_at _).trans rfl) (by decide +kernel), L.word' (q := ("lift", 46)) (by decide), L.word' (q := ("by_sigmoid", 22)) (by decide), dealt "bonus" 22 ((spot_at _).trans rfl) (by decide +kernel),
      rule_shows ((spot_at _).trans rfl) (fun _ => see "words/rule" (l := _)) rule]
  · exact L.word' (q := ("keep", 22)) (by decide)
  · exact outer_shows L.words
omit L
variable {N : Network General.scheme} {parts : ℕ → ℕ} (s : fulfilled D) (b : Depth.broad) (H : Housed D .wide General.read N parts w)
include s b H
set_option maxHeartbeats 1000000 in
/-- What the format shows of ends and layers. -/
theorem housed_facts : ((∀ i < layers, (switch "wide" (i + 1) "block").val w = if i < depth w then 1 else 0) ∧ Kept w wide ∧ 0 < width w ∧ Allow.WideEq.Singles (V 0) 0 ∧ (General.read w).ends.bias_block < width w / 512) ∧
    ∀ i < depth w, (Live w (i + 1) ∧ 0 < (denseMask (i + 1)).live V) ∧ ∃ n, shortest ≤ n ∧ 0 < shortest ∧ ∀ d < Reach.spans, ∀ e < 64, w (i + 1) "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0 := by
  have c := (of_decide_eq_true (fulfilled.near s (Bool.eq_false_iff.2 fun f => absurd (b.symm.trans (far_parted f).2.1) nofun))).1; have h := H.format.1; have up : family.on 0 w "family" = 1 := H.lit
  have f : Depth.fixed ∧ Depth.parted := by revert b; unfold Depth.broad Depth.fixed Depth.least Depth.parted; split <;> simp_all
  have m' := (both_in c f.1).2.2 b; have k := of_decide_eq_true c; obtain ⟨G, C⟩ := chosen k.2.1 h.1; have g := k.2.2.2.2.2.2.2.2 b
  obtain rfl : broad = G := (C.others _ m').resolve_right fun z => one_ne_zero (up.symm.trans z)
  have T := tidy_seen g.1 (C.tidy _ m'); have deep := deep_seen g.1 C.deep; have R := Broad.solid g.2.1 g.2.2.1 T (h.2 _ m') deep
  have one' {i} (hi : i ≤ layers) : Allow.WideEq.Singles ((broadParts.seen w) i) i := by obtain ⟨U, hU, e, o⟩ : family.Format (broadParts.seen w) := h.2 _ m'; exact e ▸ Allow.WideEq.singles_of hU o hi
  have ct {i m} (hi : i ≤ layers) (x : m ∈ family.masks i) : (∀ y ∈ raw broadParts m, Kept w y) ∧ ((raw broadParts m).map (·.live w)).prod = m.live (broadParts.seen w) :=
    ⟨fun y z => kept_of k.2.1 h.1 (.tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨_, C.mem, List.mem_flatMap.2 ⟨m, x, by rwa [raw, if_pos f.2] at z⟩⟩⟩))), (if_pos f.2 : seen broadParts w = (broadParts.seen w)) ▸ live_raw (fun _ => g.1) hi x⟩
  have own {i m} (hi : i ≤ layers) (x : m ∈ family.masks i) (r : m.inParts broadParts = [m]) : Kept w m ∧ m.live w = m.live (broadParts.seen w) := by simpa [raw, f.2, r] using ct hi x
  have sv (i x) (m : x ∈ "family" :: family.whole :: family.parts.flatMap fun q => q.1 :: q.2) : (switch "wide" i x).val w = family.on i (broadParts.seen w) x := (on_seen g.1 m i).symm
  have wd := kept_of k.2.1 h.1 (m := wide) (.head _)
  have bias := (General.bias_is g.2.1 T (h.2 _ m') ((deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).1; rw [width_seen (w := w) g.1] at bias
  refine ⟨⟨fun i hi => (sv _ "block" (.tail _ (.head _))).trans (deep.2 _ hi), wd, (C.tidy _ m').width.2, one' (Nat.zero_le _), bias⟩, fun i hi => ?_⟩
  have lt := hi.trans_le deep.1; have on : family.on (i + 1) (broadParts.seen w) "block" = 1 := (deep.2 _ lt).trans (if_pos hi); have F := @Broad.Sound.facts (shape _ _) _ _ _ (R.2 _ hi i.succ_ne_zero)
  have need (x m) (y : (x, m) ∈ family.needs (i + 1)) : family.on (i + 1) (broadParts.seen w) x = 1 → 0 < m.live (broadParts.seen w) := T.needs i lt _ y
  have de := ct lt (m := denseMask (i + 1)) (by simp [family]); have hd := own (Nat.zero_le _) (m := headMask) (by simp [family]) rfl
  rw [show raw broadParts (denseMask (i + 1)) = [broadParts.parts (i + 1), broadParts.groups (i + 1)] from if_pos f.2] at de
  have L : Live w (i + 1) := ⟨f.2, F, one' lt, fun x m => (sv _ x (by simp [family] at m ⊢; tauto)).trans (Broad.on_is _), ⟨hd.1, (Nat.sub_add_cancel (need "block" headMask (by simp [family, Broad.whole]) on)).trans hd.2.symm⟩,
    ⟨⟨de.1 _ (.head _), de.1 _ (.tail _ (.head _))⟩, (Nat.sub_add_cancel (need "block" (denseMask (i + 1)) (by simp [family, Broad.whole]) on)).trans (de.2.symm.trans (by simp))⟩,
    List.forall_mem_cons.2 ⟨own (Nat.zero_le _) (by simp [family]) rfl, List.forall_mem_cons.2 ⟨own (Nat.zero_le _) (by simp [family]) rfl, List.forall_mem_singleton.2 (own lt (by simp [family]) rfl)⟩⟩,
    fun z => need "experts" _ (by simp [family, Broad.part]) ((Broad.on_is _).trans z)⟩
  obtain ⟨n, le, far⟩ := (line_placed c f.1 h).2.2 b i lt
  exact ⟨⟨L, need "block" _ (by simp [family, Broad.whole]) on⟩, n, le, by have := of_decide_eq_true f.1; unfold shortest; rcases Reach.is with p | p <;> omega, far⟩
omit s b in
theorem row_is' {A Y} (hi : i < depth w) (e : N.layers[i]? = some [.attention A, .tiledMLP Y]) : Value.list [A.written, Y.written] =
    .list [(@General.attentionOf (shape (i + 1) V) (V 0) (V (i + 1)) _).written, (@General.tiledOf (shape (i + 1) V) (V (i + 1))).written] := by
  have row := congrArg (·[i]?) (Value.list.inj (Prod.mk.inj (List.cons.inj (congrArg (·.fields) H.text)).1).2)
  simp only [General.read, General.readAs, List.getElem?_map, e, List.getElem?_range hi, Option.map_some, Option.some.injEq] at row; exact row.symm
theorem least {A Y} (hi : i < depth w) (e : N.layers[i]? = some [.attention A, .tiledMLP Y]) (h : parts i = partsOf Y.dense_tiles ∨ Depth.budgets ≠ [] ∧ dear Y.dense_tiles) : Least w (broadParts.parts (i + 1)) (broadParts.groups (i + 1)) := by
  have tiles : Y.dense_tiles = (shape (i + 1) V).n + 1 := congrArg (fun x => ((x.entry [1]).field "dense_tiles").number) (row_is' H hi e)
  rw [tiles, ((housed_facts s b H).2 i hi).1.1.tiles.2, ← H.parts i hi _ (.tail _ (.head _))] at h
  simp only [Least, ones, Parts.parts, Parts.groups, Nat.div_one] at h ⊢; exact h
omit s b H
/-- **The lines of a member**, whose tables lie as its text names them. -/
theorem patched {spec : Dsl.Spec} {lines text} {rope : Bool → General.RoPE} (s : fulfilled D) (has : Depth.broad) (tidy : Narrow.tidy (tools D) (hosts D) spec.families) (plain : spec.plainly D)
    (made : compile D spec = .ok lines) (mem : text ∈ spec.families) (is : N.Instantiates text) (forms : ∀ layer ∈ N.layers, ∃ A M, layer = [.attention A, .tiledMLP M] ∧ ∀ R ∈ A.pos, ∃ a, R.written = (rope a).written) :
    ∃ (f : Bool → Bool) (pick : ℕ → Bool), (∀ i A M, N.layers[i]? = some [.attention A, .tiledMLP M] → ∀ R ∈ A.pos, R.written = (rope (f (pick i))).written) ∧ ∀ w parts, Housed D .wide General.read N parts w → More pick w →
      (∀ i A M, N.layers[i]? = some [.attention A, .tiledMLP M] → parts i = partsOf M.dense_tiles ∨ Depth.budgets ≠ [] ∧ dear M.dense_tiles) → Patched D lines w := by
  obtain ⟨j, mem, -, tabled⟩ := plainly_ok plain mem; obtain ⟨⟨scheme, -⟩, σ, a, b', -⟩ := is
  obtain ⟨φ, pick, t, among, deep', each⟩ := General.picks (tabled scheme) a forms
  refine ⟨φ, pick, fun i A M e => (each i A M e).1, fun w parts H M few => patched_of (who := .wide) (σ := σ) (n := depth w) tidy made has mem scheme ?_ H.others H.tiny⟩
  obtain ⟨⟨val, wd, pos, one, bias⟩, live⟩ := housed_facts s has H
  rw [← (List.cons.inj (congrArg (·.fields) H.text)).2, ← H.deep] at b'; rw [← H.deep] at deep'
  refine host_shows H.lit val (fun i hi z => place_still fun _ => M.quiet i hi (not_lt.1 z)) ⟨t, among, deep', fun i hi => ?_⟩ b' ?_; swap
  · refine List.forall_mem_append.2 ⟨ends_show H.format wd pos ⟨rfl, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨_, rfl, by shows; exact outer_shows one⟩,
      List.forall_mem_cons.2 ⟨⟨_, rfl, biased_shows ?_ ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, by shows; exact gain_shows⟩⟩⟩⟩
    · have := width_le w; generalize (General.read w).ends.bias_block = n at bias; exact (wd.bits n (by show 512 * n ≤ 8191; omega)).trans (if_pos (by show 512 * n < width w; omega))
    · have := List.findIdx_getElem (w := bias.trans_eq List.length_range.symm); rw [List.getElem_range, decide_eq_true_eq] at this
      exact (congrFun (seen_own w 0 "words/last" (by decide +kernel)) _).symm.trans this
  obtain ⟨A, Y, e, -⟩ := forms _ (List.getElem_mem (H.deep ▸ hi)); replace e := (List.getElem?_eq_getElem _).trans (congrArg some e); obtain ⟨-, τ, words, homes, z⟩ := each i A Y e
  obtain ⟨⟨L, some⟩, n, far⟩ := live i hi; rw [row_is' H hi e] at z
  exact ⟨τ, _, words, z, list_shows (.cons (attention_shows L far (M.pick i hi) homes) (.cons (tiles_shows L (List.forall_mem_singleton.2 ⟨by decide +kernel, M.masks.1⟩) (List.forall_mem_singleton.2 ⟨by decide +kernel, M.masks.2⟩)
    (least s has H hi e (few i A Y e)) (M.rule i hi) (M.times i hi) some) .nil)) ⟨_, _, rfl⟩⟩
end KL.Menu.Views.Wide
