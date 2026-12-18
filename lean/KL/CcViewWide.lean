-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcViewWide.lean: the view of int_general is the network that the weights hold. -/
import KL.CcViewWideParts
import KL.AllowWideForward
import KL.AllowWideSeen
namespace KL.Menu.Views.Wide
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Spec Narrow Levers Eval
open Dsl (Value)
open Broad (headMask denseMask groupMask expertMask chosenMask family shape)
open Allow.WideEq (seen_own seen_spot Still Moves)
variable [Depth] {D : Llama.Dial} {B : Batch} {w : Tensors} {held : String → Value} {i : ℕ} {S : Spot} {p : Place} {lead : List Mask} {key : String}
local notation "Has" => Narrow.Is (levers D) w held
abbrev entryAt (w : Tensors) (S : Spot) (key : String) (T : List ℕ) : ℤ := w S.layer key (index S (spread (S.axes.map (·.map (real w))) T))
section
variable (a : spotAt (kit D) p = some S) (k : (S.keys = [key] ∧ S.dealt = false) ∧ S.limbs = false)
include a k
theorem row_is {n} {f : ℕ → ℤ} (h : (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → Lit w S ∧ shapeOf S (real w) = [n] ∧ ∀ x < n, f x = entryAt w S key [x]) : Has (arrayed (kit D) p lead) (array n f) :=
  array_is a (fun u => let ⟨L, s, e⟩ := h u; ⟨L, covers k.1, s ▸ array_congr (shape := [n]) (f := (f <| ·.headD 0)) fun | _, .cons x .nil => e _ x⟩) k.2
theorem rows_is {n m} {f : Mat ℤ} (h : (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → Lit w S ∧ shapeOf S (real w) = [n, m] ∧ ∀ x < n, ∀ y < m, f x y = entryAt w S key [x, y]) : Has (arrayed (kit D) p lead) (array₂ n m f) :=
  array_is a (fun u => let ⟨L, s, e⟩ := h u; ⟨L, covers k.1, s ▸ array_congr (shape := [n, m]) (f := fun T => f (T.headD 0) (T.getD 1 0)) fun | _, .cons x (.cons y .nil) => e _ x _ y⟩) k.2
theorem cube_is {n m l} {f : Cube ℤ} (h : (∀ m ∈ lead, ((bits m).at 0).val w ≠ 0) → Lit w S ∧ shapeOf S (real w) = [n, m, l] ∧ ∀ x < n, ∀ y < m, ∀ z < l, f x y z = entryAt w S key [x, y, z]) : Has (arrayed (kit D) p lead) (array₃ n m l f) :=
  array_is a (fun u => let ⟨L, s, e⟩ := h u; ⟨L, covers k.1, s ▸ array_congr (shape := [n, m, l]) (f := fun T => f (T.headD 0) (T.getD 1 0) (T.getD 2 0)) fun | _, .cons x (.cons y (.cons z .nil)) => e _ x _ y _ z⟩) k.2
end
macro "entries" : tactic => `(tactic| (refine node_is ?_; repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ⟨rfl, .atom⟩ ?_ | refine List.Forall₂.cons ⟨rfl, ?_⟩ ?_))
theorem spot_at (key) : spotAt (kit D) (at' (i + 1) key) = (wideSpots (kit D) (i + 1)).lookup key := by
  have skip {F : String} (n : F.toList.head? ≠ some 'w' ∧ F.toList ≠ []) (l : List (String × Spot)) : (l.map fun q => (F ++ q.1, q.2)).lookup ("wide/" ++ key) = none :=
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q _ => bne_iff_ne.2 fun e => by have := congrArg (·.toList.head?) e; revert this n; cases h : F.toList <;> simp [h]; exact fun a b => a b.symm)
  simp only [spotAt, at', spots, Nat.add_one_ne_zero, if_false, List.lookup_append, skip (F := "ints/") (by decide), skip (F := "super/") (by decide), Option.none_or]
  induction wideSpots (kit D) (i + 1) with | nil => rfl | cons q l ih => cases q; simp only [List.map_cons, List.lookup_cons, ih, beq_eq_decide, String.append_right_inj]
local notation "V" => broadParts.seen w
theorem word_is {bits} (a : spotAt (kit D) (at' i key) = some (oneWord i ("wide/ints/" ++ key) bits)) (s : Conditions.IsSingle (V i) key bits)
    (k : Still ("ints/" ++ key) ∧ Still ("ints/" ++ (key ++ "/low")) ∧ Still ("ints/" ++ (key ++ "/high")) := by decide +kernel) : Has (one (kit D) i key) (.int (KL.Ints.word (V i) ("words/" ++ key))) := one_is a fun n _ e => by
  rw [Allow.WideShared.single_word s, ← e]; have := s.2.2; rw [seen_own _ _ _ k.1, seen_own _ _ _ k.2.1, seen_own _ _ _ k.2.2] at this
  have j (x : String) : "wide/" ++ ("ints/" ++ x) = "wide/ints/" ++ x := by rw [← String.append_assoc]; rfl
  simp only [j, ← String.append_assoc] at this; split <;> rename_i u <;> simp only [u, if_true, if_false] at this; exacts [this.symm, by rw [this.1, this.2]; omega]
theorem atLeast_is {m : Mask} {n : ℕ} (k : Kept w m) (g : 0 < m.grain ∧ m.grain ≤ m.axis.top + 1) (e : n = if m.live w = 0 then m.grain else m.live w) : Has (atLeast m) (.int n) := by
  have b : (m.raw (.num 0)).val (ofWeights w) 0 = if m.grain * 0 < m.live w then 1 else 0 := k.bits 0 (Nat.zero_le _)
  have c : m.grain * (grains m).ex.val (ofWeights w) 0 = (m.live w : ℤ) := k.counts.1; have le := Super.Hybrid.live_le (w := w) m; have d := Nat.le_of_dvd (m := m.grain) (n := m.live w)
  refine .count ⟨?_, ?_, fun f u => ⟨by simp [counting, size], fun j pos lt => ?_⟩⟩
  · simp only [Size.val, fromOne, Narrow.Word.val, List.map, List.prod_cons, List.prod_nil, mul_one, Ex.val_sub, Ex.val_add, b, mul_sub, mul_add, c, e]; split <;> split <;> simp <;> omega
  · have := fun x => d x k.counts.2; simp [counting, size, e]; split <;> omega
  cases u; simp only [counting, List.map, List.prod_cons, List.prod_nil, mul_one, one_mul] at lt ⊢; rw [k.bits j (by omega), e]
  have := Nat.mul_le_mul_left m.grain pos; exact if_congr (by split <;> omega) rfl rfl
/-- The eighth row is the frame's. -/
theorem rule_is {f : List ℕ → ℤ} (a : spotAt (kit D) p = some { layer := i, keys := [key], least := 0, most := 2 ^ 38 - 1, axes := [masked [] [KL.Ints.eight], masked [] [Broad.rank]] }) (h : ∀ l, f l = w i key l) :
    Has (pinned (kit D) p (some .parts) [] ruled) (array₂ 7 8 ⟨7, fun k => ⟨8, (f [k, ·])⟩⟩) := pinned_is a fun _ s _ _ _ e P σ => by
  obtain ⟨_, e, -⟩ | ⟨e, -⟩ := laid_of e ⟨nofun, nofun⟩ P rfl (covers ⟨rfl, rfl⟩); · cases e
  replace e : (s.spread [7, 8]).items ++ [.array [8] 0] = (List.range 7).map (fun k => .array [8] fun T => w i key (k :: T)) ++ [.array [8] fun T => w i key (7 :: T)] :=
    (Value.list.inj e).trans (List.range_succ ▸ List.map_append.trans (congrArg₂ _ (List.map_congr_left fun _ _ => array_congr fun | _, .cons _ .nil => rfl) (congrArg ([·]) (array_congr fun | _, .cons _ .nil => rfl))))
  replace e := (List.append_inj' e rfl).1; obtain rfl : f = w i key := funext h
  show Admits σ s (.array [7, 8] (w i key)); unfold Value.spread at e; split at e
  · rw [show Value.array [7, 8] (w i key) = _ from congrArg Value.list e.symm]; exact isAll_array (shape := [7, 8]) fun _ _ => rfl
  unfold Value.items at e; split at e; swap; · cases e
  rw [e]; exact admits_array (shape := [7, 8])
variable (w i) in
/-- What the format shows of a live layer. -/
structure Live : Prop where
  parted : Depth.parted
  facts : @Broad.Facts (shape i V) _ (V 0) (V i)
  words : Allow.WideEq.Singles (V i) i
  switches : ∀ x ∈ "experts" :: Broad.normedKinds, (switch "wide" i x).val w = Broad.lit (V i) x
  heads : Kept w headMask ∧ (shape i V).p + 1 = headMask.live w
  tiles : (Kept w (broadParts.parts i) ∧ Kept w (broadParts.groups i)) ∧ (shape i V).n + 1 = (broadParts.parts i).live w * (broadParts.groups i).live w
  others : ∀ m ∈ [groupMask, expertMask, chosenMask i], Kept w m ∧ m.live w = m.live V
  chosen : Broad.lit (V i) "experts" = 1 → 0 < (chosenMask i).live V
theorem outer_is (s : Allow.WideEq.Singles (V i) i) : Has (norm (kit D) i "outer") (General.normOf (V i) "outer" true).written := by
  have s q (m : q ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)]) := s q (List.mem_append_left _ m)
  cases i <;> entries
  exacts [word_is rfl (s _ (.head _)), word_is rfl (s ("outer_floor", 34) (by simp)), word_is rfl (s ("gain", 44) (by simp)),
    word_is (spot_at _) (s _ (.head _)), word_is (spot_at _) (s ("outer_floor", 34) (by simp)), word_is (spot_at _) (s ("gain", 44) (by simp))]
variable (L : Live w (i + 1))
include L
theorem Live.word {q} (m : q ∈ Broad.singles 1) : Has (one (kit D) (i + 1) q.1) (.int (KL.Ints.word (V (i + 1)) ("words/" ++ q.1))) :=
  have k : ∀ q ∈ Broad.singles 1, (Still ("ints/" ++ q.1) ∧ Still ("ints/" ++ (q.1 ++ "/low")) ∧ Still ("ints/" ++ (q.1 ++ "/high"))) ∧ (Broad.singles 1).lookup q.1 = some q.2 := by decide +kernel
  word_is ((spot_at _).trans (by
    have (l : List (String × ℕ)) : (l.map fun q => (q.1, oneWord (i + 1) ("wide/ints/" ++ q.1) q.2)).lookup q.1 = (l.lookup q.1).map (oneWord (i + 1) ("wide/ints/" ++ q.1) ·) := by
      induction l with | nil => rfl | cons a l ih => cases a; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rename_i z; exacts [by rw [beq_iff_eq.1 z]; rfl, rfl]
    simp only [wideSpots, List.lookup_append, this, (k q m).2]; rfl)) (L.words q m) (k q m).1
theorem Live.factor {x name more ts} (m : x ∈ Broad.normedKinds) (a : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Has q.2 r.2) more ts) : let n k := Value.int (KL.Ints.word (V (i + 1)) k)
    Has (factor (kit D) (i + 1) x name more) (if Broad.lit (V (i + 1)) x = 1 then .node name (("eps", n ("words/" ++ x ++ "_eps")) :: ("target", n ("words/" ++ x ++ "_target")) :: ts) else .node "Scale" [("by", n ("words/" ++ "plain_" ++ x))]) := by
  have z := L.switches x (.tail _ m); have y := (letI := shape (i + 1) V; L.facts.normed x m)
  have n {q} (k : q ∈ [("plain_" ++ x, 20), (x ++ "_eps", 90), (x ++ "_target", 60), (x ++ "_root", 46), (x ++ "_factor", 20)]) := L.word (D := D) (held := held) (q := q) (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, k⟩)))
  have a1 := n (.head _); have a2 := n (.tail _ (.head _)); have a3 := n (.tail _ (.tail _ (.head _))); dsimp only at a1 a2 a3; rw [← String.append_assoc] at a1 a2 a3
  exact either (fun u => ⟨z.trans u, node_is (.cons ⟨rfl, a2⟩ (.cons ⟨rfl, a3⟩ a))⟩) fun u =>
    ⟨by simp only [Narrow.Word.val, Narrow.Word.not, Ex.val_sub] at z ⊢; rw [z, y.resolve_right (u ·.1)]; rfl, node_is (.cons ⟨rfl, a1⟩ .nil)⟩
theorem attention_is {n} (far : shortest ≤ n ∧ 0 < shortest ∧ ∀ d < Reach.spans, ∀ e < 64, w (i + 1) "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0) (turns : ∀ j < 2, held s!"angles{j}" = (General.rope (V 0) j).written) :
    Has (attention (kit D) (i + 1)) (@General.attentionOf (shape (i + 1) V) (V 0) (V (i + 1)) _).written := by
  letI := shape (i + 1) V; have H : General.heads = headMask.live w * 2 := congrArg (· * 2) L.heads.2
  have lit {S : Spot} (u : S.masks = [headMask] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_singleton.2 L.heads.1, by rw [u.2]; nofun⟩
  have count : Has Wide.heads (.int General.heads) := count_is (List.forall_mem_singleton.2 L.heads.1) (by simp [H, mul_comm]) (Nat.mul_pos (Nat.succ_pos _) two_pos)
  have other : Kept w { headMask with axis := @Broad.hB Broad.rooms } := by have k := L.heads.1; exact ⟨by have := k.counts; unfold Counts Mask.live at *; exact this, by have := k.runs; unfold Mask.Runs Mask.live at *; exact this, by have := k.bits; unfold Mask.live at *; exact this⟩
  have see (k) (h : Still k := by decide +kernel) (l) := congrFun (seen_own w (i + 1) k h) l
  have live : ({ headMask with axis := @Broad.hB Broad.rooms } : Mask).live w = headMask.live w := by unfold Mask.live; rfl
  have scale {x} (m : x ∈ ["q", "k"]) : Has (headNorm (kit D) (i + 1) x) ((General.headScale (V (i + 1)) x).written General.heads) ∧ Has (arrayed (kit D) (at' (i + 1) x)) (array₂ General.heads 64 (General.byHead 64 (V (i + 1) ("words/" ++ x) [·, ·, ·]))) := by
    rw [General.headScale, apply_ite (General.HeadScale.written _)]
    rcases List.mem_pair.1 m with rfl | rfl <;> refine ⟨L.factor (by simp) (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)), ?_⟩ <;> refine rows_is ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun _ => ?_
    exacts [⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/q_weights" (l := _)⟩, ⟨⟨List.forall_mem_cons.2 ⟨L.heads.1, List.forall_mem_singleton.2 other⟩, nofun⟩, by rw [H]; simp [shapeOf, masked, real, live], fun _ _ _ _ => by simpa [entryAt, spread, digits, index, masked, real, General.byHead] using see "words/q_together" (l := _)⟩,
      ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/q" (l := _)⟩, ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/k_weights" (l := _)⟩,
      ⟨⟨List.forall_mem_cons.2 ⟨L.heads.1, List.forall_mem_singleton.2 other⟩, nofun⟩, by rw [H]; simp [shapeOf, masked, real, live], fun _ _ _ _ => by simpa [entryAt, spread, digits, index, masked, real, General.byHead] using see "words/k_together" (l := _)⟩, ⟨lit ⟨rfl, rfl⟩, H ▸ rfl, fun _ _ _ _ => see "words/k" (l := _)⟩]
  have rope {j} (lt : j < 2) : Has (rope j) (General.rope (V 0) j).written := turns j lt ▸ .once (turns j lt ▸ by entries <;> exact hidden_is)
  entries
  · exact count
  · exact count
  · exact (scale (.head _)).1
  · exact (scale (.tail _ (.head _))).1
  · have pick (a) : ((picked (i + 1)).at a).val w = V (i + 1) "words/pick" [a] := (see "words/pick" (l := _)).symm
    show Has _ (Option.elim (ite ..) ..); split_ifs with u v
    · exact .cases (.tail _ (.head _)) ((pick 0).trans u) (rope two_pos)
    · exact .cases (.tail _ (.tail _ (.head _))) ((pick 1).trans v) (rope one_lt_two)
    refine .cases (.head _) ?_ .atom
    have b (a) (ha : a < 2) : 0 ≤ V (i + 1) "words/pick" [a] ∧ V (i + 1) "words/pick" [a] ≤ 1 := by have := L.facts.ranges (Broad.words "pick" [Broad.angles] 1) (by simp [Broad.ranges]) [a] (by simp [Broad.words]; omega); simpa [Broad.words] using this
    have := b 0 two_pos; have := b 1 one_lt_two; have p := L.facts.pick; have s := L.words ("still", 1) (by simp [Broad.singles])
    have e : V (i + 1) "ints/still" [0] = KL.Ints.word (V (i + 1)) "words/still" := s.2.2.trans (Allow.WideShared.single_word s).symm
    rw [seen_own _ _ _ (by decide +kernel)] at e; exact e.trans (by omega)
  · exact (scale (.head _)).2
  · exact (scale (.tail _ (.head _))).2
  · refine rows_is ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun _ => ?_; exact ⟨lit ⟨rfl, rfl⟩, (congrArg ([·, 2]) H).symm, fun _ _ _ _ => see "words/join" (l := _)⟩
  · have := mask_is (levers := levers D) (held := held) far.1 far.2.1 far.2.2
    rw [← General.reach_eq (w := V (i + 1)) (seen_own w (i + 1) "words/far" (by decide +kernel) ▸ far.2.2)] at this
    show Has _ (Option.elim (ite ..) ..); split_ifs with u <;> simp only [u, if_true, if_false] at this <;> exact this
  · refine row_is ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun _ => ?_; exact ⟨lit ⟨rfl, rfl⟩, (congrArg ([·]) H).symm, fun _ _ => see "words/o" (l := _)⟩
  · show Has _ (.int (ite .. : ℕ)); cases Reach.long <;> exact .atom
  · show Has _ (General.OutScale.written 10 (ite ..)); rw [apply_ite (General.OutScale.written _)]; exact L.factor (by simp) (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, L.word (q := ("aside", 22)) (by decide)⟩ .nil))
  · entries; exacts [L.word (q := ("inner_eps", 90)) (by decide), L.word (q := ("inner_floor", 34)) (by decide)]
theorem tiles_is : Has (tiles (kit D) (i + 1)) (@General.tiledOf (shape (i + 1) V) (V (i + 1))).written := by
  letI := shape (i + 1) V; have gr := L.others _ (.head _); have ex := L.others _ (.tail _ (.head _)); have ch := L.others _ (.tail _ (.tail _ (.head _)))
  have see (k) (h : Still k := by decide +kernel) (l) := congrFun (seen_own w (i + 1) k h) l
  have some {m : Mask} (k : Kept w m) (u : ∀ x ∈ [m], ((bits x).at 0).val w ≠ 0) : 0 < m.live w := by_contra fun n => u m (.head _) ((k.bits 0 (Nat.zero_le _)).trans (if_neg n))
  have raw' : raw (kit D).broad (denseMask (i + 1)) = [broadParts.parts (i + 1), broadParts.groups (i + 1)] := if_pos L.parted
  have G (u) : Sized.Shape.r + 1 = groupMask.live w := (Nat.sub_add_cancel (gr.2 ▸ some gr.1 u)).trans gr.2.symm
  have eight : 8 ∣ expertMask.live w := ex.1.counts.2
  have E : General.experts = if expertMask.live w = 0 then 8 else expertMask.live w := by show ite (expertMask.live V - 1 = 0) 8 (expertMask.live V - 1 + 1) = _; rw [← ex.2]; split <;> split <;> omega
  have lit {S : Spot} {m} (k : Kept w m) (u : S.masks = [m] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_singleton.2 k, by rw [u.2]; nofun⟩
  have spot (key : String) (least most) (more : List Var) (m : (key, least, most, more) ∈ [("times", (0 : ℤ), (95 : ℤ), []), ("loudness", 0, 2 ^ 11 - 1, []), ("silu", -2 ^ 24, 2 ^ 24 - 1, [KL.Ints.three, KL.Ints.planeAxis])]) : spotAt (kit D) (at' (i + 1) key) =
      .some { layer := i + 1, keys := ["wide/words/" ++ key], least, most, axes := masked [broadParts.parts (i + 1), broadParts.groups (i + 1)] :: more.map (masked [] [·]), joined := true } := by
    rw [spot_at, wideSpots, raw']; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  have both {S : Spot} (u : S.masks = [broadParts.parts (i + 1), broadParts.groups (i + 1)] ∧ S.under = []) : Lit w S := ⟨by rw [u.1]; exact List.forall_mem_cons.2 ⟨L.tiles.1.1, List.forall_mem_singleton.2 L.tiles.1.2⟩, by rw [u.2]; nofun⟩
  have moved (k) (h : Moves k 0) {g} (lt : g < Sized.Shape.n + 1) (l) : V (i + 1) k (g :: l) = w (i + 1) ("wide/" ++ k) ((64 * (g / (broadParts.groups (i + 1)).live w) + g % (broadParts.groups (i + 1)).live w) :: l) := by
    rw [seen_spot w _ k 0 h (g :: l) (lt.trans_le L.facts.ok.2.1)]; exact congrArg (fun x => w _ _ (x :: l)) (if_pos (lt.trans_eq L.tiles.2))
  have dealt (key : String) (bits : ℕ) (a : spotAt (kit D) (at' (i + 1) key) = .some { layer := i + 1, keys := ["wide/words/" ++ key], least := 0, most := 2 ^ bits - 1, axes := [masked [expertMask]], dealt := true }) (s : Still ("words/" ++ key)) :
      Has (arrayed (kit D) (at' (i + 1) key) [expertMask]) (array General.experts (V (i + 1) ("words/" ++ key) [General.place ·])) := array_is (f := fun T => V (i + 1) ("words/" ++ key) [General.place (T.headD 0)]) a fun u => by
    have p := some ex.1 u; have e : General.experts = expertMask.live w := E.trans (if_neg p.ne'); have z : Broad.Shape.e + 1 = expertMask.live w := (Nat.sub_add_cancel (ex.2 ▸ p)).trans ex.2.symm
    refine ⟨lit ex.1 ⟨rfl, rfl⟩, fun T hT => ?_, by rw [e, ← mul_one (expertMask.live w)]; rfl⟩
    obtain _ | ⟨x, ⟨⟩⟩ : List.Forall₂ (· < ·) T [expertMask.live w * 1] := hT
    have y := General.place_lt (z ▸ eight) (z ▸ mul_one (expertMask.live w) ▸ x); rw [z] at y
    refine ⟨[_], .cons y.1 .nil, (_, 0), .head _, ?_, (see _ s _).trans (by rw [← String.append_assoc]; rfl)⟩
    simp [Spot.order, Spot.place, shapeOf, masked, real, General.place, e]; rename_i a; have := Nat.div_add_mod a (expertMask.live w / 8)
    rw [Nat.mod_eq_of_lt y.2.1, show (a % (expertMask.live w / 8) * 8 + a / (expertMask.live w / 8)) / 8 = a % (expertMask.live w / 8) by have := y.2.1; generalize a / _ = q at *; omega, mul_comm]; exact this
  entries
  · exact count_is (raw' ▸ List.forall_mem_cons.2 ⟨L.tiles.1.1, List.forall_mem_singleton.2 L.tiles.1.2⟩) (L.tiles.2.trans (by rw [raw']; simp)) (Nat.succ_pos _)
  · exact atLeast_is ex.1 (by decide) E
  · exact atLeast_is gr.1 (by decide) (by show groupMask.live V - 1 + 1 = ite _ 1 _; rw [← gr.2]; split <;> omega)
  · have z := L.switches _ (.head _); have c : (1 : ℕ) * (grains (chosenMask (i + 1))).val w = _ := ch.1.counts.1; have le : (chosenMask (i + 1)).live w ≤ 8 := Super.Hybrid.live_le _
    refine .count ⟨?_, ⟨Nat.zero_le _, ?_⟩, nofun⟩ <;> show _ <;> simp only [Size.val, List.map, List.prod_cons, List.prod_nil, z, General.tiledOf]
    · rcases L.facts.kind with ⟨-, k⟩ | ⟨-, k⟩ <;> simp only [k]; · simp
      have := L.chosen k; rw [if_true, show Broad.Shape.k + 1 = (chosenMask (i + 1)).live w from (Nat.sub_add_cancel this).trans ch.2.symm, ← c]; simp
    · split; exacts [L.facts.ok.2.2.2.2.2, Nat.zero_le _]
  · refine scaled_is (spot _ _ _ _ (.head _)) fun _ => ⟨both ⟨rfl, rfl⟩, covers ⟨rfl, rfl⟩, (congrArg ([·]) (L.tiles.2.trans (by simp [masked, real]))).symm, array_congr (shape := [_]) (f := fun T => General.scales (V (i + 1)) "" 0 (T.headD 0)) fun | _, .cons x .nil => ?_⟩
    refine congrArg (fun x : ℤ => 96 / (1 + x)) ?_; exact ((moved "words/times" (by decide +kernel) x []).trans (by simp [index, spread, digits, masked, real, Spot.vars, Parts.groups, Parts.group]))
  · refine scaled_is ((spot_at _).trans rfl) fun u => ⟨?_, covers ⟨rfl, rfl⟩, (congrArg ([·]) ((G u).trans (mul_one _).symm)).symm, ?_⟩
    exacts [lit gr.1 ⟨rfl, rfl⟩, array_congr (shape := [_]) (f := fun T => General.scales (V (i + 1)) "routed_" 0 (T.headD 0)) fun | _, .cons _ .nil => congrArg (fun x : ℤ => 96 / (1 + x)) (see "words/routed_times" (l := _))]
  · entries; refine cube_is (spot _ _ _ _ (.tail _ (.tail _ (.head _)))) ⟨⟨rfl, rfl⟩, rfl⟩ fun _ => ⟨both ⟨rfl, rfl⟩, (congrArg ([·, 3, 43]) (L.tiles.2.trans (by simp [masked, real]))).symm, fun _ x _ _ _ _ => ?_⟩
    exact (moved "words/silu" (by decide +kernel) x _).trans (by simp [entryAt, index, spread, digits, masked, real, Spot.vars, Parts.groups, Parts.group])
  · entries; refine cube_is ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun u => ?_
    exact ⟨lit gr.1 ⟨rfl, rfl⟩, (congrArg ([·, 3, 43]) ((G u).trans (mul_one _).symm)).symm, fun _ _ _ _ _ _ => see "words/routed_silu" (l := _)⟩
  · refine row_is (spot _ _ _ _ (.tail _ (.head _))) ⟨⟨rfl, rfl⟩, rfl⟩ fun _ => ⟨both ⟨rfl, rfl⟩, (congrArg ([·]) (L.tiles.2.trans (by simp [masked, real]))).symm, fun _ x => ?_⟩
    exact (moved "words/loudness" (by decide +kernel) x _).trans (by simp [entryAt, index, spread, digits, masked, real, Spot.vars, Parts.groups, Parts.group])
  · refine row_is ((spot_at _).trans rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun u => ?_
    exact ⟨lit gr.1 ⟨rfl, rfl⟩, (congrArg ([·]) ((G u).trans (mul_one _).symm)).symm, fun _ _ => see "words/routed_loudness" (l := _)⟩
  · show Has _ (General.OutScale.written 8 (ite ..)); rw [apply_ite (General.OutScale.written _)]; exact L.factor (by simp) (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))
  · entries
    exacts [dealt "bias" 46 ((spot_at _).trans rfl) (by decide +kernel), L.word (q := ("lift", 46)) (by decide), L.word (q := ("by_sigmoid", 22)) (by decide), dealt "bonus" 22 ((spot_at _).trans rfl) (by decide +kernel),
      rule_is ((spot_at _).trans rfl) fun _ => see "words/rule" (l := _)]
  · exact L.word (q := ("keep", 22)) (by decide)
  · exact outer_is L.words
omit L
set_option maxHeartbeats 1000000 in
/-- **The words hold the network.** -/
theorem hosted (c : checked D B) (b : Depth.broad) (h : (body (families D)).Format w) (up : family.on 0 w "family" = 1) : let N := General.read w
    ∃ held, (host (kit D)).Is (levers D) w held (N.layers.map (.list <| ·.map General.scheme.written)) N.ends.written := by
  have f : Depth.fixed ∧ Depth.parted := by revert b; unfold Depth.broad Depth.fixed Depth.least Depth.parted; split <;> simp_all
  have m' := (both_in c f.1).2.2 b; have k := of_decide_eq_true c; obtain ⟨G, C⟩ := chosen k.2.1 h.1; have g := k.2.2.2.2.2.2.2.2 b
  obtain rfl : broad = G := (C.others _ m').resolve_right fun z => one_ne_zero (up.symm.trans z)
  have T := tidy_seen g.1 (C.tidy _ m'); have deep := deep_seen g.1 C.deep; have R := Broad.solid g.2.1 g.2.2.1 T (h.2 _ m') deep
  have one' {i} (hi : i ≤ layers) : Allow.WideEq.Singles (V i) i := by obtain ⟨U, hU, e, o⟩ : family.Format V := h.2 _ m'; exact e ▸ Allow.WideEq.singles_of hU o hi
  have ct {i m} (hi : i ≤ layers) (x : m ∈ family.masks i) : (∀ y ∈ raw broadParts m, Kept w y) ∧ ((raw broadParts m).map (·.live w)).prod = m.live V :=
    ⟨fun y z => kept_of k.2.1 h.1 (.tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨_, C.mem, List.mem_flatMap.2 ⟨m, x, by rwa [raw, if_pos f.2] at z⟩⟩⟩))), (if_pos f.2 : seen broadParts w = V) ▸ live_raw (fun _ => g.1) hi x⟩
  have own {i m} (hi : i ≤ layers) (x : m ∈ family.masks i) (r : m.inParts broadParts = [m]) : Kept w m ∧ m.live w = m.live V := by simpa [raw, f.2, r] using ct hi x
  have sv (i x) (m : x ∈ "family" :: family.whole :: family.parts.flatMap fun q => q.1 :: q.2) : (switch "wide" i x).val w = family.on i V x := (on_seen g.1 m i).symm
  have wd := kept_of k.2.1 h.1 (m := wide) (.head _)
  obtain ⟨held, e⟩ : ∃ held : String → Value, ∀ j < 2, held s!"angles{j}" = (General.rope (V 0) j).written := ⟨fun x => (General.rope (V 0) (if x = "angles0" then 0 else 1)).written, fun j hj => by interval_cases j <;> rfl⟩
  refine ⟨held, ?_⟩; simp only [General.read, General.readAs, List.map_map]
  refine host_is up ⟨Says.Menu.some_layer C h.1, deep.1⟩ (fun i hi => (sv _ "block" (.tail _ (.head _))).trans (deep.2 _ hi)) (fun i hi => ?_) ?_; swap
  · have last := seen_own w 0 "words/last" (by decide +kernel); have wide := width_seen (w := w) g.1
    have bias := General.bias_is g.2.1 T (h.2 _ m') ((deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _))); rw [wide] at bias
    have bit n (lt : n < 16) : V 0 "live/last" [512 * n + 480] = (if (512 * n + 480) / 32 % 16 = 15 then V 0 "words/last" [(512 * n + 480) / 512] else 0) ∧ Bits (V 0 "words/last" [·]) 16 := by obtain ⟨U, hU, e, o⟩ : family.Format V := h.2 _ m'; exact e ▸ Broad.last_is hU (Broad.shown g.2.1 hU (e ▸ T) o (Nat.zero_le _)) (c := 512 * n + 480) (by omega)
    simp only [General.Ends.written, embeddingAndHead, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, used_is fun _ _ => rfl⟩, ⟨by decide, _, rfl, count_is (List.forall_mem_singleton.2 wd) (by simp; rfl) (C.tidy _ m').width.2⟩, ⟨by decide, _, rfl, .atom⟩,
      ⟨by decide, _, rfl, biased_is (fun n lt y z => ?_) (fun n lt => wd.bits n (by show 512 * n ≤ 8191; omega)) fun n lt => last ▸ (bit n lt).2 n lt⟩, ⟨by decide, _, rfl, by entries; exact outer_is (one' (Nat.zero_le _))⟩, by decide, _, rfl, by entries; exact gain_is⟩
    have : 512 ∣ width w := wd.counts.2
    have := ((bias.2 (512 * n + 480) (by omega)).2 (by rw [(bit n lt).1, if_pos (by omega), last, show (512 * n + 480) / 512 = n by omega]; exact z)).1; exact (show n = (512 * n + 480) / 512 by omega).trans this
  have lt := hi.trans_le deep.1; have on : family.on (i + 1) V "block" = 1 := (deep.2 _ lt).trans (if_pos hi); have F := @Broad.Sound.facts (shape _ _) _ _ _ (R.2 _ hi i.succ_ne_zero)
  have need (x m) (y : (x, m) ∈ family.needs (i + 1)) : family.on (i + 1) V x = 1 → 0 < m.live V := T.needs i lt _ y
  have de := ct lt (m := denseMask (i + 1)) (by simp [family]); have hd := own (Nat.zero_le _) (m := headMask) (by simp [family]) rfl
  rw [show raw broadParts (denseMask (i + 1)) = [broadParts.parts (i + 1), broadParts.groups (i + 1)] from if_pos f.2] at de
  have L : Live w (i + 1) := ⟨f.2, F, one' lt, fun x m => (sv _ x (by simp [family] at m ⊢; tauto)).trans (Broad.on_is _), ⟨hd.1, (Nat.sub_add_cancel (need "block" headMask (by simp [family, Broad.whole]) on)).trans hd.2.symm⟩,
    ⟨⟨de.1 _ (.head _), de.1 _ (.tail _ (.head _))⟩, (Nat.sub_add_cancel (need "block" (denseMask (i + 1)) (by simp [family, Broad.whole]) on)).trans (de.2.symm.trans (by simp))⟩,
    List.forall_mem_cons.2 ⟨own (Nat.zero_le _) (by simp [family]) rfl, List.forall_mem_cons.2 ⟨own (Nat.zero_le _) (by simp [family]) rfl, List.forall_mem_singleton.2 (own lt (by simp [family]) rfl)⟩⟩,
    fun z => need "experts" _ (by simp [family, Broad.part]) ((Broad.on_is _).trans z)⟩
  obtain ⟨n, le, far⟩ := (line_placed c f.1 h).2.2 b i lt
  exact list_is (.cons (attention_is L ⟨le, by have := of_decide_eq_true f.1; unfold shortest; rcases Reach.is with p | p <;> omega, far⟩ e) (.cons (tiles_is L) .nil))
end KL.Menu.Views.Wide
