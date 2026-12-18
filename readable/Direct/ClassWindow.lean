-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Windows and tables of angles are held to the common rules. -/
import Direct.ClassPlain
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model
open KL.Spec hiding ahead
open KL (Var Env Ok)
open KL.Menu (windowed spanBefore placeBefore keyBefore keyLow anySpan ahead both' spun turnRooms)
open KL.Wide (apart keysApart)
open KL.Nemotron (each)
open Format (limbsFor)
local notation "𝔽" => Direct.F
theorem val_ahead {k u v x W e} (ne : u.name ≠ v.name) (le : k + u.top ≤ v.top) (he : Ok e) : (ahead k u v x).val W e = x.val W (update e v (k + e u)) := by
  have := he u; simp [ahead, KL.Aff.val, KL.var, KL.shift, ne, show k + e u < v.top + 1 by omega]
theorem passes_plain {R : Rules} {W} (r : R.reads [] []) (b : Based [] W) : R.Passes [] W.weights ↔ R.Hold W := by
  simpa [Group.Some, Group.Met, Twin, Rules.Passes, and_assoc] using Group.some_iff (g := { core := R }) (by simpa [Group.ok]) rfl b nofun
theorem windowed_iff [d : KL.Menu.Depth] (p : d.parted) {W j} (b : Based [] W) :
    (@windowed d.reach (@KL.Menu.shortest d.reach _) j).Passes [] W.weights ↔ (@windowed d.reach 1024 j).Hold W := by
  have : d.least = 1024 := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases p
  rw [passes_plain rfl b]; unfold KL.Menu.shortest; rw [this, min_eq_left (by generalize d.reach = R; obtain ⟨_ | _⟩ := R <;> decide)]
variable [Setting] [Outline] [Stating] [R : KL.Spec.Reach] {N : Knows} {D : Dict}
theorem says_window {far : Tensor.V} {j} (G : far.Good) (ax : far.axes = [axis "spans_apart" Reach.spans, axis "keys_apart" 64]) (val : ∀ θ W, N θ W → ∀ η, InRange η →
    far.val θ η = W ⟨.weight, j, "wide/words/far"⟩ (far.axes.map η)) : Says N (Scope.window.V far) (windowed 1024 j).Hold := by
  let d := axis "spans_apart" Reach.spans; let x := axis "keys_apart" 64
  let D : Dict := [(apart Reach.spans, [d]), (keysApart, [x]), (spanBefore, [axis (d.name ++ "_but_one") (d.size - 1)]),
    (keyBefore, [axis (x.name ++ "_but_one") (x.size - 1)]), (keyLow, [Model.pos])]
  have V : D.Valid := by obtain ⟨_ | _⟩ := R <;> exact ⟨by decide, by decide +kernel, by unfold Bare; decide, by decide⟩
  have big : 32 ≤ Reach.spans := by obtain ⟨_ | _⟩ := R <;> decide
  have all : [_, _, _, _, _] ⊆ D := List.Subset.refl _
  simp only [List.cons_subset] at all; obtain ⟨m1, m2, m3, m4, m5, -⟩ := all
  have h : Seen N D far fun W e => W ⟨.weight, j, "wide/words/far"⟩ [e (apart Reach.spans), e keysApart] :=
    ⟨G, fun θ W n η e m => by simp [val θ W n η m.range, ax, m.get m1, m.get m2, d, x]⟩
  have ne : spanBefore ≠ apart Reach.spans := mt (congrArg Var.name) nofun
  rw [Scope.window.V, ax]
  refine .made (h.picked V m2 m4 (by decide)) fun _ a => .made (h.picked V m2 m4 (by decide)) fun _ b => .made (h.picked V m2 m5 (by decide)) fun _ c =>
    .made (c.picked V m1 m3 ne) fun _ c => .made (h.picked V m2 m5 (by decide)) fun _ y => .made (y.picked V m1 m3 ne) fun _ y => ?_
  have z := (h.fix V m1 (k := 31) (by simp; omega)).fix V m2 (k := 63) le_rfl
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine (Adds.next (Seen.zero V (by seen_plain)).1 <| .next (Seen.zero V (by seen_plain)).1 <| .next (Seen.zero V (by seen_plain)).1 <| .next (z.zero V).1 (.pure trivial)).congr fun _ W _ => ?_
  simp only [windowed, zeros_hold, List.forall_mem_cons, Nought]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (by simp)))) <;> refine forall₂_congr fun e he => ?_ <;>
    simp [val_ahead (k := 1) (u := keyBefore) (v := keysApart) nofun le_rfl he, val_ahead (k := 32) (u := keyLow) (v := keysApart) nofun le_rfl he,
      val_ahead (k := 1) (u := spanBefore) (v := apart Reach.spans) nofun (by simp; omega) he, KL.Ints.weight, KL.Menu.beyond, Scope.scores]

/-- The rules on a table of angles, but for ranges. -/
def Turning (h : String) (vs : List Var) (W : KL.Spec.World) : Prop := let B := both' h vs "within_" [.num 0]
  (∀ a ∈ [B.1 * (B.1 - KL.Ints.pow2 46), B.2, (both' h vs "span_" [.num 0]).2], Nought a W) ∧ ∀ q ∈ turnRooms h vs, Roomy q W
def SeenTwo (N : Knows) (D : Dict) (l : List Tensor.V) (x : KL.Spec.Ex × KL.Spec.Ex) : Prop :=
  ∃ a b, l = [a, b] ∧ Seen N D a (x.1.val ·) ∧ Seen N D b (x.2.val ·)
theorem makes_two {f : String → V Tensor.V} {h vs key ixs} (k : ∀ part ∈ ["cos", "sin"], Makes (f part)
    (Seen N D · fun W => (KL.Ints.weight 0 (h ++ "words/" ++ key ++ part) (ixs ++ each vs)).val W)) : Makes (["cos", "sin"].mapM f) (SeenTwo N D · (both' h vs key ixs)) := by
  simp only [List.mapM_cons, List.mapM_nil]
  exact (k _ (.head _)).bind fun _ a => (k _ (.tail _ (.head _))).bind fun _ b => .pure ⟨_, _, rfl, a, b⟩
theorem says_angles {family h before after span vs} (V : D.Valid) (off : ∀ v ∈ vs, v.name ≠ 2 ∧ v.name ≠ 3)
    (m : [(KL.Spec.pos, [Model.pos]), (anySpan, [span]), (placeBefore, [axis "pos_but_one" 31]), (spanBefore, [axis (span.name ++ "_but_one") (span.size - 1)])] ⊆ D)
    (words : ∀ q ∈ [("within_", [Model.pos], [KL.Spec.Ix.on [KL.Spec.pos]]), ("step_", [], []), ("span_", [span], [.on [anySpan]]), ("", [span, Model.pos], [.on [anySpan, KL.Spec.pos]])],
      ∀ part ∈ ["cos", "sin"], Makes (fitted.V s!"model/{family}/{q.1}{part}" (before ++ q.2.1 ++ after))
        (Seen N D · fun W => (KL.Ints.weight 0 (h ++ "words/" ++ q.1 ++ part) (q.2.2 ++ each vs)).val W)) :
    Says N (angles.V family before after span) (Turning h vs) := by
  obtain ⟨m1, m2, m3, m4, -⟩ := show _ ∧ _ ∧ _ ∧ _ ∧ _ by simpa only [List.cons_subset] using m
  have big : 32 ≤ Reach.spans := by obtain ⟨_ | _⟩ := R <;> decide
  have both q m := makes_two (words q m)
  simp only [List.forall_mem_cons] at both; obtain ⟨b1, b2, b3, b4, -⟩ := both
  have same (v : Var) (k : v.name = 2 ∨ v.name = 3) (e : Env) i : vs.map (update e v i) = vs.map e :=
    List.map_congr_left fun u x => update_of_ne (by rintro rfl; have := off u x; omega) ..
  have fix {l key v x k} (m : (v, [x]) ∈ D) (o : v.name = 2 ∨ v.name = 3) (le : k ≤ v.top) (s : SeenTwo N D l (both' h vs key [.on [v]])) :
      SeenTwo N D (l.map (Tensor.fix.V · [x] k)) (both' h vs key [.num k]) := by
    obtain ⟨_, _, rfl, a, b⟩ := s
    exact ⟨_, _, rfl, (a.fix V m le).congr (by simp [both', KL.Ints.weight, same v o]), (b.fix V m le).congr (by simp [both', KL.Ints.weight, same v o])⟩
  have shift {l X v u x β k R C} {g : List Tensor.V → GV β} (m : (v, [x]) ∈ D) (m' : (u, [axis (x.name ++ "_but_one") (x.size - 1)]) ∈ D) (ne : u.name ≠ v.name)
      (le : k + u.top ≤ v.top) (s : SeenTwo N D l X) (t : ∀ l, SeenTwo N D l (ahead k u v X.1, ahead k u v X.2) → Adds N (g l) R C) :
      Adds N ((l.mapM fun y => StateT.lift (StateT.lift (shifted.V y x k))) >>= g) R C := by
    obtain ⟨_, _, rfl, a, b⟩ := s
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    exact .made (a.picked V m m' (mt (congrArg _) ne)) fun _ a => .made (b.picked V m m' (mt (congrArg _) ne)) fun _ b => t _
      ⟨_, _, rfl, a.congr fun _ _ _ _ he => by rw [val_ahead ne le he], b.congr fun _ _ _ _ he => by rw [val_ahead ne le he]⟩
  have low {l key u v} (o : v.name = 2 ∨ v.name = 3) (ne : u.name ≠ v.name) (le : 0 + u.top ≤ v.top)
      (s : SeenTwo N D l (ahead 0 u v (both' h vs key [.on [v]]).1, ahead 0 u v (both' h vs key [.on [v]]).2)) : SeenTwo N D l (both' h vs key [.on [u]]) := by
    obtain ⟨_, _, rfl, a, b⟩ := s
    exact ⟨_, _, rfl, a.congr fun _ _ _ _ he => by simp [val_ahead ne le he, both', KL.Ints.weight, same v o],
      b.congr fun _ _ _ _ he => by simp [val_ahead ne le he, both', KL.Ints.weight, same v o]⟩
  unfold angles.V
  refine .made b1 fun within hw => .made b2 fun step hs => .made b3 fun spans hp => ?_
  extract_lets one z rounded
  have round {a b p A B P} (key us n bits) (e : roundUp bits 7 = 7 * n ∧ 0 < n) (x : SeenTwo N D a A) (y : SeenTwo N D b B) (w : SeenTwo N D p P) :
      Says N (rounded a b p bits) fun W => ∀ q ∈ spun h vs key us n bits A B P, Roomy q W := by
    obtain ⟨_, _, rfl, _, _⟩ := x; obtain ⟨_, _, rfl, _, _⟩ := y; obtain ⟨_, _, rfl, _, _⟩ := w
    simp only [rounded, List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, e.1]
    refine (Adds.next (Seen.spelled V (by seen_plain)) <| .next (Seen.spelled V (by seen_plain)) (.pure trivial)).congr fun _ W _ => ?_
    rw [limbs_pow (by omega), show (7 * n + 6) / 7 = n by omega]
    simp [spun, Roomy, KL.Ints.pow2, mul_comm (2 ^ (7 * n - bits) : 𝔽)]
  have hz := fix m1 (.inr rfl) (k := 1) (by decide) hw; have h0 := fix m1 (.inr rfl) (k := 0) (by decide) hw; have s0 := fix m2 (.inl rfl) (k := 0) (by simp) hp
  refine Adds.congr (Adds.next ?_ <| .next ?_ <| .next ?_ <| shift m1 m3 (k := 0) (by decide) (by decide) hw fun _ a => shift m1 m3 (k := 1) (by decide) (by decide) hw fun _ b =>
    (round "turns/within" [placeBefore] 7 46 (by decide) (low (.inr rfl) (by decide) (by decide) a) hz b).next <|
    (round "turns/step" [] 7 46 (by decide) (fix m1 (.inr rfl) (k := 31) (by decide) hw) hz hs).next <|
    shift m2 m4 (k := 0) (by simp) (by simp; omega) hp fun _ a => shift m2 m4 (k := 1) (by simp) (by simp; omega) hp fun _ b =>
    (round "turns/span" [spanBefore] 7 46 (by decide) (low (.inl rfl) (by simp) (by simp; omega) a) hs b).next <|
    .made b4 fun _ t => round "turns/table" [anySpan, KL.Spec.pos] 11 77 (by decide) hp hw t)
    fun _ W _ => and_congr .rfl (List.forall_mem_cons.trans (and_congr .rfl
    (List.forall_mem_cons.trans (and_congr .rfl ?_)))).symm
  on_goal 4 => simp only [List.append_eq, List.nil_append, List.forall_mem_append, and_assoc]
  all_goals
    obtain ⟨_, _, rfl, -⟩ := hw; obtain ⟨_, _, rfl, -⟩ := hp; obtain ⟨_, _, ⟨⟩, _, _⟩ := hz; obtain ⟨_, _, ⟨⟩, _, _⟩ := h0; obtain ⟨_, _, ⟨⟩, _, _⟩ := s0
    simp only [one, z, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at *
  · exact (Adds.next (Seen.zero V (by seen_plain)).1 <| .next (Seen.zero V (by seen_plain)).1 <| .next (Seen.zero V (by seen_plain)).1 (.pure trivial)).congr (by simp [Nought, KL.Ints.pow2])
  all_goals refine (Seen.spelled V (by seen_plain)).congr fun _ _ _ => ?_; rw [limbs_pow (by decide)]; simp [Roomy, KL.Ints.pow2]
end Readable.Menu.Said
