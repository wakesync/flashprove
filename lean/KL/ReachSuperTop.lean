-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperTop.lean: Super's kinds pay a family's debts for soundness on dealt requests. After HybridTop. -/
import KL.ReachSuperOnce
import KL.ReachSuperLayers
import KL.HybridTop
namespace KL.Super.Hybrid.Far
open Finset Function Spec Super.Axis
open Nemotron (Has row tok cell)
open KL.Reach (Deal Carried At clock seats has_seats clock_lt seats_lt)
open KL.Reach.Deal (time)
variable {W : World} {i ρ n : ℕ} {e : Env} {w : Tensors} [Deal]
theorem parts_one [Shape] [Bytes] [Reach] [Fold] {D F} (sub : Reach.MambaRules.data ⊆ D) : ∀ P ∈ parts i, ∀ t ∈ P.tabs, t.One D F := by
  have r {j p C c o} (h : Cut.main C) (x : c ≠ cell j (p ++ "rest") ∧ o ≠ cell j (p ++ "rest") := by simp [cell]) : ((site j p C c o).rest room).One D F := rest_one (site_ok h).1 x
  have m {l κ f} t ht : Tab.One t D F := fun W W' e he p p' => Reach.MambaRules.one (i := l) (κ := κ) (finer := f) t ht W W' e he (p.mono sub) (p'.mono sub)
  cases i <;> simp only [parts, Hybrid.parts, mixerPart, List.forall_mem_cons]
  exacts [⟨⟨r mains.2.1, nofun⟩, nofun⟩, ⟨nofun, fun t h => m (κ := 0) (f := true) t (List.mem_append_left _ h), ⟨r mains.2.1, fun t h => m t (List.mem_append_right _ h)⟩, ⟨r mains.1, fun t h => m t (List.mem_append_right _ h)⟩,
    ⟨r mains.2.1, AttentionRules.one (.tail _ (.head _))⟩, ⟨r mains.2.2, ExpertRules.one (.tail _ (.head _))⟩, nofun⟩]
variable [Menu.Depth]
/-- A kind is off, or its masks are live. -/
theorem kind_is (T : family.Tidy w) (P : once.Passes [] w) (hi : i ≤ Menu.layers) {Q} (m : Q ∈ roomy i) : (under i Q.kind).switch = switch i Q.kind ∧
    (w i (key Q.kind) [0] = 0 ∨ w i (key Q.kind) [0] = 1 ∧ ∀ W : World, W.weights = w → (under i Q.kind).Lives (topOf w i) W) := by
  have k := List.mem_map_of_mem (f := Part.kind) m
  generalize Q.kind = x at *
  rcases i with _ | i
  · obtain rfl : x = "family" := List.mem_singleton.1 k
    refine ⟨rfl, (T.lead 0 hi).imp_right fun u => ⟨u.1, ?_⟩⟩
    rintro W rfl; exact lives (by simpa [masks, axesOf] using fun _ => T.width)
  have s := switches T hi
  change x ∈ ["layer", "state_space", "narrow", "wide", "attention", "experts"] at k
  exact ⟨if_neg (by revert x; decide), (show w (i + 1) (key x) [0] = 0 ∨ w (i + 1) (key x) [0] = 1 by revert x; simp only [List.forall_mem_cons] at s ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> omega).imp_right fun u => ⟨u, fun _ => lives_of T P hi (.tail _ k) (.inr u)⟩⟩
theorem lifts (T : family.Tidy W.weights) (P : once.Passes [] W.weights) (hi : i ≤ Menu.layers) {Q} (m : Q ∈ roomy i) : (upon i Q.kind).Lifts (under i Q.kind) W := by
  obtain ⟨s, k⟩ := kind_is T P hi m
  unfold upon; split; swap; · exact .refl
  rename_i x; refine Masks.lifts_also (k.imp (fun k _ _ => s ▸ k) fun k => ?_)
  rcases i with _ | i; · rw [List.mem_singleton.1 m] at x; exact absurd x (by decide)
  have s := switches T hi; have u := k.1
  suffices z : _ from List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨all_groups T P hi z, List.forall_mem_singleton.2 (all_groups T P hi z)⟩)
  generalize Q.kind = y at x u; clear k; revert u; revert y; simp only [List.forall_mem_cons] at s ⊢; refine ⟨?_, ?_, ?_, nofun⟩ <;> omega
variable (ok : Deal.ok) (c : checked) (T : family.Tidy W.weights) (P : once.Passes [] W.weights)
include ok c T P in
theorem live_hold (hi : i ≤ Menu.layers) (h : (family.rules room i).Hold W) : ∀ Q ∈ live W.weights i, lit W.weights i Q.kind → Q.rules.Hold W := parts_to ok ▸ List.forall_mem_map.2 fun Q m u => by
  obtain ⟨s, k⟩ := kind_is T P hi m
  have k := k.resolve_left ((of_decide_eq_true u).trans_ne one_ne_zero)
  exact Q.to_rules _ ▸ Masks.hold (k.2 W rfl) (fun _ _ => s ▸ k.1) (of_decide_eq_true (((of_decide_eq_true c).1 i hi).1 Q m).1).1 fun e he => ((lifts T P hi m).at_iff ((of_decide_eq_true c).2.2 i hi Q m).1 he).1 ((h.of_all (List.mem_map_of_mem m)).of_all (.head _) e he)
include T in
theorem formed (hi : i ≤ Menu.layers) (S : family.Streamed room W) : letI := shapeOf W.weights; Formed (cell i "stream") (after room i) room W := fun e he => by
  letI := shapeOf W.weights
  have l : e d < Menu.width W.weights := width_is T ▸ Nat.lt_succ_of_le (he d); have b3 : e (byte 3) ≤ 2 := he _
  obtain ⟨b, x, f⟩ := S i hi _ ((he.update (v := Menu.channel) ((he d).trans fits.1)).update (v := Ints.three) b3)
  rw [show (Menu.stream room i).bits W _ = (⟨cell i "stream", tok room [d]⟩ : Cell).bits W e from funext fun _ => by simp [Menu.stream, Cell.bits, cell], if_pos (by simpa using l)] at x f
  replace b : Bits ((⟨cell i "stream", tok room [d]⟩ : Cell).bits W e) 14 := by simpa [Menu.stream, Cell.bits, cell, Bits] using b
  refine ⟨⟨b, ?_⟩, Eq.trans (by simp [Menu.features, Source.features, Source.name, after]) (f.trans (Eq.trans ?_ (forms_val (r := ⟨fun _ => _, 0, 0, 0⟩) (c := 0) streamCode_ok b rfl (Nat.lt_succ_of_le b3)).symm))⟩
  · have k (j) (hj : j < 14) := b.bit_spell (first := 0) hj
    refine Eq.trans (by simp [Menu.x, Source.x, Source.name, after]) (x.trans ((congrArg (-8194 + ·) (weigh_congr (first' := 0) _ fun j hj => by simpa using (k j hj).symm)).trans ?_))
    simp [weigh, spell, family, Hybrid.family, List.range_succ, sum_range_succ]; ring
  rw [update_self]; exact form_is ⟨fun _ => _, 0, 0, 0⟩ 0 b3
omit [Deal] [Menu.Depth] in
theorem few (w : Tensors) : (@group (shapeOf w)).top ≤ 7 := min_le_right ..
theorem now_is (S : Shape) : family.nowEx room i = (if i = 0 then 0 else ofMiddle i (·.marker room)) + ofStream (·.marker room) i := by cases i <;> same_terms
include ok c T P in
/-- **The rows are the function's**, up to a layer whose live rules hold. -/
theorem rows (hB : Menu.suits room) (both : Based (Menu.tileData room ++ family.data room) W) {k} (D : family.Deep W.weights k) (S : family.Streamed room W) {u : ℕ → ℕ → ℤ}
    (hu : Reach.Fed W Menu.most 8191 ρ n u) : letI := shapeOf W.weights
    ∀ i ≤ k, (∀ j ≤ i, ∀ Q ∈ live W.weights j, lit W.weights j Q.kind → Q.rules.Hold W) → Carried (after room i) W ρ n (stream W.weights u i) ∧ ∀ e, At ρ n e → let y := caps W.weights u i (clock e)
      spell (((attended i).value room).bits W e) 0 14 = (stream W.weights u i (clock e)).code (e d) ∧ ((if i = 0 then 0 else ofMiddle i (·.marker room)) + ofStream (·.marker room) i).val W e = y ∧ 0 ≤ y ∧ y < 64 := by
  letI := shapeOf W.weights; letI := Menu.fold room; letI := Menu.Depth.reach; have := hB.folds
  intro i hi hold
  have G := (whole_of T P ((D.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).1; have d1 : k ≤ Menu.layers := D.1
  have b : Based (tileData room ++ data) W := both
  induction i with
  | zero =>
    have q (a ha s hs x) := @first_forced _ _ _ _ _ _ _ (bytesOf W.weights 0) _ _ (has_seats (a := a) (s := s) (n := n) ha hs) both.small G (formed T (by omega) S)
      (fun Q m => hold 0 le_rfl Q m (List.mem_singleton.1 m ▸ decide_eq_true G.family)) (fun t => u (time a s t)) fun t ht => hu a ha s hs t (seats_lt.1 ht).1 x (seats_lt.1 ht).2
    exact ⟨fun a ha s hs x => (q a ha s hs x).1, fun e he => have z := Reach.place he.ok; have y := (q _ z.1 _ z.2.1 he.request).2 e he.inside; ⟨y.2, (zero_add _).trans y.1.1, y.1.2.1, y.1.2.2.trans_lt (by omega)⟩⟩
  | succ i ih =>
    letI := bytesOf W.weights (i + 1)
    have F := fit_of T P c (show i < Menu.layers by omega) ((D.2 (i + 1) (hi.trans d1)).trans (if_pos hi))
    have p := middle_forced ok (few _) b G F (fun _ m => hold _ le_rfl _ (List.mem_of_mem_take m)) (ih (by omega) fun j hj => hold j (by omega)).1
    have q := stream_forced ok (seated hB) b G F (hold _ le_rfl) (formed T (by omega) S) p.1
    exact ⟨q.1, fun e he => have m := (q.2 e he).1; have m' := p.2 e he; ⟨(q.2 e he).2, congrArg₂ (· + ·) m'.1 m.1, add_nonneg m'.2.1 m.2.1, (add_le_add m'.2.2 m.2.2).trans_lt (by omega)⟩⟩
theorem dealt (ok : Deal.ok) (hB : Menu.suits room) (c : checked) : Reach.Dealt family where
  format W b _ h := ⟨W, b, rfl, h⟩
  one i hi := List.forall_mem_flatMap.2 fun Q m => List.forall_mem_map.2 fun t z => have x := (((of_decide_eq_true c).1 i hi).1 Q m).2.2 t z; have y := ((of_decide_eq_true c).2.2 i hi Q m).2.1 t z; Masks.Lifts.one y.1 y.2 x.2 (fun _ f => lifts f.1 f.2 hi m) <| Masks.one x.1 x.2 fun w ⟨T, P⟩ => by
    obtain ⟨s, k⟩ := kind_is T P hi m
    refine k.imp (fun k W hw _ _ => by subst hw; exact s ▸ k) fun k => ⟨_, fun W hw => ⟨k.2 W hw, fun _ _ => by subst hw; exact s ▸ k.1⟩, ?_⟩
    exact @parts_one i _ (shapeOf w) (bytesOf w i) Menu.Depth.reach (Menu.fold room) _ _ (fun x m => by simp [family, m]) _ (parts_to ok ▸ List.mem_map_of_mem m : _ ∈ live w i) _ (List.mem_map_of_mem z)
  forces W u ρ n k both T P D hold S hu e he := by
    intro t i hi
    have r := (rows ok c T P hB both D S hu i hi fun j hj => live_hold ok c T P (hj.trans (hi.trans D.1)) (hold j (hj.trans (hi.trans D.1)))).2
    refine ⟨fun l => ?_, now_is (shapeOf W.weights) ▸ (r e he).2, rfl, le_rfl, show (0 : ℤ) < 64 by decide⟩
    have := (r _ (he.update (v := @d (shapeOf W.weights)) (Nat.le_of_lt_succ (l.trans_eq (width_is T).symm)))).1
    rw [Reach.clock_update (by simp), update_self] at this
    exact (congrArg (spell · 0 14) (funext fun _ => by simp [Menu.stream, Cell.bits, cell, Site.value, attended, closing, site])).trans this
  quiet W e T i hi off := by
    refine ⟨?_, rfl⟩
    have v (i k) : (switch i k).val W e = W.weights i (key k) [0] := rfl
    rcases i with _ | i
    · simp [family, Hybrid.family, ofStream, v, show W.weights 0 (key "family") [0] = 0 from off]
    have s := switches T hi; replace off : W.weights (i + 1) (key "layer") [0] = 0 := off
    simp only [List.forall_mem_cons] at s
    have z : ∀ k ∈ ["narrow", "wide", "attention", "experts"], W.weights (i + 1) (key k) [0] = 0 := by simp; omega
    simp [family, Hybrid.family, ofStream, ofMiddle, v, z]
end KL.Super.Hybrid.Far
