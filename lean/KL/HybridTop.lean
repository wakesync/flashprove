-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridTop.lean: Super's kinds pay a family's debts for soundness. -/
import KL.HybridOnce
import KL.HybridMambaOne
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron (Has In row tok cell)
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {L : Starts} {w : Tensors}
theorem parts_one [Shape] [Bytes] [Reach] [Fold] {D F} (sub : MambaRules.data B ⊆ D) : ∀ P ∈ parts B i, ∀ t ∈ P.tabs, t.One D F := by
  have r {j p C c o} (h : Cut.main C) (x : c ≠ cell j (p ++ "rest") ∧ o ≠ cell j (p ++ "rest") := by simp [cell]) : ((site j p C c o).rest B).One D F := rest_one (site_ok h).1 x
  have m {i l κ f} t ht : Tab.One t D F := fun W W' e he p p' => MambaRules.one (i := l) (κ := κ) (finer := f) (S := after B i) (.head _) t ht W W' e he (p.mono sub) (p'.mono sub)
  cases i <;> simp only [parts, mixerPart, List.forall_mem_cons]
  exacts [⟨⟨r mains.2.1, nofun⟩, nofun⟩, ⟨nofun, fun t h => m (κ := 0) (f := true) t (List.mem_append_left _ h), ⟨r mains.2.1, fun t h => m t (List.mem_append_right _ h)⟩, ⟨r mains.1, fun t h => m t (List.mem_append_right _ h)⟩,
    ⟨r mains.2.1, AttentionRules.one (.tail _ (.head _))⟩, ⟨r mains.2.2, ExpertRules.one (.tail _ (.head _))⟩, nofun⟩]
variable [Menu.Depth]
theorem form_is (r : Row) (c) {j} (hj : j ≤ 2) : (family.features.getD j (0, [])).of (r.code c) = r.feature streamCode j c := by
  interval_cases j <;> simp [family, formOf, Menu.Form.of, Row.feature, streamCode, Code.form, weigh]
/-- A kind is off, or its masks are live. -/
theorem kind_is (T : family.Tidy w) (P : once.Passes [] w) (hi : i ≤ Menu.layers) {Q} (m : Q ∈ roomy B i) : (under i Q.kind).switch = switch i Q.kind ∧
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
variable (c : checked B) (T : family.Tidy W.weights) (P : once.Passes [] W.weights)
include c T P in
theorem live_hold (hi : i ≤ Menu.layers) (h : (family.rules B i).Hold W) : ∀ Q ∈ live W.weights B i, lit W.weights i Q.kind → Q.rules.Hold W := parts_to ▸ List.forall_mem_map.2 fun Q m u => by
  obtain ⟨s, k⟩ := kind_is T P hi m
  have k := k.resolve_left ((of_decide_eq_true u).trans_ne one_ne_zero)
  exact Q.to_rules _ ▸ Masks.hold (k.2 W rfl) (fun _ _ => s ▸ k.1) (of_decide_eq_true (((of_decide_eq_true c).1.1 i hi).1 Q m).1).1 ((h.of_all (List.mem_map_of_mem m)).of_all (.head _))
include T in
theorem formed (hi : i ≤ Menu.layers) (S : family.Streamed B W) : letI := shapeOf W.weights; Formed (cell i "stream") (after B i) B W := fun e he => by
  letI := shapeOf W.weights
  have l : e d < Menu.width W.weights := width_is T ▸ Nat.lt_succ_of_le (he d); have b3 : e (byte 3) ≤ 2 := he _
  obtain ⟨b, x, f⟩ := S i hi _ ((he.update (v := Menu.channel) ((he d).trans fits.1)).update (v := Ints.three) b3)
  rw [show (Menu.stream B i).bits W _ = (⟨cell i "stream", tok B [d]⟩ : Cell).bits W e from funext fun _ => by simp [Menu.stream, Cell.bits, cell], if_pos (by simpa using l)] at x f
  replace b : Bits ((⟨cell i "stream", tok B [d]⟩ : Cell).bits W e) 14 := by simpa [Menu.stream, Cell.bits, cell, Bits] using b
  refine ⟨⟨b, ?_⟩, Eq.trans (by simp [Menu.features, Source.features, Source.name, after]) (f.trans (Eq.trans ?_ (forms_val (r := ⟨fun _ => _, 0, 0, 0⟩) (c := 0) streamCode_ok b rfl (Nat.lt_succ_of_le b3)).symm))⟩
  · have k (j) (hj : j < 14) := b.bit_spell (first := 0) hj
    refine Eq.trans (by simp [Menu.x, Source.x, Source.name, after]) (x.trans ((congrArg (-8194 + ·) (weigh_congr (first' := 0) _ fun j hj => by simpa using (k j hj).symm)).trans ?_))
    simp [weigh, spell, family, List.range_succ, sum_range_succ]; ring
  rw [update_self]; exact form_is ⟨fun _ => _, 0, 0, 0⟩ 0 b3
theorem first_forced [Shape] [Bytes] [Reach] [Fold] (has : Has B a s n) (small : ∀ n l, 2 * |W n l| < prime) (G : Whole W.weights) (f : Formed (cell 0 "stream") (after B 0) B W) (hold : ∀ Q ∈ parts B 0, Q.rules.Hold W) {u : ℕ → ℕ → ℤ}
    (hu : ∀ t < n, ∀ c ≤ 8191, W embedded [a, s, t, c] = u t c ∧ |u t c| ≤ (Menu.most : ℤ)) : let r := stream W.weights u 0
    Carries (after B 0) B W a s n r ∧ ∀ e, In B a s n e → Marking (ofStream (·.marker B) 0) W e (r (row B e)).marker ∧ spell (((attended 0).value B).bits W e) 0 14 = (r (row B e)).code (e d) := by
  have h := hold _ (.head _); have v (f : Site → Ex) (e) : (ofStream f 0).val W e = (f first).val W e := (congrArg (· * _) G.family).trans (one_mul _)
  have q := cut_forces (S := first) (site_ok mains.2.1).1 (V := fun t c => 2 ^ 12 * u t c) (E := firstLeast W.weights) G.grain (fun e (he : In B a s n e) => (f e he.ok).1) small
    (.all (List.forall_mem_cons.2 ⟨(h.of_all (.head _)).of_all (.head _), List.forall_mem_singleton.2 (h.of_all (.tail _ (.head _)))⟩)) (fun _ => rfl) (by have := G.first; omega) fun e he =>
      have x := hu _ he.row _ ((he.ok d).trans fits.1); ⟨by simp [he.card, he.slot, x.1]; rfl, (abs_mul_le le_rfl x.2).trans (by decide)⟩
  exact ⟨carries_of has mains.2.1 f q (v (·.step B)), fun e he => ⟨⟨(v ..).trans (q e he).2.2.2.1, (q e he).2.2.2.2⟩, (q e he).1⟩⟩
theorem tiles : Menu.tileData B = @tileData Menu.Depth.reach (Menu.fold B) B := rfl
theorem now_is (S : Shape) : family.nowEx B i = (if i = 0 then 0 else ofMiddle i (·.marker B)) + ofStream (·.marker B) i := by cases i <;> same_terms
theorem seated (hB : Menu.suits B) : @Seated Menu.Depth.reach B := ⟨hB.tiled, hB.sizes.2.2.1⟩
include c T P in
/-- **The rows are the function's**, up to a layer whose live rules hold. -/
theorem rows (hB : Menu.suits B) (has : Has B a s n) (both : Based (Menu.tileData B ++ family.data B ++ B.layout L) W) {k} (D : family.Deep W.weights k) (S : family.Streamed B W) {u : ℕ → ℕ → ℤ}
    (hu : ∀ t < n, ∀ c ≤ 8191, W embedded [a, s, t, c] = u t c ∧ |u t c| ≤ (Menu.most : ℤ)) : letI := shapeOf W.weights; let o := B.start L a s; let R i t := stream W.weights (fun j => u (o t + j)) i (t - o t)
    ∀ i ≤ k, (∀ j ≤ i, ∀ Q ∈ live W.weights B j, lit W.weights j Q.kind → Q.rules.Hold W) → Carries (after B i) B W a s n (R i) ∧ ∀ e, In B a s n e → let y := caps W.weights (fun j => u (o (row B e) + j)) i (row B e - o (row B e))
      spell (((attended i).value B).bits W e) 0 14 = (R i (row B e)).code (e d) ∧ ((if i = 0 then 0 else ofMiddle i (·.marker B)) + ofStream (·.marker B) i).val W e = y ∧ 0 ≤ y ∧ y < 64 := by
  letI := shapeOf W.weights; letI := Menu.fold B; letI := Menu.Depth.reach; have := hB.folds
  intro o R i hi hold
  have G := (whole_of T P ((D.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).1; have d1 : k ≤ Menu.layers := D.1
  have b : Based (tileData B ++ family.data B) W := tiles ▸ both.mono (List.subset_append_left ..)
  induction i with
  | zero =>
    have q := @first_forced _ _ _ _ _ _ _ (bytesOf W.weights 0) _ _ has both.small G (formed T (by omega) S) (fun Q m => hold 0 le_rfl Q m (List.mem_singleton.1 m ▸ decide_eq_true G.family)) _ hu
    have z : R 0 = stream W.weights u 0 := funext fun t => congrArg (fun j => (across afterNarrow).row streamBox _ fun c => 2 ^ 12 * u j c) (Nat.add_sub_cancel' start_le)
    rw [← z] at q
    exact ⟨q.1, fun e he => have m := (q.2 e he).1; ⟨(q.2 e he).2, (zero_add _).trans m.1, m.2.1, m.2.2.trans_lt (by omega)⟩⟩
  | succ i ih =>
    letI := bytesOf W.weights (i + 1)
    have F := fit_of T P c (show i < Menu.layers by omega) ((D.2 (i + 1) (hi.trans d1)).trans (if_pos hi)); have hL : Lays B L W := ⟨both.mono (List.subset_append_right ..), hB.admits L⟩
    have p := middle_forced has (seated hB) b hL G F (fun _ m => hold _ le_rfl _ (List.mem_of_mem_take m)) (ih (by omega) fun j hj => hold j (by omega)).1
    have q := stream_forced has (seated hB) b hL G F (hold _ le_rfl) (formed T (by omega) S) p.1
    rw [own_eq mixed_congr fun o => stream W.weights (fun r => u (o + r)) i] at p q
    rw [own_eq closed_congr fun o => mixed W.weights (i + 1) (stream W.weights (fun r => u (o + r)) i)] at q
    exact ⟨q.1, fun e he => have m := (q.2 e he).1; have m' := p.2 e he; ⟨(q.2 e he).2, congrArg₂ (· + ·) m'.1 m.1, add_nonneg m'.2.1 m.2.1, (add_le_add m'.2.2 m.2.2).trans_lt (by omega)⟩⟩
theorem forced (hB : Menu.suits B) (c : checked B) : family.Forced B where
  format W b _ h := ⟨W, b, rfl, h⟩
  one L i hi := List.forall_mem_flatMap.2 fun Q m => List.forall_mem_map.2 fun t z => have x := (((of_decide_eq_true c).1.1 i hi).1 Q m).2.2 t z; Masks.one x.1 x.2 fun w ⟨T, P⟩ => by
    obtain ⟨s, k⟩ := kind_is T P hi m
    refine k.imp (fun k W hw _ _ => by subst hw; exact s ▸ k) fun k => ⟨_, fun W hw => ⟨k.2 W hw, fun _ _ => by subst hw; exact s ▸ k.1⟩, ?_⟩
    exact @parts_one B i (shapeOf w) (bytesOf w i) Menu.Depth.reach (Menu.fold B) _ _ (fun x m => by simp [family, m]) _ (parts_to ▸ List.mem_map_of_mem m : _ ∈ live w B i) _ (List.mem_map_of_mem z)
  forces L W u a s n k has both T P D hold S hu e he := by
    intro o v t i hi
    have r := (rows c T P hB has both D S hu i hi fun j hj => live_hold c T P (hj.trans (hi.trans D.1)) (hold j (hj.trans (hi.trans D.1)))).2
    refine ⟨fun l => ?_, now_is (shapeOf W.weights) ▸ (r e he).2, rfl, le_rfl, show (0 : ℤ) < 64 by decide⟩
    have := (r _ (he.update (v := @d (shapeOf W.weights)) (Nat.le_of_lt_succ (l.trans_eq (width_is T).symm)))).1
    rw [Nemotron.row_update (by simp) (by simp), update_self] at this
    exact (congrArg (spell · 0 14) (funext fun _ => by simp [Menu.stream, Cell.bits, cell, Site.value, attended, closing, site])).trans this
  quiet W e T i hi off := by
    refine ⟨?_, rfl⟩
    have v (i k) : (switch i k).val W e = W.weights i (key k) [0] := rfl
    rcases i with _ | i
    · simp [family, ofStream, v, show W.weights 0 (key "family") [0] = 0 from off]
    have s := switches T hi; replace off : W.weights (i + 1) (key "layer") [0] = 0 := off
    simp only [List.forall_mem_cons] at s
    have z : ∀ k ∈ ["narrow", "wide", "attention", "experts"], W.weights (i + 1) (key k) [0] = 0 := by simp; omega
    simp [family, ofStream, ofMiddle, v, z]
end KL.Super.Hybrid
