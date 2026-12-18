-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperLayers.lean: a layer's live kinds force the rows of a request, at any shape. After HybridLayers. -/
import KL.ReachSuperBody
import KL.ReachSuperAttend
import KL.ReachMambaTop
import KL.HybridLayers
namespace KL.Super.Hybrid.Far
open Finset Function Spec Super.Axis
open Nemotron (Has row tok cell laid_at)
open Super.Mamba (last)
open KL.Reach (Deal Carried At clock seats has_seats at_of clock_lt)
open KL.Reach.Deal (time)
variable [Shape] [Deal] {W : World} {i j ρ n : ℕ} {e : Env} {Y old : Source} {r : ℕ → Row} {C : Cut} {p : String} {code : Nm}
def data : Data := ExpertRules.data ++ (Reach.MambaRules.data ++ Deal.data)
omit [Shape] in
theorem dealt_in {D : Data} : D ++ Deal.data ⊆ D ++ data := List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m))⟩
omit [Shape] in
theorem at_in {a s} (q : Deal.request a = ρ) (h : Nemotron.In room a s (seats a s n) e) : At ρ n e ∧ clock e = time a s (row room e) := q ▸ at_of h
/-- A cut pins the rows of the request, slot by slot. -/
theorem ended {u key K} {U : ℕ → ℕ → ℤ} (hC : C.main) (G : Whole W.weights) (f : Formed code Y room W) (small : ∀ n l, 2 * |W n l| < prime) (rest : ((site j p C code (Y.name "x")).rest room).own.Hold W)
    (hold : (ending room i (site j p C code (Y.name "x")) C key old u).Hold W) (h : Carried old W ρ n r) (F : Kept (cutWords key K) (W.weights (256 + i))) (hK : K ≤ 4096)
    (hu : ∀ e, At ρ n e → u.val W e = U (clock e) (e d) ∧ |U (clock e) (e d)| ≤ 2 ^ 55) (step : ∀ e, Y.step.val W e = ((site j p C code (Y.name "x")).step room).val W e) : let R t := add C (W.weights (256 + i)) key (r t) (U t)
    Carried Y W ρ n R ∧ ∀ e, At ρ n e → (site j p C code (Y.name "x")).Pins room W e (R (clock e)) :=
  have q (a ha s hs x) := ending_pins (U := fun t => U (time a s t)) hC G f small rest hold (h a ha s hs x) F hK fun e he => have z := at_in x he; z.2 ▸ hu e z.1
  ⟨fun a ha s hs x => carries_of (has_seats ha hs) hC f (q a ha s hs x) step, fun e he => have z := Reach.place he.ok; q _ z.1 _ z.2.1 he.request e he.inside⟩
variable [Bytes] [Reach] [Fold] [Folds room] (ok : Deal.ok) (hB : Seated room) (few : group.top ≤ 7) (based : Based (tileData room ++ data) W) (G : Whole W.weights) (F : Fit W.weights (i + 1))
include ok few based G F in
theorem middle_forced (hold : ∀ P ∈ (parts (i + 1)).take 4, lit W.weights (i + 1) P.kind → P.rules.Hold W) (h : Carried (after room i) W ρ n r) : let m := mixed W.weights (i + 1) r
    Carried (middle room i) W ρ n m ∧ ∀ e, At ρ n e → Marking (ofMiddle (i + 1) (·.marker room)) W e (if lit W.weights (i + 1) "through" then 0 else (m (clock e)).marker) := by
  obtain ⟨k0, k1, k2, k3, -⟩ := F.kinds
  have z (e) (he : Ok e) := ((hold _ (.head _) k0).of_all (.tail _ (.head _)) e he).zero
  have v (f : Site → Ex) (e) : (ofMiddle (i + 1) f).val W e = if lit W.weights (i + 1) "through" then 0 else (f (mixing (i + 1) (lit W.weights (i + 1) "wide"))).val W e := by
    simp only [ofMiddle, Ex.val_add, Ex.val_mul, F.val "narrow", F.val "wide", k2]; revert k3; cases lit W.weights (i + 1) "through" <;> cases lit W.weights (i + 1) "wide" <;> simp
  have st (e) : (middle room i).step.val W e = _ := congrArg₂ (· + ·) (v (·.step room) e) (congrArg (· * (after room i).step.val W e) (F.val "through" (e := e)))
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, F.val "state_space", F.val "through", k1] at z
  unfold mixed Marking; simp only [v]
  by_cases c : lit W.weights (i + 1) "through" <;> simp only [c, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, zero_mul, one_mul, zero_add, add_zero] at z st k1 k2 ⊢
  · refine ⟨fun a ha s hs q => ?_, by simp⟩
    have has := has_seats (n := n) ha hs; replace h := h a ha s hs q
    refine ⟨has.index1 _ fun e he => ?_, fun {t} ht {c k} hc hk => has.index2 (P := fun t k c => W _ [a, s, t, c, k] = (r (time a s t)).feature _ c k) d (byte 3) (fun e he => ?_) (by simp) t ht k hk c hc, fun e he => st e ▸ h.step e he⟩
    · have x := h.x _ he.row _ (he.ok d)
      exact ⟨eq_of_small (by simpa [Source.x, he.card, he.slot, x.1] using (z e he.ok).1) (based.small ..) (x.2.trans (by norm_num)), x.2⟩
    · exact eq_of_small (by simpa [Source.features, he.card, he.slot, h.feature he.row (he.ok (byte 3)) (he.ok d)] using (z e he.ok).2.1) (based.small ..) ((feature_le streamCode_ok ..).trans (by norm_num))
  have h1 := hold _ (.tail _ (.head _)) k1
  have h2 : (mixerPart i (lit W.weights (i + 1) "wide")).rules.Hold W := by
    cases y : lit W.weights (i + 1) "wide"; exacts [hold _ (.tail _ (.tail _ (.head _))) (k2.trans (by rw [y]; rfl)), hold _ (.tail _ (.tail _ (.tail _ (.head _)))) y]
  have f : Formed (cell (256 + (i + 1)) "middle/stream") (middle room i) room W := fun e he => by
    have b := (laid_at ((h1.of_all (.tail _ (.head _))).of_all (.head _) e he)).1; have := b.spell 0 14
    have y := forms_val (r := ⟨fun _ => _, 0, 0, 0⟩) (c := 0) (v := byte 3) streamCode_ok b rfl (Nat.lt_succ_of_le (he _))
    exact ⟨⟨b, eq_of_small (by simpa [mixing, site, Site.value] using (z e he).1) (based.small ..) (abs_le.2 ⟨by change _ ≤ spell (((mixing (i + 1) true).value room).bits W e) 0 14 - _; omega, by change spell (((mixing (i + 1) true).value room).bits W e) 0 14 - _ ≤ _; omega⟩)⟩,
      eq_of_small (z e he).2.1 (based.small ..) ((congrArg abs y).trans_le ((feature_le streamCode_ok ..).trans (by norm_num)))⟩
  have M := F.mamba c
  have q := ended (U := Mamba.update _ _ r) (mixer_main _) G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (last_words M.2) (by split <;> omega) (fun e he =>
    ⟨Reach.MambaRules.forces ok few (based.mono fun x m => by simp [data, m]) M.1.1 M.1.2 (.all (List.forall_mem_append.2 ⟨fun _ => (h1.of_all (.head _)).of_all, fun _ => ((h1.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))).of_all⟩))
      (.all (List.forall_mem_append.2 ⟨fun _ m => (h2.of_all (.head _)).of_all (.tail _ m), fun _ => ((h2.of_all (.tail _ (.head _))).of_all (.head _)).of_all⟩)) (fun _ => G.least) h he,
      (Mamba.update_le _ _ _ M.1.1 M.1.2 M.2 (he.ok d)).trans (by split <;> omega)⟩) st
  exact ⟨q.1, fun e he => (q.2 e he).2.2.2⟩
include ok hB based G F in
theorem stream_forced (hold : ∀ P ∈ parts (i + 1), lit W.weights (i + 1) P.kind → P.rules.Hold W) (f : Formed (cell (i + 1) "stream") (after room (i + 1)) room W) (h : Carried (middle room i) W ρ n r) : let c := closed W.weights (i + 1) r
    Carried (after room (i + 1)) W ρ n c ∧ ∀ e, At ρ n e → Marking (ofStream (·.marker room) (i + 1)) W e (c (clock e)).marker ∧ spell (((attended (i + 1)).value room).bits W e) 0 14 = (c (clock e)).code (e d) := by
  have k := F.kinds.2.2.2.2
  have v (f : Site → Ex) (e) : (ofStream f (i + 1)).val W e = (f (if lit W.weights (i + 1) "attention" then attended (i + 1) else gathered (i + 1))).val W e := by
    simp only [ofStream, Ex.val_add, Ex.val_mul, F.val "attention", F.val "experts", k]; cases lit W.weights (i + 1) "attention" <;> simp
  unfold closed Marking; simp only [v]
  by_cases c : lit W.weights (i + 1) "attention" <;> simp only [c, Bool.not_false, Bool.false_eq_true, if_true, if_false] at k v ⊢
  · have h2 := hold _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) c; have M := F.attention c
    have q := ended (U := Attention.update _ r) mains.2.1 G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (List.forall_mem_append.1 M).2 (by omega) (fun e he =>
      ⟨AttentionRules.forces ok hB (based.mono dealt_in) M (.all (List.forall_mem_cons.2 ⟨(h2.of_all (.tail _ (.head _))).of_all (.head _), fun _ m => (h2.of_all (.head _)).of_all (.tail _ m)⟩)) h he,
        (Attention.update_le M (he.ok d)).trans (by norm_num)⟩) (v (·.step room))
    exact ⟨q.1, fun e he => ⟨(q.2 e he).2.2.2, (q.2 e he).1⟩⟩
  have h2 := hold _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) k; have M := F.experts c
  have q := ended (U := fun t => Experts.update _ _ (r t)) mains.2.2 G f based.small ((h2.of_all (.head _)).of_all (.head _)) ((h2.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))) h (List.forall_mem_append.1 M.1).2 (by omega) (fun e he =>
    have z := Reach.place he.ok
    have y := ExpertRules.forces (has_seats z.1 z.2.1) (based.mono fun x m => by simp [data, m]) M.1 (.all (List.forall_mem_append.2 ⟨fun _ => ((h2.of_all (.tail _ (.head _))).of_all (.head _)).of_all, fun _ m => (h2.of_all (.head _)).of_all (.tail _ m)⟩)) (h.at he) (F.coding c) he.inside
    ⟨y, (Experts.update_le M.1 M.2.1 (he.ok d)).trans (by norm_num)⟩) (v (·.step room))
  exact ⟨q.1, fun e he => ⟨(q.2 e he).2.2.2, (q.2 e he).1⟩⟩
end KL.Super.Hybrid.Far
