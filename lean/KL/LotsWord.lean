-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsWord.lean: the committed word of a plan: values, labels and tiles at their places. -/
import KL.Lots
import KL.LotsLabels
import KL.LotsPages
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] {H : Plan} {W : World} {e : Env}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
theorem ties_val {fs : List Factor} (h : ∀ f ∈ fs, f.1 = .tie 0) (a b : Leaves (ZMod p)) : prodF a 0 fs = prodF b 0 fs := funext fun e =>
  congrArg List.prod (List.map_congr_left fun f m => Head.congr _ (by simp [h f m, Head.ids]) (by simp) _)
def Plan.values (H : Plan) (W : World) : List (ℕ → ℤ) := H.regions.toList.flatMap (fun R => [R.hotValue H.M W, R.numberValue H.M W]) ++ H.pages.map (·.value H.M W)
theorem Plan.bits : ∀ f ∈ H.values W, ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  simp only [values, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons]
  refine ⟨fun R _ => ⟨fun x => ?_, fun x => ?_, nofun⟩, fun G _ x => ?_⟩ <;> simp only [Region.hotValue, Region.numberValue, Pages.value] <;> split_ifs <;> simp
theorem Plan.laid {Q : ℕ × ℕ → (ℕ → ℤ) → Prop} (h : ∀ q ∈ H.runs.zip (H.values W), Q q.1 q.2) : (∀ R ∈ H.regions.toList, Q (R.hot, R.tiles * R.shapes.length) (R.hotValue H.M W) ∧ Q (R.number, R.tiles * (2 * R.bits)) (R.numberValue H.M W)) ∧
    ∀ G ∈ H.pages, Q (G.words, G.count * (2 * G.bits)) (G.value H.M W) := by
  rw [runs, values, List.zip_append (by simp [List.length_flatMap]), List.forall_mem_append, List.zip_map'] at h
  refine ⟨?_, List.forall_mem_map.1 h.2⟩
  replace h := h.1; generalize H.regions.toList = l at h
  induction l with
  | nil => nofun
  | cons R l ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zip_cons_cons, List.forall_mem_cons] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, ih h.2.2⟩
/-- The word w, and beside it v, where tensors in tiles have rows of their own. -/
theorem Plan.word {a b last} {cs : List (Plot × List Aff)} (f : ℕ → List ℕ → ℤ) (apart : H.P.apart) (none : ∀ x ∈ H.P.all.toList, x.2.2 ≠ 0) (wide : 8 * H.P.W ≤ a + 1) (row : H.M.row ≤ b)
    (places : ∀ q ∈ cs.zipIdx, H.P.placed [a, last] q.2 q.1) (labels : ∀ q ∈ H.labels.zipIdx, H.P.placed [a, last] (cs.length + q.2) q.1)
    (rows : ∀ q ∈ H.regions.toList.zipIdx, q.1.fits H.M H.P.W ∧ ∀ r < q.1.rows, q.1.dealt (q.1.first + r) ≤ b ∧
      H.P.owner ⟨0, [(H.P.W, fresh 7 0), (1, fresh (H.P.W - 1) 1)]⟩ (num (q.1.dealt (q.1.first + r))) = some (cs.length + H.labels.length + q.2 + 2)) :
    ∃ w v : List ℕ → ℤ, (∀ q ∈ cs.zipIdx, ∀ e, Ok e → prodF (σ H.P.r.entry) 0 q.1.1.fs e ≠ 0 → let l := [q.1.1.a.val e, q.1.1.b.val e]; v l = f q.2 (q.1.2.map (Aff.val e)) ∧ (List.Forall₂ (· ≤ ·) l [a, b] → w l = v l)) ∧
      ((∀ R ∈ H.regions.toList, R.Labelled H.M W w ∧ R.Gathers H.M W w v H.P.W) ∧ ∀ G ∈ H.pages, ∀ x < G.count * (2 * G.bits), w [G.words + x, H.M.row] = G.value H.M W x) ∧
      (∀ l, v l = 0 ∨ ∃ k, H.P.Owns (k + 2) l ∧ if k < cs.length then ∃ x, v l = f k x else 0 ≤ v l ∧ v l ≤ 1) ∧
      ∀ l, w l = 0 ∨ List.Forall₂ (· ≤ ·) l [a, b] ∧ (w l = v l ∨ ∃ k, cs.length + H.labels.length ≤ k ∧ H.P.Owns (k + 2) l) := by
  classical
  have no l : ¬ H.P.Owns 0 l := fun ⟨x, m, z, _⟩ => none x m z
  have all : ∀ q ∈ (cs ++ H.labels).zipIdx, H.P.placed [a, last] q.2 q.1 := by
    rw [List.zipIdx_append, List.forall_mem_append, zero_add, List.zipIdx_eq_map_add (i := cs.length), List.forall_mem_map]; exact ⟨places, labels⟩
  obtain ⟨v, -, put, rest⟩ := Estates.settled (p := p) apart all fun k l => if k < cs.length then f k l else (H.values W)[k - cs.length]?.elim 0 (· (l.headD 0))
  let w (l : List ℕ) : ℤ := if List.Forall₂ (· ≤ ·) l [a, b] then if h : ∃ q ∈ H.regions.toList.zipIdx, H.P.Owns (cs.length + H.labels.length + q.2 + 2) l then h.choose.1.value H.M W v H.P.W l else v l else 0
  have same (q) (m : q ∈ (cs ++ H.labels).zipIdx) (e) (he : Ok e) (z : prodF (σ H.P.r.entry) 0 q.1.1.fs e ≠ 0) (i : List.Forall₂ (· ≤ ·) [q.1.1.a.val e, q.1.1.b.val e] [a, b]) : w [q.1.1.a.val e, q.1.1.b.val e] = v [q.1.1.a.val e, q.1.1.b.val e] := by
    refine (if_pos i).trans (dif_neg fun ⟨_, _, o⟩ => ?_)
    obtain ⟨k, u, o'⟩ := Estates.owned_ok he (of_decide_eq_true (all q m)).2.1 z
    have := Estates.Owns.one apart o o'; have := of_decide_eq_true u; have := (List.mem_zipIdx' m).1; rw [List.length_append] at this; omega
  have lab := Plan.laid (H := H) (W := W) (Q := fun q g => ∀ x < q.2, w [q.1 + x, H.M.row] = g x) fun q m x hx => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m; obtain ⟨r, g⟩ := List.getElem?_zip_eq_some.1 hj
    have m : ((⟨[], shift q.1.1 (fresh (q.1.2 - 1) 0), num H.M.row⟩, [var (fresh (q.1.2 - 1) 0)]), cs.length + j) ∈ (cs ++ H.labels).zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_append_right, Plan.labels, r])
    have he := ok_zero.update (v := fresh (q.1.2 - 1) 0) (i := x) (Nat.le_sub_one_of_lt hx)
    obtain ⟨⟨-, -, _ | ⟨u, -⟩, -⟩, -⟩ := of_decide_eq_true (all _ m)
    simpa [g] using (same _ m _ he (by simp) (.cons ((Aff.val_le he _).trans u) (.cons row .nil))).trans (put _ m _ he (by simp))
  refine ⟨w, v, fun q m e he z => ?_, ⟨fun R m => ⟨lab.1 R m, ?_⟩, lab.2⟩, fun l => (rest l (no l)).imp_right fun y => ?_, fun l => ?_⟩
  · have m' : q ∈ (cs ++ H.labels).zipIdx := List.zipIdx_append ▸ List.mem_append_left _ m
    exact ⟨(put q m' e he z).trans (if_pos (List.mem_zipIdx' m).1), same q m' e he z⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem m; replace m := (List.mem_zipIdx_iff_getElem? (x := (R, j))).2 hj
    refine Region.gathers (rows _ m).1 fun r hr c hc i hi => ?_
    have o := Estates.owns ((ok_zero.update (v := fresh 7 0) (Nat.le_of_lt_succ hc)).update (v := fresh (H.P.W - 1) 1) (Nat.le_sub_one_of_lt hi)) ((rows _ m).2 r hr).2
    simp [Aff.val, fresh, num] at o
    have x : ∃ q ∈ H.regions.toList.zipIdx, H.P.Owns (cs.length + H.labels.length + q.2 + 2) _ := ⟨_, m, o⟩
    refine (if_pos (.cons (by nlinarith) (.cons ((rows _ m).2 r hr).1 .nil))).trans ((dif_pos x).trans ?_)
    obtain ⟨s, t⟩ := x.choose_spec; have := Estates.Owns.one apart t o
    rw [Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 s).symm.trans (show x.choose.2 = j by omega ▸ hj))]
  · obtain ⟨-, k, x, o, y⟩ := y; refine ⟨k, o, ?_⟩; split_ifs at y ⊢; · exact ⟨x, y⟩
    rw [y]; cases k : (H.values W)[k - cs.length]?; · simp
    exact Plan.bits _ (List.mem_of_getElem? k) _
  simp only [w]; split_ifs with i h
  exacts [.inr ⟨i, .inr (let ⟨q, _, o⟩ := h; ⟨_, Nat.le_add_right _ q.2, o⟩)⟩, .inr ⟨i, .inl rfl⟩, .inl rfl]
end KL.Lots
