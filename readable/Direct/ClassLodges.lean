-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rows of a class's models have the tensors of its rules. -/
import Direct.ClassKind
import Direct.ClassLaid
import Direct.ClassSteps
import Direct.MenuFit
noncomputable section
namespace Readable.Menu.Class
open KL KL.Spec KL.Bridge Direct Model List Roll
variable [Setting] [KL.Menu.Depth] (K : Class) (Y : Shapes) {L : Bridge.Setup} (Format : Tensors → Prop)
def guardBooking [Outline] : List (String × Nm × List Axes) :=
  [("safeguard/words", ⟨.guard, 0, "safeguard/words"⟩, [guardLines, Model.probe :: channels]),
    ("safeguard/steps", ⟨.guard, 0, "safeguard/steps"⟩, [ownedLines, [pattern], [state]])]
@[reducible] def books : Booked := let _ := K.ends; classBooks (Y.flatMap (·.2)) (fun a b c => (a, b, c) ∈ guardBooking) Format
variable {K Y Format}
omit [KL.Menu.Depth] in
theorem stocked {oracles r n a} (h : Filed (K.stock Y) oracles r n) (m : a ∈ r.weights) {i j : ℕ} {l y} (p : l ∈ (K.stock Y)[i]?) (q : y ∈ l[j]?)
    (e : y.name = a.name) : ∃ o ∈ oracles[i]?, Stocked o (y, j) a := by
  obtain ⟨_, _, o, u, _, p', _, q', s⟩ := h.each a m
  obtain ⟨rfl, rfl⟩ := flat_place_inj (h.names ▸ h.nodup) p q p' q' (e.trans s.name)
  cases p.symm.trans p'; cases q.symm.trans q'; exact ⟨o, u, s⟩
omit [Setting] [KL.Menu.Depth] in
theorem guarded [M : Outline] (un : Unmasked channels ∧ Unmasked embeddingLines) {name n g} (b : (name, n, g) ∈ guardBooking) :
    ∃ j : ℕ, ∃ y ∈ guardOracle[j]?, (y.name = name ∧ n = ⟨.guard, 0, y.name⟩) ∧ y.rows ++ y.columns = g.flatten ∧
      Unmasked g.flatten ∧ spot ⟨.guard, 0, y.name⟩ y (g.map Readable.volume) guardLayout j ∈ guardSpots := by
  simp only [guardBooking, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at b
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := b
  · exact ⟨0, _, rfl, ⟨rfl, rfl⟩, by simp, by simpa [Unmasked, guardLines, Model.probe, axis] using un.1,
      by simp [guardSpots, guardOracle, Model.probe, axis]; exact .inr rfl⟩
  · exact ⟨1, _, rfl, ⟨rfl, rfl⟩, by simp [← append_assoc], by
      simpa [Unmasked, ownedLines, cardAxis, pattern, state, axis, or_imp, forall_and] using fun v m => un.2 v (mem_of_mem_tail m),
      by simp [guardSpots, guardOracle, state, axis]; exact .inl rfl⟩
theorem lodges (s : K.Sets) (h : K.once.Sited Y (L.laid.getD 0 [])) (fit : @guardFits K.ends) (only : L.only .guard = [@guardLaid K.ends]) :
    @Lodges K Y L Format _ (K.books Y Format) := by
  let _ := K.ends; let _ := K.books Y Format
  have laid u (k : K.Member Y L Format u) : K.once.Laid Y (L.laid.getD 0 []) u ∧ Neat (K.trees Y) K.once.inner (K.once.sets Y) u := by
    obtain ⟨-, p, e, c⟩ := s
    have := h.laid (P := p) ⟨by rw [e, Class.with, Class.with, share_once]; rfl, c⟩ (by rw [share_once]; exact k.2)
    exact ⟨this, (this.tidy.1 (by have := k.1.2; rwa [Layout.tidy, headD_eq_head?_getD, head?_eq_getElem?] at this)).1⟩
  have worded u (k : K.Member Y L Format u) (W : Spec.World) (e : W.weights = weightsAt L u) : Booked.worded W :=
    ⟨e ▸ (laid u k).1.words (laid u k).2.bits.sane, e ▸ k.1.1⟩
  have last : guardOracle ∈ (K.stock Y)[Y.length]? := by simp [stock]
  have guard := @guarded K.ends ⟨show Unmasked allChannels by unfold Unmasked; decide, show Unmasked (cutLines ..) by simp [Unmasked, cutLines, axis, Model.lane]⟩
  have place {x} (m : x ∈ Y.flatMap (·.2)) : ∃ i j : ℕ, ∃ o ∈ Y[i]?, x ∈ o.2[j]? ∧ o.2 ∈ (K.stock Y)[i]? := by
    obtain ⟨o, a, b⟩ := mem_flatMap.1 m; obtain ⟨i, a⟩ := mem_iff_getElem?.1 a; obtain ⟨j, b⟩ := mem_iff_getElem?.1 b
    exact ⟨i, j, o, a, b, by rw [stock, getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 a).1), getElem?_map, a]; rfl⟩
  refine ⟨fun u k => have n := (laid u k).2; ⟨n.bits.sane, n.pages, fun T m x a pos =>
    (n.bits.labels x (mem_flatMap.2 ⟨T, m, mem_filter.2 ⟨a, decide_eq_true pos⟩⟩)).padded ((laid u k).1.few T m x a) pos⟩, worded, fun _ r _ f a m => ?_,
    fun oracles last' r _ u g θ f low k t => ⟨fun _ _ _ => least_valMinAbs _, fun _ _ _ => least_valMinAbs _, fun a m i v => ?_, fun W hw hg a m n gs b => ?_, worded u k⟩⟩
  · have has n g (b : Booked.has a.name n g) : (a : Tensor.V).Good ∧ a.axes = g.flatten := by
      obtain ⟨j, y, q, e, ax, un, -⟩ := guard b; obtain ⟨o, -, S⟩ := stocked f m last q e.1
      exact ⟨(S.has (θ := 0) (ax ▸ un)).1, (S.axes (ax ▸ un)).trans ax⟩
    refine ⟨let ⟨_, _, _, _, _, _, _, _, S⟩ := f.each a m; S.fair, fun n g b => (has n g b).1, fun n g b => (has n g b).2, ?_⟩
    rintro n _ _ ⟨x, i, cut, e, -, rfl, rfl⟩; obtain ⟨i, j, o, -, q, p⟩ := place i; obtain ⟨o, -, S⟩ := stocked f m p q e
    exact ⟨S.bounded, fun _ _ => S.dead⟩
  · exact Nat.lt_succ_of_le ((mem_append.1 (f.reads a m i v)).elim (fun c => (low i c).le) fun c => (mem_singleton.1 c).le)
  have len : oracles.length = Y.length := by simpa [stock] using f.ids.2.1
  obtain b | ⟨_, x, i, cut, e, b, rfl, rfl⟩ := b
  · obtain ⟨j, y, q, ⟨e, rfl⟩, ax, un, sp⟩ := guard b; obtain ⟨o, c, S⟩ := stocked f m last q e
    obtain rfl : last' = o := by simpa [← len] using c
    refine ⟨nofun, fun η r => ?_⟩
    have : W.guard = guardIn g := hg.trans (tensors_only (L := L.toLayout) (L' := ⟨[], [guardLaid]⟩) (only.trans (by
      simp [Layout.only, filter_eq_self.2 fun x m => decide_eq_true (guardLaid_kind x m)])) 0 g)
    rw [(S.has (ax ▸ un)).2 η r, S.axes (ax ▸ un), ax, t.2]
    refine .trans ?_ ((congrArg _ (congrFun (congrFun₂ this ..) _)).trans (guard_booked fit (u := fun name n => guardTensors g [(guardOracle.map (·.name)).idxOf name, n])
      (fun j x q _ _ => ?_) q sp r)).symm
    all_goals rcases j with _ | _ | _ <;> cases q <;> rfl
  obtain ⟨i, j, o, y, q, p⟩ := place i; obtain ⟨v, c, S⟩ := stocked f m p q e
  have lt := (List.getElem?_eq_some_iff.1 y).1; rw [getElem?_append_left (len ▸ lt)] at c
  have tl : i < (K.trees Y).length := by simpa [trees, Class.laid, laidClass] using lt
  have kind : n.kind = .weight := booked_kind b
  refine ⟨by simp [kind], fun η r => ?_⟩
  rw [(S.val θ).2 η r, t.1 (v, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨c, getElem?_eq_getElem tl⟩)), S.bounded.1.1]
  refine ((laid u k).1.weights (laid u k).2.bits.sane _ j x ⟨i, o, y, getElem?_eq_getElem tl, q⟩ n cut (e ▸ b) η r).symm.trans ?_
  exact (congrArg _ (congrFun (congrFun₂ hw ..) _)).symm.trans (by rw [Spec.World.weights, ← kind])
end Readable.Menu.Class
