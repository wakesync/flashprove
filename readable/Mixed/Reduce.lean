-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The masked weights on u and its squares, and the terms on s. -/
import Mixed.Veil
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand Sumcheck
variable [Setting] [Unclassed] {σ : Sides} {l l' : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V} {μ : Meanings} {u : SecretV} {s : State}
local notation "c" => cardCount
section
variable [Judge]
theorem wp_up {β} {m : SV β} {Q} (h : wp m w fun b w' => Q b (l, d, w')) : wp (StateT.lift (StateT.lift m)) (l, d, w) Q := wp_lift (wp_lift h)
theorem wp_pointBare {L : Layout} {f : Folded.V} (lies : f.Lies L) (lies' : Lies L f) (start : ∀ y card side b i, f.u.entry y [card, side, b, i] =
    L.start y [card, side, b, i]) {y left} (h : HandedFor y (some f.u) left) (pos : 0 < y.maskedWeights) : let r := left.head!
    wp (Folded.pointOf.V f r) s fun p s' => s' = s ∧ r.weights[0]!.shape = [c] ∧ p.high.shape = [L.sides, L.numbers / 512] ∧
      (∀ card < c, ∀ i < 512 / c, p.low [512 / c * card + i] =
        Reduced.coef.V r 1 * Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take (log2 (512 / c))) i) ∧
      ∀ T H (μ : Meanings), H 0 = L.onSheet T → (∀ n ≠ 0, H n = 0) →
        hiddenNet H (μ f.u.key) y.maskedWeights left = L.dot T p.row - L.dot T (L.row (f.u.at μ)) :=
  wp_mono (wp_pointOfLeft lies lies' start h pos) fun _ _ ⟨a, b, d, e, _, _, net⟩ => ⟨a, b, d, e, fun T H μ p q => by
    simpa using (net [] [] .nil).2 T H μ (by simpa using p) ((q 1 nofun).trans (funext fun _ => by simp [Layout.onSheet])) fun n _ k => q n (by omega)⟩
theorem wp_unveil (fine : s.Fine) : wp (l.veiled.toList.mapM fun x => V.weightsOn x x.shape 1) s fun ws s' => ∃ δ, Gains s s' δ ∧
    ∀ σ μ u s₀, l.Keys σ μ u s₀ → δ μ = -((ws.map (·.entry [])).sum * l.veil σ u μ) := by
  cases e : l.veiled with
  | none => exact wp_pure ⟨0, .refl fine, by simp⟩
  | some x =>
    refine wp_then (wp_weightsOn fine) fun W _ ⟨_, g, _, is⟩ => wp_pure ⟨_, g, fun σ μ u _ k => ?_⟩
    obtain ⟨-, ⟨-, -, -, shape⟩, -, box⟩ := (e ▸ k.veiled :)
    simp only [pow_one, box _]; rw [is, shape]; simp [overAll]
theorem wp_onSides {vs : List Veiled.V} {φ : Veiled.V → Values → F} (fine : w.2.s.Fine) (lin : ∀ v ∈ vs, IsLinearMap F fun y => φ v (u.entry y)) :
    wp (forIn vs PUnit.unit fun v _ => (do StateT.lift (StateT.lift (fromP (V.claim u (φ v) 1))); pure (.yield .unit) : StateT Lodging.V (StateT Descent.V SV) _))
      (l, d, w) fun _ p => ∃ s, p = (l, d, w.withO w.2.o s) ∧ Gains w.2.s s fun μ => (vs.map fun v => φ v (u.at μ)).sum :=
  wp_for (fun vs p => ∃ s, p = (l, d, w.withO w.2.o s) ∧ Gains w.2.s s fun μ => (vs.map fun v => φ v (u.at μ)).sum) ⟨_, rfl, .refl fine⟩ fun _ a _ _ e ⟨_, q, h⟩ => q ▸
    wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (wp_claim h.fine (lin a (by simp [e]))) fun _ _ g =>
      wp_pure ⟨rfl, _, rfl, (h.trans g.1).congr fun _ => by simp⟩))))))))
end
end Readable.Direct
namespace Readable.Lodging.V.Keys
open Direct KL Finset Sumcheck
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {μ : Meanings} {u : SecretV} {s : Direct.State}
local notation "F" => Direct.F
variable (k : l.Keys σ μ u s)
include k
theorem linear (W : F) (f : Veiled.V → F) : ∀ v ∈ l.onU, IsLinearMap F fun y => l.s.entry y [v.bit, v.side] * W * f v := fun v m => by
  rw [(k.sides (List.ne_nil_of_mem (k.onU v m).1)).1.2.2.1]; dsimp only [id]; linear
theorem onSides (W : F) (f : Veiled.V → F) :
    (l.onU.map fun v => l.s.at μ 1 [v.bit, v.side] * W * f v).sum = (l.onU.map fun v => σ.val v.bit v.side * W * f v).sum :=
  congrArg _ (List.map_congr_left fun v m => by
    obtain ⟨a, b, -⟩ := k.onU v m; obtain ⟨⟨-, -, e, shape⟩, box⟩ := k.sides (List.ne_nil_of_mem a)
    have : l.owed.min?.get! ≤ v.bit := by
      cases e : l.owed.min? with
      | none => cases List.min?_eq_none_iff.1 e ▸ a
      | some n => exact (List.min?_eq_some_iff.1 e).2 _ a
    simp [SecretV.at, e, box _, shape, b, this, Nat.lt_succ_of_le (Ring.le_largest a)])
/-- What is left of the tenants' weights, with the number veiled. -/
theorem net {left p} (W : F) (H) (room : u.shape.tail.prod ≤ spans left[0]!) (h : ∀ v ∈ l.onU, p = 2 ∧ 1 < left.length ∧ v.upTo ≤ spans left[1]!) :
    hiddenNet (fun n i => H n i + veilOn u l.onU (fun v => σ.val v.bit v.side * W) n i) (μ u.key) p left = hiddenNet H (μ u.key) p left +
      ((l.onU.map fun v => σ.val v.bit v.side * W * v.form (pointOn.V u left[1]!) (pointOn.V u left[0]!)).sum - W * l.veil σ u μ) := by
  rw [net_veiled _ _ room fun v m => ⟨(k.onU v m).2.2, h v m⟩, Lodging.V.veil, ← List.sum_map_mul_left]
  simp only [sub_eq_add_neg, List.sum_map_add, mul_add, List.sum_neg, List.map_map, Function.comp_def, mul_neg, mul_assoc, mul_left_comm W]; rfl
theorem cleared (u') : Lodging.V.Keys { l with owed := [], onU := [], veiled := none } σ μ u' s :=
  ⟨fun e => ⟨(k.unhoused e).1, rfl, rfl⟩, k.b, nofun, nofun, rfl⟩
theorem veil_eq {ν : Meanings} (e : ∀ n, Odd n → s.Fixed n → μ n = ν n) : l.veil σ u μ = l.veiled.elim 0 (ν ·.key []) := by
  have := k.veiled; revert this; cases l.veiled
  · intro z; rw [Lodging.V.veil, show l.onU = [] from z]; rfl
  · rintro ⟨-, ⟨a, b, -, shape⟩, -, box⟩; rw [Option.elim, ← e _ a b, box, shape, if_pos .nil]
theorem bare (e : l.onU = []) : l.veil σ u μ = 0 := by rw [Lodging.V.veil, e]; rfl
end Readable.Lodging.V.Keys
namespace Readable.Direct
open KL Finset Stand Sumcheck
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ : Ghost} {w : All} {r : F}
local notation "c" => cardCount
/-- Y are the operands of the summands beside. -/
theorem wp_housedBeginRootC {beside} (fine : γ.Fine w) (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (bits : l.bits.isSome) (Y : ℕ → ℕ → Values) :
    wp (Housed.beginRootC.V beside) (l, d, w) fun y p => ∃ γ', p.1 = { l with owed := [], onU := [], veiled := none } ∧ p.2.1 = d ∧
      γ.Step w (r + Sumcheck.valueAll beside Y) γ' p.2.2 (r + Sumcheck.owedAll beside Y y.2) ∧ p.2.2.1.rowValues = w.1.rowValues ∧
      (∃ k, Sumcheck.Moved beside k y.2) ∧ p.1.Keys σ γ'.μ p.2.2.1.before.u p.2.2.2.s := by
  refine wp_bind (wp_up (wp_mono (fine.spec spec_newSheet (r + valueAll beside Y)) ?_))
  rintro sheet _ ⟨_, o₀, s₀, rfl, ⟨rfl, -⟩, a⟩
  refine wp_bind (wp_modifyGet (wp_bind (wp_up (wp_fromP (wp_mono (wp_unveil a.fine.low.o.state.1) ?_)))))
  rintro ws s₁ ⟨δ, g, took⟩
  generalize (ws.map (·.entry [])).sum = W at took ⊢
  have start := (a.cast (add_zero _).symm (show r + W * l.veil σ w.1.before.u γ.μ + valueAll beside Y + δ γ.μ = _ by rw [took _ _ _ _ keys, Pi.zero_apply, Pi.zero_apply]; ring) id).trans (a.fine.gains g _)
  have S : (All.withO (w.withO o₀ s₀) o₀ s₁).1 = w.1 := rfl
  replace keys := keys.keeps start.later.low.keeps
  change wp _ (_, _, All.withO (w.withO o₀ s₀) o₀ s₁) _
  change γ.Step _ _ γ (All.withO (w.withO o₀ s₀) o₀ s₁) _ _ at start
  change l.Keys _ γ.μ _ (All.withO (w.withO o₀ s₀) o₀ s₁).2.s at keys
  generalize All.withO (w.withO o₀ s₀) o₀ s₁ = v at start S keys ⊢
  rw [← S] at keys start ⊢; clear took g a fine S; have h := start.fine
  suffices wp _ (_, d, v) fun (y : Sheet × List Reduced.V) p => ∃ γ', p.1 = { l with owed := [], onU := [], veiled := none } ∧ p.2.1 = d ∧ γ.Step v (r + W * l.veil σ v.1.before.u γ.μ + valueAll beside Y) γ' p.2.2
      (r + owedAll beside Y y.2) ∧ p.2.2.1.rowValues = v.1.rowValues ∧ ∃ k, Moved beside k y.2 from
    wp_mono this fun _ _ ⟨_, a, b, e, f, g⟩ => ⟨_, a, b, (start.trans e).cast rfl rfl fun _ => trivial, f, g, a ▸ (keys.keeps e.later.low.keeps).cleared _⟩
  clear start; rename' w => w₀', v => w; dsimp only
  obtain ⟨p, power⟩ := exists_power h.low.o w.1.before.u
  have use H := h.spec (spec_reduce (sheet := sheet) (wordsOnly := false) (beside := beside) Y H p power) (r + W * l.veil σ w.1.before.u γ.μ)
  refine wp_bind (wp_up (wp_get (wp_bind (wp_up (wp_fromD (wp_get (wp_bind (wp_up (wp_fromP (wp_ghost (wp_bind (wp_up (wp_fromO (wp_get
    (wp_bind (wp_up (wp_fromP (wp_require fun two => ?_))))))))))))))))))
  simp only [List.splitAt_eq] at use ⊢
  have none {H all μ o s} (step : γ.Step w (r + W * l.veil σ w.1.before.u γ.μ + valueAll beside Y) { γ with μ } (w.withO o s)
      (r + W * l.veil σ w.1.before.u γ.μ + ((([] : List _).map (hiddenNet H (γ.μ w.1.before.u.key) p)).sum + owedAll beside Y all)))
      (e : decide (l.onU.isEmpty = true ∨ (!([] : List (List Reduced.V)).isEmpty) = true) = true) : γ.Step w _ _ _ (r + owedAll beside Y all) :=
    step.cast rfl (by simp [keys.bare (by simpa using e)]) id
  have waits := h.onU
  cases e : w.1.onU <;> rw [e] at waits
  · refine wp_bind (wp_up (wp_mono (use 0) ?_))
    rintro all _ ⟨μ, o, s, rfl, ⟨-, -, moved, -⟩, step⟩
    revert step; cases all.take _ <;> intro step <;> refine wp_bind (wp_up (wp_fromP (wp_require fun z => ?_)))
    · exact wp_bind (wp_pure (wp_pure ⟨_, rfl, rfl, none step z, rfl, moved⟩))
    · rw [List.forIn_cons]
      exact wp_bind (wp_bind (wp_bind (wp_up (wp_modifyGet (wp_elim (fun _ => wp_bind (wp_up (wp_fromP wp_fail))) fun _ a => by cases e.symm.trans a)))))
  rename_i x
  obtain ⟨L, H, u⟩ := waits
  obtain ⟨q, hq⟩ : ∃ q, w.2.d.queries[x.stage]! = q := ⟨_, rfl⟩
  let K μ (side n : ℕ) := x.syndromes.A.dot x.syndromes.W (x.syndromes.A.signed Setting.string c (w.2.signs μ) side n)
  let T := H + K γ.μ + q.layout.onSpots q.g q.digit q.weights
  let P (n : ℕ) : Values := if n = 0 then L.onSheet T else 0
  refine wp_bind (wp_up (wp_mono (use fun n i => P n i + veilOn w.1.before.u l.onU (fun v => σ.val v.bit v.side * W) n i) ?_))
  rintro all _ ⟨μ, o, s, rfl, ⟨-, -, moved, handed⟩, step⟩
  revert handed step; rcases all.take _ with _ | ⟨left, rest⟩ <;> intro step handed <;> refine wp_bind (wp_up (wp_fromP (wp_require fun z => ?_)))
  · exact wp_bind (wp_pure (wp_pure ⟨_, rfl, rfl, none step z, rfl, moved⟩))
  generalize r + W * l.veil σ w.1.before.u γ.μ + valueAll beside Y = r₀ at step ⊢
  rw [List.map_cons, List.sum_cons] at step
  generalize hE : List.sum (α := F) (rest.map _) = E at step
  generalize hr : r + owedAll beside Y (all.drop (all.length - beside.length)).flatten + E = r₁
  obtain ⟨y, m, -, pos, handed⟩ := handed left (.head _)
  obtain rfl := let ⟨⟨_, e, key, _⟩, _⟩ := handed; power y m _ e key
  let v : All := ({ w.1 with onU := .none }, (w.withO o s).2)
  have free r : Ghost.Step { γ with μ } (w.withO o s) r { γ with μ, onU := 0 } v (r + γ.onU) :=
    ⟨⟨.refl, ⟨rfl, rfl, rfl, .rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, { step.fine with onU := (owed_bare h.plain).symm }, fun k => ⟨⟨add_zero (r + γ.onU) ▸ k.1, k.2⟩, trivial⟩⟩
  have f₀ := (free 0).fine
  rw [List.forIn_cons]
  refine wp_bind (wp_bind (wp_bind (wp_up (wp_modifyGet (wp_elim (fun a => by cases e.symm.trans a) fun _ a => ?_)))))
  cases e.symm.trans a
  refine wp_bind (wp_up (wp_fromD (wp_get (wp_bind (wp_up (wp_fromP (wp_require fun lt => wp_bind (wp_up (wp_get (wp_bind (wp_up (wp_fromP
    (wp_mono (wp_pointBare u.lies' u.lies u.u.2.2 handed pos) ?_)))))))))))))
  rintro pt _ ⟨rfl, w₀, high, low, net⟩
  obtain ⟨lt, reach⟩ := of_decide_eq_true lt
  replace lt : x.stage < w.2.d.queries.size := lt
  have ok := hq ▸ h.low.d.1.1 _ (get_mem lt)
  have of : q.toFolded = w.1.before := u.stage.2 q (by simp [← hq, lt])
  have row : q.u μ = L.row (w.1.before.u.at γ.μ) := by rw [row_queried u.lies' ok of, step.later.low.keeps.at u.u.2.1]
  replace net := (keys.net W P (HandedFor.room handed pos) fun z n => ⟨?_, of_decide_eq_true (List.all_eq_true.1 reach z n)⟩).trans
    (congrArg (· + _) (net T P γ.μ rfl fun _ e => if_neg e)); swap
  · obtain z | z := of_decide_eq_true two; · cases List.isEmpty_iff.1 z ▸ n
    obtain ⟨⟨_, ⟨⟩, key, -⟩, -⟩ := handed; exact of_decide_eq_true (Array.all_eq_true'.1 z y m) key.symm
  generalize hC : (l.onU.map fun v => σ.val v.bit v.side * W * v.form (pointOn.V w.1.before.u left[1]!) (pointOn.V w.1.before.u left[0]!)).sum = C at net
  refine wp_bind (wp_up (wp_fromP (wp_mono (u.chain _ pt _ f₀.low.o.state.1 w₀ low) fun _ s₁ g => ?_)))
  have s₁ r := f₀.gains g r
  refine wp_bind (wp_up (wp_fromD (wp_lift (wp_mono (wp_deferAt (x := w.2.i) u.lies' (s₁ 0).fine.low.i.1 u.matrix.1 u.matrix.2.2.1 u.matrix.2.2.2 high) ?_))))
  rintro _ _ ⟨i, rfl, fine, owed⟩
  have s₂ := (s₁ 0).fine.stepI (i := { w.2.i with deferred := i }) (r := r₁ + C + (q.onU pt.row - q.onU (q.u μ))) (fun _ => rfl) rfl fine (owed μ)
  refine wp_bind (wp_up (wp_fromD (wp_mono (wp_deferOnU s₂.fine.low.d lt hq pt) ?_)))
  rintro _ _ ⟨d', rfl, fine, alike, -, owed⟩
  have s₃ := s₂.fine.stepD (r := r₁ + C) (a := q.onU pt.row - q.onU (q.u μ)) (b := 0) fine alike (by
    have : _ = _ + q.onU pt.row := owed μ
    linear_combination this)
  have upTo := step.trans (((free _).cast rfl ?_ id).trans ((s₁ _).trans (s₂.trans (s₃.cast rfl (add_zero _).symm id)))); swap
  · have signs : K μ = K γ.μ := by simp only [K, ← step.later.low.signs_eq h.low u.matrix.1]; rfl
    simp only [Option.elim, net, T, Layout.dot_add, dot_spots u.lies' ok of, u.worth, pages_bare u.pages, owed_bare h.plain, ← row, ← hr,
      List.map_nil, List.sum_nil]
    change _ + (L.dot (K μ) _ - _ * ∑ side ∈ _, ∑ n ∈ _, K μ side n) + _ = _
    rw [signs]; ring
  have k₃ := keys.keeps upTo.later.low.keeps
  refine wp_then (wp_onSides s₃.fine.low.o.state.1 (k₃.linear W _)) ?_
  rintro _ _ ⟨s₄, rfl, g⟩
  have s₄ := upTo.trans ((s₃.fine.gains g r₁).cast (by rw [← hC]; exact congrArg _ (k₃.onSides ..).symm) rfl id)
  refine wp_mono (show wp _ _ fun b p => b = .yield ⟨⟩ ∧ ∃ γ' w', p = ({ l with owed := [], onU := [], veiled := .none }, d, w') ∧ γ.Step w r₀ γ' w' r₁ ∧ w'.1 = v.1 from ?_) ?_; swap
  · rintro _ _ ⟨rfl, _, _, rfl, t, S⟩
    cases rest; · exact wp_pure (wp_pure ⟨_, rfl, rfl, t.cast rfl (by rw [← hr, ← hE]; exact (add_zero _).symm) id, S ▸ rfl, moved⟩)
    dsimp only; rw [List.forIn_cons]; exact wp_bind (wp_bind (wp_up (wp_modifyGet (by rw [S]; exact wp_bind (wp_up (wp_fromP wp_fail))))))
  refine wp_ite (fun _ => wp_pure ⟨rfl, _, _, rfl, s₄.cast rfl rfl fun _ => trivial, rfl⟩) fun ne => wp_bind (wp_up (wp_fromP (wp_ghost ?_)))
  have k₄ := keys.keeps s₄.later.low.keeps; replace ne : l.owed ≠ [] := by simpa using ne
  obtain ⟨n, -, b, box⟩ := k₄.b bits; obtain ⟨own, box'⟩ := k₄.sides ne
  refine wp_bind (wp_up (wp_mono (s₄.fine.spec (spec_settle ne own.2.2.2 ⟨b.2.2.1, _, b.2.2.2⟩ ⟨own.2.1, b.2.1⟩ ⟨box', box⟩) r₁) ?_))
  rintro _ _ ⟨_, _, _, rfl, -, z⟩
  exact wp_pure ⟨rfl, _, _, rfl, (s₄.trans (z.cast (add_zero _).symm (add_zero _).symm id)).cast rfl rfl fun _ => trivial, rfl⟩
theorem wp_housedOpenOn [Judge] {p Q} (h : (∀ i y, w.1.Has i y → p i ∨ w.1.onU = none ∧ l.Has i) → Q () (l, d, w)) : wp (Housed.openOn.V p) (l, d, w) Q := by
  refine wp_bind (wp_up (wp_get (wp_bind (wp_get (wp_up ?_)))))
  unfold openOn.V
  refine wp_bind (wp_get (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_require fun k => h fun i _ ⟨_, m, _⟩ => ?_)))))))
  obtain ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 m
  exact (of_decide_eq_true (List.all_eq_true.1 k i (by simp [Assoc.keys, e]))).imp_right (.imp Option.isNone_iff_eq_none.1
    fun u => let ⟨X, a, b⟩ := List.mem_flatMap.1 u; let ⟨y, b, e⟩ := List.mem_map.1 b; ⟨y, List.mem_flatMap.2 ⟨X, a, b⟩, e⟩)
end Readable.Direct
