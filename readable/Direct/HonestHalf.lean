-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage, for the honest prover: from two row weights to the fold. -/
import Direct.StageHalfSpec
import Direct.HonestMove
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' : Oracles.V} {s s' : State} {L L' : Ledger} {Y : Layout} {M : Matrix} {y : OneRow.V}
  {all : List (Layout.Left F)} {X : Hid → Wide F}
theorem hp_underMasks {shape cells} (calm : L.Calm) (free : L.Free false shape cells)
    (rest : ∀ l, In l (tops shape) → L.Settled fun h => L.mind.next h l - h.tape (cells l)) : hp A (V.send shape false .masked) s L fun y s' L' =>
      s' = s.at none s.opened ∧ L.Talked L' (∃ l, In l (tops shape) ∧ cells l = ·) ∧ ∀ h, L'.path h → ∀ l, In l (tops shape) → y l = L.mind.next h l :=
  hp_masked calm.going nofun (fun _ => nofun) free fun _ _ _ => ⟨rfl, ⟨⟨(Ledger.le_mask free).trans (Ledger.le_said ..), calm.mask free fun h h' u e l m => by
    have := congrFun e l; rw [clip_in _ m, clip_in _ m] at this; linear_combination this - rest l m h h' u, fun _ => id⟩, fun _ => .inr, rfl, rfl, rfl, rfl⟩,
    fun _ p l m => (congrFun p.2 l).symm.trans (clip_in _ m)⟩
theorem Taken.away {x cells} (a : Taken o s L x cells) (b : o.After s L o s' L') (g : ∀ l, In l (tops x.shape) → ¬L'.barred (cells l)) :
    Taken o s' L' x cells :=
  ⟨⟨⟨a.masks.1.1, fun l m => ⟨g l m, (a.masks.1.2 l m).2⟩⟩, fun h l m => .trans (congrArg (x.entry · l)
      (funext fun i => congrArg (· ^ 1) ((b.wrote _ i (a.written i)).2 h))) (a.masks.2 h l m)⟩, fun l => (b.wrote _ l (a.written l)).1, a.even, b.fixed _ a.fixed,
    fun l m => ⟨fun ⟨k, i, e, u⟩ => (a.cells l m).1 ⟨k, i, e, u.imp_left fun u => by have := b.count; omega⟩, (a.cells l m).2⟩, a.apart⟩
/-- A sum-check of the polynomial in the register, with slopes under the masks p. -/
theorem hp_halfRounds {g : Degrees} {ss bits n risk m p cells more} (h : o.Sure s L) (a : Taken o s L m cells) (picks : m.Picks) (shape : m.shape = [g.masks])
    (within : ∀ x ∈ ss, x.Within g.rounds) (plain : ∀ x ∈ ss, ¬ Summand.masked.V x) {G} (is : L.mind.summand = G) (settled : L.Settled G)
    (low : ∀ h, Low g.rounds g.at' (G h)) (b : Taken o s L p more) (pads : n = 0 ∨ p.shape = [g.rounds, n]) (apart : ∀ l l', In l' (tops p.shape) → cells l ≠ more l')
    (slopes : ∀ i j ρ, j < n → L.Settled fun h => L.mind.further i j h ρ - L.mind.of p h [i, j]) :
    hp A (sumcheck.V g ss m bits n risk) s L fun out s' L' => let ρ := pointOf out.point; Ended g ss n out ∧
      Went o s L o s' L' (fun h _ => ∑ v ∈ range (2 ^ g.rounds), G h (bitsAt v)) (fun h _ => (∏ a ∈ range g.rounds, ρ a)⁻¹ * G h ρ) ∧ s'.pending = s.pending ∧
      (n = 0 → Taken o s' L' p more) ∧ ∀ h, L'.path h → ∀ i < g.rounds, ∀ j < n, out.messages[i]! [g.at' i + j] = L.mind.further i j h (upToRound i ρ) := by
  let _ := A.judge; obtain ⟨D, μ, f⟩ := h.shape; subst is
  have none : {n ∈ range ss.length | Summand.masked.V ss[n]!} = ∅ := filter_eq_empty_iff.2 fun n hn => plain _ (by simp [mem_range.1 hn])
  have summed t : L.mind.summed g ss m t = L.mind.summand t := funext fun _ => by simp only [Mind.summed, paddedAt, none, sum_empty, add_zero]
  have inside {i j} (u : i < g.rounds) (v : j < n) : In [i, j] (tops p.shape) := pads.resolve_left (by omega) ▸ InBox.in (.cons u (.cons v .nil))
  rw [← bind_pure (sumcheck.V g ss m bits n risk)]
  refine hp_then (hp_sumcheck (cells := cells) (more := (more [·, ·])) f.state.1 (by simpa using lin_picks picks) h.calm within
    ⟨by rintro _ ⟨⟩; exact ⟨a.masks, _, shape, by rw [padsOf.V, List.filter_eq_nil_iff.2 plain]; rfl⟩,
      fun t t' e => ⟨settled t t' e, fun i lt k => (plain _ (by simp [lt]) k).elim⟩, fun i u j v => ⟨rfl, b.masks.1.2 _ (inside u v),
        fun _ _ => apart _ _ (inside u v), fun i' u' j' v' e => by simpa using b.masks.1.1 (inside u v) (inside u' v') e,
        fun ρ => by simpa only [b.masks.2 _ _ (inside u v)] using slopes i j ρ v⟩⟩) ?_
  rintro out s' L' ⟨ended, -, ⟨δ, k⟩, talk, said⟩
  refine hp_some fun t u => hp_pure ?_
  intro ρ
  have w := went_talked (t := fun h _ => ∑ v ∈ range (2 ^ g.rounds), L.mind.summand h (bitsAt v)) (u := fun h _ => (∏ a ∈ range g.rounds, ρ a)⁻¹ *
    L.mind.summand h ρ) h talk ⟨t, u⟩ k (by rintro z (⟨_, ⟨⟩, u⟩ | ⟨i, u, j, v, e⟩); exacts [⟨m, cells, a, u⟩, ⟨p, more, b, _, inside u v, e⟩]) fun t _ μ u v => by
      simpa only [none, sum_empty, add_zero, summed] using! (said t v.1).2 (summed t ▸ low t) μ (by rintro _ ⟨⟩; exact a.allows u)
  refine ⟨ended, w, k.pending, fun e => b.away w.after fun l u v => (talk.barred _ v).elim (b.masks.1.2 l u).1 ?_, fun t u => (said t u).1⟩
  rintro (⟨_, -, l', -, e⟩ | ⟨_, -, _, v, -⟩); exacts [apart _ _ u e, by omega]
theorem Mind.sample_eq (m : Mind) (h w rows held z lambda r) : m.sample h (5 + w) rows held z lambda r = ∑ v ∈ range (2 ^ (5 + w)), KL.eqF r (5 + w) v •
    ∑ n ∈ range held, ∑ i ∈ range rows, z n * (lambda i * m.get "stage" 1 h [v / 32, i, 8 * (v % 4) + v / 4 % 8, n]) := by
  simp only [Mind.sample, Nat.add_sub_cancel_left, Layout.fold, sum_lanes (L := Mind.onlyRows w rows), eqF_lanes, Layout.onRows, smul_eq_mul, mul_sum,
    sum_comm (s := range held), mul_left_comm (z _)]
  rfl
/-- The slopes lead from one point to another. -/
theorem slopes_sum {T : (ℕ → F) → F} (affine : AffineIn T) (p r : ℕ → F) (n) : let at' a t := T fun b => if b < a then r b else if b = a then t else p b
    T p + ∑ a ∈ range n, (r a - p a) * (at' a 1 - at' a 0) = T fun b => if b < n then r b else p b := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u, v, k⟩ := affine (fun b => if b < n then r b else p b) n
    have e t : (fun b => if b < n then r b else if b = n then t else p b) = Function.update (fun b => if b < n then r b else p b) n t :=
      funext fun b => by grind
    intro _; rw [sum_range_succ, ← add_assoc, ih, show (fun b => if b < n + 1 then r b else p b) = _ from (funext fun b => by grind).trans (e (r n))]
    conv_lhs => rw [show (fun b => if b < n then r b else p b) = _ from (funext fun b => by grind).trans (e (p n))]
    simp +zetaDelta only [e, k, smul_eq_mul]; ring
/-- Sample j of the held syndromes in the prover's register, folded by λ and at this point. -/
def _root_.Readable.OneRow.V.sampled (y : OneRow.V) (Y : Layout) (M : Matrix) (m : Mind) (h : Hid) (j : ℕ) : (ℕ → F) → F :=
  m.sample h (5 + Y.w) Y.rows (M.heldRoom M.committed) (y.weights [j, ·]) (y.lambda [·])
variable (Y M y o s L) in
/-- The corners' samples were true, and the slopes' masks are still unused. -/
structure SampledBy : Prop where
  shapes : y.lambda.shape = [Y.rows] ∧ y.weights.shape = [5 + Y.w + 6, M.heldRoom M.committed] ∧ y.points.length = 5 + Y.w ∧
    y.pads.shape = [5 + Y.w, 5 + Y.w + 6]
  (masked : y.Masked s) (pads : ∃ cells, Taken o s L y.pads cells) (held : L.Settled (L.mind.get "stage" 1))
  corners : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ j < 5 + Y.w + 6,
    ∑ i ∈ range 4, y.onCorner [i] * y.atCorner μ j i = y.sampled Y M L.mind h j (y.points[·]! [j])
theorem SampledBy.form (h : SampledBy o s L Y M y) (f) : SampledBy o s (L.think (·.setForm 4 f)) Y M y :=
  have same n (ne : n ≠ "stage") : (L.mind.setForm 4 f).get n = L.mind.get n := Mind.get_set_ne ne
  have one : (L.mind.setForm 4 f).get "stage" 1 = L.mind.get "stage" 1 := (congrFun Mind.get_set 1).trans (Function.update_of_ne (by decide) ..)
  ⟨h.shapes, h.masked, h.pads.imp fun _ a => { a with
      masks := ⟨a.masks.1, by simpa only [Mind.of, Mind.meanings, Mind.secret, Ledger.think, same "secret" (by decide)] using! a.masks.2⟩
      written := by simpa only [Mind.written, Ledger.think, same "written" (by decide)] using a.written },
    one ▸ h.held.mono (Ledger.le_think _), fun t D μ u j m => (h.corners t D μ { u with
      secret := by simpa only [Mind.written, Mind.secret, Ledger.think, same "written" (by decide), same "secret" (by decide)] using u.secret
      rows := by simpa only [Mind.rows, Ledger.think, same "rows" (by decide)] using u.rows } j m).trans (by
        simp only [OneRow.V.sampled, Mind.sample, Ledger.think, one])⟩
variable (settled : L.Settled X)
include settled
theorem serves_oneRow {x : TwoRows.V} (shape : x.a.shape = [Y.rows]) (held : L.Settled (L.mind.get "stage" 1))
    (forms : ∀ h v, L.mind.form 2 Y.rows h v = Y.Q all (X h) v v ∧ L.mind.form 3 Y.rows h v = Y.l all (X h) v) :
    Serves A (oneRow.V x M (5 + Y.w)) o s L (fun h _ => Y.Q all (X h) (x.a [·]) (x.b [·]) + Y.l all (X h) (x.a [·]))
      (fun y h _ => y.ofQ * Y.Q all (X h) (y.lambda [·]) (y.lambda [·]) + y.ofL * Y.l all (X h) (y.lambda [·]))
      fun y o' s' L' => s.pending ⊆ s'.pending ∧ SampledBy o' s' L' Y M y := serves_of fun h => by
  let _ := A.judge
  have size : Arr.size.V x.a = Y.rows := by simp [Arr.size.V, shape]
  unfold oneRow.V; rw [size]
  refine hp_bind (serves_masks.use h fun m₁ o₁ s₁ L₁ w₁ ⟨_, g₁, p₁, e₁, _, _, t₁, _⟩ => hp_bind (serves_masks.use w₁.sure
    fun m₂ o₂ s₂ L₂ w₂ ⟨_, g₂, p₂, e₂, _, _, t₂, fresh₂, _⟩ => hp_bind (hp_lift (hp_wp (wp_bind (wp_require fun _ => wp_bind (wp_coins_all fun k _ _ _ _ =>
      wp_bind (wp_point_all fun z _ _ hz _ => wp_bind (wp_point_all fun ρ u v _ _ => wp_pure (hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift ?_))))))))))))))
  generalize hn : 5 + Y.w + 6 = n at *
  let room := M.heldRoom M.committed; let g := log2 room
  let S : Samples F := ⟨(x.a [·]), (x.b [·]), k, n, g, room, fun _ => none, fun j b => if b < g then z[g * j + b]!.val 0 else ρ[(5 + Y.w) * j + (b - g)]!.val 0⟩
  obtain ⟨D, μ, f₂⟩ := w₂.sure.shape
  obtain ⟨a, b, d, e⟩ := sure_keeps (f := Mind.samples x room (5 + Y.w) k z ρ m₁) w₂.sure fun _ ne _ => Mind.get_set_ne ne
  have w := (w₁.trans w₂).trans (went_ledger ⟨a, b, d⟩)
  have stage : L₂.mind.get "stage" = L.mind.get "stage" := (w₁.trans w₂).after.registers _ (by decide)
  generalize (fun l => maskCell false m₁.key _) = cells at t₁
  have t := t₁.light w₂.after g₂.light
  have inside {l} (m : In l (tops [4 * n])) : In [l[0]! / 4, l[0]! % 4] (tops m₁.shape) ∧ l = [l[0]!] := by
    obtain _ | ⟨m, _ | _⟩ := m; exact ⟨e₁ ▸ In.pair (by simp at m ⊢; omega) (show _ ≤ 3 by omega), rfl⟩
  refine hp_mono (hp_underMasks (cells := fun l => cells [l[0]! / 4, l[0]! % 4]) a.calm ⟨fun l u l' u' e => ?_, fun l u => t.masks.1.2 _ (inside u).1⟩
    fun l u h h' e => ?_) ?_
  · have := t.masks.1.1 (inside u).1 (inside u').1 e
    simp only [List.cons.injEq] at this; rw [(inside u).2, (inside u').2]; congr 1; omega
  · simp only [Ledger.think, Mind.samples, Mind.next_say, t.masks.2 _ _ (inside u).1, add_sub_cancel_right, Mind.sample, stage, held h h' (w.after.le.same _ _ e)]
  rintro sent _ L₃ ⟨rfl, talk, said⟩
  refine hp_some fun h₀ u₀ => ?_
  have w₃ := went_talked (t := 0) (u := 0) a talk ⟨h₀, u₀⟩ (gains_at f₂.state.1 none v) (fun _ ⟨l, u, k⟩ => ⟨_, _, t.light b e, _, (inside u).1, k⟩) fun _ _ _ _ _ => rfl
  have t₃ := (t₂.light b e).away w₃.after fun l u k => (talk.barred _ k).elim (t₂.masks.1.2 l u).1 fun ⟨l', u', k⟩ => (t₁.cells _ (inside u').1).1 (k ▸ (fresh₂ l).1)
  refine hp_bind (serves_masks.use w₃.sure fun m o₄ s₄ L₄ w₄ ⟨_, g₄, p, sm, _, _, taken, fresh, _⟩ => hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift ?_)))))
  obtain ⟨ss, eq, within, plain, left⟩ := overCorners_eq (m := m)
  obtain ⟨a₅, b₅, d₅, e₅⟩ := sure_keeps (f := Mind.corners x k) w₄.sure fun _ _ _ => rfl
  have w₅ := ((w.trans w₃).trans w₄).trans (went_ledger ⟨a₅, b₅, d₅⟩)
  have stage₄ : L₄.mind.get "stage" = L.mind.get "stage" := w₅.after.registers _ (by decide)
  rw [eq]
  refine hp_then (hp_halfRounds a₅ (taken.light b₅ e₅) p sm within plain (G := fun t => Y.atCorners all (X t) S ([2⁻¹ ^ 2, -2⁻¹ ^ 2].getD · 0) ([2⁻¹, 2⁻¹].getD · 0))
    (funext₂ fun t r => ?_) ((settled.map (Y.atCorners all · _ _ _)).mono w₅.after.le) (fun _ => corners_low _ _) ((t₃.light w₄.after g₄.light).light b₅ e₅) (.inl rfl)
    (fun l l' u e => (t₃.cells l' u).1 (e ▸ (fresh l).1)) fun _ _ _ => nofun) ?_
  · rw [Layout.atCorners, ← (forms t _).1, ← (forms t _).2]; simp only [Ledger.think, Mind.corners, Mind.form, stage₄, size]; rfl
  rintro out s₆ L₆ ⟨ended, w₆, pending, t₆, -⟩
  refine hp_pure ?_
  obtain ⟨r, r', c₀, c₁, _, _, _, rfl, weights, coefs⟩ := left _ ended
  refine hp_bind (hp_lift (hp_of (wp_weighSamples (S := S) ⟨rfl, ⟨hz, fun _ _ _ m => (if_pos m).symm⟩, fun _ _ _ _ => by simp [S]⟩ rfl) ?_))
  rintro ⟨W, ps⟩ _ ⟨rfl, h₁, h₂, h₃⟩
  refine hp_bind (hp_lift (hp_of (wp_lambdaAt (S := S) size rfl rfl rfl weights) ?_))
  rintro l _ ⟨rfl, h₄, h₅⟩
  simp only [Layout.corners_sum S two_halves, coefs] at w₆
  have all' := w₅.same.trans w₆
  have stage₆ : L₆.mind.get "stage" = L.mind.get "stage" := all'.after.registers _ (by decide)
  have late := after_trans w₄.after (after_trans b₅ w₆.after)
  refine hp_pure ⟨by simpa only [Layout.Q, Layout.l, Layout.onRows_congr h₅] using all', pending ▸ List.Subset.trans (g₁.trans g₂).pending g₄.pending,
    hn ▸ ⟨h₄, h₁, h₂, e₂⟩, ⟨p₁, p₂, late.fixed _ t.fixed, (t₆ rfl).fixed⟩, ⟨_, t₆ rfl⟩, stage₆ ▸ held.mono all'.after.le, fun h D μ u j m => ?_⟩
  have u₃ := (late.allows _ _ _ u).1
  rw [hn] at m
  have corner i (lt : i < 4) : sent [4 * j + i] - m₁.at μ 1 [j, i] = L.mind.sample h (5 + Y.w) Y.rows room (KL.eqF (z[g * j + ·]!.val 0) g)
      (S.corner Y i) (ρ[(5 + Y.w) * j + ·]!.val 0) := by
    rw [said h u₃.path _ (In.single (show _ ≤ 4 * n - 1 by omega)), SecretV.at, t.allows (b.allows _ _ _ (w₃.after.allows _ _ _ u₃).1).1]
    simp only [Ledger.think, Mind.samples, Mind.next_say, List.getElem!_cons_zero, Run.split_at lt, Mind.of, SecretV.at, Mind.meanings,
      add_sub_cancel_right, Mind.sample, stage, size]; rfl
  rw [sum_congr rfl fun i lt => by rw [OneRow.V.atCorner, weights i (mem_range.1 lt), corner i (mem_range.1 lt)]]
  simp only [OneRow.V.sampled, Mind.sample_eq, stage₆, smul_eq_mul, mul_sum, sum_comm (s := range 4)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun q hq => sum_congr rfl fun i hi => ?_
  rw [(h₃ j m).1 q (mem_range.1 hq), h₅ i (mem_range.1 hi), eqF_congr fun b lt => (h₃ j m).2 b lt, Samples.lambda, sum_mul, mul_sum, mul_sum,
    eqF_congr (z := S.w j) (g := S.g) fun b lt => if_pos lt]
  exact sum_congr rfl fun _ _ => by simp only [S, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left]; ring
theorem serves_bindLanes (k : SampledBy o s L Y M y) (form : ∀ h, L.mind.form 4 (5 + Y.w) h = Y.atLanes all (X h) y.ofQ y.ofL (y.lambda [·])) :
    Serves A (bindLanes.V y Y.half) o s L (fun h _ => y.ofQ * Y.Q all (X h) (y.lambda [·]) (y.lambda [·]) + y.ofL * Y.l all (X h) (y.lambda [·]))
      (fun out h _ => Reduced.coef.V out.left.head! 0 * Y.atLanes all (X h) y.ofQ y.ofL (y.lambda [·]) (pointOf out.point))
      fun out _ s' L' => s.pending ⊆ s'.pending ∧ BoundAt Y (pointOf out.point) out.left.head! ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ →
        ∀ j < 5 + Y.w + 6, y.claimed out μ j = y.sampled Y M L.mind h j (pointOf out.point) := serves_of fun h => by
  let _ := A.judge
  obtain ⟨⟨rows, weights, long, shape⟩, -, ⟨more, pads⟩, held, corners⟩ := k
  refine hp_bind (serves_masks.use h fun m o₁ s₁ L₁ w₁ ⟨_, g₁, picks, sm, _, _, taken, fresh, _⟩ => hp_bind (hp_lift (hp_ghost (hp_lift ?_))))
  obtain ⟨ss, eq, within, plain, left⟩ := laneRounds_eq (m := m) long
  obtain ⟨a, b, d, e⟩ := sure_keeps (f := Mind.lanes y) w₁.sure fun _ _ _ => rfl
  have stage : L₁.mind.get "stage" = L.mind.get "stage" := w₁.after.registers _ (by decide)
  have le := w₁.after.le.trans b.le
  have t := (pads.light w₁.after g₁.light).light b e
  rw [weights, List.head!_cons] at eq left; rw [eq]
  refine hp_mono (hp_halfRounds a (taken.light b e) picks (long ▸ sm) within plain (G := fun t => Y.atLanes all (X t) y.ofQ y.ofL (y.lambda [·]))
    (funext fun t => Eq.trans (by simp only [Ledger.think, Mind.lanes, long]; unfold Mind.form; rw [stage]) (form t)) ((settled.map (Y.atLanes all · _ _ _)).mono le)
    (fun _ => lanes_low _ _ _) t (.inr shape) (fun l l' u e => (pads.cells l' u).1 (e ▸ (fresh l).1)) fun i j ρ _ t t' e => ?_) ?_
  · simp only [Ledger.think, Mind.lanes, Mind.of, SecretV.at, Mind.meanings, Mind.secret, add_sub_cancel_right, Mind.sample, stage, held t t' (le.same _ _ e)]
  rintro out s' L' ⟨ended, w, pending, -, said⟩
  obtain ⟨len, bound, coef⟩ := left _ ended
  simp only [Layout.lanes_sum, ← coef] at w
  refine ⟨(w₁.same.trans (went_ledger ⟨a, b, d⟩)).trans w, pending ▸ g₁.pending, bound, fun h D μ u j m => ?_⟩
  have u₁ := (w.after.allows _ _ _ u).1
  have affine : AffineIn (y.sampled Y M L.mind h j) := by
    rw [OneRow.V.sampled, funext (Mind.sample_eq _ _ _ _ _ _ _)]; exact .sum (affine_eqF _) _ _
  refine Eq.trans (congrArg₂ (· + ·) (corners h D μ (w₁.after.allows _ _ _ (b.allows _ _ _ u₁).1).1 j m) (sum_congr (congrArg _ long) fun i lt => ?_))
    ((slopes_sum affine _ (pointOf out.point) (5 + Y.w)).trans ?_)
  · replace lt := mem_range.1 lt
    have := said h u.path i lt j m
    rw [show Degrees.at' _ i = 2 by simp [Degrees.at']] at this
    rw [this, pointOf_at (len.1 ▸ lt), SecretV.at, t.allows u₁]
    simp +contextual only [Ledger.think, Mind.lanes, Mind.of, SecretV.at, Mind.meanings, Mind.secret, add_sub_cancel_right, OneRow.V.sampled, Mind.sample, stage, long, rows,
      weights, upToRound, if_true, List.head!_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
  · simp only [OneRow.V.sampled, Mind.sample_eq, eqF_congr (z' := pointOf out.point) fun b m => if_pos m]
end Readable.Direct
