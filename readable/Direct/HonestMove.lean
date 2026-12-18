-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move, for the honest prover. -/
import Direct.HonestTake
import Direct.HonestSumcheck
import Direct.Move
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {A : Aim} {o : Oracles.V} {s s' : State} {L L' : Ledger} {ss : List Summand.V} {bits : Option ℕ} {bare : Bool} {least alive : ℕ}
/-- Messages under masks that were taken, and steps of P. -/
theorem went_talked {C δ} {t u : [Decoding] → Hid → Meanings → F} (h : o.Sure s L) (talk : L.Talked L' C) (some : ∃ h, L'.path h) (g : Gains s s' δ)
    (taken : ∀ z, C z → ∃ x cells, Taken o s L x cells ∧ ∃ l, In l (tops x.shape) ∧ cells l = z)
    (worth : ∀ h (D : Decoding) μ, L.Allows h D μ → L'.good h → s'.worth μ + u h μ = s.worth μ + t h μ) : Went o s L o s' L' @t @u :=
  have a := sure_taken h talk.toSpent some talk.keeps talk.rest.1 talk.rest.2.2 taken
  { (went_ledger a).trans (went_gains a.1 g) with holds t _ μ p q _ e := have p' := (a.2.1.allows _ _ _ p).1
      ⟨by linear_combination e.1 + worth t _ μ p' ⟨p.path, q⟩, (owes_gains (h.fine _ _ _ p').1 g).2 e.2⟩ }
theorem hp_move {Q} (h : ∀ vs, Fits ss bare least vs → let g := degreesOf ss bare least vs
    hp A (if bare then pure none else some <$> masks.V [g.masks + padsOf.V (vs.map (·.1))]) (o, s) L fun m p L =>
      hp A (sumcheck.V g (vs.map (·.1)) m (bits.getD Setting.parameters.work) 0 (degreeRisk alive)) p.2 (L.think (Mind.products g (vs.map (·.1)) (filled vs)))
        fun out s' L' => (∃ h, L'.path h) → s'.Fine ∧ ∀ s'', Gains s' s'' (fun _ => (unveiled out vs).2.sum) →
          Q { out with left := (unveiled out vs).1 } (p.1, s'') L') : hp A (moveAlive.V alive ss bits bare least) (o, s) L Q := by
  let _ := A.judge
  refine hp_bind (hp_lift (hp_wp (wp_require fun axes => ?_)))
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at axes
  refine hp_bind (hp_lift (hp_wp (wp_choice fun l => ?_)))
  generalize e : List.mapIdx _ _ = vs
  have veils : List.Forall₂ Veils (Sumcheck.placed ss least) vs := e ▸ veils_all fun x m => (axes x m).1
  simp -zeta only [List.unzip_eq_map (l := vs)]
  extract_lets +onlyGivenNames g
  refine hp_bind (hp_lift (hp_wp (wp_require fun fits => ?_)))
  replace h := h vs ⟨fun x m => (axes x m).2, veils, fun x m => show Summand.fits.V x g _ ∧ (_ → _ ≤ g.at' 4) by
    simpa [Option.isSome_iff_ne_none, imp_iff_not_or] using List.all_eq_true.1 fits x m⟩
  extract_lets jp
  cases bare <;> exact hp_then h fun _ _ _ h => hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_pure (hp_bind (hp_lift (hp_mono h fun _ _ L' q =>
    hp_some fun t u => hp_wp (wp_unveil (Q := (Q · · L')) (wp_mono (wp_addKnown (q ⟨t, u⟩).1) fun _ => (q ⟨t, u⟩).2))))))))))
theorem serves_someMasks {n} : Serves A (if bare then pure none else some <$> masks.V [n]) o s L 0 0 fun m o' s' L' => Still o o' ∧ Gentle o s L o' s' L' ∧
    m.isSome = !bare ∧ ∃ cells, ∀ x ∈ m, x.Linear ∧ x.shape = [n] ∧ Taken o' s' L' x cells ∧ ∀ l, o.Unused s (cells l) := serves_of fun h => by
  let _ := A.judge; cases bare
  · exact hp_map (serves_masks.use h fun x _ _ _ w ⟨a, b, d, e, _, _, f, g, _⟩ => ⟨w, a, b, rfl, _, by rintro _ ⟨⟩; exact ⟨d.linear, e, f, (g · |>.1)⟩⟩)
  · exact hp_pure ⟨.refl h, ⟨.refl, rfl, rfl, rfl, fun _ _ => rfl⟩, .refl, rfl, default, nofun⟩
theorem bareEntry_operands {g Y Y' ρ} (e : ∀ n < ss.length, ∀ i < ss[n]!.unknown.length, Y n i = Y' n i) : bareEntry g ss Y ρ = bareEntry g ss Y' ρ := by
  have op ρ n (m : n ∈ range ss.length) i (l : i ∈ range ss[n]!.unknown.length) : ss[n]!.operand ρ (Y n) i = ss[n]!.operand ρ (Y' n) i := by
    simp only [Summand.V.operand, e n (mem_range.1 m) i (mem_range.1 l)]
  funext a i; unfold bareEntry; congr 1
  · congr; funext x; congr; funext ρ; exact sum_congr rfl fun n m => congrArg (_ * ·) (prod_congr rfl fun j l => by rw [op ρ n m j l])
  · exact sum_congr rfl fun n m => sum_congr rfl fun j l => by rw [op ρ n (mem_filter.1 m).1 j l]
/-- An advised operand adds a masked value. -/
theorem unveiled_of {vs} (fits : Fits ss bare least vs) (e : padsOf.V (vs.map (·.1)) = padsOf.V ss) : vs.map (·.1) = Sumcheck.placed ss least ∧ ∀ v ∈ vs, v.2 = [] := by
  have same : padsOf.V (Sumcheck.placed ss least) = padsOf.V ss := by
    simp only [padsOf.V, Sumcheck.placed, List.filter_map, List.map_map, Function.comp_def, placed_same]
  have more {g zs vs} (h : List.Forall₂ Veils zs vs) (fit : ∀ v ∈ vs, Summand.fits.V v.1 g (!bare)) :
      padsOf.V zs + (vs.map (·.2.length)).sum ≤ padsOf.V (vs.map (·.1)) := by
    induction h with
    | nil => simp
    | @cons z v _ _ a _ ih =>
      have := ih fun v m => fit v (.tail _ m)
      simp only [padsOf.V, List.map_cons, List.filter_cons, List.sum_cons] at this ⊢
      by_cases u : v.2 = []; · rw [a.none u, u]; split <;> simp <;> omega
      rw [if_pos (a.masked (fit v (.head _)) u)]; have := a.length; split <;> simp only [List.map_cons, List.sum_cons] <;> omega
  have := more fits.veils fun v m => (fits.fits _ (List.mem_map_of_mem m)).1
  have none v (m : v ∈ vs) : v.2 = [] := List.length_eq_zero_iff.1 (List.sum_eq_zero_iff.1 (by omega) _ (List.mem_map_of_mem (f := (·.2.length)) m))
  refine ⟨List.ext_getElem (by simp [fits.veils.length_eq]) fun n a b => ?_, none⟩
  rw [List.getElem_map]; exact (fits.veils.get b (by simpa using a)).none (none _ (List.getElem_mem _))
/-- **The move.** Operands come from the registers operand. A bare move's are the same in all states. -/
theorem serves_moveAlive' (settled : ∀ h h', (if bare then L.path h ∧ L.path h' else L.Same h h') →
      ∀ n < ss.length, ∀ i < ss[n]!.unknown.length, ∀ l, InBox l (ss[n]!.sizes ss[n]!.unknown[i]!.1) → L.mind.operand n i h l = L.mind.operand n i h' l) :
    Serves A (moveAlive.V alive ss bits bare least) o s L (fun h _ => valueAll ss (L.mind.operand · · h)) (fun out h _ => owedAll ss (L.mind.operand · · h) out.left)
      fun out o' s' L' => (Still o o' ∧ Gentle o s L o' s' L' ∧ out.point.length = roundsOf ss least ∧ Moved ss out.point out.left) ∧
        (bare → out.values.shape = [padsOf.V ss] → ∀ h, L'.path h → out.Says (bareEntry (degrees.V (roundsOf ss least) (Sumcheck.placed ss least) bare) (Sumcheck.placed ss least) (L.mind.operand · · h) (pointOf out.point))) := by
  refine serves_of fun h => hp_move fun vs fits => serves_someMasks.use h fun m o' s₁ L₁ w ⟨still, gentle, has, cells, taken⟩ => ?_
  let _ := A.judge; obtain ⟨D, μ, f⟩ := w.sure.shape
  have axis n (k : n ∈ range ss.length) := fits.axes ss[n]! (by simp [mem_range.1 k])
  have same : L₁.mind.operand = L.mind.operand := by unfold Mind.operand; rw [gentle.operand]
  refine hp_mono (hp_sumcheck_dense (cells := cells) f.state.1 (fun x u => (taken x u).1) w.sure.calm (fun x u => has ▸ (fits.fits x u).1)
    (fun x u => ⟨(taken x u).2.2.1.masks, _, (taken x u).2.1, le_rfl⟩) fun t t' e n lt => ?_) ?_
  · rw [List.length_map, fits.length] at lt; obtain ⟨a, b, c, -⟩ := fits.at' lt
    intro i _; rw [same, filled, b, c]
    by_cases m : i ∈ range (Sumcheck.placed ss least)[n]!.unknown.length; swap
    · simp only [Summand.V.filled, a.length, Nat.add_sub_cancel, if_neg (mt mem_range.2 m), implies_true]
    rw [(a.old _ m).1, (a.old _ m).1, (a.old 0 m).2, a.sizes]; rw [placed_at lt] at m ⊢; simp only [Summand.V.sizes, placed_same, mem_range] at m ⊢
    rw [List.map_congr_left fun a k => placed_size ((axis n (mem_range.2 lt)).unknown (mem_range.2 m) a k)]
    refine settled t t' ?_ n lt i m; rw [has] at e
    cases bare; exacts [w.after.le.same _ _ e, ⟨w.after.le.path e.1, w.after.le.path e.2⟩]
  rintro out s' L' ⟨⟨ended, -, ⟨δ, g⟩, talk, worth⟩, told⟩ p
  refine ⟨g.fine, fun s'' g' => ?_⟩; replace g := g.trans g'
  obtain ⟨a, b, d, e⟩ := sure_keeps (f := Mind.products (degreesOf ss bare least vs) (vs.map (·.1)) (filled vs)) w.sure fun _ _ _ => rfl
  refine ⟨(w.same.trans (went_ledger ⟨a, b, d⟩)).trans (went_talked a talk p g (fun z u => ?_) fun t _ μ u v => ?_), ⟨still,
    ⟨fun z u => u.elim (fun u => (talk.barred z u).elim (gentle.light z <| .inl ·) ?_) fun u => gentle.light z ((sure_gains w.sure g).2.2.2 z (.inr u)),
      g.pending ▸ gentle.pending, (Mind.keeps_of talk.mind (by decide)).trans gentle.operand⟩, ended.point.1, ended.moved fits⟩, fun e wide t q => ?_⟩; rotate_right
  · obtain ⟨u, told⟩ := told (by simpa [e] using has)
    obtain ⟨is, none⟩ := unveiled_of fits (u ▸ congrArg (·[0]!) wide)
    have := told t q; rw [degreesOf, same, bareEntry_operands (Y' := (L.mind.operand · · t)) fun n lt i l => ?_, is] at this; · exact this
    obtain ⟨-, b, c, -⟩ := fits.at' (n := n) (by simpa [fits.length] using lt)
    rw [filled, c, none _ (by simp [List.length_map _ ▸ lt]), Summand.V.filled]; exact if_pos l
  · obtain ⟨x, u, v⟩ | ⟨_, -, _, u, -⟩ := u; exacts [⟨x, cells, (taken x u).2.2.1.light b e, v⟩, nomatch u]
  · have := worth t v.1 μ fun x k => ((taken x k).2.2.1.light b e).allows u
    rw [same, show ∑ n ∈ _, _ = _ from ended.owed fits (L.mind.operand · · t), show ∑ n ∈ _, _ = _ from fits.value (L.mind.operand · · t)] at this
    rw [g'.worth]; linear_combination this
  · rintro (⟨x, k, l, -, rfl⟩ | ⟨_, -, _, k, -⟩); exacts [.inr ((taken x k).2.2.2 l), nomatch k]
theorem serves_moveAlive (settled : ∀ h h', (if bare then L.path h ∧ L.path h' else L.Same h h') →
      ∀ n < ss.length, ∀ i < ss[n]!.unknown.length, ∀ l, InBox l (ss[n]!.sizes ss[n]!.unknown[i]!.1) → L.mind.operand n i h l = L.mind.operand n i h' l) :
    Serves A (moveAlive.V alive ss bits bare least) o s L (fun h _ => valueAll ss (L.mind.operand · · h)) (fun out h _ => owedAll ss (L.mind.operand · · h) out.left)
      fun out o' s' L' => Still o o' ∧ Gentle o s L o' s' L' ∧ out.point.length = roundsOf ss least ∧ Moved ss out.point out.left :=
  serves_of fun h => (serves_moveAlive' settled).use h fun _ _ _ _ w q => ⟨w, q.1⟩
theorem serves_move (settled : ∀ h h', (if bare then L.path h ∧ L.path h' else L.Same h h') →
      ∀ n < ss.length, ∀ i < ss[n]!.unknown.length, ∀ l, InBox l (ss[n]!.sizes ss[n]!.unknown[i]!.1) → L.mind.operand n i h l = L.mind.operand n i h' l) :
    Serves A (move.V ss bits bare least) o s L (fun h _ => valueAll ss (L.mind.operand · · h)) (fun out h _ => owedAll ss (L.mind.operand · · h) out.left)
      fun out o' s' L' => Still o o' ∧ Gentle o s L o' s' L' ∧ out.point.length = roundsOf ss least ∧ Moved ss out.point out.left := serves_moveAlive settled
end Readable.Direct
