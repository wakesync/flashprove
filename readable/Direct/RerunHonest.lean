-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A class without a circuit, for the honest prover. -/
import Direct.Rerun
import Direct.HonestMove
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {n unit : ℕ} {W : SecretV} {Φ : Values → Values} {w : LeafV} {y : Values}
local notation "c" => Setting.parameters.cards
theorem coefficients_spec {f : F → F} (h : OfDegree 64 f) : ∀ t, f t - linePowers (coefficients f) t = f 0 :=
  Classical.epsilon_spec (h.coefs.imp fun _ e t => sub_eq_of_eq_add ((e t).trans (congrArg _ (sum_congr rfl fun _ _ => mul_comm ..))))
/-- The first message is g, which reads the mask of the second. -/
theorem hp_drawLine {shape cells} {g : Hid → (F → Values) → ℕ → F} (calm : L.Calm) (masks : L.Masks W cells) (size : W.shape = [c, 64 + 2 ^ unit * n]) (pos : 0 < c)
    (boxed : clip (tops [2 ^ unit * n, c]) w = w) (settled : L.Settled g)
    (next : ∀ h l, L.mind.next h l = g h (onLine (2 ^ unit * n) w (L.mind.of W h)) l[0]! + L.mind.of W h [0, l[0]!]) :
    hp A (drawLine.V unit n (applies [2 ^ unit * n, c] shape Φ) W w) s L fun x s' L' => (∃ u o, s' = s.at u o) ∧ x.onLow.shape = [2 ^ unit] ∧
      L.Talked L' (∃ l, In l (tops W.shape) ∧ cells l = ·) ∧ ∀ h, L'.path h → let m := L.mind.of W h; let line := onLine (2 ^ unit * n) w m
        x.y.entry = Φ (line (x.t [])) ∧ (∀ k < 64, x.g [k] - m [0, k] = g h line k) ∧ ∀ j < 2 ^ unit * n, ∀ card < c, x.u [j, card] = m [card, 64 + j] + x.s.val 0 * w [j, card] := by
  let _ := A.judge
  have inv (a : F) (ne : a ≠ 0) := eq_inv_of_mul_eq_one_left (inverse_coin ne)
  unfold drawLine.V applies coinsByCard.V; generalize prime - 2 = d at inv ⊢
  simp only [pure_bind]; generalize 2 ^ unit * n = N at *
  let valid (b : ℕ) l := b = 0 ∧ InBox l [64] ∨ b = 1 ∧ InBox l [N, c]
  let at' (b : ℕ) (l : List ℕ) := if b = 0 then [0, l[0]!] else [l[1]!, 64 + l[0]!]
  have within b l (v : valid b l) : In (at' b l) (tops W.shape) := size ▸ InBox.in (by
    obtain ⟨rfl, _ | ⟨_, _ | _⟩⟩ | ⟨rfl, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := v <;> simp [at'] <;> omega)
  have lined : L.Lined false valid fun b l => cells (at' b l) := ⟨fun b l b' l' u v e => by
    have := masks.1.1 (within _ _ u) (within _ _ v) e
    obtain ⟨rfl, _ | ⟨_, _ | _⟩⟩ | ⟨rfl, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := u <;> obtain ⟨rfl, _ | ⟨_, _ | _⟩⟩ | ⟨rfl, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := v <;>
      simp [at'] at this ⊢ <;> omega, fun b l u => masks.1.2 _ (within _ _ u)⟩
  refine hp_bar_last ?_
  hp_use hp_talk lined (.refl calm.going) (fun l u => .inl ⟨rfl, inBox_of_in (by simp) u⟩) nofun nofun
  rintro sent _ L₁ ⟨-, rfl, talk, -, mind, said⟩; hp_step
  refine hp_wp (wp_strings_all fun x _ => ?_)
  have ne := (CoinV.Drawn.ne (k := { size := 1, raw := x }) rfl 0).1
  generalize CoinV.mk .. = x at ne ⊢
  hp_step
  by_cases zero : 0 ∈ [N, c]; · exact fun _ _ => honest_ite (absurd zero)
  refine hp_mono (hp_talk lined (talk.think (Mind.quiet_set ..)) (fun l u => .inr ⟨rfl, inBox_of_in zero u⟩) nofun nofun) ?_
  rintro u _ L₂ ⟨-, rfl, talk', le, -, said'⟩
  simp only [Ledger.think, Mind.next_say, mind] at said'
  have first h (p : L₂.path h) k (lt : k < 64) : sent [k] - L.mind.of W h [0, k] = g h (onLine N w (L.mind.of W h)) k := by
    rw [said h (le.path p :), clip_inside (by simpa), next]; simp
  have second h (p : L₂.path h) j (a : j < N) card (b : card < c) : u [j, card] = L.mind.of W h [card, 64 + j] + x.val 0 * w [j, card] := by
    rw [said' h p, clip_inside (by simp [a, b])]; rfl
  refine hp_wp (wp_bind (wp_define_clip fun t _ ht => wp_bind (wp_point_all fun r _ _ _ _ => wp_bind (wp_eqArray_if fun low e _ =>
    wp_bind (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure (wp_pure ⟨_, ⟨_, _, rfl⟩, e, talk'.talked calm
      (fun _ ⟨_, _, _, v, e⟩ => ⟨_, within _ _ v, e⟩) ?_, fun h p => ⟨?_, first h p, second h p⟩⟩)))))))
  · rintro _ ⟨b, -, l, v, rfl⟩ h h' same
    have two j a card b := add_right_cancel ((second h same.left j a card b).symm.trans (second h' same.right j a card b))
    dsimp only; rw [← masks.2 h _ (within _ _ v), ← masks.2 h' _ (within _ _ v)]
    obtain ⟨rfl, _ | ⟨a, _ | _⟩⟩ | ⟨rfl, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ := v; swap; · exact two _ a _ b
    have := (first h same.left _ a).trans (.trans (by
      rw [settled h h' ((talk'.le.trans (Ledger.le_bar _)).same _ _ same)]
      refine congrArg (g h' · _) (funext₂ fun _ _ => congrArg _ (congrArg _ (congrFun (clip_congr fun l v => ?_) _)))
      obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := inBox_of_in zero v; exact two _ a _ b) (first h' same.right _ a).symm)
    exact sub_right_injective this
  · replace ht : t [] = (x.val 0)⁻¹ := by simp [ht, inv _ ne]
    dsimp only; rw [ht, onLine_eq ne boxed (second h p) zero]
theorem WordsClaimed.went {words d p} (h : WordsClaimed o s words d p) (sure : o.Sure s L) (held : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ q ∈ words, HasWords o q.2 q.1) :
    Went o s L p.1 p.2 L (fun _ _ => d) 0 := by
  obtain ⟨⟨_, _, rfl⟩, step⟩ := h
  have fine h D μ p := (sure.fine h D μ p).1
  exact ⟨{ sure with fine _ _ _ p := ⟨(step _ (fine _ _ _ p)).2.1, { (sure.fine _ _ _ p).2 with }⟩ }, { (after_refl (o := o)).1 with allows _ _ _ p := ⟨p, (step _ (fine _ _ _ p)).1⟩ },
    (after_refl (o := o)).2.1, fun _ _ _ p _ r z => by simpa using ((step _ (fine _ _ _ p)).2.2 (held _ _ _ p) r).2 z⟩
/-- **Complete and hiding.** -/
theorem serves_alongLine {k : Kept.V} {shape wholes sizes} (along : Along 64 w y Φ) (fit : ∀ q ∈ wholes.zip sizes, q.1.shape = [c, q.2])
    (b : ∀ z ∈ wholes, Lin z.entry ∧ ∃ v, L.Settled v ∧ L.Has z v) (held : ∀ h (D : Decoding) μ, L.Allows h D μ → HasWords o k w) :
    Serves A (alongLine.V unit (applies w.shape shape Φ) w k wholes sizes) o s L (fun _ μ => oldClaim wholes sizes μ y) 0 fun _ o' s' L' =>
      o.Light s L o' s' L' ∧ s.pending ⊆ s'.pending ∧ o'.stack = o.stack ∧ o'.ending = o.ending := serves_of fun sure => by
  let _ := A.judge
  obtain ⟨plain, boxed, -⟩ := held _ _ _ (L.allows sure.some.choose_spec)
  unfold alongLine.V; hp_step; rename_i e
  generalize w.shape[0]! / 2 ^ unit = n at e ⊢
  replace e := of_decide_eq_true e
  refine serves_masks.use sure fun W o₀ s₀ L₀ w₀ ⟨pooled, g₀, picks, size, _, _, taken, unused, _⟩ => ?_
  hp_step; rw [e] at boxed ⊢
  have old h D μ h' D' μ' (p : L₀.Allows h D μ) (q : L₀.Allows h' D' μ') (same : L₀.Same h h') : oldClaim wholes sizes μ = oldClaim wholes sizes μ' :=
    oldClaim_congr fun z m a u d v => by
      obtain ⟨-, _, settled, has⟩ := b _ (List.of_mem_zip m).1; have i : InBox [a, d] z.1.shape := by rw [fit z m]; exact .cons u (.cons v .nil)
      rw [has.after w₀.after _ _ _ p _ i, has.after w₀.after _ _ _ q _ i, settled.mono w₀.after.le _ _ same]
  generalize e₁ : L₀.think _ = L₁
  obtain ⟨a₁, b₁, d₁, light⟩ : o₀.Sure s₀ L₁ ∧ o₀.After s₀ L₀ o₀ s₀ L₁ ∧ o₀.Frame L₀ o₀ s₀ L₁ ∧ o₀.Light s₀ L₀ o₀ s₀ L₁ := e₁ ▸ sure_keeps w₀.sure fun _ a _ => Mind.get_set_ne a
  have mind : L₁.mind.meanings = L₀.mind.meanings := e₁ ▸ Mind.meanings_of (Mind.quiet_set ..)
  replace taken := taken.light b₁ light
  obtain ⟨D, μ, f₀⟩ := a₁.shape
  refine hp_mono (hp_drawLine (g := fun h line => coefficients fun t => oldClaim wholes sizes (L₀.mind.meanings h) (Φ (clip (tops [2 ^ unit * n, c]) (line t))))
    a₁.calm taken.masks size f₀.state.2.1 boxed (fun h h' p => ?_) fun h l => ?_) ?_
  · have p := b₁.le.same _ _ p; simp only [old _ _ _ _ _ _ (L₀.allows p.left) (L₀.allows p.right) p]
  · simp only [Mind.of, mind]; rw [← e₁]; exact congrFun (congrFun Mind.next_say h) l
  rintro x _ L₂ ⟨⟨_, _, rfl⟩, low, talk, said⟩
  hp_sure wp_lineClaim (f₀.state.1.at _ _) picks.linear fun z m => (b z m).1
  intro _ s₁ g
  refine hp_some fun t p => ?_
  have w₂ := went_talked (t := fun _ μ => oldClaim wholes sizes μ y) (u := fun _ _ => ∑ card ∈ range c, ∑ h ∈ range n, ∑ l ∈ range (2 ^ unit),
      x.s.val 0 * x.onRun [card, h] * x.onLow [l] * w [2 ^ unit * h + l, card]) a₁ talk ⟨t, p⟩ g.at (fun _ u => ⟨W, _, taken, u⟩) fun h _ μ u v => by
    obtain ⟨i, j, k⟩ := said h v.1
    have p := (b₁.allows _ _ _ u).1
    have on : W.at μ 1 = L₁.mind.of W h := by rw [SecretV.at, taken.allows u]; rfl
    have line t : clip (tops [2 ^ unit * n, c]) (onLine (2 ^ unit * n) w (L₁.mind.of W h) t) = onLine (2 ^ unit * n) w (L₁.mind.of W h) t := funext fun l => by
      by_cases i : In l (tops [2 ^ unit * n, c]); exacts [if_pos i, (if_neg i).trans (by rw [onLine, ← boxed, clip, clip, if_neg i, if_neg i]; simp)]
    have := coefficients_spec (oldClaim_degree (wholes := wholes) (sizes := sizes) (μ := μ) (along.2 w (clip (tops [2 ^ unit * n, c]) fun l => L₁.mind.of W h [l[1]!, 64 + l[0]!]))) (x.t [])
    simp only [line, old _ _ _ _ _ _ (L₀.allows p.path) p (.refl p.path)] at j
    rw [g.worth, State.worth_at, on, add_assoc, add_assoc, ← each_words, i, linePowers, sum_congr rfl fun k m => by rw [j k (mem_range.1 m)],
      show x.each _ _ _ = 0 from sum_eq_zero fun _ a => sum_eq_zero fun _ b => sum_eq_zero fun _ d => by
        rw [k (2 ^ unit * _ + _) ((Nat.add_lt_add_left (mem_range.1 d) _).trans_le (Nat.mul_le_mul_left _ (mem_range.1 b))) _ (mem_range.1 a)]; ring, add_zero]
    simp only [zero_mul, add_zero, along.1] at this
    exact congrArg _ this
  have w₂ := (w₀.same.trans (went_ledger ⟨a₁, b₁, d₁⟩)).trans w₂
  obtain ⟨D, μ, f₂⟩ := w₂.sure.shape
  refine hp_of (wp_claimWords e low f₂ plain) ?_
  intro _ _ q; have := q.went w₂.sure fun _ _ _ p => by rintro _ ⟨⟩; exact (held _ _ _ (w₂.after.allows _ _ _ p).1).later (w₂.after.allows _ _ _ p).2.stack
  obtain ⟨⟨_, _, rfl⟩, -⟩ := q
  exact ⟨w₂.trans this,
    fun z u => u.elim (fun u => (talk.barred z u).elim (fun u => g₀.light z (light z (.inl u))) fun ⟨l, _, e⟩ => .inr (e ▸ (unused l).1))
      fun u => g₀.light z ((sure_gains w₀.sure g.at).2.2.2 z (.inr u)), g.pending ▸ g₀.pending, pooled.2.2.2.1, pooled.1.2.2.1⟩
end Readable.Direct
