-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The late claim is complete, and hides. -/
import Modular.Held
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset Sumcheck
variable [Setting] {A : Aim} {L : Ledger}
local notation "c" => Setting.parameters.cards
@[reducible] def honestWalk (A : Aim) : Walk := letI := A.judge; {
  W := All × Ledger
  go m w Q := hp A m w.1 w.2 fun b s L => Q b (s, L)
  mono h g := hp_mono h fun _ _ _ => g _ _
  pure h := hp_pure h
  bind h := hp_bind h
  fail := fun _ _ => trivial }
/-- The start, the tables modulo q, what may be read, and the first key of masks. -/
structure Outset extends Frame where
  (L : Ledger) (θ : Hid → Tabs F) (R : List ℕ) (k : ℕ) (plain : ∀ j ∈ R, L.Plainly (θ · j))
variable {X : Outset} {G : List F} {K : Readings} {w : All × Ledger} {r r' : Rider} {β : Type} {o o' : Oracles.V} {L' : Ledger}
abbrev Outset.n (X : Outset) : ℕ := c * X.masks.J1 * 4
abbrev Outset.True (X : Outset) (L : Ledger) (v : Rider) : Prop := ∀ h, L.good h → v (X.θ h) = 0
structure Tended (X : Outset) (o : Oracles.V) (L : Ledger) : Prop where
  (calm : L.Calm) (follows : Follows X.L L (· ∈ Ico X.k (X.k + X.n))) (pool : Stocked X.pool X.k X.n o L)
  (tables : ∀ h, ((minds L).get "table" · h) = X.θ h) (masks : ∀ h, (minds L).secret X.pool.key h = masksOn X.masks (X.θ h))
theorem Tended.next (h : Tended X o L) (g : L'.Calm ∧ Follows L L' (· ∈ Ico X.k (X.k + X.n)) ∧ Stocked X.pool X.k X.n o' L' ∧
    (minds L).Keeps (minds L')) :
    Tended X o' L' := ⟨g.1, h.follows.trans g.2.1, g.2.2.1, g.2.2.2 "table" (by decide) (by decide) ▸ h.tables, by
  rw [Mind.secret, g.2.2.2 _ (by decide) (by decide)]; exact h.masks⟩
def Firm (X : Outset) (G : List F) (K : Readings) (w : All × Ledger) (r : Rider) : Prop := Tended X w.1.o w.2 ∧
    Held X.toFrame (X.True w.2) G K w.1 r
namespace Firm
theorem quietly (h : Tended X w.1.o w.2) {m : SV β} {P Q} (g : @Quietly _ _ A.judge m w.1 P) (k : ∀ b s, Tended X s.o w.2 →
    P b s → Q b (s, w.2)) :
    (honestWalk A).go m w Q := letI := A.judge; hp_of g fun _ _ q => k _ _ (q.1 ▸ h) q.2
theorem congr (h : Firm X G K w r) (e : ∀ x, X.L.good x → r' (X.θ x) = r (X.θ x)) : Firm X G K w r' :=
  h.imp_right (.imp fun _ => .imp_right fun k x g => by rw [← k x g]; dsimp only; rw [e x (h.1.follows.le.good _ g)])
theorem coins {n risk} (h : Firm X G K w r) : (honestWalk A).go (fromP (V.coins n risk)) w fun k w' => k.size = n ∧
    Firm X G K w' r := letI := A.judge
  quietly h.1 (h.2.idle fun f => wp_coins_all fun _ _ _ e _ => ⟨(Gains.refl f).to_at .., e⟩) fun _ _ a b => ⟨b.1, a, b.2⟩
theorem floor (G) : @Floor _ (honestWalk A) (Firm X G) False := letI := A.judge; @Floor.mk _ (honestWalk A) _ _
  (fun m h => quietly h.1 (h.2.quiet m) fun _ _ a b => ⟨b.1, a, b.2⟩) (fun h => quietly h.1 h.2.known fun _ _ => .intro)
  (fun h => quietly h.1 h.2.rows fun _ _ => .intro) (fun a b h => quietly h.1 (h.2.claim a b) fun _ _ => .intro)
      (.imp_right (·.less nofun))
  (fun a h => quietly h.1 (h.2.defer a) fun _ _ => .intro)
  (fun h => hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_foretell fun _ => ⟨h, nofun⟩))))))
  fun _ h => quietly h.1 (h.2.idle (Q := ⊤) fun f => wp_eqCoins_all fun _ _ _ => ⟨(Gains.refl f).to_at .., trivial⟩)
      fun _ _ a b => ⟨⟨a, b.2⟩, nofun⟩
theorem aging : @Aging _ (honestWalk A) X.R (Firm X) False := letI := A.judge; @Aging.mk _ (honestWalk A) _ _ _ floor
  (fun h => quietly h.1 h.2.ages fun _ _ a b => ⟨b.1, a, b.2⟩) <| by
  rintro N G ⟨w, L⟩ K r ss y keys a plain reads ⟨k, ν, b, e⟩
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost ?_)))))
  generalize hL : thought L _ = L₁
  have ops n i h : (minds L₁).operand n i h = y n i (X.θ h) := by simp [← hL, Mind.operand, Mind.operands, k.tables]
  have keeps : (minds L).Keeps (minds L₁) := fun _ _ ne => by rw [← hL, minds_thought]; exact Function.update_of_ne ne ..
  have f : Follows L L₁ (· ∈ Ico X.k (X.k + X.n)) := hL ▸ .thought k.follows.going _
  have k₁ := k.next ⟨hL ▸ calm_thought k.calm _, f, k.pool.mono (congrFun (keeps _ (by decide) (by decide)) _) (hL ▸ rfl), keeps⟩
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (hp_move b.fine k₁.calm k₁.pool plain fun j _ i _ l _ h h' s => ?_) ?_))))
  · simp only [ops, reads j i _ _ fun u m => k₁.follows.plainly (X.plain u m) h h' s]
  rintro out ⟨o', s'⟩ L' ⟨x, after, next, v⟩; obtain ⟨_, moved⟩ := after.moved; obtain ⟨b', gain⟩ := b.moved after
  refine ⟨_, moved.leaves, nofun, x, k₁.next next, ν, b', fun h g => ?_⟩
  have := v h g (ν (X.θ h)) (((b.means _ (.head _)).2.2 _).trans (k₁.masks h).symm)
  simp only [ops, ← totals_eq, ← rests_eq moved, totals, rests] at this
  linear_combination this + gain + x * e h ((f.trans next.2.1).le.good _ g)
theorem joins {R : Rider} (zero : X.True X.L R) : @Joins _ (honestWalk A) (Firm X G) (Firm X G) R := fun _ _ _ h =>
  (honestWalk A).mono h.coins fun _ _ q => q.2.congr fun x g => by simp [zero x g]
theorem batches {δ} (zero : ∀ i < c, X.True X.L (δ i)) : @Batches _ (honestWalk A) (Firm X G) (Firm X G) False δ :=
    fun _ _ _ _ h =>
  (honestWalk A).mono h.coins fun _ _ p => (honestWalk A).mono p.2.coins fun _ _ q => ⟨q.2.congr fun x g => by
    rw [sum_eq_zero fun i m => by rw [zero i (mem_range.1 m) x g, mul_zero]]; simp, p.1, nofun⟩
theorem ending : @Ending _ (honestWalk A) (Firm X) (fun w r => Tended X w.1.o w.2 ∧
    Done X.toFrame (X.True w.2) w.1 r) X.masks X.pool :=
  letI := A.judge; @Ending.mk _ (honestWalk A) _ _ _ _ (fun h => quietly h.1 h.2.work fun _ _ => .intro)
  (fun ⟨k, ν, b, e⟩ => hp_lift <| hp_lift <| hp_mono (Deferred.hp_draws b.fine k.calm k.pool b.d) <| by
    rintro _ _ _ ⟨_, _, l, rfl, still, ⟨_, g⟩, next, v⟩
    refine ⟨l, k.next next, ν, b.scaled l g still (b.d.closed _ 0).1, fun h u => ?_⟩
    have := v h u (ν (X.θ h)) (((b.means _ (.head _)).2.2 _).trans (k.masks h).symm)
    linear_combination this + (b.d.closed 0 _).2 + l.prod * e h (next.2.1.le.good _ u))
  (fun h => quietly h.1 h.2.gather fun _ _ => .intro) (fun _ _ _ _ _ h => quietly h.1 h.2.since fun _ _ a b => ⟨b.1, a, b.2⟩)
  (fun h => quietly h.1 h.2.taken fun _ _ => .intro) fun g h => quietly h.1 (h.2.tables g) fun _ _ a b => ⟨b.1, a, b.2⟩
end Firm
/-- **From the constraints and numbers to the sum**, modulo q. -/
theorem hp_ledSteps {masks rules named returned q next queries terms s k lead returns held D} (runs : Runs returns D lead held)
    (h : LateInputs masks rules named returned queries)
    (modulus : q.Modulus ∧ q.entry = Setting.modulus) (pending : ∀ k ∈ s.pending, k < 2 * s.count) (calm : L.Calm) :
    let x₀ := LateClaim.V.start q next named returned returns held; let θ := lateTables x₀ L.mind; let n := c * masks.J1 * 4
    k + n ≤ 2 ^ 42 → (∀ i < n, ¬L.own.spent (k + i) ∧ ∀ h, masksOn masks (θ h) [i] = longMask (k + i) h) →
    (∀ j ∈ rules.flatMap Dy.Tensor.reads.V ++ named.flatMap (·.reads) ++ held, L.Plainly (θ · j)) →
    (∀ h, L.good h → (∀ a ∈ rules, a.toM.Zero (θ h)) ∧ (∀ y ∈ returned, ∀ card < c, gap y card (θ h) = 0) ∧ ∀ δ ∈ D.gaps,
        δ (θ h) = 0) →
    hp A (lateSteps.V masks rules x₀ lead queries terms) (.start s) L fun x t L' => t.Empty →
      (s.count ≤ t.count ∧ t.pending = s.pending) ∧ (x.1.out.Made x₀.out D.more ∧ D.Post x.1.out.rest) ∧
      (L'.Calm ∧ Follows L L' (· ∈ Ico k (k + n))) ∧
      ∀ h, L'.good h → ∀ z words, x.1.Reads D (θ h) z words → x.1.worth z words = x.1.out.phi.res 0 := by
  intro x₀ θ n small free plain right; let _ := A.judge; let _ := honestWalk A
  refine wpg_steps h pending fun X d w e e' blank o start => hp_think ⟨rfl, ?_⟩
  subst e; let Y : Outset := ⟨X, L, θ, _, k, plain⟩
  have turn : Turn Y.R (Firm Y) (Firm Y) False (rules.map (·.toM)) 0 0 := ⟨Firm.aging, Firm.aging, sound_toM h, fun _ =>
      List.forall_mem_map.2 fun a m _ z =>
    have j := Firm.joins fun x g => z _ ((right x g).1 a m); ⟨j, j, nofun⟩, nofun, .inr rfl⟩
  have new : minds (L.think (entering X.masks x₀)) = _ := Function.update_self ..
  have tended : Tended Y w.o (L.think (entering X.masks x₀)) := by
    refine ⟨calm.think _, ?_, ⟨⟨o.1, X.shape⟩, ?_, fun i lt x => ?_, _, _, o.2, fun i lt _ => (free i lt).1⟩, ?_, ?_⟩
    · exact (show thought L (fun _ =>
          minds (L.think (entering X.masks x₀))) = L.think (entering X.masks x₀) by rw [new]; simp only [thought, Ledger.think, entering]) ▸
        Follows.thought calm.going _
    exacts [by dsimp only [Y, Outset.n]; omega, new ▸ (free i lt).2 x, fun _ => new ▸ rfl, fun _ => new ▸ rfl]
  refine hp_mono (goes_descendLate (w := (w, _)) runs (List.subset_append_right ..) ⟨fun _ => turn, turn, Firm.floor _, fun y m =>
    have b : Batches (Firm Y []) _ False (gap y) := Firm.batches fun i lt x g =>
        by { dsimp only [Y]; exact (right x g).2.1 y m i lt }; ⟨b, b⟩,
    fun δ m => have j := Firm.joins (X := Y) fun x g => (right x g).2.2 δ m; ⟨j, j⟩, .inl (.inr rfl)⟩
    Firm.ending Firm.ending h.good h.returned modulus blank ⟨tended, start _ fun _ _ => rfl⟩) fun x w L' k a b u => ?_
  obtain ⟨made, v, ⟨t, done⟩, val⟩ := k a
  exact ⟨(e' ▸ done.1 :), made, ⟨t.calm, t.follows⟩, fun x g z words l =>
      sub_eq_zero.1 ((val _ z words l).trans (done.2 u b x g))⟩
end Readable.Direct.Mod
