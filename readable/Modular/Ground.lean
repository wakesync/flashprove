-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The late claim is sound. -/
import Modular.Held
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset Sumcheck
variable [Setting] [Large] {X : Frame} {θ : Tabs F} {A A' : Prop}
local notation "c" => Setting.parameters.cards
@[reducible] def strictWalk : Walk := ⟨All, wp, wp_mono, wp_pure, wp_bind, wp_fromP wp_fail⟩
attribute [local instance] strictWalk
/-- A true claim gives A. -/
abbrev Ground (X : Frame) (θ : Tabs F) (A : Prop) : List F → Order := Held X fun v => v θ = 0 → A
theorem Quietly.go {β} {m : SV β} {w Q} (h : Quietly m w Q) : wp m w Q := wp_mono h fun _ _ => And.right
namespace Ground
theorem aging {R} {lucky : Prop} (free : lucky → A) : Aging R (Ground X θ A) lucky where
  floor G := ⟨fun m h => (h.quiet m).go, (·.known.go), (·.rows.go), fun a b h => (h.claim a b).go, (·.less nofun), fun a h =>
      (h.defer a).go,
    fun h => wp_fromP (wp_foretell fun e => ⟨h, fun _ => e⟩), fun a ⟨ν, b, k⟩ =>
        wp_fromP (wp_eqCoins_zero a fun _ _ _ _ _ _ luck =>
      ⟨⟨ν, b.step ((Gains.refl b.fine).to_at ..), k⟩, fun _ => luck⟩)⟩
  ages h := h.ages.go
  move {_ _ w _ r _ y} keys a plain _ := fun ⟨ν, b, k⟩ => wp_fromP <| wp_ghost <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| by
    by_cases luck : lucky
    · exact wp_mono (wp_floorMove b.fine b.o plain keys a) fun _ _ ⟨x, after, D, l, s⟩ => ⟨D, l, fun _ => s, x, ν,
          (b.moved after).1, fun _ => free luck⟩
    refine wp_mono (spec_floorMove b.fine b.o plain y θ (ν θ) (w.d.waiting w.s.since + r θ)) fun _ _ ⟨x, after, ⟨D, l⟩, e⟩ => ?_
    obtain ⟨b', gain⟩ := b.moved after; unfold totals rests at e
    exact ⟨D, l, (luck · |>.elim), x, ν, b', fun z => k (by linear_combination e (by linear_combination z - gain))⟩
theorem joins {G} {R : Rider} (a : A → R θ = 0 → A') : Joins (Ground X θ A G) (Ground X θ A' G) R := fun w r _ ⟨ν, b, k⟩ =>
  wp_fromP (wp_batch_one (fun _ : Unit => w.s.worth (ν θ) + (w.d.waiting w.s.since + r θ)) (fun _ => R θ) fun x _ _ one _ luck =>
    ⟨ν, b.step ((Gains.refl b.fine).to_at ..), fun e => have := luck (fun _ =>
        by rw [← e]; simp [CoinV.entry, add_assoc]; rfl) (); a (k this.1) this.2⟩)
theorem batches {δ} (a : A → (∀ i < c, δ i θ = 0) → A') : Batches (Ground X θ A []) (Ground X θ A' []) False δ :=
    fun _ w r _ ⟨ν, b, k⟩ =>
  wp_fromP <| wp_coins_all fun x _ _ one drawn => wp_fromP <| wp_batch (fun _ : Unit =>
      w.s.worth (ν θ) + (w.d.waiting w.s.since + r θ))
    (fun _ i => x.val 0 * δ i θ) fun v _ _ _ luck => ⟨⟨ν, b.step ((Gains.refl b.fine).to_at ..), fun e =>
      have := luck (fun _ => by rw [← e]; simp [mul_sum, mul_left_comm, add_assoc]; rfl) ()
      a (k this.1) fun i m => (mul_eq_zero.1 (this.2 i m)).resolve_left (drawn.ne (one ▸ one_pos))⟩, one, nofun⟩
theorem batches_free {δ} : Batches (Ground X θ True []) (Ground X θ True []) True δ := fun a _ _ _ ⟨ν, b, _⟩ =>
  wp_fromP <| wp_coins_all fun _ _ _ one _ => wp_fromP <| wp_batch 0 a fun _ _ _ _ luck =>
    ⟨⟨ν, b.step ((Gains.refl b.fine).to_at ..), fun _ => trivial⟩, one, fun _ z j => (luck (by simpa using z) j).2⟩
theorem ending : Ending (Ground X θ A) (Done X fun v => v θ = 0 → A) X.masks X.pool :=
  ⟨(·.work.go), fun {_ _ _ r} ⟨ν, b, k⟩ => wp_lift <| wp_lift <| wp_mono (Deferred.spec_draws b.d b.fine b.o (ν θ) (r θ)) <| by
    rintro _ _ ⟨_, _, l, rfl, still, ⟨_, g⟩, e⟩
    exact ⟨l, ν, b.scaled l g still (b.d.closed _ 0).1, fun z =>
        k (by linear_combination e (by simpa [(b.d.closed 0 _).2] using z))⟩,
    (·.gather.go), fun _ _ _ _ _ h => h.since.go, (·.taken.go), fun g h => (h.tables g).go⟩
theorem turn {R rules n} (good : ∀ a ∈ rules, a.Sound) : Turn R (Ground X θ A) (Ground X θ A) False rules n θ :=
  ⟨aging nofun, aging nofun, good, fun _ _ _ _ _ => ⟨joins fun a _ => a, joins fun a _ => a, nofun⟩, nofun, .inr rfl⟩
/-- All is right, a number is wrong, or a constraint fails. -/
theorem fall {R rules returned gaps} (good : ∀ a ∈ rules, a.Sound) : ∃ lucky n, Fall R (Ground X θ True)
    (Ground X θ ((∀ a ∈ rules, a.Zero θ) ∧ (∀ y ∈ returned, ∀ card < c, gap y card θ = 0) ∧ ∀ δ ∈ gaps,
        δ θ = 0)) lucky rules returned gaps n θ := by
  have keep {A δ} := joins (X := X) (θ := θ) (A := A) (G := []) (R := δ) fun a _ => a
  have same {A δ} : Batches (Ground X θ A []) (Ground X θ A []) False δ := batches fun a _ => a
  by_cases zero : ∀ a ∈ rules, a.Zero θ
  · refine ⟨False, 0, fun e => e.resolve_left id ▸ turn good, turn good, (aging (R := R) nofun).floor _, fun _ _ => ⟨same, same⟩,
      fun _ _ => ⟨keep, keep⟩, ?_⟩
    by_cases right : ∀ y ∈ returned, ∀ card < c, gap y card θ = 0
    · by_cases led : ∀ δ ∈ gaps, δ θ = 0; · exact .inl (.inr (by rw [eq_true (And.intro zero ⟨right, led⟩)]))
      obtain ⟨y, m, ne⟩ := not_forall₂.1 led; exact .inr (.inr ⟨y, m, joins fun _ z => (ne z).elim⟩)
    · obtain ⟨y, m, ne⟩ := not_forall₂.1 right; exact .inr (.inl ⟨y, m, batches fun _ z => (ne z).elim⟩)
  obtain ⟨_, m, ne⟩ := not_forall₂.1 zero; obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
  exact ⟨True, n, fun _ => ⟨aging id, aging nofun, good, fun _ _ _ _ _ => ⟨joins fun a _ => a, joins fun a _ => a, fun _ e =>
      joins fun _ z => (e z).elim⟩,
    fun _ => ⟨lt, by simpa [lt]⟩, .inl trivial⟩, turn good, (aging (R := R) id).floor _, fun _ _ => ⟨batches_free, same⟩, fun _ _ => ⟨keep, keep⟩, .inl (.inl trivial)⟩
end Ground
/-- **From the sum to the constraints and numbers**, modulo q. -/
theorem wp_ledSteps {masks rules named returned q next queries terms s lead returns held D} (runs : Runs returns D lead held)
    (h : LateInputs masks rules named returned queries) (θ) (modulus : q.Modulus ∧ q.entry = Setting.modulus)
        (pending : ∀ k ∈ s.pending, k < 2 * s.count) :
    let x₀ := LateClaim.V.start q next named returned returns held
    wp (lateSteps.V masks rules x₀ lead queries terms) (.start s) fun x t => t.Empty → (s.count ≤ t.count ∧
        t.pending = s.pending) ∧
      (x.1.out.Made x₀.out D.more ∧ D.Post x.1.out.rest) ∧ ∀ z words, x.1.Reads D θ z words →
          x.1.worth z words = x.1.out.phi.res 0 →
        (∀ a ∈ rules, a.toM.Zero θ) ∧ (∀ y ∈ returned, ∀ card < c, gap y card θ = 0) ∧ ∀ δ ∈ D.gaps, δ θ = 0 := by
  refine wp_wpg fun g => wpg_steps h pending fun X d w e e' blank _ start => hp_wp (wp_think ⟨rfl, ?_⟩)
  obtain ⟨_, _, f⟩ := Ground.fall (X := X) (θ := θ) (returned := returned) (gaps := D.gaps) (sound_toM h); subst e
  refine hp_of (goes_descendLate runs (List.subset_append_right ..)
      f Ground.ending Ground.ending h.good h.returned modulus blank (start _ fun _ => trivial))
    fun x w k a b => ⟨rfl, fun u => ?_⟩
  obtain ⟨made, v, done, val⟩ := k a
  exact ⟨(e' ▸ done.1 :), made, fun z words l o => by simpa using done.2 u b (by rw [← val θ z words l, o, sub_self])⟩
end Readable.Direct.Mod
