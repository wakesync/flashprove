-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest move in a late claim. -/
import Modular.HonestSumcheck
import Modular.Move
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open KL Finset Sumcheck
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' : Ledger} {ss : List Summand.V} {bits : Option ℕ} {least k n : ℕ} {x : SecretV}
/-- The pool x has the long masks of the n keys from k on, and those that it hasn't given out aren't spent. -/
structure Stocked (x : SecretV) (k n : ℕ) (o : Oracles.V) (L : Ledger) : Prop where
  (whole : x.entry = id ∧ x.shape = [n]) (small : k + n ≤ 2 ^ 42)
  means : ∀ i < n, ∀ h, (minds L).secret x.key h [i] = longMask (k + i) h
  free : ∃ sheet used, o = ⟨some ⟨sheet, x, used⟩, none⟩ ∧ ∀ i < n, used ≤ i → ¬L.own.spent (k + i)
theorem Stocked.fine (h : Stocked x k n o L) : o.Fine := by
  obtain ⟨_, _, rfl, -⟩ := h.free; exact List.forall_mem_singleton.2 (h.whole.1 ▸ Lin.id)
theorem Stocked.mono (h : Stocked x k n o L) (e : (minds L').secret x.key = (minds L).secret x.key) (own : L'.own = L.own := by rfl) :
    Stocked x k n o L' := ⟨h.whole, h.small, e ▸ h.means, own ▸ h.free⟩
/-- **The move.** Operands come from the registers operand. -/
theorem hp_move (fine : s.Fine) (calm : L.Calm) (pool : Stocked x k n o L) (plain : ∀ y ∈ ss, y.veilsAll = false)
    (settled : ∀ j < ss.length, ∀ i < ss[j]!.unknown.length, ∀ l, InBox l (ss[j]!.sizes ss[j]!.unknown[i]!.1) → L.Plainly ((minds L).operand j i · l)) :
    hp A (move.V ss bits false least) (o, s) L fun out p L' => ∃ c, After ss least o s c out p.1 p.2 ∧
      (L'.Calm ∧ Follows L L' (· ∈ Ico k (k + n)) ∧ Stocked x k n p.1 L' ∧ (minds L).Keeps (minds L')) ∧
      ∀ h, L'.good h → ∀ μ : Meanings, μ x.key = (minds L).secret x.key h →
        p.2.worth μ + owedAll ss ((minds L).operand · · h) out.left = c * (s.worth μ + valueAll ss ((minds L).operand · · h)) := by
  let _ := A.judge
  refine hp_bind (hp_lift (hp_wp (wp_require fun axes => ?_)))
  extract_lets +onlyGivenNames rounds zs
  refine hp_bind (hp_lift (hp_pure ?_))
  simp -zeta only [veiled_none]
  extract_lets +onlyGivenNames g
  refine hp_bind (hp_lift (hp_wp (wp_require fun fits => ?_)))
  replace axes := axes_of axes
  replace fits : Fits ss false least := fun y m => show Summand.fits.V y g _ ∧ (_ → _ ≤ g.at' 4) by
    simpa [Option.isSome_iff_ne_none, imp_iff_not_or] using List.all_eq_true.1 fits y m
  have len : (placed ss least).length = ss.length := List.length_map _
  have axis j (m : j ∈ range ss.length) := axes ss[j]! (by simp [mem_range.1 m])
  obtain ⟨⟨entry, shape⟩, small, means, sheet, used, rfl, free⟩ := pool
  refine hp_bind (hp_map (hp_of (wp_masks fine) ?_))
  rintro _ ⟨o', s₁⟩ ⟨still, g₁, y, m, rfl, room, e⟩
  cases List.mem_singleton.1 m; cases e rfl
  replace room : used + ((degreesOf ss false least).masks + padsOf.V (placed ss least)) ≤ n := by simp [shape] at room; exact room
  refine hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_pure (hp_bind (hp_lift (hp_mono (hp_sumcheck_dense (g := degreesOf ss false least)
    (ss := placed ss least) (k := k + used) g₁.fine (by rintro _ ⟨⟩; exact Lin.part (entry ▸ Lin.id)) calm (fun y u => (fits y u).1)
    (fun t lt => ?_) fun j lt => ?_) ?_))))))))
  · rw [add_assoc]; refine ⟨fun h => .trans ?_ (means _ (by omega) h), free _ (by omega) (by omega), by omega⟩
    simp [maskAt, SecretV.at, Secret.part.V, Secret.view.V, shape, entry, Mind.meanings, digits.V]
  · rw [len] at lt; rw [placed_at lt]; simp only [Summand.V.sizes, placed_same]
    intro i m; rw [List.map_congr_left fun a u => placed_size ((axis j (mem_range.2 lt)).unknown (mem_range.2 m) a u)]
    exact settled j lt i m
  rintro out s' (L' : Ledger) ⟨eps, ended, ⟨δ, gains⟩, ⟨calm', after, quiet⟩, worth⟩
  rw [unveiled_none (ss := zs) ended.left.length_eq.symm]; refine hp_wp (wp_bind (wp_lift (wp_nothing (wp_ite nofun fun _ => wp_pure ?_))))
  have keeps : (minds L).Keeps (minds L') := fun _ ne _ => (Mind.keeps_of quiet ne).trans (by rw [minds_thought]; rfl)
  refine ⟨_, ⟨still, ended.point.1, ⟨_, ended.moved fits⟩, _, (g₁.scale _).trans gains⟩, ⟨calm', (Follows.thought calm.going _).trans
    (after.mono fun j => by simp only [mem_Ico]; omega), ⟨⟨entry, shape⟩, small, ?_, _, _, rfl, fun i lt le u => ?_⟩, keeps⟩, fun h p μ same => ?_⟩
  · rwa [Mind.secret, keeps _ (by decide) (by decide)]
  · replace le : used + ((degreesOf ss false least).masks + padsOf.V (placed ss least)) ≤ i := by simp at le; exact le
    exact (after.spent _ u).elim (free i lt (by omega)) (by simp only [mem_Ico]; omega)
  have := worth h p μ same
  rwa [len, sum_congr rfl fun j u => by rw [placed_at (mem_range.1 u), owed_placed (axis j u)],
    sum_congr (s₁ := range ss.length) (f := fun j => (placed ss least)[j]!.value ((minds L).operand j · h)) rfl
    fun j u => by rw [placed_at (mem_range.1 u), value_placed (axis j u)], g₁.worth, Pi.zero_apply, add_zero] at this
end Readable.Direct.Mod
