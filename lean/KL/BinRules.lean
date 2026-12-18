-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinRules.lean: the rules of the second field are sound. -/
import KL.BinOpen
set_option linter.unusedSectionVars false
namespace KL
open Finset Function Bin RulesKit
section
variable {F : Type} [CommRing F] {τ : Leaves F} {ρ : Coins F} {now : ℕ} {cs : List Claim}
theorem units_fail (hb : ∀ b ∈ cs, b.Holds τ ρ now) : ∀ u ∈ cs.filterMap unitOf, ∃ e, Ok e ∧ ∃ r, Ext now ρ r ∧ IsUnit (cube u.pending (sumT τ e u.terms) r) := fun u hu => by
  obtain ⟨b, a, e⟩ := List.mem_filterMap.1 hu
  unfold unitOf at e; split at e <;> cases e
  have x := hb _ a _ ok_zero ρ (.refl _ _)
  simp [add_neg_eq_zero] at x
  exact ⟨_, ok_zero, ρ, .refl _ _, by simpa [zero] using IsUnit.of_mul_eq_one _ x⟩
theorem steps_hold (hb : ∀ b ∈ cs, b.Holds τ ρ now) : ∀ {xs : List Step} {c c'}, xs.foldlM (Step.apply now cs (cs.filterMap unitOf)) c = some c' →
    (c'.Holds τ ρ now → c.Holds τ ρ now) ∧ ((∀ x ∈ xs, !x matches .round _) → c.Holds τ ρ now → c'.Holds τ ρ now)
  | [], _, _, h => by cases h; exact ⟨id, fun _ => id⟩
  | x :: xs, _, _, h => by
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨fun g => Step.sound_ring a hb (units_fail hb) ((steps_hold hb b).1 g), fun n g => (steps_hold hb b).2 (fun y m => n y (.tail _ m))
      (Step.forward a (by rintro s rfl; simpa using n _ (.head _)) hb g)⟩
end
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact}
theorem pow_unit {a : E} (ne : a ≠ 0) {n : ℕ} (h : n = 2 ^ (64 * (extTop + 1)) - 1) : a ^ n = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one a ne
  have e := Ef.card_eq
  generalize Fintype.card E = m at this e
  rwa [show n = m - 1 by omega]
theorem sure_holds {c n} : (sure c n).Holds G σ ↔ c.On (view σ) n := ⟨fun h => h nofun, fun h _ => h⟩
theorem gives_sure {c n} (h : c.On (view σ) n) : Props.Holds G σ ρ now ⟨[], [sure c n]⟩ := ⟨nofun, List.forall_mem_singleton.2 (sure_holds.2 h)⟩
theorem Cross.sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (r : Cross) : Sound G σ ρ now (r.apply facts) := by
  cases r
  case opened => exact opened_sound hf
  case modulus =>
    have a : (⟨2⟩ : HashCore.Bf) ^ 64 = ⟨2⟩ ^ 4 + (⟨2⟩ ^ 3 + (⟨2⟩ + 1)) ∧ (⟨2305843009213693952⟩ : HashCore.Bf) = ⟨2⟩ ^ 61 := by simp only [pow_succ, pow_zero]; decide +kernel
    refine sound_when fun h _ => ⟨nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩ <;> refine sure_holds.2 (holds_equal.2 fun e _ r _ => ?_) <;> simp [view_x, view_y]
    · have := congrArg Ef.ofBHom a.1
      simp only [map_add, map_pow, map_one] at this; exact this
    · exact (sq _).trans ((Ef.Y_sq h).trans (congrArg _ ((congrArg _ a.2).trans (map_pow Ef.ofBHom ..))))
  case lined => exact lined_sound hf
  case lift => exact lift_sound hf
  case apart => exact apart_sound hf
  case byPoint => exact byPoint_sound hf
  case steps back o beside xs =>
    intro needs gives h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    refine sound_when (fun ⟨h1, h2⟩ hn => ⟨nofun, ?_⟩) _ _ h
    obtain ⟨a, b⟩ := List.forall_mem_append.1 hn.2
    have key (g : o.given.Hold σ) := steps_hold (τ := view σ) (ρ := coinsAt _) (List.forall_mem_map.2 fun u hu =>
      (b _ (List.mem_map_of_mem hu) fun q hq => g q ((h1 u hu).2 hq)).later fun _ _ e => e.trans_le (h1 u hu).1) hc
    cases back
    · refine List.forall_mem_singleton.2 fun g => (key g).1 ?_
      by_cases e : c.terms = []
      · obtain ⟨ks, ts⟩ := c; cases e; exact holds_nil ks
      · exact a (.over { o with c }) (by simp [e]) g
    · intro d hd
      obtain rfl : d = .over { o with c } := by simp at hd; exact hd.2
      exact fun g => (key g).2 (h2 rfl) (a (.over o) (by simp) g)
  case merge back o b k =>
    intro needs gives h
    obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.1 h
    have := merge_sound (σ := view σ) (ρ := coinsAt (view σ)) hc
    cases back <;> cases h <;> props
    exacts [fun h => ⟨fun g => (this.1 (h g)).1, fun g => (this.1 (h g)).2⟩, fun a b g => this.2 ⟨a g, b g⟩]
  case assume o given n =>
    refine sound_when fun h hn => ⟨nofun, List.forall_mem_singleton.2 fun g => ?_⟩
    refine (hn.2 _ (.head _) fun b hb => ?_).later h
    by_cases e : b ∈ o.given
    exacts [g b e, hn.2 _ (.tail _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hb, decide_eq_true e⟩)))]
  case settled o => exact sound_when fun h hn => ⟨nofun, List.forall_mem_singleton.2 fun g => hf _ h (hn.2 _ (.head _) g)⟩
  case sumIs id params body n =>
    refine sound_when fun ⟨h1, h2⟩ _ => gives_sure (holds_equal.2 fun e he r hr => ?_)
    rw [val_leaf, view_ext, show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, ext_store (In.env he _), bodyVal_congr h2 (fun _ _ => rfl) hr, bodyVal_env h2.2 he]; rfl
  case wordBits b a i vs =>
    refine sound_when fun ⟨h1, h2, h3⟩ _ => ⟨List.forall_mem_singleton.2 (holds_bits.2 fun e _ => ?_), (gives_sure (ρ := ρ) (now := now) (holds_equal.2 fun e he r _ => ?_)).2⟩
    · rw [show σ b = _ from hf _ h1, Ghost.val, binaryF, clip]; split_ifs <;> simp
    · rw [val_leaf, view_word, word_bits, sumT_cons, val_bound, h2]
      simp only [Int.cast_one, one_mul, sumT_nil, add_zero]
      refine sum_congr rfl fun j hj => ?_
      simp only [prodF_cons, val_leaf, List.map_cons, update_self, map_update h3, val_var, List.map_nil, Head.val_power, prodF_nil, mul_one, view_int, view_x]
      rw [show σ b = _ from hf _ h1, Ghost.val, binaryF, clip_inside (.cons (Nat.le_of_lt_succ (mem_range.1 hj)) (In.env he vs))]
      congr 1
      simp only [List.tail_cons, List.headD_cons]; split_ifs <;> simp [least_one]
  case extWords a h vs =>
    refine sound_when fun ⟨h1, h2⟩ _ => gives_sure (holds_equal.2 fun e he r _ => ?_)
    rw [val_leaf, view_ext, Bin.ext, sumT_cons, val_bound, h1]
    simp [view_word, map_update h2, view_y]
  case column a h i j =>
    refine sound_when fun ⟨h1, h2, h3⟩ _ => gives_sure (holds_equal.2 fun e he r _ => ?_)
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at h3
    rw [val_leaf, view_column, show 128 = 2 * 64 from rfl, sum_range_mul]
    simp only [sumT_cons, sumT_nil, Term.val, sumOver, h1, h2, Int.cast_one, one_mul, add_zero]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
    have := mem_range.1 hv
    rw [show (64 * u + v) / 64 = u by omega, show (64 * u + v) % 64 = v by omega]
    simp [view_int, radix, Aff.val, volume, tops, num, var, h2, h3.1.1, Ne.symm h3.1.2.1, Ne.symm h3.2.1.1, view_x, view_y]
  case coinIs k v => exact sound_some fun _ => gives_sure (holds_equal.2 fun e _ r hr => by simp [hr k (Nat.lt_succ_self _), coinsAt, leaf])
  case two => exact sound_some fun _ => gives_sure fun e _ r _ => by simpa using Ef.two_eq_zero
  case invert id u ks n =>
    rw [Cross.apply]
    have : 1 < 2 ^ (64 * (extTop + 1)) := Nat.one_lt_two_pow (by omega)
    generalize hN : 2 ^ (64 * (extTop + 1)) - 2 = N
    refine sound_when fun h hn => gives_sure fun e he r hr => ?_
    have a := holds_equal.1 (sure_holds.1 (hn.2 _ (.head _))) e he r hr
    have b := holds_equal.1 (sure_holds.1 (hn.2 _ (.tail _ (.head _)))) e he r hr
    have ne : prodF (view σ) r (ones (ks.map (·.1))) e ≠ 0 := by
      rw [prodF_ones, List.map_map]
      refine List.prod_ne_zero fun g => ?_
      obtain ⟨k, hk, g⟩ := List.mem_map.1 g
      obtain ⟨h1, h2, h3, h4⟩ := h k hk
      refine (hf _ h4 0 h3).1 ?_
      rw [← view_ext, ← h2, Nat.div_add_mod, ← g, comp_apply, hr _ h1]; rfl
    simp [leaf, -List.map_map] at a b ⊢
    rw [b, a, ← pow_succ, pow_unit ne (by omega), add_neg_cancel]
end KL
