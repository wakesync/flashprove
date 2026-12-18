-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The late claim, for the honest prover. -/
import Floats.LateClaim
import Floats.Leafy
import Floats.LateMasks
import Modular.Firm
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open Finset
local notation "c" => cardCount
section
variable [Setting] {named : List Dy.Atom.V} {θ θ' : Tabs F} {y : Carried.V} {Θ : Tabs Dya} {L L' : Ledger} {o o' :
      Oracles.V} {s s' : State}
theorem least_word {n : ℤ} (h : -2 ^ 72 ≤ n ∧ n < 2 ^ 72) : (n : F).valMinAbs = n := KL.RulesKit.least_cast (by omega) (by omega)
theorem exactly_congr {i} (h : θ i = θ' i) : exactly named θ i = exactly named θ' i := by unfold exactly; rw [h]
/-- No weight is named both in limbs and as integers. -/
def OneWay (named : List Dy.Atom.V) : Prop := ∀ w ∈ weightsOf named, (w.1, w.2.1, 0) ∈ weightsOf named → w.2.2 = 0
theorem limbs_exactly (h : OneWay named) : Limbs (weightsOf named) (exactly named θ) fun i l => ((θ i l).valMinAbs : ℤ) :=
  ⟨fun _ _ e => if_neg (by omega), fun w m _ => if_congr ⟨fun k => h w m k.2, fun e => ⟨rfl, show (w.1, w.2.1, 0) ∈ _ from e ▸ m⟩⟩ rfl rfl⟩
theorem right_words (h : y.Fine) (short : y.x.Short Θ) : y.Right Θ fun _ l => y.words Θ l[0]! l[1]! := fun card lt => by
  obtain ⟨n, e, le⟩ : ∃ n : ℤ, y.sum Θ card * 2 ^ 133 = n ∧ |n| ≤ volume y.x.axes.tail * 2 ^ 513 := by
    have r := inRange_card h lt; unfold Carried.V.sum cardSum; generalize Function.update (0 : Axis → ℕ) _ _ = η at r ⊢
    induction y.x.axes.tail generalizing η with
    | nil =>
      obtain ⟨n, le, e⟩ := short η r
      refine ⟨_, by rw [sumOn, mul_assoc, e, ← Int.cast_mul, ← Int.cast_mul], ?_⟩
      rw [abs_mul, abs_mul, show (volume [] : ℕ) * (2 : ℤ) ^ 513 = 2 ^ 126 * 2 ^ 126 * 2 ^ (128 + 133)
            by rw [← pow_add, ← pow_add]; exact one_mul _]
      gcongr; exacts [under_least h.a.2 _, under_least h.b.2 _]
    | cons v l ih =>
      choose! n e le using fun i (m : i ∈ range v.size) => ih _ (r.update (mem_range.1 m))
      refine ⟨∑ i ∈ range v.size, n i,
            by rw [sumOn, sum_mul, sum_congr rfl e, Int.cast_sum], (abs_sum_le_sum_abs ..).trans ((sum_le_sum le).trans_eq ?_)⟩
      generalize (2 : ℤ) ^ 513 = b; simp [volume, mul_assoc]
  have k : ((y.sum Θ card).rat * 2 ^ 133).num = n := by simpa [map_ofNat] using congrArg (Rat.num <| Dya.rat ·) e
  have := congrArg (Int.cast (R := Dya)) (wordAt_sum (n := n) (by have := tail_le h; omega))
  simp only [numberOf, ← sum_mul, Carried.V.words, List.getElem!_cons_zero, List.getElem!_cons_succ, k]; push_cast at this
  rw [this, ← e, mul_assoc, mul_comm (2 ^ 133), Halved.half_pow, mul_one]
theorem Ledger.Carrying.words {Θ} (a : L.Carrying Θ y) : ∃ v : Hid → List ℕ → ℤ, L.Leafy v ∧ ∀ h D μ, L.Allows h D μ →
    (∀ l, InBox l [c, 8] → numbersOf μ y.number l = v h l) ∧ y.Right (Θ h) (numbersOf μ) := by
  obtain ⟨v, a, b, d⟩ := a
  refine ⟨v, a, fun h D μ p => (and_iff_left_of_imp fun e card lt => ?_).2 fun l m => ?_⟩
  · exact .trans (sum_congr rfl fun k u => by simp only [e _ (.cons lt (.cons (mem_range.1 u) .nil))]) ((d h p.path).2 card lt)
  · rw [numbersOf, Number.at, b h D μ p l m, least_word ((d h p.path).1 l)]
theorem think_alike {f g} (h : f L.mind = g L.mind) : L.think f = L.think g := by rw [Ledger.think, h]; rfl
theorem after_own (a : o.After s L o' s' L) (n) : o.After s { L with own := n } o' s' { L with own := n } :=
  { a with le := le_rfl, allows h D μ p := (a.allows h D μ { p with }).imp_left ({ · with }), own := rfl }
end
theorem Mod.Follows.went [Mod.Setting] {L L' K} {o : Readable.Oracles.V} {s} (a : Follows L L' K) (h : o.Sure s L) (calm :
      L'.Calm)
    (some : ∃ h, L'.path h) : Went o s { L with own := L'.own } o s L' 0 0 := by
  have g := grown_of h a.le calm some a.rest.1 fun _ _ => by rw [a.get]
  have old b k i (m : L'.barred (maskCell b k i)) := (a.barred _ m).resolve_right fun ⟨_, _, e⟩ =>
        by simp [longCell, maskCell] at e; omega
  refine went_ledger ⟨g.still h (by rw [a.get]) (by rw [a.get]) fun b k i m => .inl (old b k i m), ?_, frame_still (by rw [a.get]) fun _ _ _ _ _ _ => old _ _ _⟩
  exact Ledger.Grown.after { g with le := { a.le with same x y e := { a.le.same x y e with } } } (fun _ _ => by rw [a.get]) rfl
theorem Mod.masksOn_bits [Mod.Setting] {t named θ old i} {h : Hid} (laid : Masking t) (bits : θ t.id = h.maskBits t) (lt :
      i < c * t.J1 * 4) :
    masksOn t (beside (exactly named θ) old) [i] = longMask (2 ^ 18 * t.id + i) h := by
  rw [← lateKey, masksOn, if_pos (.cons lt .nil), longMask, ← long_spelt]; push_cast
  refine sum_congr rfl fun p a => sum_congr rfl fun l b => ?_
  have a := mem_range.1 a; have b := mem_range.1 b
  have pos : 0 < t.J1 := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt))
  rw [beside_off _ _ (by simp), Dy.tabsM, exactly, if_neg (by simp), bits, List.getElem!_cons_zero, maskBits_at _ a, Nat.div_add_mod, Nat.div_add_mod,
    Dya.lift, ← Int.cast_natCast, least_word (by omega), pow_add, mul_assoc, map_intCast, Int.cast_natCast]
  have := Nat.mod_lt (i / 4) pos; have : i / 4 / t.J1 < c := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  simp [KL.In, Slab.shape, Table.V.slab, laid.1, laid.2]; unfold cardCount at *; omega
end Readable.Direct
