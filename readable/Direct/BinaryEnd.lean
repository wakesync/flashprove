-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The end of the binary claim is sound. -/
import Direct.BinaryClaim
import Prover.BinaryEnd
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open Finset Binary.V RulesKit
variable [Setting] {μ : Meanings} {Ω : Hashes} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {sheet : Sheet} {r : F} {R : E}
local notation "c" => Setting.parameters.cards
section
variable {n : ℕ} (short : log2 n + log2 c ≤ 15)
include short
theorem sum_flatRow (f : ℕ → ℕ → E) (g : ℕ → E) :
    ∑ j ∈ range (2 ^ (3 * 5)), flatRow n f j * g j = ∑ card ∈ range c, ∑ i ∈ range n, f card i * g (2 ^ log2 n * card + i) := by
  have a : c ≤ 2 ^ (15 - log2 n) := (le_two_pow c).trans (Nat.pow_le_pow_right two_pos (by omega))
  rw [show 3 * 5 = 15 - log2 n + log2 n by omega, pow_add]
  refine (sum_divMod _ _ fun j u v => (if u < c ∧ v < n then f u v else 0) * g j).symm.trans ?_
  rw [← sum_subset (range_mono a) fun u _ m => by simp [mt mem_range.2 m]]
  refine sum_congr rfl fun u m => ?_
  rw [← sum_subset (range_mono (le_two_pow n)) fun u _ m => by simp [mt mem_range.2 m]]
  exact sum_congr rfl fun v e => by rw [if_pos ⟨mem_range.1 m, mem_range.1 e⟩]
theorem flatRow_value (ψ g) : ∑ j ∈ range (2 ^ (3 * 5)), flatRow n (rowWeight n ψ) j * flatRow n g j = rowValue (n, ψ) g :=
  (sum_flatRow short ..).trans <| sum_congr rfl fun u m => sum_congr rfl fun v e => by
    have := (mem_range.1 e).trans_le (le_two_pow n)
    rw [flatRow, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, add_zero, if_pos ⟨mem_range.1 m, mem_range.1 e⟩]
/-- What follows the last sum-check. -/
theorem wp_lastWeights [Judge] {ψ row Q} {y : OutcomeE.V} (linear : RowLinear n ψ) (len : y.point.length = 3 * 5) (fine : s.Fine)
    (go : ∀ F w s', b.spelled[row]? = some F → Gains s s' 0 → s'.Fixed F.bits.key → (∀ g : ℕ → ℕ → E, ∑ card ∈ range c, ∑ i ∈ range n, w card i * g card i =
      y.factor * (Lines.fold y.point (flatRow n (rowWeight n ψ)) 0 * Lines.fold y.point (flatRow n g) 0)) → Q () (b.weigh row w, q, i, o, s')) :
    wp (lastWeights.V row n ψ y) (b, q, i, o, s) Q := by
  choose eq pure_eq eq_val using eqE_pure
  obtain ⟨v, e, val⟩ := linear (eq ((y.point.drop (log2 n)).take (log2 c))) (y.point.take (log2 n)) (by simp; omega)
  simp only [lastWeights.V, List.splitAt_eq, pure_eq]; wp_steps; rw [e]; wp_steps
  refine wp_weighSpelled fine fun F s' a g f => go F _ s' a g f fun g => ?_
  have inside {u} (m : u ∈ range c) {j} (e : j ∈ range n) : 2 ^ log2 n * u + j < 2 ^ y.point.length := by
    have a : c ≤ 2 ^ (15 - log2 n) := (le_two_pow c).trans (Nat.pow_le_pow_right two_pos (by omega))
    rw [len, show 3 * 5 = log2 n + (15 - log2 n) by omega, pow_add]
    nlinarith [mem_range.1 m, mem_range.1 e, le_two_pow n]
  rw [fold_sum, fold_sum, len, sum_flatRow short, sum_flatRow short, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun u m => (sum_congr rfl fun j e => ?_).trans (mul_sum ..).symm
  rw [eq_val _ _ (inside m e), clipE_in _ .nil, onNone, eq_val _ _ (Nat.two_pow_pos _), val, mul_assoc, mul_comm (g u j), mul_assoc y.factor]
  congr 2; simp only [mul_sum]
  refine sum_congr rfl fun u m => sum_congr rfl fun j e => ?_
  have := (mem_range.1 m).trans_le (le_two_pow c)
  rw [eq_val _ _ (by rwa [List.length_take_of_le (by simp; omega)]), weight_split _ _ ((mem_range.1 e).trans_le (le_two_pow n)),
    show weight (y.point.drop _) u = _ by simpa using weight_split _ 0 this]
  simp only [List.drop_drop]; ring
end
theorem bits_weigh {k w} {row : ℕ} : (b.weigh k w).spelled[row]?.map (·.bits) = b.spelled[row]?.map (·.bits) := by
  rw [weigh, Array.getElem?_modify]; split <;> simp [Function.comp_def]
variable (fine : s.Fine) (ok : b.Fine Ω s)
include fine ok
theorem wp_foldAllRoots {Q} (h : ∀ x Ω' b' s', Closes μ Ω b s 0 Ω' b' s' (owedBy (·.value) [x]) → x.Ok → Q x (b', q, i, o, s')) :
    wp foldAllRoots.V (b, q, i, o, s) Q := by
  delta foldAllRoots.V; wp_steps
  refine wp_foldRoots μ fine ok fun l b' s' g all => ?_
  wp_steps
  refine wp_forIn (fun _ l p => ∃ Ω' b' s', p = (b', q, i, o, s') ∧ Closes μ Ω b s 0 Ω' b' s' (owedBy (·.value) l) ∧ ∀ x ∈ l, x.Ok) ⟨_, _, _, rfl, g, all⟩ ?_ ?_
  · rintro - - - l _ - ⟨Ω', b', s', rfl, g, all⟩
    exact wp_ite (fun _ => wp_bind (wp_commitWithFolded μ g.gains.fine g.fine all fun _ _ _ u _ => wp_bind (wp_foldRoots μ u.gains.fine u.fine
      fun _ _ _ v all => wp_pure ⟨_, _, _, rfl, (g.trans u).trans v, all⟩))) fun _ => wp_pure ⟨_, _, _, rfl, g, all⟩
  · rintro (_ | ⟨x, _ | _⟩) _ ⟨Ω', b', s', rfl, g, all⟩ <;> wp_steps
    exact h x _ _ _ g (all x (.head _))
theorem wp_weighLastRow {row masks n ψ Q} {F : Spelled.V} (linear : RowLinear n ψ) (at' : b.spelled[row]? = some F) (shape : F.bits.shape = [c, n, 128])
    (h : ∀ b' s', Closes μ Ω b s (rowValue (n, ψ) (F.element μ)) Ω b' s' 0 → Q () (b', q, i, o, s')) :
    wp (weighLastRow.V row masks n ψ) (b, q, i, o, s) Q := by
  delta weighLastRow.V; wp_steps
  have short := of_decide_eq_true ‹_›
  refine wp_masked {()} (fun _ _ => True) (by simp [Pr_false]) (by decide) (fun _ => flatRow n (rowWeight n ψ)) (fun _ => flatRow n (F.element μ))
    μ Ω (·.value) fine ok.toShaped fun y s' g shaped len _ back => wp_lastWeights short linear len g.fine fun G w s'' a u f e =>
    h _ _ ⟨g.then u, { ok with toShaped := (shaped.mono fun _ _ => u.keeps _).weigh a f }, fun _ m => ⟨m, rfl⟩, fun z => Bits.weigh (b := b) z.weigh, fun z => ?_⟩
  have same : G.bits = F.bits := by simpa [at'] using (congrArg (·.map (·.bits)) a).symm.trans bits_weigh
  rw [sum_singleton, sum_singleton, flatRow_value short, ← e] at back
  rw [add_zero, worth_weigh a, Spelled.V.under] at z
  exact back (by simpa only [Spelled.V.element, same, shape] using! z)
omit fine ok
theorem ClaimMoves.wp_closeRoots {Q} (fine : o.Fine μ s) (ok : b.Fine Ω s) (go : ∀ μ' Ω' b' o' s', ClaimMoves μ Ω b o s r 0 μ' Ω' b' o' s' 0 → Q () (b', q, i, o', s')) :
    wp closeRoots.V (b, q, i, o, s) Q := by
  delta closeRoots.V; wp_steps
  refine wp_foldAllRoots (μ := μ) fine.state.1 ok fun x Ω' b' s' g good => ?_
  wp_steps
  refine ((ClaimMoves.refl (r := r) fine ok).closes g).spec spec_newSheet fun sheet _ _ _ g _ => ?_
  wp_steps
  refine g.wp_spell fun bits _ _ g _ shape => ?_
  wp_steps
  refine g.wp_addMasksE ?_
  rintro (_ | ⟨masks, _ | _⟩) _ _ _ g - <;> wp_steps
  refine g.spec spec_commit fun _ ν _ _ g _ => ?_
  wp_steps
  refine wp_openRoots ν g.fine.state.1 g.ok [Spelled.V.element ν ⟨bits, []⟩] rfl (List.forall_mem_singleton.2 good) ?_
  rintro (_ | ⟨y, _ | _⟩) known _ u lens rows <;> wp_steps
  rw [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_singleton] at u
  exact wp_weighLastRow u.gains.fine u.fine (rows y (.head _)) (by simp [spelt, Array.getElem_push]) (shape.trans (congrArg ([c, ·, 128]) (List.cons.inj lens).1.symm))
    fun _ _ v => go _ _ _ _ _ (g.closes (u.trans v))
theorem onBits_eq : b.onBits μ = spelledSum b.spelled.toList b.parities μ := by
  rw [spelledSum, elements_sum]; rfl
def _root_.Readable.Binary.V.ended (b : Binary.V) : Binary.V := { b with known := [], spelled := #[], parities := [], masks := [], held := [] }
theorem worth_ended {W} (e : spelledSum b.spelled.toList b.parities μ = b.known.sum) : b.worth μ Ω W = b.ended.worth μ Ω W := by
  rw [worth, onBits_eq, e]; simp only [worth, ended, onBits, List.map_nil, List.sum_nil]; linear_combination Ef.add_self b.known.sum
theorem ClaimMoves.tested {μ' Ω' b' o' s' s'' H} (h : ClaimMoves μ Ω b o s r 0 μ' Ω' b' o' s' 0) (dvd : c ∣ 128) (t : Tests s' s'' μ' (o'.worth μ' + r)
    (AllBits b'.spelled.toList b'.parities μ' ∧ spelledSum b'.spelled.toList b'.parities μ' = b'.known.sum) H) : ClaimMoves μ Ω b o s r 0 μ' Ω' b'.ended o' s'' 0 :=
  let ⟨_, g⟩ := t.gains; have := fine_gains h.fine g
  h.trans ⟨this.2, fun _ m => ⟨m, rfl⟩, this.1, { h.ok with spelled := nofun, parities := nofun }, fun ⟨a, e, _⟩ =>
    have ⟨u, bits, v⟩ := t.sound strictly (by linear_combination a.1)
    ⟨⟨by linear_combination u, { a.2 with bounded z m f := a.2.bounded z m (g.keeps _ f) }⟩, by rwa [worth_ended v],
      fun x m j hj => (bits.2 x m).numbered dvd j hj 0 one_pos, fun _ x m _ => bits.1 x m⟩⟩
/-- The step tests G. -/
def Testing [Judge] (first : V Unit) (G : Meanings → Prop) : Prop :=
  ∀ (s : State) μ r, s.Fine → wp first s fun _ s' => Tests s s' μ r (G μ) G
theorem testing_pure [Judge] : Testing (pure ()) ⊤ := fun _ _ _ f => wp_pure ((Gains.refl f).tests (by simp) fun _ _ => rfl)
theorem spec_endBinary {first G} {P : Prop} (test : Testing first G) (old : ∀ ν, (∀ k, Even k → s.Fixed k → ν k = μ k) → G ν → P) :
    SpecB (endBinary.V first) μ Ω b q o s (fun _ _ _ _ _ _ => True) P := fun i r fine ok => by
  delta endBinary.V; wp_steps
  refine ClaimMoves.wp_closeRoots (r := r) fine ok fun μ₁ Ω' b' o' _ g₀ => ?_
  wp_use test _ μ₁ (o'.worth μ₁ + r) g₀.fine.state.1
  rintro - s₁ ⟨⟨_, gain⟩, sound, -⟩; have l := fine_gains g₀.fine gain
  have g := ClaimMoves.refl (r := r) (R := 0) l.1 (g₀.ok.gains gain)
  wp_steps
  refine wp_mono (wp_for (fun _ p => ∃ s', p = (b', q, i, o', s') ∧ ClaimMoves μ₁ Ω' b' o' s₁ r 0 _ Ω' b' o' s' 0) ⟨_, rfl, g⟩ ?_) ?_
  · rintro - _ - _ - ⟨_, rfl, g⟩; wp_steps
    exact wp_mono (wp_fixed g.fine.state.1) fun _ _ u => wp_pure ⟨rfl, _, rfl, g.closes ⟨u.1, g.ok.gains u.1, .refl, id, id⟩⟩
  rintro - _ ⟨_, rfl, g⟩; wp_steps
  replace g : ClaimMoves _ _ _ _ _ _ _ _ _ _ { o' with spare := none } _ _ :=
    { g with later := { g.later with }, fine := { g.fine with pools x m := g.fine.pools x (by simp at m; simp [m]) }
             back z := g.back ⟨⟨z.1.1, { z.1.2 with }⟩, z.2⟩ }
  refine g.spec spec_newSheet fun sheet _ _ _ g _ => ?_
  delta Sheet.addPolynomial.V; wp_steps
  refine g.spec spec_addShared fun T _ _ _ g hT => ?_
  wp_steps
  refine g.spec spec_add_stops fun digits _ _ _ g hd => ?_
  wp_steps
  refine g.spec spec_commit fun _ ν o₂ _ g _ => ?_
  wp_steps
  refine wp_absorbE fun phi shape e => ?_
  wp_steps
  refine wp_mono (wp_testEnd g.fine.state.1 ((T.reads_of_id hT.2.1).part ..) ⟨hd.2.2.2.1, hd.1⟩ (fun x m => (g.ok.spelled x m).1)
    (fun x m => (g.ok.parities x m).imp_right (·.2.2)) shape rfl ν (o₂.worth ν + r)) fun _ s' t => ?_
  rw [e, zero_add] at t
  wp_steps
  refine wp_mono (wp_for (fun _ p => ∃ ν o₂ s', p = (_, q, i, o₂, s') ∧ ClaimMoves μ₁ Ω' b' o' s₁ r 0 ν Ω' b'.ended o₂ s' 0) ⟨_, _, _, rfl, g.tested t.1 t.2⟩ ?_) ?_
  · rintro - _ - _ - ⟨_, _, _, rfl, g⟩; wp_steps
    exact g.spec spec_release fun _ _ _ _ g _ => wp_pure ⟨rfl, _, _, _, rfl, g⟩
  · rintro - _ ⟨_, _, _, rfl, g⟩; wp_steps
    refine ⟨_, _, _, _, _, rfl, later_trans g₀.later (later_trans l.2 g.later), g₀.words.trans g.words, g.fine, g.ok, trivial, fun z => ?_⟩
    obtain ⟨a, d, -⟩ := (g.done trivial).2.2.2.2.2 z
    obtain ⟨u, v⟩ := sound strictly (by linear_combination a.1)
    exact ((g₀.done trivial).2.2.2.2.2 ⟨⟨by linear_combination u, { a.2 with bounded z m f := a.2.bounded z m (gain.keeps _ f) }⟩, d⟩).imp_right
      (.imp_right fun _ => old _ (fun k _ f => (g₀.later.keeps k f).2) v)
end Readable.Direct
