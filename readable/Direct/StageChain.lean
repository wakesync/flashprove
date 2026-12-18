-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain is sound. -/
import Direct.StageChainSteps
import Direct.Move
import Direct.StageRing
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL Sumcheck
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {tables : List Placed.V} {L : Layout} {x : Chain.V} {Z : SecretV}
attribute [local irreducible] prime
local notation "c" => Setting.parameters.cards

theorem Sumcheck.Moved.atPoint {n₀ n₁ n₂ byCard r y} (h : Moved [twoMasked n₀ n₁ n₂ byCard] r [y]) : AtPoint y 1 n₁ ∧ AtPoint y 2 n₂ := by
  obtain _ | ⟨⟨a, b, -⟩, -⟩ := h.left
  have len : 3 ≤ (Summand.placed.V (twoMasked n₀ n₁ n₂ byCard) r.length).dims.length := by
    rcases placed_cases (x := twoMasked n₀ n₁ n₂ byCard) (n := r.length) with ⟨-, e⟩ | ⟨-, -, e⟩ <;>
      (rw [← List.length_map (·.size), e]; simp [twoMasked, stacked])
  have at' i (m : i < 3) := placed_size (x := twoMasked n₀ n₁ n₂ byCard) m ▸ a.atPoint b placed_same.2.1 (m.trans_le len)
  exact ⟨at' 1 (by omega), at' 2 (by omega)⟩
/-- The width of the sums Z. -/
def chainWidth (tables : List Placed.V) : ℕ := (8 * 10 * 32 * c * (tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum).size + 1
theorem spec_addChain {sheet} : Spec (Sheet.addChain.V sheet tables) μ o s 0 0 fun Z μ' o' s' => μ' = μ ∧ Z.Picks ∧ Z.key = key o sheet ∧
    Z.shape = [c, 16 * 12 / c, 12] ∧ o'.bounded = o.bounded ++ [⟨sheet, Z, chainWidth tables, none⟩] := fun r fine => by
  refine wp_bind (wp_lift (wp_pure (wp_bind (spec_add.use r fine ?_))))
  rintro Z _ o₁ s₁ l₁ f₁ ⟨rfl, q, picks, even, named, k, shape, -⟩ h₁
  wp_steps
  refine (spec_bound picks.linear even named).use r f₁ ?_
  rintro _ _ o₂ _ l₂ f₂ ⟨rfl, rfl, b⟩ h₂
  exact wp_pure ⟨_, later_trans l₁ l₂, f₂, ⟨rfl, picks, k, shape, q.2.2.2.1 ▸ b⟩, fun h => h₁ (h₂ h).1⟩
/-- Z has the true sums. -/
def _root_.Readable.Chain.V.Right (x : Chain.V) (L : Layout) (X : Wide F) (Z : Values) : Prop :=
  ∀ card < c, ∀ l < 16 * 12 / c, ∀ k < 12, Z [card, l, k] = (x.sifting c).Z L X (16 * 12 / c * card + l) k
/-- With luck, right sums in range make all entries small. -/
theorem chain_small {X sheet w n} (dvd : c ∣ 64) (luck : (x.sifting c).Lucky L X (2 ^ n)) (le : w ≤ n) (shape : Z.shape = [c, 16 * 12 / c, 12])
    (right : x.Right L X (Z.at μ)) (range : Bounded.V.Holds μ ⟨sheet, Z, w + 1, none⟩) : L.Entries X (Small (16 * 2 ^ n)) := by
  refine luck fun n hn k hk => Small.mono ?_ (pow_le_pow_right₀ one_le_two le)
  have e : 16 * 12 / c * c = 192 := Nat.div_mul_cancel (dvd.trans (by decide))
  have a := Nat.div_lt_of_lt_mul (e ▸ hn)
  have b := Nat.mod_lt n (Nat.pos_of_mul_pos_right (e ▸ by omega : 0 < 16 * 12 / c * c))
  obtain ⟨m, lo, hi, d⟩ := range _ (by rw [shape]; exact .cons a (.cons b (.cons hk .nil)))
  rw [← Nat.div_add_mod n (16 * 12 / c), ← right _ a _ b k hk]
  exact ⟨m, lo, by simp only [pow_succ, Nat.add_sub_cancel] at *; omega, d⟩
/-- **The test.** The new row values get their meanings; all else keeps those of a later state. -/
theorem wp_chainTest (same : L.tables = tables.map (·.slab)) (drawn : x.Drawn L) (linear : Z.Linear) (X : Wide F) (r : F) (fine : o.Fine μ s) :
    wp (Chain.test.V x Z tables) (o, s) fun out p => ∃ μ₁ μ' : Meanings, o.Later μ s μ₁ p.1 p.2 ∧ (∀ k ∉ out.1.map (·.key), μ' k = μ₁ k) ∧
      Keeps μ s μ' p.2 ∧ p.1.Fine μ' p.2 ∧ p.1.bounded = o.bounded ∧ List.Forall₂ (fun t z => z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ z.entry = id ∧
        Odd z.key ∧ 2 * s.count ≤ z.key ∧ p.2.Fixed z.key ∧ μ' z.key = L.clipped X t.slab ((x.sifting c).v out.2)) tables out.1 ∧
      (p.1.Holds μ' p.2 r → o.Holds μ s r ∧ x.Right L X (Z.at μ) ∧ ∀ z ∈ o.bounded, z.numbers = Z → z.Holds μ) := by
  have dvd : c ∣ 64 := drawn.fits.cards
  let y := L.stacked X L.tables 0
  let D (k n : ℕ) := (x.sifting c).Z L X n k - Z.at μ 1 [n / (16 * 12 / c), n % (16 * 12 / c), k]
  unfold Chain.test.V; wp_steps
  refine wp_batch (J := Fin 12) 0 (D ·) fun g4 u v _ b4 => ?_
  wp_steps
  refine wp_batch (J := Unit) (fun _ => s.worth μ + o.worth μ + r) (fun _ k => ∑ n ∈ range 192, g4 n * D k n) fun g3 u' v' _ b3 => ?_
  wp_use wp_claim ((fine.state.1.at u v).at u' v') (Lin.neg (.sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .left _ (.at _ linear)))
  rintro _ s₁ ⟨g₁, fixed⟩
  replace g₁ := g₁.at.at
  obtain ⟨f₁, l₁⟩ := fine_gains fine g₁
  wp_steps
  refine (spec_move (ss := [twoMasked c x.chunks 16 true]) fun _ => twoValues ((x.sifting c).upper y g3) ((x.sifting c).upperBits g4)).use r f₁ ?_
  rintro out μ₂ o₂ s₂ l₂ f₂ ⟨t₂, -, m₂⟩ h₂
  refine wp_listCases (fun _ => wp_lift wp_fail) fun up tail e => wp_listCases ?_ fun _ _ _ => wp_lift wp_fail
  rintro rfl
  rw [e] at m₂ h₂
  obtain ⟨low, high, v, a1, a2, a3, a4⟩ := upper_step drawn m₂.atPoint.1 g4
  wp_steps; rw [a1]; wp_steps; rw [a2]; wp_steps; rw [a3]
  wp_use wp_addKnown f₂.state.1
  rintro _ s₃ g₃
  obtain ⟨f₃, l₃⟩ := fine_gains f₂ g₃
  wp_steps
  refine (spec_move (ss := [twoMasked 16 10 x.rows false]) fun _ => twoValues ((x.sifting c).lower y (Reduced.coef.V up 0) (Reduced.eq.V up 0)
    (Reduced.eq.V up 1)) ((x.sifting c).lowerBits (Reduced.eq.V up 2) g3)).use r f₃ ?_
  rintro out μ₄ o₄ s₄ l₄ f₄ ⟨t₄, -, m₄⟩ h₄
  refine wp_listCases (fun _ => wp_lift wp_fail) fun down tail e => wp_listCases ?_ fun _ _ _ => wp_lift wp_fail
  rintro rfl
  rw [e] at m₄ h₄
  obtain ⟨low, high, v', a1, a2, a3, a5⟩ := lower_step (y := up) drawn m₄.atPoint.2 g3
  wp_steps; rw [a1]; wp_steps; rw [a2]; wp_steps; rw [a3]
  wp_use wp_addKnown f₄.state.1
  rintro _ s₅ g₅
  obtain ⟨f₅, l₅⟩ := fine_gains f₄ g₅
  refine wp_then (wp_named g₅.fine _ _ (onChainValues up down) fun _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .left _ (.at _ .id)) ?_
  rintro zs ⟨_, s₆⟩ ⟨rfl, le, new, g₆, named⟩
  obtain ⟨μ', off, on⟩ := named (fun q => L.clipped X q.1.slab ((x.sifting c).v (Reduced.eq.V down 0 · * Reduced.eq.V down 1 ·))) μ₄
  have later := later_trans (later_trans (later_trans l₁ l₂) (later_trans l₃ l₄)) l₅
  have old k (h : s₅.Fixed k) : μ' k = μ₄ k := off k fun m => by
    obtain ⟨z, n, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem n
    have := (new.get (new.length_eq ▸ hi) hi).2.2.2.1; have := h.1; simp only [List.get_eq_getElem] at *; omega
  obtain ⟨f₅', w₅, o₅⟩ := stable (μ' := μ') f₅ g₅.fine rfl le_rfl fun k _ => old k
  have count := count_le fine fun k h => (later.keeps k h).1
  refine wp_pure ⟨μ₄, μ', later_trans later (fine_gains f₅ g₆).2, off, fun k h => ⟨g₆.keeps _ (later.keeps k h).1, (old _ (later.keeps k h).1).trans (later.keeps k h).2⟩,
    (fine_gains f₅' g₆).1, t₄.1.2.2.2.1.trans t₂.1.2.2.2.1, ?_, fun h => ?_⟩
  · rw [← List.map_fst_zip (l₁ := tables) (l₂ := starts (tables.map (Table.chunks.V ·.toTable))) (by simp), List.forall₂_map_left_iff]
    exact List.forall₂_iff_get.2 ⟨new.length_eq, fun i h h' => let ⟨a, b, d, e, f⟩ := new.get h h'; ⟨a, b, d, (Nat.mul_le_mul_left 2 count).trans e, f, on.get h h'⟩⟩
  rw [holds_gains f₅' g₆, last_step same drawn X on, Oracles.V.Holds, w₅, o₅, g₅.fine.congr old] at h
  simp only [valueAll, owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, twoMasked_value, twoMasked_owed] at h₂ h₄
  replace h := (h₄ (add_assoc r .. ▸ a5 ▸ (holds_gains f₄ g₅).1 h)).1
  replace h : o₂.Holds μ₂ s₃ (r + _ * atThree up c x.chunks 16 _) := (congrArg (o₂.Holds μ₂ s₃ <| r + ·) ((x.sifting c).lower_eq ..)).mpr h
  have h' := (h₂ (add_assoc r .. ▸ a4 ▸ (holds_gains f₂ g₃).1 h)).1
  replace h := (holds_gains fine g₁).1 h'
  have cut {card l} (m : l < 16 * 12 / c) : (16 * 12 / c * card + l) / (16 * 12 / c) = card ∧ (16 * 12 / c * card + l) % (16 * 12 / c) = l :=
    mul_comm card _ ▸ Lot.pair_div m
  obtain ⟨zero, all⟩ := b3 (fun _ => Eq.trans (by
    rw [← show _ = ∑ card ∈ range c, ∑ chunk ∈ range x.chunks, _ from (x.sifting c).upper_eq y g4 g3, add_assoc r, ← add_assoc]
    simp only [mul_sum]
    rw [sum_comm, sums_by_card dvd, sums_by_card dvd, ← sub_eq_add_neg]
    simp only [← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun l m => sum_congr rfl fun _ _ => by
      simp only [D, Sifting.Z, y]; rw [(cut (mem_range.1 m)).1, (cut (mem_range.1 m)).2]; ring)) h.1) ()
  refine ⟨⟨zero, h.2⟩, fun card a l b k d => ?_, fun z m e => h'.2.bounded z m (e ▸ fixed)⟩
  have := (b4 (fun j => (zero_add _).trans (all j j.2)) ⟨k, d⟩).2 (16 * 12 / c * card + l) (by
    have := Lot.pair_lt a b; rwa [Nat.mul_div_cancel' (dvd.trans (by decide)), mul_comm] at this)
  simp only [D, cut b] at this
  exact (sub_eq_zero.1 this).symm
end Readable.Direct
