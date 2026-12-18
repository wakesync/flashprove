-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A term moves from the roots of trees to their leaves. -/
import Third.Twins.Net
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL hiding Lot Sieve
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
variable [Setting] [M : Far] {pages m : ℕ} {u : List ArrV} {x : OnLevel.V} {f f' : ℕ → ℕ → ℕ → F}
theorem onPages_add : onPages u pages (fun a b c => f a b c + f' a b c) = onPages u pages f + onPages u pages f' := by
  simp only [onPages, mul_add, sum_add_distrib]
theorem onPages_sub : onPages u pages (fun a b c => f a b c - f' a b c) = onPages u pages f - onPages u pages f' := by
  simp only [onPages, mul_sub, sum_sub_distrib]
theorem onPages_sum (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → F) : onPages u pages (∑ i ∈ s, f i · · ·) = ∑ i ∈ s, onPages u pages (f i) := by
  simp only [onPages, mul_sum]
  exact (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans sum_comm
theorem onPages_mul (c : F) : onPages u pages (c * f · · ·) = c * onPages u pages f := by simp only [onPages, mul_sum, mul_left_comm c]
theorem onPages_const (h : u.map Arr.size.V = [M.cards, units, pages]) (c : F) : onPages u pages (fun _ _ _ => c) = OnPages.total.V u * c := by
  simp [onPages, OnPages.total.V, h, sum_mul]
namespace Chain.OnLevel.V
/-- The term on these rows. -/
def strip (x : OnLevel.V) (pages first n : ℕ) (y : (card unit page column row : ℕ) → F) : F := onPages x.onPage pages fun card unit page =>
  ∑ i ∈ range (Arr.size.V x.onColumn), ∑ j ∈ range n, x.onColumn [i] * x.onRow [first + j] * y card unit page i (first + j)
def Sized (x : OnLevel.V) (pages m : ℕ) : Prop := x.onPage.map Arr.size.V = [M.cards, units, pages] ∧ Arr.size.V x.onColumn = m
theorem strip_add (first n k y) : x.strip pages first (n + k) y = x.strip pages first n y + x.strip pages (first + n) k y := by
  simp only [strip, sum_range_add, sum_add_distrib, onPages_add, add_assoc]
theorem strip_congr {first n y y'} (h : ∀ a b c, ∀ i < Arr.size.V x.onColumn, ∀ j < n, y a b c i (first + j) = y' a b c i (first + j)) :
    x.strip pages first n y = x.strip pages first n y' :=
  congrArg (onPages _ _) (funext₃ fun a b c => sum_congr rfl fun i u => sum_congr rfl fun j v => by rw [h a b c i (mem_range.1 u) j (mem_range.1 v)])
theorem strip_sub (first n y) : x.strip pages first n y = x.strip pages first n (y - 1) + x.strip pages first n 1 := by
  simp only [strip, ← onPages_add, ← sum_add_distrib, ← mul_add, Pi.sub_apply, sub_add_cancel]
end Chain.OnLevel.V
open OnLevel.V
variable [Judge] [Walk] {Φ : Deck} {P : Prop} {w : Walk.W} {r : Load}
theorem go_define {a : ArrV} {Q} (h : ∀ y : LeafV, y.shape = a.shape → (∀ l, InBox l a.shape → y l = a l) → Q y w) : go (StateT.lift (V.define a)) w Q :=
  Walk.pure (h _ rfl fun l m => if_pos (List.forall₂_map_right_iff.2 (m.imp fun _ _ => Nat.le_sub_one_of_lt)))
theorem go_ones {first n} (s : x.Sized pages m) (h : Φ.I P w fun θ => r θ + x.strip pages first n 1) :
    go (StateT.lift (OnLevel.ones.V x first n)) w fun _ w' => Φ.I P w' r := Φ.known (Φ.congr h fun _ => by
  simp only [strip, onPages_const s.1, Chain.Arr.total.V, Pi.one_apply, mul_one, ← sum_mul_sum, zero_add]; ring)
theorem go_descendTree {rows} {y : Load (Chain.Spot → Gf)} {a : ArrV} (s : u.map Arr.size.V = [M.cards, units, pages]) (two : 2 ≤ rows)
    (reads : ∀ θ θ', (∀ i, Φ.Open i → θ i = θ' i) → y θ = y θ') (h : Φ.I P w fun θ => r θ + onPages u pages fun card unit page =>
      ∑ i ∈ range (Arr.size.V a), a [i] * ∏ row ∈ range rows, y θ (card, unit, page, i.pair row)) :
    go (descendTree.V rows y u a) w fun x w' => x.Sized pages (Arr.size.V a) ∧ rows ≤ Arr.size.V x.onRow ∧
      (∀ i < Arr.size.V a, x.onColumn [i] = eqAtV x.point i) ∧ Φ.I P w' fun θ => r θ + x.strip pages 0 (Arr.size.V x.onRow) (nodes (y θ) rows 0) := by
  let I n (x : OnLevel.V) w := x.Sized pages (Arr.size.V a) ∧ ceilDiv rows (2 ^ n) ≤ Arr.size.V x.onRow ∧
    (n < log2 rows → ∀ i < Arr.size.V a, x.onColumn [i] = eqAtV x.point i) ∧ Φ.I P w fun θ => r θ + x.strip pages 0 (Arr.size.V x.onRow) (nodes (y θ) rows n)
  unfold descendTree.V
  generalize e : (fun (_ : ℕ) (_ : OnLevel.V) => (_ : GV OnLevel.V)) = f
  have all n : ∀ x w, I n x w → go ((List.range n).foldrM f x) w (I 0) := by
    induction n with | zero => exact fun _ _ => Walk.pure | succ l ih => ?_
    rintro ⟨v, row, col, at'⟩ w ⟨z, le, -, h⟩
    rw [List.range_succ, List.foldrM_append, List.foldrM_cons, List.foldrM_nil, pure_bind]
    refine Walk.then ?_ ih; subst e; dsimp only; rw [s]
    generalize e : ceilDiv rows (2 ^ (l + 1)) = n at le
    obtain _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩ := v <;> have := congrArg List.length z.1 <;> simp at this
    refine Walk.then (go_ones (r := fun θ => r θ + strip ⟨[a₀, a₁, a₂], row, col, at'⟩ pages 0 n (nodes (y θ) rows (l + 1))) z (Φ.congr h fun θ => ?_)) fun _ _ h =>
      Walk.then (Φ.move (r := r) (fun _ _ q _ _ => by rw [reads _ _ q]) (Φ.congr h fun θ => congrArg _ ?_)) fun _ _ h => Walk.then h ?_
    · rw [add_assoc, strip_congr (y := 1) (y' := nodes (y θ) rows (l + 1)) fun _ _ _ _ _ _ _ => (node_out (by omega)).symm]
      conv_rhs => rw [← Nat.add_sub_cancel' le, strip_add, zero_add]
    · simp [valueAll, Summand.V.value, stacked, List.range_succ, strip, onPages, OnPages.entry.V, z.2, mul_sum, nodes, node_succ, prod_range_succ, mul_assoc]
    rintro ⟨ρ, _ | ⟨q, _ | _⟩, _⟩ w ⟨moved, h⟩; rotate_right; iterate 2 exact Walk.fail
    obtain _ | ⟨⟨left, within, -⟩, -⟩ := moved.left
    obtain ⟨cs, _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | _⟩⟩⟩⟩⟩, points⟩ := q <;> have := left.length <;> simp [Summand.placed.V, stacked] at this
    have k i (lt : i < 5) := left.weights i (by simpa [Summand.placed.V, stacked])
    have size i (lt : i < 5) : Arr.size.V [b₀, b₁, b₂, b₃, b₄][i]! = [M.cards, units, pages, Arr.size.V a, n][i]! := by
      rw [Arr.size.V, (k i lt).1]; interval_cases i <;> simp [Summand.placed.V, stacked]
    refine Walk.bind (go_define fun o d eo => Walk.pure ⟨⟨?_, size 3 (by decide)⟩, ?_, fun _ i lt => ?_, Φ.congr h fun θ => congrArg _ ?_⟩)
    · simpa using And.intro (size 0 (by decide)) (And.intro (size 1 (by decide)) (size 2 (by decide)))
    · rw [Arr.size.V, d, List.prod_singleton, ← e, ceilDiv, ceilDiv, pow_succ, ← Nat.div_div_eq_div_mul,
        show rows + 2 ^ l * 2 - 1 = rows + 2 ^ l - 1 + 2 ^ l by omega, Nat.add_div_right _ (by positivity)]; omega
    · refine ((k 3 (by decide)).2 i (by simpa [Summand.placed.V, stacked])).trans ?_
      rw [show points = _ from left.points]
      exact (eqAtV_point (fun b m => within.1 b (List.mem_flatMap.2 ⟨_, .tail _ (.tail _ (.tail _ (.head _))), m⟩)) i).symm
    have eo' j (lt : j ∈ range n) i (two : i < 2) : o [2 * j + i] = b₄ [j] * Reduced.coef.V ⟨cs, [b₀, b₁, b₂, b₃, b₄], points⟩ i := by
      rw [eo _ (.cons (by rw [mem_range] at lt; omega) .nil)]
      refine (sum_eq_single_of_mem j lt fun _ _ _ => by rw [if_neg (by omega), if_neg (by omega)]; ring).trans ?_
      interval_cases i <;> simp [Reduced.eq.V]
    rw [strip, Arr.size.V.eq_1 o.toArrV, d, List.prod_singleton, mul_comm 2, size 3 (by decide)]
    simp +contextual only [sum_range_mul _ n 2, zero_add, eo', mem_range.1]
    simp [owedAll, Reduced.V.owed, Summand.V.under, Summand.V.sizes, stacked, List.range_succ, onPages, OnPages.entry.V, mul_sum, sum_range_succ,
      Reduced.eq.V, ← sum_add_distrib]
    congr! 5; ring
  refine Walk.mono (all _ _ _ ⟨⟨s, rfl⟩, ?_, (absurd · (lt_irrefl _)), Φ.congr h fun θ => by simp [strip, Arr.size.V, nodes, node_root]⟩) fun x _ =>
    .imp_right (.imp (by simp [ceilDiv]) (.imp_left (· (Nat.clog_pos one_lt_two two))))
  have := Nat.le_pow_clog one_lt_two rows
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show _ < 2 ^ Nat.clog 2 rows * 2 by unfold log2; omega))
end Readable.Direct.Thd
