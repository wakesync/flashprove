-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Parts of steps 5 and 6 of a stage, for the honest prover. -/
import Direct.StageFold
import Direct.HonestHalf
import Direct.HonestTwoRows
import Direct.HonestBits
import Direct.IndexSignsHonest
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F} {x : Stage.V} {β : Type}
local notation "c" => cardCount
namespace Layout
variable {L : Layout} {p q t : ℕ → F}
theorem fold_at {ι α : Type} [AddCommMonoid α] [Module F α] (X : ℕ → ℕ → ℕ → ι → α) (i) : L.fold p q t X i = L.fold p q t (X · · · i) := by
  simp [fold, onRows]
theorem fold_all {X X' : ℕ → ℕ → ℕ → F} (h : L.All fun a b d => X a b d = X' a b d) : L.fold p q t X = L.fold p q t X' :=
  sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ (sum_congr rfl fun _ w => congrArg _ (h _ (mem_range.1 u) _ (mem_range.1 w) _ (mem_range.1 v)))
theorem fold_const (total : ∑ i ∈ range L.half, q i = 1 ∧ ∑ i ∈ range 32, t i = 1) (d : F) :
    L.fold p q t (fun _ _ _ => d) = (∑ i ∈ range L.rows, p i) * d := by simp [fold, onRows, ← sum_mul, ← mul_sum, total]
theorem checks_fold (total : ∑ i ∈ range L.half, q i = 1 ∧ ∑ i ∈ range 32, t i = 1) (C : Checks F) (X : Wide F) (o) :
    C.of L (L.fold p q t X) (∑ i ∈ range L.rows, p i) o = L.fold p q t fun card row lane => C.of L (X card row lane) 1 o := by
  simp only [Samples.of_apply, ← fold_const total]
  simp only [fold, onRows, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_sum, sum_mul, mul_assoc, one_mul, mul_add, sum_add_distrib,
    sum_comm (s := range (L.sides * L.numbers))]
theorem fold_weights {α} [AddCommMonoid α] [Module F α] {q' t'} (u : ∀ i < L.half, q i = q' i) (v : ∀ i < 32, t i = t' i) (X : ℕ → ℕ → ℕ → α) :
    L.fold p q t X = L.fold p q' t' X := lanes_congr u v fun w i j => w • L.onRows p X i j
theorem row_box (ok : L.Ok) {side n} (hs : side < L.sides) (hn : n < L.numbers) : let run := 512 / L.cards
    InBox [n % 512 / run, side, n / 512, n % run] [L.cards, L.sides, L.numbers / 512, run] ∧ 512 * (n / 512) + (run * (n % 512 / run) + n % run) = n := by
  intro run
  have e : L.cards * run = 512 := run_eq ok
  have := blocks_eq ok
  refine ⟨.cons (Nat.div_lt_of_lt_mul (by rw [mul_comm, e]; omega)) (.cons hs (.cons (by omega)
    (.cons (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (by omega : 0 < L.cards * run))) .nil))), ?_⟩
  rw [← Nat.mod_mod_of_dvd n (Dvd.intro_left _ e), Nat.div_add_mod, Nat.div_add_mod]
end Layout
theorem Mind.form_eq {m : Mind} {i n} {f : Hid → (ℕ → F) → F} (e : m.get "stage" i = fun h l => f h fun j => (l.getD j 0 : ℕ)) (h v)
    (reads : ∀ v', (∀ j < n, v' j = v j) → f h v' = f h v) : m.form i n h v = f h v := by
  rw [form, e]; exact reads _ fun j lt => by simp [lt]

/-- The room up to n in sheet i, under the key k, is still blank. -/
def BlankRoom (i k n : ℕ) (o : Oracles.V) (s : State) (L : Ledger) : Prop :=
  (∃ y ∈ o.sheets[i]?, y.all.key = k ∧ n ≤ y.size) ∧ k ∈ s.pending ∧ L.mind.Blank k 0 n
theorem BlankRoom.went {i k n o s L o' s' L'} (h : BlankRoom i k n o s L) (after : o.After s L o' s' L') (frame : o.Frame L o' s' L') (p : s.pending ⊆ s'.pending) :
    BlankRoom i k n o' s' L' := by
  obtain ⟨⟨y, m, rfl, le⟩, on, blank⟩ := h; obtain ⟨y', m', e, le'⟩ := after.sheets i y m
  exact ⟨⟨y', m', by rw [e], le.trans le'⟩, p on, (frame i y m y' m').1 (·.2 (p on)) _ _ le blank⟩
theorem hp_fromO {w : All} {L} {m : StateT Oracles.V V β} {Q} (h : hp A m (w.2.o, w.2.s) L fun b p => Q b (w.withO p.1 p.2)) : hp A (liftO m) w L Q :=
  letI := A.judge; hp_lift (hp_lift (hp_lift (hp_lift h)))
theorem hp_fromP {w : All} {L} {m : V β} {Q} (h : hp A m w.2.s L fun b s => Q b (w.withO w.2.o s)) : hp A (liftO (.lift m)) w L Q :=
  letI := A.judge; hp_fromO (hp_lift h)
namespace Spot'
theorem Base.stateFine (b : a.Base) : a.s.Fine := let ⟨_, _, f⟩ := b.sure.shape; f.state.1
theorem Base.laid (b : a.Base) : a.L.Settled (a.X x) := b.tables.map x.layout.laid
end Spot'

variable (st : a.Stands g r)
include st
theorem hp_checkSyndromes {f : Folded.V} {y out} (h : a.Within g x) (sides : f.sides = x.sides) (rows : f.lambda.shape = [x.rows])
    (cards : f.onCard.shape = [x.layout.half]) (total : ∑ i ∈ range x.layout.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1)
    (picks : y.masks.Picks ∧ y.pads.Picks) : let C h := x.A.checks Setting.string c (Mind.signs h) x.sides; let U h := f.of x.layout (a.X x h)
    (∀ h (D : Decoding) μ, a.L.Allows h D μ → ∀ j < y.weights.shape.head!,
      y.take x.A j ((C h).of x.layout (U h) (∑ i ∈ range x.layout.rows, f.lambda [i])) = y.claimed out μ j) →
    hp A (Stage.checkSyndromes.V x f y out) a.w a.L fun q w L => L = a.L ∧ q.A = x.A ∧ ∃ v o s ν, let S := { a.w.1 with rowValues := v }
      w = All.withO (S, a.w.2) o s ∧ (a.Till g ⟨w, L, ν⟩ g fun h => r h + q.worth x.layout (C h) (U h)) ∧
      ∀ id z, S.Has id z → id = x.Y.id ∧ x.plain = none ∨ a.w.1.Has id z := by
  intro C U samples; let _ := A.judge
  obtain ⟨laid, ok, all, one⟩ := h.laid
  obtain ⟨-, -, -, -, room, le, -⟩ := of_decide_eq_true laid
  obtain ⟨-, listed, fits, -⟩ := h.matrix
  refine hp_bind (hp_fromP (hp_of (wp_weighSyndromes_of (L := x.layout) (P := fun ζ _ _ => ζ.Formed x.A f.sides x.Y.A) fits (sides ▸ ok.sides) (sides ▸ le)
    (x.A.listed_sizes listed).2.2.2.2.1.le st.1.stateFine (lin_picks picks.1) (lin_picks picks.2) rows cards total fun _ _ =>
      wp_drawZeta_all fits fun _ _ _ formed _ => ⟨formed, wp_coins_all fun _ _ _ size _ => ⟨size, ⟨_, _, rfl⟩,
        wp_coins_all fun _ _ _ size _ => ⟨⟨size, formed⟩, _, _, rfl⟩⟩⟩) ?_))
  rintro ⟨_, k, q⟩ s ⟨same, -, -, size, ζ, b, δ, rfl, formed, gains, e⟩
  simp only [sides] at e size formed
  let T h := ∑ t ∈ range x.sides, k t * ∑ i ∈ range x.Y.A, ζ.zeta [i] *
    (C h).of x.layout (U h) (∑ i ∈ range x.layout.rows, f.lambda [i]) (x.A.committedAt x.A.committed x.sides t i)
  have t₁ := st.gains (r' := fun h => r h + q.worth x.layout (C h) (U h) - T h) gains (fun _ _ _ => rfl) fun p D μ _ m _ => by
    have := e μ (C p) (U p)
    rw [sum_eq_zero (s := range y.weights.shape.head!) fun j n => by rw [samples p D μ m.1 j (mem_range.1 n), sub_self, mul_zero]] at this
    linear_combination -this
  have is p D μ (m : a.L.Allows p D μ) : T p = ∑ t ∈ range x.sides, k t * ∑ i ∈ range x.Y.A, ζ.zeta [i] *
      x.layout.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) fun card row lane => x.plain.elim (x.layout.spelled x.Y.slab x.A.width (a.θ p) card row lane t i)
        fun words => μ words.key [card, i, 32 * row + lane] := sum_congr rfl fun t u => by
    rw [formed.beyond fits ok.sides le, formed.beyond fits ok.sides le]
    refine congrArg _ (sum_congr rfl fun i v => congrArg _ ((Layout.checks_fold total ..).trans (Layout.fold_all fun card u₁ row u₂ lane u₃ => ?_)))
    exact ((h.sums p D μ m card u₁ row u₂ lane u₃ t (mem_range.1 u) i ((mem_range.1 v).trans_le le)).trans (if_pos (mem_range.1 v))).symm
  have Y := h.Y.2.2.2
  refine hp_elim (fun plain => ?_) fun words plain => ?_ <;> simp only [plain, Option.elim] at is one
  · obtain ⟨_, _, fine⟩ := t₁.2.1.sure.shape
    refine hp_bind (hp_bind (hp_fromP (hp_bind (hp_pure (hp_bind (hp_of (wp_newSecret gains.fine) ?_))))))
    rintro z s₂ ⟨g₂, shape, whole, odd, new, fixed⟩
    replace new (m : s.Fixed z.key) := m.1.not_ge new
    replace fixed : s₂.Fixed z.key := ⟨fixed, fun m => Nat.not_even_iff.2 odd (fine.pending _ (g₂.pending ▸ m)).1⟩
    let R : RowValues.V := ⟨x.Y, z, (ζ.zeta [·] * f.onLane [·]), false⟩
    have t₂ := t₁.2.gains (ν := fun h => Function.update (a.ν h) z.key (R.read (a.θ h))) g₂
      (fun _ _ m => Function.update_of_ne (by rintro rfl; exact new m) ..) fun _ _ _ _ _ _ => (add_zero _).symm
    refine hp_pure (hp_then (hp_keep t₂.2 (y := R) rfl (fun _ => ⟨⟨whole, odd, fixed, shape⟩, Function.update_self ..⟩) fun _ _ m e =>
      new (e ▸ ((t₁.2.1.rows _ _ m).2.1 default).z.2.2.1 :)) ?_)
    rintro _ ⟨S, _⟩ _ ⟨rfl, rfl, eS, has, t₃⟩
    refine hp_pure (hp_bind (hp_fromP (hp_of (wp_minusSpelled (L := x.layout) g₂.fine rows cards (whole ▸ Lin.id) sides room.ge
      (Nat.mul_pos ok.rows (Nat.succ_pos _))) fun _ s₃ ⟨δ, g₃, e⟩ => hp_pure ⟨rfl, same, S.rowValues, a.o, s₃, _, congrArg (·, _) eS,
        ((t₁.trans t₂).trans t₃).trans (t₃.2.gains g₃ (fun _ _ _ => rfl) fun p D μ _ m _ => ?_), fun i y m => ((has i y).1 m).symm.imp_left (⟨·.1, plain⟩)⟩)))
    rw [e μ (a.θ p) (ζ.zeta [·]) (by rw [all, SecretV.at, whole, m.2 _ (Nat.odd_iff.2 odd) fixed]; simp [R, RowValues.V.read]), sides, is p D μ m.1]
    simp only [Layout.fold_at, sub_eq_add_neg]
  · have one := one.2 rfl
    have half : x.layout.half = c := by rw [← all, Layout.cards, show x.layout.sides = 1 from one, one_mul]
    refine hp_bind (hp_fromO ((Exact.serves (exact_claimWords (by simp) (by simpa [half] using cards) rfl) fun _ _ _ q => ⟨by rw [q.2.2], by rw [q.1]⟩).use
      t₁.2.1.sure ?_))
    rintro _ o₂ s₂ _ w₂ ⟨rfl, -⟩
    have t₂ := t₁.2.went (r' := fun h => r h + q.worth x.layout (C h) (U h)) w₂ (fun _ _ _ => rfl) fun p D μ _ m _ => by
      simp only [is p D μ m.1, one, sum_range_one, (Y _ plain).2, mul_assoc, ← mul_sum, onWords_sum (a := ⟨[x.rows], _⟩) rfl, Layout.fold, Layout.onRows, half]
      simp [mul_sum, CoinV.entry, mul_assoc, mul_left_comm, sum_comm (s := range x.Y.A), sub_eq_add_neg, add_assoc, Stage.V.layout, layoutOf]
    refine hp_bind (hp_fromO ((Exact.serves exact_closeWords fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩).use t₂.2.1.sure ?_))
    rintro _ o₃ s₃ _ w₃ ⟨rfl, -⟩
    exact hp_pure ⟨rfl, same, _, o₃, s₃, _, rfl, (t₁.trans t₂).trans (t₂.2.went w₃ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl), fun _ _ => .inr⟩
end Readable.Direct
