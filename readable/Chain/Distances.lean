-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The link's polynomials are the rules' gates and distances. -/
import Chain.HeldRules
import Chain.Scores
noncomputable section
namespace Readable.Chain
open KL KL.Spec KL.Far Finset Function
open Nemotron (tok)
local notation "𝔽" => Direct.F
variable [M : Far] {W : World} {i : ℕ}
local notation "K" => M.setting
local notation "Z" => M.frame
section
variable {x y : ℕ → 𝔽} {b : ℕ → ℤ} {s t : States}
omit M in
theorem stateOf_eq {w first n j} (e : ∀ p < w, x p = b p) (h : Lin.State b first n j) (le : first + n ≤ w) (a) :
    stateOf x first n a = if a = j then 1 else 0 := by
  have k p (m : p < n) : x (first + p) = if p + 1 = j then 1 else 0 := by rw [e _ (by omega), h.2 p m]; simp
  have := h.1; unfold stateOf
  rcases a with _ | a
  · rw [if_pos rfl, sum_congr rfl fun p m => k p (mem_range.1 m)]
    rcases j with _ | j; exacts [by simp, by simp [show j < n by omega]]
  · rw [if_neg a.succ_ne_zero]; split; exacts [k a ‹_›, (if_neg (by omega)).symm]
theorem linkAt_eq {k u v} (a : u < 128) (b : v < 128) (c : isTotal ∨ k < 53) :
    linkAt k u v = Far.product u v (k - if isTotal then 277 else 42) := by
  unfold linkAt; cases t : isTotal <;> simp only [t, Bool.false_eq_true, if_false, if_true, false_and, true_and, false_or] at *
  · split; · rw [rounded_eq, show (k - 42 : ℤ) = (k - 26 : ℕ) - 16 by omega]; simp
    rw [product_small a b (by omega)]; simp
  split_ifs; · omega
  · rw [rounded_eq, show (k - 277 : ℤ) = (k - 261 : ℕ) - 16 by omega, Nat.cast_zero, add_zero]
  · rw [show (k - 277 : ℤ) = (k - 277 : ℕ) by omega, product_whole]; push_cast; ring
  · rw [product_small a b (by omega)]; simp
theorem overCodes_eq {key f α o U V} {G : ℕ → 𝔽} (u : U < 8 ∧ V < 16) (lt : o < (ranks key).head! * downs + α)
    (h : ∀ a < (ranks key).head!, ∀ d < downs, ∀ h < 8, ∀ l < 16,
      f a d h l = if downs * a + d + α = o then if h = U ∧ l = V then G (downs * a + d) else 0 else 0) :
    overCodes key f = if α ≤ o then G (o - α) else 0 := by
  rw [overCodes, sum_congr rfl fun a m => sum_congr rfl
      (g := fun d => if downs * a + d + α = o then G (downs * a + d) else 0) fun d n => by
    rw [sum_congr rfl fun p q => sum_congr rfl fun l r =>
      h a (mem_range.1 m) d (mem_range.1 n) p (mem_range.1 q) l (mem_range.1 r)]
    simp [ite_and, u], ← sum_range_mul (f := fun n => if n + α = o then G n else 0)]
  split; swap; · exact sum_eq_zero fun _ _ => if_neg (by omega)
  exact (sum_eq_single_of_mem (o - α) (mem_range.2 (by omega)) fun _ _ _ => if_neg (by omega)).trans (if_pos (by omega))
/-- The planes are bits in these states. -/
def InStates (x : ℕ → 𝔽) (s : States) : Prop := ∃ b : ℕ → ℤ, (∀ p < code.width, x p = b p) ∧ Coded K b s.h s.l s.p s.r
abbrev orderOf (s : States) : ℕ := Setting.order K s.p s.r
namespace InStates
variable (h : InStates x s)
include h
theorem sizes : (Setting.upper K s.h < 8 ∧ s.l < 16) ∧ orderOf s ≤ if isTotal then 261 else 27 :=
  let ⟨_, _, c⟩ := h; ⟨⟨c.sizes.1, c.sizes.2.1⟩, c.sizes.2.2.1⟩
theorem mantissa {u l} (lt : u < 8) :
    mantissaAt x u l = if u = Setting.upper K s.h ∧ l = s.l then (Setting.sign K s.h : 𝔽) else 0 := by
  obtain ⟨b, e, c⟩ := h; have := c.high.1
  have k : 0 + code.highs ≤ code.width ∧ code.low + 15 ≤ code.width := by unfold code Setting.code; split_ifs <;> decide
  simp only [mantissaAt, stateOf_eq e c.high k.1, stateOf_eq e c.low k.2]
  cases t : Setting.total K <;> simp only [code, Setting.code, Setting.sign, Setting.upper, t, if_true,
    Bool.false_eq_true, if_false, First.code, Total.code] at this ⊢ <;> split_ifs <;> first | omega | simp
theorem weights {a d rung} (lt : d < downs) : let n := downs * a + d
    (keyAt x a d = if n + (if isTotal then 0 else 1) = orderOf s then 1 else 0) ∧
    (fineAt x a d = if n + (if isTotal then 0 else 1) = orderOf s + (if isTotal then 7 else 0) then 1 else 0) ∧
    coarseAt x rung a d = if n + (if isTotal then 4 * rung else 8) = orderOf s + 0 then 1 else 0 := by
  obtain ⟨b, e, c⟩ := h
  have k : code.rank + code.ranks ≤ code.width ∧ code.power + code.powers ≤ code.width ∧ code.powers ≤ 12 := by
    unfold code Setting.code; split_ifs <;> decide
  have below d : belowAt x d = if d = s.p % 4 then 1 else 0 := by
    have := c.power.1.trans k.2.2
    rw [belowAt, sum_eq_single_of_mem s.p (mem_range.2 (by omega)) fun _ _ n => by simp [stateOf_eq e c.power k.2.1, n]]
    simp [stateOf_eq e c.power k.2.1]
  simp only [keyAt, fineAt, coarseAt, rankOf, stateOf_eq e c.rank k.1, below, downs, orderOf, Setting.order, isTotal] at lt ⊢
  rcases Bool.eq_false_or_eq_true (Setting.total K) with t | t <;>
    simp only [t, Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false] at lt ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
theorem looked {a d u l} (p : a < (ranks false).head!) (q : d < downs) (r : u < 8) (v : l < 16) :
    lookedAt x a d u l = Setting.sign K s.h * Far.product (16 * u + l) (16 * Setting.upper K s.h + s.l)
      ((downs * a + d : ℕ) + orderOf s - if isTotal then 277 else 43) := by
  have z := h.sizes
  rw [lookedAt, overCodes_eq z.1 (α := if isTotal then 0 else 1) (o := orderOf s)
    (G := fun n => linkAt (downs * a + d + n) (16 * u + l) (16 * Setting.upper K s.h + s.l) * Setting.sign K s.h) ?_
    fun _ _ _ m _ n _ _ => by
      rw [(h.weights (rung := 0) m).1, h.mantissa n]; split_ifs <;> simp [*]]
  all_goals simp only [ranks, downs] at *; cases t : isTotal <;> simp [t] at p q z ⊢ <;> try omega
  · split; swap; · rw [product_small (by omega) (by omega) (by omega)]; simp
    rw [linkAt_eq (by omega) (by omega) (by omega), mul_comm, t]; congr 3; simp; omega
  · rw [linkAt_eq (by omega) (by omega) (.inl t), mul_comm, t]; simp
theorem rounds (g : InStates y t) {ρ : ℕ → ℕ → 𝔽} {α β : ℕ} (fits : β ≤ 7 ∧ (isTotal ∨ β < α))
    (r : ∀ a, ∀ d < downs, ρ a d = if downs * a + d + α = orderOf s + β then 1 else 0) :
    (overCodes false fun a d u l => ρ a d * mantissaAt x u l * lookedAt y a d u l) =
      near (s.number K * t.number K * 2 ^ (β - α - if isTotal then 277 else 43 : ℤ)) := by
  have z := h.sizes; have z' := g.sizes
  rw [near_numbers, overCodes_eq z.1 (α := α) (o := orderOf s + β) (G := fun n => Setting.sign K s.h *
    (Setting.sign K t.h * Far.product (16 * Setting.upper K s.h + s.l) (16 * Setting.upper K t.h + t.l)
      (n + orderOf t - if isTotal then 277 else 43))) ?_
    fun _ k _ m _ n _ v => by rw [r _ _ m, h.mantissa n, g.looked k m n v]; split_ifs <;> simp [*]]
  · unfold orderOf at *
    split; swap; · rw [product_small (by omega) (by omega) (by split_ifs at * <;> omega)]; simp
    push_cast; congr 4; omega
  · simp only [ranks, downs] at *; cases t : isTotal <;> simp [t] at fits z ⊢ <;> omega
end InStates
omit M in
theorem numberOn_eq {w first n} (e : ∀ p < w, x p = b p) (le : first + n ≤ w) : numberOn x first n = spell b first n := by
  rw [numberOn, spell]; push_cast; exact sum_congr rfl fun k m => by rw [e _ (by have := mem_range.1 m; omega)]
end
/-- The planes are those of the world's tables. -/
def Bits.In (b : Bits) (W : World) (i : ℕ) : Prop := let B := slotted; ∀ e, Ok e →
  let x := pairAt i e; let c := 2 * e Bf16.pair + e Bf16.side; let g := e (Bf16.Frame.source Z)
  (∀ p < code.width, b.q x.head x.row c p = (Far.codes i (queries Z B i)).bits W e p ∧
    b.k g x.row c p = (Far.codes i (keys Z B i)).bits W e p) ∧
  (∀ p < if isTotal then 258 else 128, b.rows x.head x.row p = (Far.rows Z B i).bits W e p) ∧
  b.on (e B.card) x.head g = onAt W i (e B.card) x.head g ∧ b.far (e B.card) = farAt W i (e B.card)
variable [S : Seated] (f : Framed) {B : ℕ → Bits} (h : (B i).In W i) {e : Env} (o : Ok e)
include f o in
theorem pair_facts : let x := pairAt i e; (i < Model.layers → x.Inside) ∧ cardOf x.row = e slotted.card ∧
    (x.row / Model.positions = x.key / Model.positions ↔ Same slotted e) ∧ (x.Later ↔ Later K slotted e) := by
  have r := rows_lt S.ok o; have p : Model.positions = M.spans * (32 * 1) := rfl
  have b : bands = M.cards * (M.slots * Model.positions) / g := rfl
  simp only [Pair.Inside, Pair.Later, Later, Far.Same, pairAt, cardOf, b, p, Seats.rows, f.cards, f.slots, f.spans] at r ⊢
  rcases f.g with u | u <;> simp only [show Setting.g K = _ from u] <;> omega
include f h
include o in
theorem score_eq {Q R ρ} {α β : ℕ} (q : Codes K i W (queries Z slotted i) Q) (r : Codes K i W (keys Z slotted i) R)
    (fits : β ≤ 7 ∧ (isTotal ∨ β < α))
    (k : ∀ x s, InStates x s → ∀ a, ∀ d < downs, ρ x a d = if downs * a + d + α = orderOf s + β then 1 else 0) :
    (B i).score (pairAt i e) ρ = (∑ g ∈ range (Bf16.Frame.sources Z), onAt W i (e slotted.card) (e (Bf16.Frame.head Z)) g *
      dot K Q R (vals e (tok slotted.toBatch [Bf16.Frame.head Z])) (vals e (keyIx slotted) ++ [g])
        (β - α - if isTotal then 277 else 43) : ℤ) := by
  simp only [Bits.score, dot, mul_sum, Int.cast_sum, Int.cast_mul, (pair_facts f o).2.1]
  refine sum_congr rfl fun g m => sum_congr rfl fun c n => ?_
  have n := mem_range.1 n
  have u := ((o.update (v := Bf16.Frame.source Z) (Nat.le_sub_one_of_lt (mem_range.1 m))).update (v := Bf16.pair) (i := c / 2)
    (by simp; omega)).update (v := Bf16.side) (i := c % 2) (by simp; omega)
  have v := atKey_ok (B := slotted) u
  have x : InStates _ _ := ⟨_, fun p l => ((h _ u).1 p l).1, q _ u⟩
  have y : InStates _ _ := ⟨_, fun p l => ((h _ v).1 p l).2, r _ v⟩
  have z := (h _ u).2.2.1; have := x.rounds y fits (k _ _ x)
  simp [pairAt, queries, Bf16.queries, keys, Bf16.site, Bf16.channel, keyIx, atKey, keyRow, Nemotron.row, Nat.div_add_mod,
    Batch.card, Batch.slot, Batch.span, Spec.pos] at this z ⊢
  rw [this, z]
theorem pairsOf_of (lt : i < Model.layers) : (pairsOf B).Of W i := fun _ e o t => by
  obtain ⟨a, b, c, d⟩ := pair_facts (i := i) f o
  refine ⟨?_, fun Q R q r j m => ?_⟩
  · have : (B i).live (e slotted.card) (pairAt i e).head = liveAt Z W i (e slotted.card) (e (Bf16.Frame.head Z)) := by
      rw [Bits.live, liveAt, Int.cast_sum]; exact sum_congr rfl fun g m => by
        simpa [pairAt, Batch.card] using (h _ (o.update (v := Bf16.Frame.source Z) (Nat.le_sub_one_of_lt (mem_range.1 m)))).2.2.1
    show (B i).gate _ = _
    rw [Bits.gate, Bits.sees, b, this, (h e o).2.2.2, mul_comm]
    obtain ⟨u, -, v⟩ | ⟨u, v⟩ := (tiled_iff f (a lt)).1 t
    · simp [u, v, c.1 u.1]
    · simp [u, v, show ¬Same slotted e from fun s => by have := u.2; rw [c.2 s] at this; omega]
  have co l := score_eq f h o q r (ρ := (coarseAt · l)) (by cases isTotal <;> simp) fun _ _ x _ _ d => (x.weights d).2.2
  have fi := score_eq f h o q r (by cases isTotal <;> simp) fun _ _ x _ _ d => (x.weights (rung := 0) d).2.1
  have w := (h e o).2.1; have n := @numberOn_eq _ _ _ (e := w)
  show (B i).base _ j + (B i).scored _ j + apartAt _ j = _
  simp only [Setting.pushes, isTotal] at *
  rcases j with _ | _ | j <;> cases T : Setting.total K <;>
    simp only [Bits.base, Bits.scored, Bits.coarse, apartAt, distanceOf, Far.digitOf, coarseOf, fineOf, truth, co, fi,
      d, T, isTotal, Bool.false_eq_true, if_false, if_true, Nat.succ_ne_zero, false_and, true_and] at m n w ⊢
  all_goals generalize Setting.mid K / 128 = z
  all_goals first | omega | ((try simp (disch := omega) only [n]); (try split_ifs) <;> simp [w] <;> ring_nf)
theorem alike_of (held : (heldRules K Z slotted i).Hold W) : (B i).Alike := fun c lt => by
  have H := held.of_all (.tail _ (.tail _ (.head _))); have few := S.ok.2.2.2.1
  have at' {c a s} (x : c < M.cards) (y : a < Bf16.Frame.heads Z) (z : s < Bf16.Frame.sources Z) :=
    have o := ((ok_zero.update (v := slotted.card) (Nat.le_sub_one_of_lt x)).update (v := Bf16.Frame.head Z)
      (Nat.le_sub_one_of_lt y)).update (v := Bf16.Frame.source Z) (Nat.le_sub_one_of_lt z)
    And.intro (h _ o).2.2 <| And.intro ((H _ o).bits _ (.head _) 0 two_pos) <| And.intro
      ((H _ o).zero _ (List.mem_append_right _ (.head _)))
      fun q m => (H _ o).zero q (List.mem_append_right _ (List.mem_append_right _ m))
  simp [pairAt, Batch.card, sameCopies, Far.plain, copies, Cell.bits, val_live S.ok] at at'
  have same {x y : ℤ} (e : Spec.prime ∣ x - y) : (x : 𝔽) = y := ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 e).symm
  have z := lt.pos; have u := f.heads.2; have v := f.sources
  refine ⟨(at' lt u v).1.2.trans ((same (at' lt u v).2.2.2.2).trans (at' z u v).1.2.symm), fun a p s q =>
    ⟨(at' lt p q).1.1.trans ((same (at' lt p q).2.2.2.1).trans (at' z p q).1.1.symm), ?_⟩⟩
  have b : Spec.Bits (onAt W i c a) (Bf16.Frame.sources Z) := fun s q => (at' lt p q).2.1
  have := b.sum
  rw [Bits.live, sum_congr rfl fun s q => (at' lt p (mem_range.1 q)).1.1, (at' lt p q).1.1, ← Int.cast_sum]
  obtain l | l := never (A := 256) (B := 256) (at' lt p q).2.2.1 (by unfold liveAt; rw [abs_le]; omega)
    (by unfold liveAt; rw [abs_le]; omega)
  · simp [(sum_eq_zero_iff_of_nonneg fun k m => (b.le (mem_range.1 m)).1).1 l _ (mem_range.2 q)]
  · rw [← liveAt, sub_eq_zero.1 l]; simp
end Readable.Chain
