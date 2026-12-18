-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The powers of T in a round's factor. -/
import Third.Deck
import Chain.RunNames
import Dyadic.Reading
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL Finset Readable.Chain Thd.Sumcheck Model
inherit_typeT Exponents
variable [Setting] [M : Far] {ω : World} {x : Exponents} {y : Exponents.V} {i m n : ℕ} {a : Leaf} {b : LeafV}
def powersOf (n k : ℕ) (f : ℕ → ℕ → ZMod ell) : V LeafV := V.define ⟨[n, k], Gf.exp ∘ onFirst fun a => onFirst fun b => onNone (f a b)⟩
omit M in
theorem den_powersOf {name k} {f : Ix → Ix → Ex} {u} (h : ∀ ω', ω ≤ ω' → ∀ i a j b, Direct.den ω' i a → Direct.den ω' j b → Reads overL ω' (f i j) (u a b)) :
    den ω (exp name (arr i < n, j < k; f i j)) (powersOf n k u) := den_exp fun _ le _ _ d => by
  obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := d; exacts [.zero, .zero, h _ le _ _ _ _ a b, .zero]
omit M in
theorem gives_powersOf [Judge] {k u} : Sumcheck.Gives (powersOf n k u) fun z => ∀ a < n, ∀ b < k, z [a, b] = .exp (u a b) := gives_pure fun _ a _ b =>
  if_pos (.cons (Nat.le_pred_of_lt a) (.cons (Nat.le_pred_of_lt b) .nil))
macro "logs" : tactic => `(tactic| repeat' first
  | exact Direct.den_num | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_ | refine Direct.den_ixAdd ?_ ?_ | refine Direct.den_ixMul ?_
  | with_reducible first
    | refine Reads.neg ?_ | refine Reads.upTo fun _ _ _ _ _ _ => ?_ | refine Reads.mul ?_ ?_ | refine Reads.add ?_ ?_ | refine Reads.same ?_ ?_
    | exact Reads.number _ | refine log_halves ?_ ?_ | refine log_index ?_ | refine log_leaf ?_ ?_
  | (refine Direct.Sem.mono ?_ (by assumption); order))
variable (h : den ω x y)
include h
@[denT] theorem den_undo (d : den ω a b) : den ω (x.undo n a) (powersOf g (256 * n) fun m e => -∑ k ∈ range 3, ∑ j ∈ range n, ∑ w ∈ range 256,
    (if e = 256 * j + w then 1 else 0) * halvesOf y.bases [k] * (y.limbs [m, j, k]).valMinAbs * (b.held [j, w]).valMinAbs) := by
  obtain ⟨_, _, -⟩ := h; obtain ⟨_, -⟩ := d; exact den_powersOf fun _ _ _ _ _ _ _ _ => by logs
@[denT] theorem den_powers (d : den ω a b) : den ω (x.powers i n a) (powersOf g n fun m v => halvesOf y.t [m, served i] * (b.held [v]).valMinAbs) := by
  obtain ⟨-, -, _, -⟩ := h; obtain ⟨_, -⟩ := d; exact den_powersOf fun _ _ _ _ _ _ _ _ => by logs
@[denT] theorem den_byWord : den ω (x.byWord i) (powersOf g 64 fun m w => halvesOf y.t [m, i] * w) := by
  obtain ⟨-, -, _, -⟩ := h; exact den_powersOf fun _ _ _ _ _ _ _ _ => by logs
omit h in
def runLog (y : Exponents.V) (i m run : ℕ) : ZMod ell := (((lengths i).zip (starts (lengths i))).mapIdx fun kind q => ∑ r ∈ range (q.1 / 64),
  (if run = q.2 / 64 + r then 1 else 0) * (halvesOf y.t [m, i] * ((pushOf i).lift + 64 * r : ℕ) + (kind : ℤ) * halvesOf y.other [m])).sum
@[denT] theorem den_byRun : den ω (x.byRun i) (powersOf g (M.cards * Chain.runs (lengths i).sum) (runLog y i)) := by
  obtain ⟨-, -, _, _, -⟩ := h
  exact den_powersOf fun _ _ _ _ _ _ _ _ => .total (forall₂_mapIdx (R := Eq) (List.forall₂_refl _) (by rintro _ ⟨_, _⟩ _ rfl; logs))
omit h
twinT Exponents.undoSteps
omit M [Setting] in
theorem mem_eraseReps {l : List ℤ} {v} : v ∈ l.eraseReps ↔ v ∈ l := by
  have loop : ∀ l a acc, v ∈ List.eraseRepsBy.loop (· == ·) a l acc ↔ v ∈ a :: l ++ acc := fun l => by
    induction l <;> intro a acc <;> simp only [List.eraseRepsBy.loop]; · simp [or_comm]
    split <;> simp_all; tauto
  cases l; exacts [.rfl, (loop ..).trans (by simp)]
omit M in
theorem dense_at {shape l xs} {v : ℤ} (h : In l (tops shape)) (e : xs[KL.flat (tops shape) l]? = some v) (small : |v| ≤ 2 ^ 126) :
    ((LeafV.of { shape, entry := listed shape (.dense (List.map signed xs).toArray) }).held l).valMinAbs = v := by
  simp [LeafV.of, LeafV.held, listed, datumOf, Bridge.Datum.val, h, e, least_signed, signed_of small]
omit M [Setting] in
theorem copies_at (l : List ℕ) : ∀ n j w, j < n → w < l.length → (List.replicate n l).flatten[j * l.length + w]? = l[w]?
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ, List.getElem?_append_left h]
  | n + 1, j + 1, w, a, h => by
    rw [List.replicate_succ, List.flatten_cons, List.getElem?_append_right (by nlinarith), ← copies_at l n j w (by omega) h]; congr; rw [add_mul]; omega
theorem round_at (lt : i < pushes) : (pushes * m + i) / pushes = m ∧ (pushes * m + i) % pushes = i := by
  simp [Nat.mul_add_div pushes_le.1, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
variable (lt : i < pushes)
include lt
theorem gives_undo [Judge] (s : Sane) (small : ∀ l, (y.limbs l).val < 2 ^ 42) : Sumcheck.Gives (Chain.Exponents.undoSteps.V y i) fun u =>
    ∀ m < g, ∀ e, Gf.exp (y.logs.undo (pushes * m + i) e) = if e < u.2 then u.1 m e else 1 := by
  refine gives_ite (fun z s => wp_bind (wp_given (wp_gives gives_powersOf fun u is => wp_pure ⟨rfl, fun m a e => ?_⟩))) fun z s =>
    wp_bind (wp_given (wp_bind (wp_given (wp_gives gives_powersOf fun u is => wp_pure ⟨rfl, fun m a e => ?_⟩))))
  all_goals simp only [Logs.undo, round_at lt]; simp only [z, if_true, if_false, Exponents.V.logs, logsBy]
  · generalize curves.flatten.length = J at *; split; swap; · rw [if_neg (by omega)]; simp
    rw [if_pos (by omega), is m a e (by omega)]; congr 2; refine sum_congr rfl fun k _ => ?_
    have w := Nat.mod_lt e (show 256 > 0 by decide)
    rw [sum_eq_single_of_mem _ (mem_range.2 ‹e / 256 < J›) fun _ _ _ => sum_eq_zero fun _ u => by rw [mem_range] at u; rw [if_neg (by omega)]; simp,
      sum_eq_single_of_mem _ (mem_range.2 w) fun _ _ _ => by rw [if_neg (by omega)]; simp, if_pos (by omega), one_mul,
      ZMod.valMinAbs_def_pos, if_pos ((small _).le.trans (by decide)), dense_at (v := Far.curve.getD (e % 256) 0)
        (.cons (Nat.le_pred_of_lt ‹_›) (.cons (Nat.le_pred_of_lt w) .nil)) ?_ ((by decide +kernel : ∀ n < 256, |(Far.curve.getD n 0 : ℤ)| ≤ 2 ^ 126) _ w)]; · simp
    have len : Far.curve.length = 256 := by decide +kernel
    have := copies_at Far.curve J _ _ ‹e / 256 < J› (w.trans_eq len.symm)
    rw [List.getElem?_map, show KL.flat _ _ = e / 256 * Far.curve.length + e % 256 by simp [KL.flat, KL.volume, tops, len], this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (w.trans_eq len.symm)]; rfl
  have sub := fun v => (List.mem_mergeSort (le := (· ≤ ·))).trans (mem_eraseReps (v := v) (l := (List.range (lengths i).sum).map (M.setting.push i).phi))
  generalize List.mergeSort _ _ = vs at *
  rw [show (lengths i).sum = (pushOf i).labels by simp [lengths, z]] at *
  split; swap; · simp
  have u := List.idxOf_lt_length_of_mem ((sub _).2 (List.mem_map_of_mem (List.mem_range.2 ‹_›)))
  have := phi_range (fun _ => some e) i; simp only [Far.phiOf, Option.elim, ‹e < _›, if_true] at this
  rw [sum_congr rfl fun v n => congrArg (· * _) (show _ = if v = vs.idxOf ((pushOf i).phi e) then (1 : Gf) else 0 by
    simp [LeafV.of, listed, datumOf, Bridge.Datum.val, tops, KL.flat, KL.volume, Nat.le_sub_one_of_lt, mem_range.1 n, apply_ite ZMod.valMinAbs, *])]
  have r := round_at (m := m) (show served i < pushes by unfold served; split <;> omega)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, u, if_true, is m a _ u, Nat.add_sub_cancel, r]
  rw [dense_at (v := (pushOf i).phi e) (.cons (Nat.le_pred_of_lt u) .nil) (by simp [KL.flat, KL.volume, tops, u]) (by have := this.2 ‹_›; rw [abs_le, pushOf]; omega)]
theorem factor_eq (tab : Tabular) {run w} (a : run < M.cards * Chain.runs (lengths i).sum) (b : w < 64) :
    y.logs.factor (pushes * m + i) (Chain.spotOf i (64 * run + w)) = runLog y i m run + halvesOf y.t [m, i] * w +
      if 64 * run < (pushOf i).labels then y.logs.undo (pushes * m + i) (64 * run + w) else 0 := by
  have le : 64 * (M.cards * Chain.runs (lengths i).sum) ≤ (lengths i).sum := by rw [← mul_assoc]; exact Nat.mul_div_le ..
  have d n (m : n ∈ lengths i) : 64 ∣ n := (Dvd.intro _ rfl).trans (tab i lt n m)
  generalize M.cards * Chain.runs (lengths i).sum = N at *
  simp only [Logs.factor, Logs.undoAt, round_at lt, Chain.spotOf, runLog, lengths, pushOf] at *
  generalize y.logs.undo _ = U; simp only [Exponents.V.logs, logsBy, round_at lt]
  by_cases z : i = 0 <;> simp only [z, if_true, if_false] at * <;> simp [starts] at *
  swap; · obtain ⟨A, u⟩ := d; simp [u, show 64 * run + w < 64 * A by omega, show run < A by omega]; ring
  obtain ⟨⟨A, u⟩, B, v⟩ := d; simp only [u, v, Nat.mul_div_cancel_left _ (show 0 < 64 by decide)] at *
  obtain q | q := lt_or_ge run A
  · rw [sum_eq_zero fun _ _ => if_neg (by omega)]; simp [show 64 * run + w < 64 * A by omega, q]; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le q
  simp [show ¬64 * (A + j) + w < 64 * A by omega, show 64 * (A + j) + w - 64 * A = 64 * j + w by omega, show j < B by omega]; ring
end Readable.Direct.Thd
