-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ring's steps without oracles. -/
import Direct.StageRingEnd
import Direct.Twins.Wholes
import Direct.Logic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Ring
open KL hiding State
open Finset
variable [Setting] {s : State} {ys : List Whole}
local notation "c" => Setting.parameters.cards
omit [Setting] in
open List in
theorem dedup_nodup {α} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => nodup_nil
  | x :: l => by
    have := length_filter_le (fun b => !b == x) l
    rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp, dedup_nodup _⟩
termination_by l => l.length
def reaches (top : ℕ) (ys : List Whole) : List ℕ := (top :: ys.map (·.reach)).eraseDups
variable {top : ℕ} {R : List ℕ}
omit [Setting] in
theorem reaches_ok : (reaches top ys).Nodup ∧ (∀ y ∈ ys, y.reach ∈ reaches top ys) ∧ ∃ l, reaches top ys = top :: l :=
  ⟨dedup_nodup _, fun _ m => List.mem_eraseDups.2 (.tail _ (List.mem_map_of_mem m)), _, List.eraseDups_cons⟩
def sumsOf (ys : List Whole) (R : List ℕ) : List (ℕ × ℕ) := R.map fun ρ => (parts ys ρ, most ys ρ)
theorem wp_ringSums [Judge] {σ} {o : σ} {Q} (h : (∀ ρ ∈ R, (most ys ρ).size + 3 ≤ ρ) → Q (sumsOf ys R) (o, s)) :
    wp (R.mapM fun ρ => (StateT.lift (ringSums.V ys ρ) : StateT σ V _)) (o, s) Q := by
  refine wp_mono (wp_mapM_each (· = (o, s)) (fun ρ q => q = (parts ys ρ, most ys ρ) ∧ (most ys ρ).size + 3 ≤ ρ) rfl ?_) ?_
  · rintro ρ - _ rfl
    refine wp_lift (wp_elim (fun _ => wp_fail) fun n e => wp_pure ⟨?_, rfl⟩)
    obtain rfl : parts ys ρ = n := congrArg (·.getD 1) e
    exact ⟨rfl, of_decide_eq_true (List.find?_some e :)⟩
  rintro l _ ⟨all, rfl⟩
  have : l = sumsOf ys R ∧ ∀ ρ ∈ R, (most ys ρ).size + 3 ≤ ρ := by clear h; induction all <;> simp_all [sumsOf]
  exact this.1 ▸ h this.2
def bitsOf (n : ℕ) (x : ℕ → ℕ) : LeafV := ⟨⟨[n - 1 + 1], (Made.bits [n - 1]).val Setting.ground.gen x⟩, some (.bits [n - 1])⟩
theorem randomBits_eq (r n risk) : randomBits.V r n risk = V.strings (ceilDiv n 256) risk >>= fun k => pure (bitsOf n k.raw) :=
  funext₂ fun k s => if_ctx_congr .rfl (fun h => congrArg _ (funext fun x => if_pos ⟨h.1, by
    have := h.1; simp only [Made.fits, volume, ceilDiv] at *; simp; omega⟩)) fun _ => rfl
/-- Three pools of bits. -/
def pools (ys : List Whole) (x : Raw) : List LeafV := [n1 ys * 128, n2 ys * 248, n3 ys * 488].mapIdx fun l n => bitsOf n (x l)
def honestAt (ys : List Whole) (y) (x : Raw) := let g := pool Setting.ground.gen; let zs := padded ys
  honestOn ys y (g (n1 zs * 128) (x 0)) (g (n2 zs * 248) (x 1)) (g (n3 zs * 488) (x 2))
theorem wp_pools {σ} {o : σ} {Q} (y) (has : ∀ y ∈ ys, y.reach ∈ R) (short : ∀ ρ ∈ R, (most ys ρ).size + 3 ≤ ρ) : let zs := padded ys
    (∀ x, ((∀ g : Group ys R c, ∀ h < 864, Small (2 ^ (most ys g.1.2.1).size) (honestAt ys y x g.1.2.1 g.1.2.2 g.1.1 h)) →
    Each ys y c fun i => Small (2 ^ ys[i]!.reach)) → Q (pools zs x) (o, s)) → wp ([n1 zs * 128, n2 zs * 248, n3 zs * 488].mapM fun n =>
      (StateT.lift (randomBits.V 0 n (1 / 2 ^ 121)) : StateT σ V _)) (o, s) Q := by
  intro zs h; simp only [randomBits_eq]
  exact wp_lift (wp_bind (f := fun ks => pure ([n1 zs * 128, n2 zs * 248, n3 zs * 488].zipWith (fun n (k : CoinV) => bitsOf n k.raw) ks))
    (wp_runs (runs := [(_, _), (_, _)]) _ ((luck _ _ _ _).trans (up_mono risk_le)) fun x l => wp_pure (h x (small has short l))))
theorem wp_pools_all [Judge] {σ} {o : σ} {Q} (h : ∀ x, Q (pools ys x) (o, s)) : wp ([n1 ys * 128, n2 ys * 248, n3 ys * 488].mapM fun n =>
      (StateT.lift (randomBits.V 0 n (1 / 2 ^ 121)) : StateT σ V _)) (o, s) Q := by
  simp only [List.mapM_cons, List.mapM_nil, randomBits_eq]
  iterate 3 (wp_step; refine wp_strings_all fun _ _ => ?_)
  wp_step
  rename_i x _ y _ z _
  exact h fun | 0 => x | 1 => y | _ => z
omit [Setting] in
theorem runs_eq (all : ∀ y ∈ ys, y.reach ∈ R) : (ys.map fun y => roundUp y.runs (sumsOf ys R)[R.idxOf y.reach]!.1) = (padded ys).map (·.runs) ∧
    ys.map (·.columns) = (padded ys).map (·.columns) ∧ ys.map (·.rows) = (padded ys).map (·.rows) := by
  simp only [padded, List.map_map]
  exact ⟨List.map_congr_left fun w h => by simp [sumsOf, List.idxOf_lt_length_of_mem (all w h)], rfl, rfl⟩
theorem runs_getD (i) : (ys.map (·.runs)).getD i 0 = ys[i]!.runs := by
  by_cases h : i < ys.length <;> simp [h]; rfl
theorem runs_sum : (ys.map (·.runs)).sum = n3 ys := by rw [← first_length, funext runs_getD, List.length_map, n3]
/-- What is owed for the tensors, under the weights that the test returns. -/
def left (ys : List Whole) (y : ℕ → ℕ → ℕ → ℕ → ℕ → F) (b : CoinV × List (ℕ → F) × LeafV × LeafV) : F :=
  owed ys y c b.1 (b.2.1[·]!) (b.2.2.1 [·]) (b.2.2.2 [·])
def one : ArrV := ⟨[1], onFirst fun _ => onNone 1⟩
def onRuns (ys : List Whole) (R : List ℕ) (ws : List ArrV) (onRun : LeafV) : List (ℕ → F) :=
  ys.zipWith (ys := starts ((padded ys).map (·.runs))) fun y first i =>
  have onPart := ws[R.idxOf y.reach]!; have share := ceilDiv y.runs (Arr.size.V onPart)
  ∑ part ∈ range (Arr.size.V onPart), ∑ run ∈ range share,
    (if i = share * part + run then 1 else 0) * onPart [part] * onRun [first + share * part + run]
/-- A weight for each part. -/
def OnParts (ys : List Whole) (R : List ℕ) (ws : List ArrV) : Prop := List.Forall₂ (fun ρ w => w.shape = [parts ys ρ]) R ws
variable {ws : List ArrV} {Zs : List SecretV}
theorem OnParts.size (h : OnParts ys R ws) {n} (lt : n < R.length) : Arr.size.V ws[n]! = parts ys R[n]! := by
  have := (List.forall₂_iff_get.1 h).2 n lt (h.length_eq ▸ lt)
  simp_all [Arr.size.V, h.length_eq ▸ lt]
theorem onRuns_at (all : ∀ y ∈ ys, y.reach ∈ R) (on : OnParts ys R ws) (onRun) {i t} (hi : i < ys.length) (ht : t < ys[i]!.runs) :
    (onRuns ys R ws onRun)[i]! t = ws[R.idxOf ys[i]!.reach]! [t / share ys i] * onRun [first ((padded ys)[·]!.runs) i + t] := by
  have lt := List.idxOf_lt_length_of_mem (all _ (List.getElem_mem hi))
  rw [onRuns, List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, starts_get (by simpa [padded] using hi), List.getElem?_eq_getElem hi, funext runs_getD]
  have size := on.size lt; rw [getElem!_pos R _ lt, List.getElem_idxOf] at size
  simp only [Option.getD_some, size, mul_assoc, add_assoc]; rw [← getElem!_pos ys i hi]
  refine (sum_split (mul_comm (share ys i) _ ▸ ht.trans_le (runs_le i)) _).trans ?_
  rw [Nat.div_add_mod, share]
/-- The gap between the true sums and Z at the point. -/
def gap (ys : List Whole) (y : ℕ → ℕ → ℕ → ℕ → ℕ → F) (raw : Raw) (ρ : ℕ) (Z : Values) (p card h : ℕ) : F := honestAt ys y raw ρ p card h - Z [card, 27 * p + h / 32, h % 32]
/-- The claim gains the gaps, with what is owed. -/
theorem wp_ringAt [Judge] (n : R.Nodup) (all : ∀ y ∈ ys, y.reach ∈ R) (on : OnParts ys R ws) (fine : s.Fine) (len : Zs.length = R.length)
    (linear : ∀ Z ∈ Zs, IsLinearMap F Z.entry) (x : LeafV) (k : CoinV) (raw) : let zs := padded ys
    wp (ringAt.V x k (Zs.zip ws) ((pools zs raw).zip ([n1 zs, n2 zs, n3 zs].zip [128, 248, 488]))) s fun l s' => ∃ u v w δ, l = [u, v, w] ∧
      Gains s s' δ ∧ ∀ μ y, δ μ + left ys y (k, onRuns ys R ws w, v, u) = ∑ n ∈ range R.length, ∑ p ∈ range (parts ys R[n]!),
        ws[n]! [p] * ∑ card ∈ range c, k card * ∑ h ∈ range 864, x [0] ^ h * gap ys y raw R[n]! (Zs[n]!.at μ 1) p card h := by
  intro zs
  simp only [ringAt.V, pools, List.mapIdx_cons, List.mapIdx_nil, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil]
  wp_step; refine wp_define fun P _ hP => ?_
  let δ (q : SecretV × ArrV) (μ : Meanings) := -∑ card ∈ range c, ∑ p ∈ range (Arr.size.V q.2), ∑ l ∈ range 27, ∑ j ∈ range 32,
    k card * q.2 [p] * P [32 * l + j] * q.1.at μ 1 [card, 27 * p + l, j]
  refine wp_bind (wp_forIn (fun l _ s' => Gains s s' fun μ => (l.map (δ · μ)).sum) (.refl fine) (fun _ q _ _ _ e g => ?_) fun _ s' g => ?_)
  · have linear := linear q.1 (List.of_mem_zip (e ▸ by simp : (q.1, q.2) ∈ Zs.zip ws)).1
    exact wp_then (wp_claim g.fine ⟨fun a b => by simp only [linear.1, Pi.add_apply, mul_add, sum_add_distrib, neg_add],
      fun a b => by simp only [linear.2, Pi.smul_apply, smul_eq_mul, mul_neg, mul_sum, mul_left_comm]⟩) fun _ _ g' =>
      wp_pure ((g.trans g'.1).congr fun _ => by simp [δ])
  wp_step; refine wp_define fun u _ hu => ?_
  wp_step; refine wp_define fun v _ hv => ?_
  wp_step; refine wp_define fun w _ hw => ?_
  wp_step
  refine ⟨u, v, w, _, rfl, g, fun μ y => ?_⟩
  have e : ((Zs.zip ws).map (δ · μ)).sum = ∑ n ∈ range R.length, δ (Zs[n]!, ws[n]!) μ := by
    have := on.length_eq
    rw [← List.ofFn_getElem (xs := Zs.zip ws), List.map_ofFn, List.sum_ofFn, show R.length = (Zs.zip ws).length by simp; omega, sum_range]
    exact sum_congr rfl fun i _ => by have := i.2; simp at this; simp [this]
  rw [e, left, owed_parts n all (ws[·]! [·]) (fun i t => w [first (zs[·]!.runs) i + t]) fun i hi t ht => onRuns_at all on w hi ht, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  simp only [δ, on.size (mem_range.1 hm)]; rw [sum_comm, neg_add_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [owed_eq (ys := zs) (x [0]) _ (fun i hi t ht => ?_) (fun j hj => ?_) fun j hj => ?_, mul_sum, mul_sum, ← sum_sub_distrib]
  · refine sum_congr rfl fun card _ => ?_
    simp only [gap, mul_sub, sum_sub_distrib]
    refine congrArg₂ _ rfl ?_
    rw [sum_cells, mul_sum, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hl hj
    rw [hP _ (by simp; omega), (two_digits hj).1, (two_digits hj).2]; simp only [onFirst, onNone]; ring
  · have := first_le (runs := (zs[·]!.runs)) hi
    rw [poly_eval]; refine (hw _ (.cons (by unfold n3; omega) .nil)).trans ?_
    simp only [onFirst, onNone, pool, bitsOf, zero_add, Nat.reduceAdd, zs]
  · rw [poly_eval]; exact hv _ (by simpa using hj)
  · rw [poly_eval]; exact hu _ (by simpa using hj)
/-- Lower reaches change nothing else. -/
def lowered (top : ℕ) (ys : List Whole) : List Whole := ys.map fun y => { y with reach := min y.reach top }
theorem lowered_at {i} (h : i < ys.length) : (lowered top ys)[i]! = { ys[i]! with reach := min ys[i]!.reach top } := by simp [lowered, h]
theorem left_lowered {y} : left (lowered top ys) y = left ys y := funext fun _ => by
  unfold left owed; exact sum_congr (by simp [lowered]) fun _ m => by rw [lowered_at (mem_range.1 m)]
theorem each_lowered {y : _ → _ → _ → _ → _ → F} {P} : Each (lowered top ys) y c P ↔ Each ys y c P := by
  unfold Each; rw [show (lowered top ys).length = ys.length from List.length_map _]
  exact forall₂_congr fun _ m => by rw [lowered_at m]
end Readable.Direct.Ring
