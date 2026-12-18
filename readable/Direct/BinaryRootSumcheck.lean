-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check over E is sound. -/
import Direct.BinaryRootSumcheckEnd
import Direct.Logic
import Direct.Twins.BinaryRoot
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Bin Finset Three Lines
variable [Setting] {s : State} {ι : Type}

theorem wp_hint {β f} {m : Unit → V β} {Q} (h : wp (m ()) s Q) : wp (V.ghost f >>= m) s Q := h
theorem wp_sendE {name n cover Q} (h : ∀ y, Q y (s.at none s.opened)) : wp (sendE.V name n cover) s Q := wp_bind (wp_send fun _ _ _ => wp_pure (h _))
theorem wp_coinE {risk Q} (P : E → Prop) (luck : Pr [1] (fun raw => ¬ P (element Setting.ground.gen 1 (raw 0) 0)) ≤ up risk)
    (h : ∀ c, c ≠ 0 → P c → Q c s) : wp (coinE.V risk) s Q :=
  wp_bind (wp_strings (fun x => P (element _ 1 x 0)) (fun _ => luck) fun x g => wp_bind (wp_pure (wp_pure (h _ (element_ne Setting.ground.gen one_pos x) g))))
/-- The three coins of a toss. -/
def triple (raw : Raw) : List E := [0, 1, 2].map fun i => element Setting.ground.gen 1 (raw i) 0
theorem wp_triple {risk Q} (P : List E → Prop) (luck : Pr [1, 1, 1] (fun raw => ¬ P (triple raw)) ≤ up risk)
    (h : ∀ a b c, a * b * c ≠ 0 → P [a, b, c] → Q [a, b, c] s) : wp ((List.range 3).mapM fun i => coinE.V (if i = 0 then risk else 0)) s Q :=
  show wp (([(1, risk), (1, 0), (1, 0)].mapM fun q => V.strings q.1 q.2) >>= fun ks => pure (ks.map fun k => element _ 1 k.raw 0)) s Q from
  wp_bind (wp_runs (P <| triple ·) luck fun x g => wp_pure (h _ _ _ (by simp [element_ne _ one_pos]) g))

abbrev Sent := ValuesE × List E
def Sent.round (q : Sent) : Round := ((q.1 [·]), q.2.getD 0 0, q.2.getD 1 0, q.2.getD 2 0)
def roundE (further : ℕ → ℚ≥0) (K : ℕ) (e : E) (k : ℕ) : V Sent := do
  V.ghost (·.roundE (K, k, e))
  let h ← sendE.V "round" 26 .masked; V.toss
  let r ← (List.range 3).mapM fun i => coinE.V (if i = 0 then riskE 6 + further k else 0)
  V.ghost (·.boundE r); pure (h, r)
def inverseOf (eps : E) (l : List Sent) : E := (eps * (l.flatMap (·.2)).prod) ^ (2 ^ 128 - 2)
def onEntries (eps : E) (l : List Sent) (k : ℕ) (r : List E) (m : ℕ) : E := inverseOf eps l * clip [25] (onFirst fun m => onNone
  (((List.range 27).erase 13).mapIdx fun i n => (if m = i then 1 else 0) * ((if 0 ∈ [n % 3, n / 3 % 3, n / 9] then 0 else r.prod) -
    (r.zipWith (· ^ ·) [n % 3, n / 3 % 3, n / 9]).prod)).sum) [m] * ((l.flatMap (·.2)).drop (3 * k + 3)).prod
def outcomeE (K : ℕ) (mu eps : E) (l : List Sent) : OutcomeE.V where
  point := l.flatMap (·.2)
  factor := inverseOf eps l * eps
  known := (l.mapIdx fun j q => ∑ m ∈ range 26, onEntries eps l j q.2 m * q.1 [m]).sum - inverseOf eps l * mu * (l.flatMap (·.2)).prod
  onMasks := clip [27 * K - 1] <| onFirst fun t => onNone
    (marks 0 t * inverseOf eps l * (l.flatMap (·.2)).prod - (l.mapIdx fun j q => onMask K j (onEntries eps l j q.2) t).sum)
theorem sumcheckE_eq (K bits further) : sumcheckE.V K bits further = (do
    V.ghost Mind.muE
    let mu ← sendE.V "mu" 1 .masked; V.toss
    let eps ← coinE.V riskE
    let _ ← V.strings 2 0
    pure (outcomeE K (mu [0]) eps (← (List.range K).mapM (roundE further K eps)))) := by
  unfold sumcheckE.V
  refine bind_congr fun _ => bind_congr fun mu => bind_congr fun _ => bind_congr fun eps => ?_
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  rw [pure_bind]; refine bind_congr fun l => ?_
  have top (a : E) : clip (tops []) (onNone a) [] = a := if_pos .nil
  simp only [pure_bind, List.mapM_pure, top, List.prod_cons]
  refine congrArg pure (congr (congrArg _ (congrArg (· - _) (congrArg _ ?_))) (congrArg (clip _ <| onFirst ·) (funext fun t => congrArg (onNone <| _ - List.sum ·) ?_))) <;>
    exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_zipWith, List.getElem_mapIdx, List.getElem_map, List.getElem_zipIdx, zero_add]; rfl

theorem point_round {l : List Sent} (three : ∀ q ∈ l, q.2.length = 3) : Three.point (l.map Sent.round) = l.flatMap (·.2) := by
  rw [Three.point, List.flatMap_map]
  exact List.flatMap_congr fun q m => by obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (three q m); simp [Sent.round, Round.coins, e]
/-- What the sum-check adds to the claim, on masks σ and with the summands' value S at the point. -/
def _root_.Readable.OutcomeE.V.worth (o : OutcomeE.V) (K : ℕ) (σ : ℕ → E) (S : E) : E :=
  o.known + ∑ t ∈ range (27 * K), o.onMasks [t] * σ t + o.factor * S
/-- **The equation.** -/
theorem outcomeE_worth {l : List Sent} (some : l ≠ []) (three : ∀ q ∈ l, q.2.length = 3) {eps : E} (ne : eps * (l.flatMap (·.2)).prod ≠ 0) (σ R mu S) :
    R + (outcomeE l.length mu eps l).worth l.length σ S =
      inverseOf eps l * (rider σ l.length 0 (eps * R + cubeSum σ - mu) (l.map Sent.round) + eps * S) := by
  have := end_eq σ (l := l.map Sent.round) (by simpa) (inv := inverseOf eps l) (eps := eps) (by rw [point_round three]; exact inverse_mul ne)
    (fun j q => onEntries eps l j q.coins) (fun j q m hm => by
      rw [point_round three, onEntries, clip, if_pos (.cons (by omega) .nil), onFirst, onNone, sent_eq _ hm, onSent, monomial]
      simp only [zero_mem, ite_not]; simp [Round.coins, mul_assoc]) R mu S
  rw [point_round three, List.length_map] at this
  have coins (i) (h : i < l.length) : l[i].round.coins = l[i].2 := by simpa [Three.point] using point_round (l := [l[i]]) (by simpa using three _ (by simp))
  rw [← this, OutcomeE.V.worth, ← add_assoc, ← add_assoc]
  refine congrArg (· + _) (congrArg₂ _ (congrArg (R + · - _ |> id) ?_ |> fun h => by simpa only [id, outcomeE, add_sub_assoc] using h) (sum_congr rfl fun t ht => congrArg (· * _) ?_))
  · exact congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx, List.getElem_map, coins]; rfl)
  · simp only [outcomeE]; rw [clip, if_pos (.cons (by have := mem_range.1 ht; omega) .nil), onFirst, onNone]
    exact congrArg (_ - List.sum ·) (List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx, List.getElem_map, coins])

variable (J : Finset ι) (σ : ℕ → E) {further : ℕ → ℚ≥0} (Good : List E → List E → Prop) {K : ℕ}
  (luck : ∀ k < K, ∀ r : List E, r.length = 3 * k → Pr [1, 1, 1] (fun raw => ¬ Good r (triple raw)) ≤ up (further k))
include luck
theorem wp_rounds (e : E) : ∀ n k (r : List E) A (w x : ι → ℕ → E), k + n = K → r.length = 3 * k →
    wp ((List.range' k n).mapM (roundE further K e)) (s.at none false) fun l s' => s' = s.at none false ∧ l.length = n ∧ (∀ q ∈ l, q.2.length = 3) ∧
      let p := l.flatMap (·.2); p.prod ≠ 0 ∧ (∀ j < n, Good (r ++ p.take (3 * j)) ((p.drop (3 * j)).take 3)) ∧
      (rider σ K k A (l.map Sent.round) + e * summed J (fold p <| w ·) (fold p <| x ·) 0 = 0 → A + e * summed J w x (3 * n) = 0)
  | 0, _, _, _, _, _, _, _ => wp_pure ⟨rfl, rfl, nofun, one_ne_zero, nofun, id⟩
  | n + 1, k, r, A, w, x, hk, hr => by
    rw [List.range'_succ, List.mapM_cons]
    refine wp_bind (wp_hint (wp_bind (wp_sendE fun h => wp_bind (wp_toss (wp_bind ?_)))))
    generalize hC : A + e * summed J w x (3 * (n + 1)) = C
    let d m := h [m] - mask σ K k m - e * coefficient J w x (3 * n) (skip m)
    refine wp_triple (fun t => (after C d (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) = 0 → C = 0) ∧ Good r t) ?_ fun a b c ne ⟨caught, good⟩ => ?_
    · simp only [not_and_or, up_add]
      exact (Pr_or ..).trans (add_le_add (by simpa only [riskE, Nat.cast_ofNat, triple, List.map, List.getD_cons_zero, List.getD_cons_succ] using round_catch _ C d)
        (luck k (by omega) r hr))
    refine wp_hint <| wp_pure (wp_bind (wp_mono (wp_rounds e n (k + 1) (r ++ [a, b, c]) (next A (fun m => h [m] - mask σ K k m) a b c) (fold [a, b, c] <| w ·)
      (fold [a, b, c] <| x ·) (by omega) (by simp [hr, mul_add])) fun l s' ⟨es, len, three, ne', goods, back⟩ => wp_pure ⟨es, by simp [len],
        List.forall_mem_cons.2 ⟨rfl, three⟩, by simpa [← mul_assoc, -List.prod_eq_zero_iff] using ⟨by simpa using ne, ne'⟩, fun j hj => ?_, fun zero => caught ?_⟩))
    · cases j; simpa using good
      simpa [mul_add] using goods _ (Nat.lt_of_succ_lt_succ hj)
    · have := back (by simpa only [Lines.fold, List.flatMap_cons, List.foldl_append, List.map_cons, rider, Sent.round, List.getD_cons_zero, List.getD_cons_succ] using zero)
      rw [round_eq, show 3 * n + 3 = 3 * (n + 1) from rfl, hC] at this; exact this
/-- **Soundness.** R rides along. Good is further luck: of the coins so far and the next three. -/
theorem wp_sumcheckE (pos : 0 < K) {bits} (w x : ι → ℕ → E) (R : E) : wp (sumcheckE.V K bits further) s fun o s' => s' = s.at none false ∧
    o.point.length = 3 * K ∧ (∀ k < K, Good (o.point.take (3 * k)) ((o.point.drop (3 * k)).take 3)) ∧
    (R + o.worth K σ (∑ j ∈ J, fold o.point (w j) 0 * fold o.point (x j) 0) = 0 → R + ∑ j ∈ J, ∑ i ∈ range (2 ^ (3 * K)), w j i * x j i = 0) := by
  rw [sumcheckE_eq, List.range_eq_range']
  refine wp_hint <| wp_bind (wp_sendE fun mu => wp_bind (wp_toss (wp_bind (wp_coinE (fun e => cubeSum σ - mu [0] + e * (R + summed J w x (3 * K)) = 0 → _ ∧ _)
    ((affine_element _ _ _).trans_eq (by rw [riskE, Nat.cast_one])) fun eps ne first => wp_bind (wp_strings (fun _ => True) (by simp [Pr_false]) fun _ _ =>
    wp_bind (wp_mono (wp_rounds J σ Good luck eps K 0 [] (eps * R + cubeSum σ - mu [0]) w x (zero_add _) rfl) ?_))))))
  rintro l s' ⟨es, rfl, three, ne', goods, back⟩
  refine wp_pure ⟨es, ?_, goods, fun zero => (first ?_).2⟩
  · simp [outcomeE, List.map_congr_left three, mul_comm]
  rw [outcomeE_worth (List.length_pos_iff.1 pos) three (mul_ne_zero ne ne'), mul_eq_zero, inverseOf, or_iff_right (pow_ne_zero _ (mul_ne_zero ne ne'))] at zero
  linear_combination back (by simpa only [summed, pow_zero, range_one, sum_singleton, outcomeE] using zero)
end Readable.Direct
