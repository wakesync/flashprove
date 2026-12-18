-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a sum-check leaves of one summand. -/
import Direct.Rounds
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] [Judge] {α β : Type} {s s' s'' : State} {δ δ' : Meanings → F} {r : List CoinV} {masks : Option SecretV}

theorem gains_refl (h : s.Fine) : Gains s s 0 := ⟨h, fun _ => id, rfl, fun _ => (add_zero _).symm⟩
theorem gains_trans (h : Gains s s' δ) (g : Gains s' s'' δ') {ε} (e : ∀ μ, ε μ = δ μ + δ' μ) : Gains s s'' ε :=
  ⟨g.fine, fun k a => g.keeps k (h.keeps k a), g.pending.trans h.pending, fun μ => by rw [g.worth, h.worth, e, add_assoc]⟩
theorem gains_at (h : Gains s s' δ) {u o} : Gains s (s'.at u o) δ := ⟨h.fine, h.keeps, h.pending, h.worth⟩
theorem wp_gives {m : V α} {f : α → V β} {p Q} (h : Gives m p) (g : ∀ a, p a → wp (f a) s Q) : wp (m >>= f) s Q :=
  wp_bind (wp_mono (h s) fun a _ ⟨e, q⟩ => e ▸ g a q)
theorem gives_number (c : F) : Gives (V.define ⟨[], onNone c⟩) fun x => x [] = c := fun _ => wp_pure ⟨rfl, clip_in _ List.Forall₂.nil⟩
theorem wp_each [Inhabited α] {l : List α} {f : α → V β} (I : List β → State → Prop) (start : I [] s)
    (step : ∀ bs s, bs.length < l.length → I bs s → wp (f l[bs.length]!) s fun b => I (bs ++ [b])) :
    wp (l.mapM f) s fun bs s' => bs.length = l.length ∧ I bs s' :=
  wp_mapM (fun done bs s => bs.length = done.length ∧ I bs s) ⟨rfl, start⟩ fun done a rest bs s e ⟨h, i⟩ => by
    have := step bs s (by simp [e, h]) i
    rw [show l[bs.length]! = a by simp [e, h]] at this
    exact wp_mono this fun _ _ q => ⟨by simp [h], q⟩
theorem snoc_old [Inhabited α] {l : List α} {i} (h : i < l.length) (a) : (l ++ [a])[i]! = l[i]! := by simp [List.getElem?_append_left h]
theorem snoc_new [Inhabited α] {l : List α} (a) : (l ++ [a])[l.length]! = a := by simp
theorem forall_snoc [Inhabited α] {l : List α} {a} {p : ℕ → α → Prop} (old : ∀ i < l.length, p i l[i]!) (new : p l.length a) :
    ∀ i < (l ++ [a]).length, p i (l ++ [a])[i]! := fun i h => by
  rcases (by simpa using h : i ≤ l.length).lt_or_eq with h | rfl
  exacts [snoc_old h a ▸ old i h, by rwa [snoc_new]]
theorem sum_snoc [Inhabited α] (l : List α) (a) (f : ℕ → α → F) :
    ∑ i ∈ range (l ++ [a]).length, f i (l ++ [a])[i]! = ∑ i ∈ range l.length, f i l[i]! + f l.length a := by
  rw [List.length_append, List.length_singleton, sum_range_succ, snoc_new, sum_congr rfl fun i m => by rw [snoc_old (mem_range.1 m)]]
theorem sum_mapIdx [Inhabited α] (l : List α) (f : ℕ → α → F) : (l.mapIdx f).sum = ∑ i ∈ range l.length, f i l[i]! := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [sum_snoc, ← ih]; simp
theorem prod_zipIdx [Inhabited α] (l : List α) (f : α × ℕ → F) : (l.zipIdx.map f).prod = ∏ i ∈ range l.length, f (l[i]!, i) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.map_append, List.prod_append, ih, List.length_append, List.length_singleton, prod_range_succ, snoc_new]
    exact congrArg₂ _ (prod_congr rfl fun i m => by rw [snoc_old (mem_range.1 m)]) (by simp)
theorem pointOf_eq {a} (h : a < r.length) : pointOf r a = r[a]!.val 0 := by simp [pointOf, h]
theorem overAll_congr : ∀ {ns} {f g : Values}, (∀ l, List.Forall₂ (· < ·) l ns → f l = g l) → overAll ns f = overAll ns g
  | [], _, _, h => h _ .nil
  | _ :: _, _, _, h => sum_congr rfl fun _ m => overAll_congr fun _ a => h _ (.cons (mem_range.1 m) a)
theorem under_congr (x : Summand.V) {axes y w w'} (h : ∀ a ∈ axes, ∀ i < x.dims[a]!.size, w a i = w' a i) : x.under axes y w = x.under axes y w' :=
  overAll_congr fun l m => by
    congr 2; unfold Summand.V.sizes at m
    induction axes generalizing l with
    | nil => rfl
    | cons a axes ih => cases m; rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h a (by simp) _ ‹_›, ih (fun a m => h a (by simp [m])) _ ‹_›]

/-- Axes lie within the rounds, and lanes have five. -/
def _root_.Readable.Summand.V.Within (s : Summand.V) (n : ℕ) : Prop :=
  (∀ a ∈ Summand.bound.V s, a < n) ∧ ∀ i ∈ s.lanes, 5 ≤ n ∧ s.dims[i]!.size = 32
/-- What is left of a summand at the point r; κ is the inverse of the coins' product. -/
structure IsLeft (s : Summand.V) (r : List CoinV) (x : Reduced.V) : Prop where
  points : x.points = s.dims.map (Dim.point.V · r)
  length : x.weights.length = s.dims.length
  weights : ∀ a < s.dims.length, x.weights[a]!.shape = [s.dims[a]!.size] ∧ ∀ i < s.dims[a]!.size, x.weights[a]! [i] = s.weight (pointOf r) a i
  single : ¬ Summand.masked.V s → x.coefs.length = 1
  masked : Summand.masked.V s → x.coefs.length = s.unknown.length
theorem IsLeft.plain {s r x} (h : IsLeft s r x) : ¬ Summand.masked.V s → x.coefs.length = 1 := h.single
structure IsReduced (s : Summand.V) (r : List CoinV) (x : Reduced.V) : Prop extends IsLeft s r x where
  plain : ¬ Summand.masked.V s → x.coefs = [(∏ a ∈ range r.length, pointOf r a)⁻¹ * s.factor (pointOf r) r.length]
  alive : Summand.masked.V s → ∀ c ∈ x.coefs, c ≠ 0
theorem wp_claimMasks (fine : s.Fine) (linear : ∀ m ∈ masks, IsLinearMap F m.entry) (c : F) (t : ℕ) :
    wp (forIn masks.toList PUnit.unit fun m _ => V.claim m (fun σ => c * σ [t]) 1 >>= fun _ => pure (.yield PUnit.unit)) s fun _ s' =>
      Gains s s' fun μ => c * maskAt masks μ t := by
  cases masks with
  | none => exact wp_pure (gains_trans (gains_refl fine) (gains_refl fine) (by simp [maskAt]))
  | some m =>
    have l := linear m rfl
    rw [Option.toList_some, List.forIn_cons]
    exact wp_bind (wp_bind (wp_mono (wp_claim fine ⟨by simp [l.map_add, mul_add], by simp [l.map_smul, mul_left_comm]⟩)
      fun _ _ h => wp_pure (wp_pure h.1)))
theorem luck_eta (c a : F) : Pr [1] (fun raw => ¬ (c + coinOf prime (raw 0 0) * a = 0 → c = 0 ∧ a = 0)) ≤ up (degreeRisk 1) := by
  simpa [CoinV.entry] using luck_linear (n := 1) (J := Unit) (fun _ => c) (fun _ _ => a) (by norm_num)

theorem wp_reduce {etas : List CoinV} (live : ∀ k ∈ etas, k.val 0 ≠ 0) {x : Summand.V} {pads u values} (fine : s.Fine) (linear : ∀ m ∈ masks, IsLinearMap F m.entry) (within : x.Within r.length)
    (pos : 0 < r.length) : let ρ := pointOf r; let κ := (∏ a ∈ range r.length, ρ a)⁻¹
    wp (Summand.reduce.V x r κ masks pads values etas u) s fun y s' => IsReduced x r y ∧
      Gains s s' (fun μ => if Summand.masked.V x then κ * x.product ρ r.length (fun i => values [u + i]) + ∑ i ∈ range x.unknown.length,
        y.coefs[i]! * ((ρ (r.length - 1) ^ 2 - ρ (r.length - 1)) * maskAt masks μ (pads + (u + i)) - values [u + i]) else 0) ∧
      (Summand.masked.V x → ∀ i < x.unknown.length, y.coefs[i]! = etas[u + i]!.val 0) := by
  intro ρ κ
  have point a i : eqAtV (Dim.point.V x.dims[a]! r) i = x.eq ρ a i := eqAtV_point (fun b m => by
    by_cases h : a < x.dims.length
    · exact within.1 b (List.mem_flatMap.2 ⟨_, by simp [h], m⟩)
    · rw [getElem!_neg x.dims a h] at m; cases m) i
  let p (a : ℕ) (w : ArrV) := w.shape = [x.dims[a]!.size] ∧ ∀ i < x.dims[a]!.size, w [i] = x.weight ρ a i
  refine wp_bind (wp_mono (wp_each (fun ws s' => s' = s ∧ ∀ a < ws.length, p a ws[a]!) ⟨rfl, nofun⟩ ?_) ?_)
  · rintro ws _ lt ⟨rfl, old⟩
    rw [show x.dims.zipIdx[ws.length]! = (x.dims[ws.length]!, ws.length) by simp at lt; simp [lt]]
    dsimp only; split <;> rename_i h
    · have := within.2 _ h
      exact wp_gives (gives_laneWeights this.1) fun w q => wp_pure ⟨rfl, forall_snoc old (by simpa only [p, this.2, Summand.V.weight, h, if_true, true_and] using q.2)⟩
    · refine wp_mono (gives_eqArray _) fun w _ q => ⟨q.1, forall_snoc old ⟨q.2.1, fun i m => ?_⟩⟩
      rw [q.2.2 i m, Summand.V.weight, if_neg h, point]; split
      · rename_i e; rw [Summand.V.eq, e]; rfl
      · rfl
  rintro ws _ ⟨len, rfl, weights⟩
  rw [List.length_zipIdx] at len; rw [len] at weights
  refine wp_gives (gives_number _) fun coef e => ?_
  replace e : coef [] = κ * x.factor ρ r.length := by
    rw [e, mul_assoc, Summand.V.factor, prod_filter]; congr 2
    · rw [prod_congr rfl fun a m => by rw [show ρ a = _ from pointOf_eq (mem_range.1 m)]]
      simp only [productOf.V, ← prod_zipIdx r fun q => if q.2 ∉ Summand.bound.V x then q.1.val 0 else 1]
      induction r.zipIdx with | nil => rfl | cons q l ih => by_cases h : q.2 ∈ Summand.bound.V x <;> simp_all
    · refine if_congr .rfl rfl (congrArg _ (List.map_congr_left fun q _ => under_congr x fun a _ i m => if_ctx_congr .rfl (fun h => ?_) fun _ => point a i))
      have h := (of_decide_eq_true h).1
      rw [(weights a (by by_contra c; rw [getElem!_neg x.dims a c] at m; cases m)).2 i m, Summand.V.weight, if_pos h]
  split <;> rename_i h; swap
  · exact wp_pure ⟨⟨⟨rfl, len, weights, fun _ => rfl, (absurd · h)⟩, fun _ => by rw [e], (absurd · h)⟩, gains_refl fine, (absurd · h)⟩
  refine wp_bind (wp_mono (wp_addKnown fine) fun _ s₁ g₁ => wp_bind (wp_mono (wp_each (fun es s' => Gains s₁ s' (fun μ => ∑ i ∈ range es.length,
    es[i]! * ((ρ (r.length - 1) ^ 2 - ρ (r.length - 1)) * maskAt masks μ (pads + (u + i)) - values [u + i])) ∧
    ∀ i < es.length, es[i]! = etas[u + i]!.val 0) ⟨gains_refl g₁.fine, nofun⟩ ?_) ?_))
  · rintro es s₂ lt ⟨g₂, old⟩
    rw [show (List.range' u x.unknown.length)[es.length]! = u + es.length by simp at lt; simp [lt]]
    refine wp_bind (wp_mono (wp_addKnown g₂.fine) fun _ _ g₃ => wp_bind (wp_mono (wp_claimMasks g₃.fine linear _ _) fun _ _ g₄ => wp_pure
        ⟨gains_trans g₂ (gains_trans g₃ g₄ fun _ => rfl) fun μ => ?_, forall_snoc (p := fun i e => e = etas[u + i]!.val 0) old rfl⟩))
    · rw [sum_snoc es _ fun i e => e * (_ * maskAt masks μ (pads + (u + i)) - values [u + i]), List.getLast!_eq_getElem!, ← pointOf_eq (r := r) (by omega)]; ring
  rintro es _ ⟨n, g₂, luck⟩
  rw [List.length_range'] at n; rw [n] at g₂ luck
  refine wp_pure ⟨⟨⟨rfl, len, weights, (absurd h ·), fun _ => n⟩, (absurd h ·), fun _ c m => ?_⟩, gains_trans g₁ g₂ fun μ => ?_, fun _ => luck⟩
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
    rw [← getElem!_pos es i lt, luck i (n ▸ lt)]
    by_cases k : u + i < etas.length; exacts [live _ (by simp [k]), by rw [getElem!_neg etas _ k]; exact inv_ne_zero two_unit]
  rw [e, Summand.V.product, ← prod_zipIdx x.unknown fun q => values [u + q.2] ^ q.1.2, mul_assoc]
  simp [List.flatMap, List.prod_flatten, comp_def]
end Readable.Direct.Sumcheck
