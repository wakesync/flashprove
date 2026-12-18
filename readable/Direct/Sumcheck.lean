-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check. -/
import Direct.Reduce
import KL.TailOk
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {g : Degrees} {ss : List Summand.V} {masks : Option SecretV} {bits further : ℕ} {risk : ℚ≥0} {s : State}

structure Ended (g : Degrees) (ss : List Summand.V) (further : ℕ) (out : Outcome.V) : Prop where
  point : out.point.length = g.rounds ∧ ∀ k ∈ out.point, k.size = 1 ∧ k.Drawn
  messages : out.messages.map (·.shape) = (List.range g.rounds).map fun a => [g.at' a + further]
  left : List.Forall₂ (IsReduced · out.point) ss out.left
theorem drawn_ne {k : CoinV} (h : k.Drawn) : k.val 0 ≠ 0 := by rw [h]; exact (coinOf_ne _).1
section
variable {out : Outcome.V} (ended : Ended g ss further out)
include ended
theorem Ended.ne : ∏ a ∈ range g.rounds, pointOf out.point a ≠ 0 := prod_ne_zero_iff.2 fun a m => by
  rw [pointOf_at (ended.point.1 ▸ mem_range.1 m)]; exact drawn_ne (ended.point.2 _ (List.getElem_mem _)).2
theorem Ended.zero (a) (h : g.rounds ≤ a) : pointOf out.point a = 0 := by simp [pointOf, ended.point.1, h]
theorem Ended.at {n} (h : n < ss.length) : IsReduced ss[n]! out.point out.left[n]! := by
  have := ended.left.length_eq ▸ h; simpa [h, this] using ended.left.get h this
theorem Ended.take {a} (le : a ≤ g.rounds) : let l := (out.messages.zip out.point).take a
    l.length = a ∧ (∀ b < a, pointOf (l.map (·.2)) b = pointOf out.point b) ∧ ∀ b < a, l[b]!.1 = out.messages[b]! := by
  have h : out.messages.length = g.rounds := by simpa using congrArg List.length ended.messages
  have := ended.point.1
  refine ⟨by simp; omega, fun b m => ?_, fun b m => ?_⟩ <;>
    simp [pointOf, m, show b < out.messages.length by omega, show b < out.point.length by omega]
end
theorem fits_within {x : Summand.V} {padded} (h : Summand.fits.V x g padded) : x.Within g.rounds := by
  obtain ⟨-, -, -, bound, -, -, lanes, -⟩ := of_decide_eq_true h
  refine ⟨bound, fun i m => ?_⟩
  obtain ⟨a, b⟩ : x.dims[i]!.size = 32 ∧ x.dims[i]!.first = 0 := by rw [Option.mem_def.1 m] at lanes; exact of_decide_eq_true lanes
  have lt : i < x.dims.length := by by_contra c; rw [getElem!_neg x.dims i c] at a; cases a
  exact ⟨bound 4 (List.mem_flatMap.2 ⟨x.dims[i]!, by simp [lt], by rw [Dim.rounds, a, b]; decide +kernel⟩), a⟩
/-- Luck of the caller's in each round, from the rounds before, the message and the coin. -/
def Lucky (n : ℕ) (risk : ℚ≥0) (L : List (LeafV × CoinV) → LeafV → F → Prop) : Prop :=
  ∀ before h, before.length < n → Pr [1] (fun raw => ¬ L before h (coinOf prime (raw 0 0))) ≤ up risk
def _root_.Readable.Outcome.V.Had (out : Outcome.V) (L : List (LeafV × CoinV) → LeafV → F → Prop) : Prop :=
  ∀ a < out.point.length, L ((out.messages.zip out.point).take a) out.messages[a]! (pointOf out.point a)
def Alive (n : ℕ) (G : (ℕ → F) → F) (a : ℕ) (ρ : ℕ → F) := ∃ ρ', (∀ b < a, ρ' b = ρ b) ∧ (∀ b, n ≤ b → ρ' b = 0) ∧ G ρ' ≠ 0
/-- G can still be other than 0. -/
def Lives (n : ℕ) (G : (ℕ → F) → F) (l : List (LeafV × CoinV)) (_ : LeafV) (x : F) : Prop :=
  Alive n G l.length (pointOf (l.map (·.2))) → Alive n G (l.length + 1) (update (pointOf (l.map (·.2))) l.length x)
theorem luck_lives {n d G} (low : Low n d G) (l h) (lt : l.length < n) :
    Pr [1] (fun raw => ¬ Lives n G l h (coinOf prime (raw 0 0))) ≤ up (degreeRisk (d l.length)) := by
  by_cases h : Alive n G l.length (pointOf (l.map (·.2))); swap; · simp [Lives, h, Pr_false]
  obtain ⟨ρ, a, b, c⟩ := h
  refine (Pr_mono fun raw => mt fun u _ => ⟨update ρ l.length (coinOf prime (raw 0 0)), fun k m => ?_, fun k m => ?_, fun z => c ?_⟩).trans
    (luck_shallow (low _ lt ρ))
  · by_cases e : k = l.length <;> simp [e]; exact a k (by omega)
  · rw [update_of_ne (by omega), b k m]
  · simpa using u z (ρ l.length)
theorem Ended.lives {out G ρ₀} (ended : Ended g ss further out) (had : out.Had (Lives g.rounds G)) (zero : ∀ a, g.rounds ≤ a → ρ₀ a = 0)
    (ne : G ρ₀ ≠ 0) : G (pointOf out.point) ≠ 0 := by
  have all a (le : a ≤ g.rounds) : Alive g.rounds G a (pointOf out.point) := by
    induction a with
    | zero => exact ⟨ρ₀, nofun, zero, ne⟩
    | succ a ih =>
      obtain ⟨len, same, -⟩ := ended.take (a := a) (by omega)
      have := had a (ended.point.1 ▸ le); simp only [Lives, len] at this
      refine (this ((ih (by omega)).imp fun _ => .imp_left fun h b m => (h b m).trans (same b m).symm)).imp fun _ => .imp_left fun h b m => ?_
      rw [h b m]; by_cases e : b = a <;> simp [e]; simpa using same b (by omega)
  obtain ⟨ρ, a, b, c⟩ := all _ le_rfl
  rwa [← funext fun k => (lt_or_ge k g.rounds).elim (a k) fun m => (b k m).trans (ended.zero k m).symm]
/-- **What the claim gains**, from mu, eps, the masked values v and the outcome. Without masks mu is 0 and eps is 1. -/
def gained (g : Degrees) (ss : List Summand.V) (σ : ℕ → F) (mu eps : F) (v : ℕ → F) (out : Outcome.V) : F :=
  let ρ := pointOf out.point; let κ := (∏ a ∈ range g.rounds, ρ a)⁻¹
  0 - (eps⁻¹ * κ * claimed g ρ (mu - shareOf g σ 0 0 0) fun a i => out.messages[a]! [i] - shareOf g σ (a + 1) (exponent i) ρ) +
  ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), (let u := padsOf.V (ss.take n)
    κ * ss[n]!.product ρ g.rounds (fun i => v (u + i)) + ∑ i ∈ range ss[n]!.unknown.length,
      out.left[n]!.coefs[i]! * ((ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * σ (g.masks + (u + i)) - v (u + i)))
/-- One batching under n single coins. -/
theorem wp_etas {n Q} (A : F) (b : ℕ → F) (h : ∀ etas : List CoinV, (∀ k ∈ etas, k.val 0 ≠ 0) → (A + ∑ u ∈ range n, etas[u]!.val 0 * b u = 0 → A = 0 ∧ ∀ u < n, b u = 0) → Q etas s) :
    wp ((List.range n).mapM fun i => V.strings 1 (if i = 0 then degreeRisk 1 else 0)) s Q := by
  obtain _ | n := n
  · exact wp_pure (h _ nofun (by simp))
  have := wp_runs (s := s) (n := 1) (risk := degreeRisk 1) (runs := (List.range n).map fun _ => (1, 0)) (Q := Q)
    (fun x => A + ∑ u ∈ range (n + 1), coinOf prime (x u 0) * b u = 0 → A = 0 ∧ ∀ u < n + 1, b u = 0) (Pr_imp fun no => ?_) fun x e => h _ (fun k m => by
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; cases i <;> simpa using (coinOf_ne (p := prime) _).1) fun z => e ?_
  · rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map] ; rw [List.mapM_cons, List.mapM_map] at this
    simpa only [comp_def, if_true, Nat.succ_ne_zero, if_false] using this
  · by_cases all : ∀ u < n + 1, b u = 0
    · exact (Pr_mono fun _ z => no ⟨by simpa [sum_eq_zero fun u m => mul_eq_zero_of_right _ (all u (mem_range.1 m))] using z, all⟩).trans (Pr_false.trans_le zero_le)
    obtain ⟨u, lt, ne⟩ : ∃ u < n + 1, b u ≠ 0 := by simpa using all
    simp only [← sum_erase_add _ _ (mem_range.2 lt), ← add_assoc]
    refine law_apart u (fun x => A + ∑ k ∈ (range (n + 1)).erase u, coinOf prime (x k 0) * b k) (fun z c => c + coinOf prime (z 0) * b u = 0)
      (fun _ _ e => congrArg _ (sum_congr rfl fun k m => by rw [e k (ne_of_mem_erase m)])) fun c => ?_
    rw [Pr_label u fun z => c + coinOf prime (z 0) * b u = 0, show List.getD _ u 0 = 1 by cases u <;> simp at lt <;> simp [*]]
    have := luck_eta c (b u)
    simpa only [ne, and_false, imp_false, not_not] using this
  · rw [← z]; exact congrArg _ (sum_congr rfl fun u m => by rw [getElem!_pos _ u (by simpa using m), List.getElem_mapIdx]; rfl)
/-- The masked operands, numbered in one run. -/
theorem flattened (B : ℕ → ℕ → F) (ss : List Summand.V) : ∃ b : ℕ → F, (∀ c : ℕ → F, ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
      ∑ i ∈ range ss[n]!.unknown.length, c (padsOf.V (ss.take n) + i) * B n i = ∑ u ∈ range (padsOf.V ss), c u * b u) ∧
    ∀ n < ss.length, Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length,
      padsOf.V (ss.take n) + i < padsOf.V ss ∧ b (padsOf.V (ss.take n) + i) = B n i := by
  induction ss using List.reverseRecOn with
  | nil => exact ⟨0, fun _ => rfl, nofun⟩
  | append_singleton l x ih =>
    obtain ⟨b, total, each⟩ := ih
    have e : padsOf.V (l ++ [x]) = padsOf.V l + if Summand.masked.V x then x.unknown.length else 0 := by split <;> simp [padsOf.V, *]
    refine ⟨fun u => if u < padsOf.V l then b u else B l.length (u - padsOf.V l), fun c => ?_, fun n lt => ?_⟩
    · rw [sum_filter, List.length_append, List.length_singleton, sum_range_succ, snoc_new, List.take_left' rfl, e, sum_range_add]
      refine congrArg₂ _ (.trans ?_ ((total c).trans (sum_congr rfl fun u m => congrArg _ (if_pos (mem_range.1 m)).symm))) (by split <;> simp)
      rw [sum_filter]; exact sum_congr rfl fun n m => by rw [snoc_old (mem_range.1 m), List.take_append_of_le_length (mem_range.1 m).le]
    rcases (by simpa using lt : n ≤ l.length).lt_or_eq with h | rfl
    · rw [snoc_old h, List.take_append_of_le_length h.le]
      exact fun m i k => let ⟨a, d⟩ := each n h m i k; ⟨by omega, (if_pos a).trans d⟩
    · rw [snoc_new, List.take_left' rfl, e]; exact fun m i k => by simp [m, k]

variable (fine : s.Fine) (linear : ∀ m ∈ masks, IsLinearMap F m.entry) (within : ∀ x ∈ ss, x.Within g.rounds)
include fine linear within
omit linear within in
theorem wp_message {shape risk cover f} {f' : CoinV → _} {E : LeafV → F → Prop} (luck : ∀ h, Pr [1] (fun raw => ¬ E h (coinOf prime (raw 0 0))) ≤ up risk) :
    wp (do V.ghost f; let h ← V.send shape false cover; V.toss; let x ← V.strings 1 risk; V.ghost (f' x); pure (h, x)) s fun q s' =>
      Gains s s' 0 ∧ q.1.shape = shape ∧ (q.2.size = 1 ∧ q.2.Drawn) ∧ E q.1 (q.2.val 0) :=
  wp_bind <| wp_ghost <| wp_bind (wp_send fun h e _ => wp_bind (wp_toss (wp_bind (wp_strings (fun z => E h (coinOf prime (z 0))) (fun _ => luck h) fun z l =>
    wp_bind <| wp_ghost <| wp_pure ⟨gains_at (gains_at (gains_refl fine)), e, ⟨rfl, rfl⟩, l⟩))))
/-- The run, with any luck: E for eps, L for the rounds, and the batching of B n i into A. -/
theorem trace {E : F → F → Prop} (luckE : ∀ mu, Pr [1] (fun raw => ¬ E mu (coinOf prime (raw 0 0))) ≤ up (degreeRisk 1))
    (bare : masks = none → E 0 1) {L : F → F → List (LeafV × CoinV) → LeafV → F → Prop}
    (luckL : (∀ a < g.rounds, 0 < g.at' a) → ∀ mu eps before h, before.length < g.rounds →
      Pr [1] (fun raw => ¬ L mu eps before h (coinOf prime (raw 0 0))) ≤ up (degreeRisk (g.at' before.length) + risk))
    (A : F → F → List LeafV → List CoinV → (ℕ → F) → F) (B : List CoinV → (ℕ → F) → ℕ → ℕ → F) :
    wp (sumcheck.V g ss masks bits further risk) s fun out s' => Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧
      ∃ mu eps v, eps ≠ 0 ∧ E mu eps ∧ out.Had (L mu eps) ∧ Gains s s' (fun μ => gained g ss (maskAt masks μ) mu eps v out) ∧
        (A mu eps out.messages out.point v + ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
          ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * B out.point v n i = 0 → A mu eps out.messages out.point v = 0 ∧
          ∀ n < ss.length, Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length, B out.point v n i = 0) := by
  refine wp_bind (wp_require fun sized => ?_)
  obtain ⟨some', pos, -⟩ := of_decide_eq_true sized
  refine wp_bind (wp_mono (Q := fun start s₁ => Gains s s₁ 0 ∧ ∃ mu eps, eps ≠ 0 ∧ E mu eps ∧ productOf.V (start.map (·.2)) = eps ∧
    ∀ c, (start.map fun q => q.1 [0] * c).sum = mu * c) ?_ ?_)
  · cases masks with
    | none => exact wp_pure ⟨gains_refl fine, 0, 1, one_ne_zero, bare rfl, rfl, by simp⟩
    | some m =>
      rw [Option.toList_some, List.mapM_cons]
      exact wp_bind (wp_mono (wp_message fine (E := fun h => E (h [0])) fun _ => luckE _) fun q _ h =>
        wp_pure ⟨h.1, _, _, drawn_ne h.2.2.1.2, h.2.2.2, by simp [productOf.V], by simp⟩)
  rintro start s₁ ⟨g₁, mu, eps, ne, hE, he, hmu⟩
  refine wp_bind (wp_mono (wp_each (fun l s' => Gains s s' 0 ∧ ∀ a < l.length, l[a]!.1.shape = [g.at' a + further] ∧
    (l[a]!.2.size = 1 ∧ l[a]!.2.Drawn) ∧ L mu eps (l.take a) l[a]!.1 (l[a]!.2.val 0)) ⟨g₁, nofun⟩ ?_) ?_)
  · rintro l s₂ lt ⟨g₂, old⟩
    rw [List.length_range] at lt; rw [show (List.range g.rounds)[l.length]! = l.length by simp [lt]]
    refine wp_mono (wp_message g₂.fine (luckL pos mu eps l · lt)) fun q _ h => ⟨gains_trans g₂ h.1 (by simp), fun a m => ?_⟩
    rw [List.take_append_of_le_length (by simpa [Nat.lt_succ_iff] using m)]
    exact forall_snoc (p := fun a q => q.1.shape = _ ∧ (q.2.size = 1 ∧ q.2.Drawn) ∧ L mu eps (l.take a) q.1 (q.2.val 0)) old
      (by rw [List.take_length]; exact h.2) a m
  rintro l s₂ ⟨len, g₂, all⟩
  rw [List.length_range] at len; rw [len] at all
  have zip := List.zip_unzip l
  have fst (a : ℕ) : l.unzip.1[a]! = l[a]!.1 := by by_cases h : a < l.length <;> simp [h]; rfl
  have snd a (h : a < g.rounds) : pointOf l.unzip.2 a = l[a]!.2.val 0 := by simp [pointOf, len, h]
  have hr : l.unzip.2.length = g.rounds := by simpa using len
  have coins : ∀ k ∈ l.unzip.2, k.size = 1 ∧ k.Drawn := fun k m => by
    obtain ⟨a, h, rfl⟩ := List.getElem_of_mem m; simpa [show a < l.length by omega] using (all a (by omega)).2.1
  have shapes : l.unzip.1.map (·.shape) = (List.range g.rounds).map fun a => [g.at' a + further] :=
    List.ext_getElem (by simp [len]) fun a h _ => by simp at h; simpa [h] using (all a (by omega)).1
  rw [zip]; generalize l.unzip.1 = hs at *; generalize l.unzip.2 = r at *
  refine wp_gives (gives_number _) fun sent e => wp_bind (wp_pure ?_)
  have nz : ∏ a ∈ range g.rounds, pointOf r a ≠ 0 := prod_ne_zero_iff.2 fun a m => snd a (mem_range.1 m) ▸ drawn_ne (all a (mem_range.1 m)).2.1.2
  have inv : productOf.V (start.map (·.2) ++ r) ^ (prime - 2) = eps⁻¹ * (∏ a ∈ range g.rounds, pointOf r a)⁻¹ := by
    have := Big.low (p := prime)
    rw [productOf.V, List.map_append, List.prod_append, ← mul_inv, ← productOf.V, ← productOf.V, he, productOf_eq, hr]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show prime - 2 + 1 = prime - 1 by omega, ZMod.pow_card_sub_one_eq_one (mul_ne_zero ne nz)])
  replace e : sent [] = -claimed g (pointOf r) mu fun a i => hs[a]! [i] := by
    rw [e, hmu, productOf_eq, hr, claimed, neg_add, sub_eq_add_neg, sum_mapIdx, len]
    refine congrArg (_ + -·) (sum_congr rfl fun a m => ?_)
    have := pos a (mem_range.1 m)
    rw [sum_mapIdx, List.length_cons, List.length_range', Nat.sub_add_cancel this, productOf_drop, hr, fst, snd a (mem_range.1 m)]
    refine sum_congr rfl fun i m => ?_
    have := mem_range.1 m
    cases i <;> simp [sentAt, exponent]
    rename_i i; simp [show i < g.at' a - 1 by omega, add_comm 2, add_assoc]
  rw [inv, he, e, mul_right_comm eps⁻¹ _ eps, inv_mul_cancel₀ ne, one_mul]
  refine wp_bind (wp_mono (wp_addKnown g₂.fine) fun _ s₃ g₃ => wp_bind (wp_mono (Q := fun _ s₄ => (∀ m ∈ masks, s₄.Fixed m.key) ∧
    Gains s₃ s₄ fun μ => eps⁻¹ * (∏ a ∈ range g.rounds, pointOf r a)⁻¹ * claimed g (pointOf r) (shareOf g (maskAt masks μ) 0 0 0)
      fun a i => shareOf g (maskAt masks μ) (a + 1) (exponent i) (pointOf r)) ?_ ?_))
  · cases masks with
    | none => exact wp_pure ⟨nofun, gains_trans (gains_refl g₃.fine) (gains_refl g₃.fine) (by simp [maskAt, shareOf, claimed])⟩
    | some m =>
      have l := linear m rfl
      rw [Option.toList_some, List.forIn_cons]
      refine wp_bind (wp_gives (gives_weights g hr pos) fun W hW => wp_gives (gives_ranking g) fun R hR => wp_bind (wp_mono (wp_claim g₃.fine
        ⟨by simp [l.map_add, mul_add, sum_add_distrib], by simp [l.map_smul, mul_left_comm, mul_sum]⟩) fun _ _ h => wp_pure (wp_pure
        ⟨by simpa using h.2, gains_trans h.1 (gains_refl h.1.fine) fun μ => ?_⟩)))
      rw [sum_congr rfl fun j a => sum_congr rfl fun t b => by rw [hW j (mem_range.1 a), hR j (mem_range.1 a) t (mem_range.1 b)]]
      simp only [shareOf, claimed_sum, mul_sum, mul_assoc, claimed_mul, Pi.zero_apply, add_zero]; rfl
  rintro _ s₄ ⟨fixed, g₄⟩
  refine wp_bind (wp_ghost ?_)
  extract_lets jp
  suffices h : ∀ v s₅, Gains s₄ s₅ 0 → wp (jp v) s₅ _ by
    split
    · exact h _ _ (gains_refl g₄.fine)
    · exact wp_bind (wp_bind (wp_send fun v _ _ => wp_bind (wp_toss (wp_pure (h v _ (gains_at (gains_at (gains_refl g₄.fine))))))))
  intro v s₅ g₅
  let δ (μ n) (y : Reduced.V) := if Summand.masked.V ss[n]! then (∏ a ∈ range r.length, pointOf r a)⁻¹ * ss[n]!.product (pointOf r) r.length
    (fun i => v [padsOf.V (ss.take n) + i]) + ∑ i ∈ range ss[n]!.unknown.length, y.coefs[i]! * ((pointOf r (r.length - 1) ^ 2 - pointOf r (r.length - 1)) *
      maskAt masks μ (g.masks + (padsOf.V (ss.take n) + i)) - v [padsOf.V (ss.take n) + i]) else 0
  obtain ⟨b, flat, hb⟩ := flattened (B r (v [·])) ss
  refine wp_bind (wp_etas (A mu eps hs r (v [·])) b fun etas live batch => wp_bind (wp_mono (wp_each (fun ys s' => (∀ n < ys.length, IsReduced ss[n]! r ys[n]!) ∧
    Gains s₅ s' (fun μ => ∑ n ∈ range ys.length, δ μ n ys[n]!) ∧ ∀ n < ys.length, Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length,
      ys[n]!.coefs[i]! = etas[padsOf.V (ss.take n) + i]!.val 0) ⟨nofun, gains_refl g₅.fine, nofun⟩ ?_) ?_))
  · rintro ys s₆ lt ⟨left, g₆, old⟩
    rw [List.length_zipIdx] at lt; rw [show ss.zipIdx[ys.length]! = (ss[ys.length]!, ys.length) by simp [lt], ← hr]
    exact wp_mono (wp_reduce live g₆.fine linear (hr ▸ within _ (by simp [lt])) (by omega)) fun y _ h =>
      ⟨forall_snoc (p := fun n => IsReduced ss[n]! r) left h.1, gains_trans g₆ h.2.1 fun μ => sum_snoc .., forall_snoc (p := fun n (y : Reduced.V) =>
        Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length, y.coefs[i]! = etas[padsOf.V (ss.take n) + i]!.val 0) old h.2.2⟩
  rintro ys s₆ ⟨n, left, g₆, luck⟩
  rw [List.length_zipIdx] at n; rw [n] at left g₆ luck
  refine wp_pure (Q := fun (out : Outcome.V) s' => _) ⟨⟨⟨hr, coins⟩, shapes, List.forall₂_iff_get.2 ⟨n.symm, fun a h h' => by simpa [h, h'] using left a h⟩⟩,
    fun m a => g₆.keeps _ (g₅.keeps _ (fixed m a)), mu, eps, (v [·]), ne, hE, fun a m => ?_,
    gains_trans (gains_trans (gains_trans g₂ g₃ fun _ => rfl) (gains_trans g₄ g₅ fun _ => rfl) fun _ => rfl) g₆ fun μ => ?_, ?_⟩
  · dsimp only; rw [zip, fst, snd a (hr ▸ m)]; exact (all a (hr ▸ m)).2.2
  · simp only [gained, sum_filter, claimed_sub, δ, hr, Pi.zero_apply]; ring
  · refine fun z => (batch ?_).imp_right fun h n lt m i k => (hb n lt m i k).2 ▸ h _ (hb n lt m i k).1
    rw [← z, ← flat]
    exact congrArg _ (sum_congr rfl fun n m => sum_congr rfl fun i k => by rw [luck n (mem_range.1 (mem_filter.1 m).1) (mem_filter.1 m).2 i (mem_range.1 k)])
/-- **Any polynomial** G stands for the summands that aren't masked. -/
theorem wp_sumcheck (μ : Meanings) (rider : F) (G : (ℕ → F) → F) (X : ℕ → ℕ → (ℕ → F) → F)
    (low : Low g.rounds g.at' fun ρ => G ρ + paddedAt g ss (maskAt masks μ) X ρ) {L} (luck : Lucky g.rounds risk L) :
    wp (sumcheck.V g ss masks bits further risk) s fun out s' => Ended g ss further out ∧ out.Had L ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧
      (∃ mu eps v, Gains s s' fun μ => gained g ss (maskAt masks μ) mu eps v out) ∧
      (let ρ := pointOf out.point
       s'.worth μ + rider + (∏ a ∈ range g.rounds, ρ a)⁻¹ * G ρ + ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
          ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * X n i ρ = 0 →
        s.worth μ + rider + cubeOf g.rounds (fun ρ => G ρ + paddedAt g ss (maskAt masks μ) X ρ) = 0) := by
  set σ := maskAt masks μ; set c := s.worth μ + rider; set H := fun ρ => G ρ + paddedAt g ss σ X ρ
  let P (eps : F) (ρ : ℕ → F) := eps * (c * ∏ a ∈ range g.rounds, ρ a + H ρ)
  let h (l : List (LeafV × CoinV)) (m : LeafV) a i := m [i] - shareOf g σ (a + 1) (exponent i) (pointOf (l.map (·.2)))
  refine wp_mono (trace fine linear within (E := fun mu eps => shareOf g σ 0 0 0 - mu + eps * (c + cubeOf g.rounds H) = 0 → c + cubeOf g.rounds H = 0)
    (fun mu => (Pr_mono fun _ => mt fun a b => (a b).2).trans (luck_eta _ _)) (by rintro rfl; simp [σ, shareOf, maskAt])
    (L := fun mu eps l m x => Round g.rounds g.at' (P eps) l.length (pointOf (l.map (·.2)))
      (upTo g.at' (pointOf (l.map (·.2))) (mu - shareOf g σ 0 0 0) (fun a => h l l[a]!.1 a) l.length) (h l m l.length) x ∧ L l m x)
    (fun pos mu eps l m lt => Pr_and (luck_round (fun a m ρ => shallow_smul _ ((shallow_smul _ (low_all pos a m ρ)).add (low a m ρ)))
      lt (pos _ lt) _ _) (luck l m lt))
    (fun mu eps hs r v => let ρ := pointOf r; let κ := (∏ a ∈ range g.rounds, ρ a)⁻¹
      c - eps⁻¹ * κ * claimed g ρ (mu - shareOf g σ 0 0 0) (fun a i => hs[a]! [i] - shareOf g σ (a + 1) (exponent i) ρ) + κ * G ρ +
        κ * ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ss[n]!.product ρ g.rounds fun i => v (padsOf.V (ss.take n) + i))
    (fun r v n i => X n i (pointOf r) + (pointOf r (g.rounds - 1) ^ 2 - pointOf r (g.rounds - 1)) * σ (g.masks + (padsOf.V (ss.take n) + i)) -
      v (padsOf.V (ss.take n) + i))) ?_
  rintro out s' ⟨ended, fixed, mu, eps, v, ne, hE, had, gains, batch⟩
  refine ⟨ended, fun a m => (had a m).2, fixed, ⟨mu, eps, v, gains⟩, fun z => hE ?_⟩
  obtain ⟨a, b⟩ := batch (by
    rw [← z, gains.worth]; simp only [gained, c, σ, mul_sum, sum_add_distrib, add_sub_assoc, mul_add]; ring)
  have nz := ended.ne
  have : ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ss[n]!.product (pointOf out.point) g.rounds (fun i => v (padsOf.V (ss.take n) + i)) =
      paddedAt g ss σ X (pointOf out.point) := sum_congr rfl fun n m => congrArg (_ * ·) (prod_congr rfl fun i k =>
    congrArg (· ^ _) (sub_eq_zero.1 (b n (mem_range.1 (mem_filter.1 m).1) (mem_filter.1 m).2 i (mem_range.1 k))).symm)
  dsimp only at a; rw [this, claimed_eq] at a
  have := chain (G := P eps) (ρ := pointOf out.point) (first := mu - shareOf g σ 0 0 0)
    (h := fun a i => out.messages[a]! [i] - shareOf g σ (a + 1) (exponent i) (pointOf out.point)) (fun a lt => ?_) _ le_rfl (by
      rw [part_last ended.zero]; simp only [P, H]; field_simp at a; linear_combination -a)
  · simp only [P, cubeOf, ← mul_sum, sum_add_distrib] at this
    have one := cubeOf_all (n := g.rounds); rw [cubeOf] at one ⊢; linear_combination -this - eps * c * one
  obtain ⟨len, same, sent⟩ := ended.take lt.le
  have share b (le : b ≤ a) i : shareOf g σ (b + 1) i (pointOf (((out.messages.zip out.point).take a).map (·.2))) =
      shareOf g σ (b + 1) i (pointOf out.point) := by
    simp only [shareOf, shareF_congr g (b := b + 1) fun k m => same k (by omega)]
  have := (had a (ended.point.1 ▸ lt)).1
  simp only [Round, len, h, share a le_rfl] at this ⊢
  rwa [part_congr same, part_congr (ρ' := update (pointOf out.point) a (pointOf out.point a)) fun b m => ?_,
    upTo_congr fun b m => ⟨same b m, ?_⟩] at this
  · simp only [share b m.le, sent b m]
  · by_cases e : b = a <;> simp [e]; simpa using same b (by omega)
/-- Whatever the claim, a polynomial that isn't 0 doesn't vanish at the point. -/
theorem wp_sumcheck_nonzero (G : (ℕ → F) → F) (low : (∀ a < g.rounds, 0 < g.at' a) → Low g.rounds g.at' G) (ρ₀ : ℕ → F)
    (zero : ∀ a, g.rounds ≤ a → ρ₀ a = 0) (ne : G ρ₀ ≠ 0) :
    wp (sumcheck.V g ss masks bits further risk) s fun out s' => Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧
      (∃ δ, Gains s s' δ) ∧ G (pointOf out.point) ≠ 0 := by
  refine wp_mono (trace fine linear within (E := fun _ _ => True) (by simp [Pr_false]) (by simp) (L := fun _ _ => Lives g.rounds G)
    (fun pos _ _ l h lt => (luck_lives (low pos) l h lt).trans (up_mono le_self_add)) 0 0) ?_
  exact fun out s' ⟨ended, fixed, mu, eps, v, _, _, had, gains, _⟩ => ⟨ended, fixed, ⟨_, gains⟩, ended.lives had zero ne⟩
/-- Free luck in place of the claim's: each round keeps ok unless a polynomial vanishes. -/
theorem wp_sumcheck_free (ok : List F → Prop) (start : ok []) (step : (∀ a < g.rounds, 0 < g.at' a) → ∀ l, l.length < g.rounds → ok l →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ g.at' l.length ∧ ∀ x, p.eval x ≠ 0 → ok (l ++ [x])) :
    wp (sumcheck.V g ss masks bits further risk) s fun out s' => Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧
      (∃ δ, Gains s s' δ) ∧ ok (out.point.map (·.val 0)) := by
  refine wp_mono (trace fine linear within (E := fun _ _ => True) (by simp [Pr_false]) (by simp)
    (L := fun _ _ l _ x => ok (l.map (·.2.val 0)) → ok (l.map (·.2.val 0) ++ [x])) (fun pos _ _ l _ lt => ?_) 0 0) ?_
  · by_cases h : ok (l.map (·.2.val 0)); swap; · simp [h, Pr_false]
    obtain ⟨p, a, b, c⟩ := step pos _ (by simpa) h
    exact (Pr_mono fun raw => mt fun u _ => c _ (mt u a)).trans ((luck_degree p (by simpa using b)).trans (up_mono le_self_add))
  rintro out s' ⟨ended, fixed, mu, eps, v, -, -, had, gains, -⟩
  have h : out.messages.length = out.point.length := by simpa [ended.point.1] using congrArg List.length ended.messages
  have all a (le : a ≤ out.point.length) : ok ((out.point.map (·.val 0)).take a) := by
    induction a with
    | zero => exact start
    | succ a ih =>
      have := had a le; dsimp only at this
      rw [List.map_take, show (out.messages.zip out.point).map (·.2.val 0) = out.point.map (·.val 0) from
        (List.map_map (g := fun k : CoinV => k.val 0) (f := Prod.snd)).symm.trans (congrArg _ (List.map_snd_zip h.ge)), pointOf_at le] at this
      rw [List.take_succ_eq_append_getElem (by simpa), List.getElem_map]; exact this (ih (by omega))
  exact ⟨ended, fixed, ⟨_, gains⟩, by simpa only [← List.map_take, List.take_length] using all _ le_rfl⟩
/-- What the caller owes for a summand: coef i x operand i x the weights of its axes. -/
def _root_.Readable.Reduced.V.owed (x : Reduced.V) (s : Summand.V) (Y : ℕ → Values) : F :=
  ∑ i ∈ range s.unknown.length, Reduced.coef.V x i * s.under s.unknown[i]!.1 (Y i) (Reduced.eq.V x)
omit within in
/-- **Products of arrays.** Y n i are the values of unknown operand i of summand n. -/
theorem wp_sumcheck_dense (fits : ∀ x ∈ ss, Summand.fits.V x g masks.isSome) (μ : Meanings) (rider : F) (Y : ℕ → ℕ → Values)
    {L} (luck : Lucky g.rounds risk L) :
    wp (sumcheck.V g ss masks bits further risk) s fun out s' => Ended g ss further out ∧ out.Had L ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧ (∃ δ, Gains s s' δ) ∧
      (s'.worth μ + rider + ∑ n ∈ range ss.length, out.left[n]!.owed ss[n]! (Y n) = 0 →
        s.worth μ + rider + ∑ n ∈ range ss.length, ss[n]!.value (Y n) = 0) := by
  have fit n (h : n ∈ range ss.length) := fits ss[n]! (by simp [mem_range.1 h])
  let pad n i := if Summand.masked.V ss[n]! then maskAt masks μ (g.masks + (padsOf.V (ss.take n) + i)) else 0
  let G ρ := ∑ n ∈ range ss.length with ¬ Summand.masked.V (ss[n]!), ss[n]!.product ρ g.rounds (ss[n]!.operand ρ (Y n))
  have all : (fun ρ => G ρ + paddedAt g ss (maskAt masks μ) (fun n i ρ => ss[n]!.operand ρ (Y n) i) ρ) = fun ρ => ∑ n ∈ range ss.length,
      ss[n]!.product ρ g.rounds fun i => ss[n]!.operand ρ (Y n) i + (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * pad n i := funext fun ρ => by
    simp only [G, paddedAt, sum_filter, ← sum_add_distrib, pad]
    exact sum_congr rfl fun n _ => by by_cases h : Summand.masked.V ss[n]! <;> simp only [h] <;> simp
  refine wp_mono (wp_sumcheck fine linear (fun x m => fits_within (fits x m)) μ rider G (fun n i ρ => ss[n]!.operand ρ (Y n) i)
    ?_ luck) ?_
  · rw [all]; refine fun a m ρ => shallow_sum _ fun n k => low_product (fit n k) _ _ (fun h => funext fun i => ?_) a m ρ
    cases masks <;> simp_all [pad, maskAt]
  rintro out s' ⟨ended, had, fixed, ⟨_, _, _, gains⟩, sound⟩
  refine ⟨ended, had, fixed, ⟨_, gains⟩, fun z => ?_⟩
  rw [all, cubeOf, sum_comm] at sound
  rw [← sum_congr rfl fun n k => cube_product (fit n k) (Y n) (pad n) (g.rounds - 1)]
  refine sound ?_
  rw [← z, add_assoc, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun n k => ?_)
  have left := ended.at (mem_range.1 k)
  obtain ⟨kept, some, -, -, axes, -⟩ := of_decide_eq_true (fit n k)
  have mem i (h : i < ss[n]!.unknown.length) := axes ss[n]!.unknown[i]! (List.mem_append_right _ (by rw [getElem!_pos _ i h]; exact List.getElem_mem _))
  refine Eq.trans ?_ (sum_congr rfl (g := fun i => out.left[n]!.coefs[i]! * ss[n]!.operand (pointOf out.point) (Y n) i) fun i m =>
    congrArg _ (under_congr _ fun a h j lt => (left.weights a ((mem i (mem_range.1 m)).2.2 a h)).2 j lt)).symm
  by_cases h : Summand.masked.V ss[n]!
  · simp only [h]; simp
  have pos q (m : q ∈ ss[n]!.unknown) := (axes q (List.mem_append_right _ m)).1
  rw [if_pos h, if_neg h, left.plain h, ended.point.1, Summand.V.product]
  simp only [Summand.masked.V, kept, Bool.true_and, decide_eq_true_eq] at h
  generalize ss[n]!.unknown = u at *
  obtain _ | ⟨q, _ | ⟨q', u⟩⟩ := u
  · exact absurd rfl some
  · have := pos q (by simp); simp at h; simp [show q.2 = 1 by omega, mul_assoc]
  · have := pos q (by simp); have := pos q' (by simp); simp at h; omega
end Readable.Direct.Sumcheck
