-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundGame.lean: the game of a committer, a second party and an honest program, for any fair pair of weights on the moments of the log.
-/
import FaceProof.RoundLog

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

open MeasureTheory

theorem preimage_eq (h : Hash) (xs : Qs) : preimage (xs.map fun x => (x, h x)).reverse = preAt (logOf h xs) := preimage_logOf h xs

/-- The public random string under g. -/
def stringAt (g : _root_.HashCore.Game.Fn) (pieces : List Bytes) : List Bytes := pieces.map fun piece => (g (tagged 11 piece)).bytes

theorem lintegral_string {pieces : List Bytes} (few : ∀ piece ∈ pieces, piece.length ≤ 62) (event : List Bytes → Prop) :
    ∫⁻ h, (if event (stringAt (short (fn h)) pieces) then 1 else 0) ∂μ = chance pieces event := lintegral_pieces few event

theorem Fair.given {xs : Qs} {F G : _root_.HashCore.Game.Fn → ℝ≥0∞} (c : Fair {y | bitsOfBytes y ∉ xs} F G) (h₀ : Hash) :
    ∫⁻ h, F (short (fn (_root_.HashCore.Game.ov xs h₀ h))) ∂μ ≤ ∫⁻ h, G (short (fn (_root_.HashCore.Game.ov xs h₀ h))) ∂μ := by
  have e : ∀ h, short (fn (_root_.HashCore.Game.ov xs h₀ h)) = mix {y | bitsOfBytes y ∉ xs} (ext fun y => fn h y.1) (short (fn h₀)) := fun h => by
    funext y
    by_cases a : bitsOfBytes y ∈ xs <;> by_cases b : y.length ≤ 64 <;> simp [short, ext, mix, fn, _root_.HashCore.Game.ov, a, b]
  simp only [e]
  rw [lintegral_short fun a => F (mix _ (ext a) _), lintegral_short fun a => G (mix _ (ext a) _)]
  exact c _

theorem fair_prob_le {α : Type} {X : Bytes → List Dig} {k N : ℕ} (hX : ∀ x, (X x).length ≤ k) {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞}
    {B : ℝ≥0∞} (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) {a : Alg α} {E : Set α}
    (T : Set _root_.HashCore.Game.Fn) (len : ∀ h r ys, Reach h a [] r ys → ys.length ≤ N)
    (cover : ∀ h r ys, Reach h a [] r ys → r ∈ E → short (fn h) ∉ T → Good X (logOf h ys) →
      1 ≤ sumL (Φ (short (fn h))) (logOf h ys)) :
    Prob a E ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ +
      ((((k + 11) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 + B) := by
  refine Game.prob_le
    (Φ := wt fun g τ => (if Hit X τ then 1 else 0) + Φ g τ)
    (Ψ := wt fun g τ => (((k + 11) * τ.length : ℕ) : ℝ≥0∞) / 2 ^ 256 + Ψ g τ)
    (measurable_wt _) (measurable_wt _)
    (measurable_of_local (Set.finite_range fun y : Game.Sh => bitsOfBytes y.1) fun a b e => by
      beta_reduce; rw [short_congr fun y => e _ ⟨y, rfl⟩])
    (fun x xs h₀ => ?_) (fun h r ys q m => ?_) fun h r ys q => ?_
  · have lg : ∀ h, logOf (_root_.HashCore.Game.ov xs h₀ h) xs = logOf h₀ xs := fun h => logOf_congr fun y m => if_pos m
    by_cases n : New h₀ x xs
    swap
    · refine le_of_eq_of_le (b := 0) ?_ bot_le
      simp only [wt, New, lg]
      rw [New] at n
      simp [n]
    have nx : x ∉ xs := fun m => n.2 (asked_logOf.2 (n.1.symm ▸ m))
    rw [ov_fresh nx h₀ (measurable_wt _ x xs), ov_fresh nx h₀ (measurable_wt _ x xs)]
    have lg1 : ∀ d h, logOf (_root_.HashCore.Game.ov (x :: xs) (Function.update h₀ x d) h) xs = logOf h₀ xs := fun d h =>
      logOf_congr fun y m => by
        rw [_root_.HashCore.Game.ov, if_pos (List.mem_cons_of_mem _ m), Function.update_of_ne (by rintro rfl; exact nx m)]
    have nw : ∀ d h, New (_root_.HashCore.Game.ov (x :: xs) (Function.update h₀ x d) h) x xs := fun d h => by
      rwa [New, lg1]
    have lg2 : ∀ d h, logOf (_root_.HashCore.Game.ov (x :: xs) (Function.update h₀ x d) h) (x :: xs)
        = (bytesOfBits x, digOfDigest d) :: logOf h₀ xs := fun d h => by
      rw [logOf_cons, if_pos (nw d h), lg1]; simp [_root_.HashCore.Game.ov]
    simp only [wt, nw, if_true, lg2]
    simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rw [avg_add, avg_add]
    refine add_le_add ?_ ?_
    · simp only [List.length_cons, avg_const]
      rw [avg_mem ((places X (bytesOfBits x)).toFinset ∪ seen X (logOf h₀ xs))
        (q := fun d => Hit X ((bytesOfBits x, digOfDigest d) :: logOf h₀ xs)) fun _ => Iff.rfl]
      refine (ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _)
      have := card_seen hX (logOf h₀ xs)
      have := card_places hX (bytesOfBits x)
      refine (Finset.card_union_le _ _).trans ?_
      rw [mul_add]; omega
    · obtain ⟨R, r1, r2⟩ := fair (bytesOfBits x) (logOf h₀ xs)
      have ms : ∀ F : _root_.HashCore.Game.Fn → ℝ≥0∞, Measurable fun h => F (short (fn (_root_.HashCore.Game.ov xs h₀ h))) := fun F =>
        (measurable_of_local (Set.finite_range fun y : Game.Sh => bitsOfBytes y.1) (F := fun h => F (short (fn h))) fun a b e => by
          beta_reduce; rw [short_congr fun y => e _ ⟨y, rfl⟩]).comp (measurable_ov xs h₀)
      have pt : ∀ d h, short (fn (_root_.HashCore.Game.ov (x :: xs) (Function.update h₀ x d) h)) =
          putAt (short (fn (_root_.HashCore.Game.ov xs h₀ h))) (bytesOfBits x) (digOfDigest d) := fun d h => by
        funext y
        by_cases e : y = bytesOfBits x
        · subst e
          unfold putAt; split
          · next s => rw [Function.update_self, short_eq s, fn, n.1]; simp [_root_.HashCore.Game.ov]
          · next s => simp [short, ext, s]
        · have e' : bitsOfBytes y ≠ x := fun q => e (by rw [← q, bytesOfBits_bitsOfBytes])
          have : putAt (short (fn (_root_.HashCore.Game.ov xs h₀ h))) (bytesOfBits x) (digOfDigest d) y = short (fn (_root_.HashCore.Game.ov xs h₀ h)) y := by
            unfold putAt; split
            exacts [Function.update_of_ne e _ _, rfl]
          rw [this]
          simp [short, ext, fn, _root_.HashCore.Game.ov, e']
      refine (avg_mono (g := fun d => ∫⁻ h, R (digOfDigest d) (short (fn (_root_.HashCore.Game.ov (x :: xs) (Function.update h₀ x d) h))) ∂μ) fun d => ?_).trans ?_
      · have := r1 (digOfDigest d)
        rw [show {y | ¬ Asked ((bytesOfBits x, digOfDigest d) :: logOf h₀ xs) y} = {y | bitsOfBytes y ∉ x :: xs} from
          Set.ext fun y => by rw [Set.mem_setOf, Set.mem_setOf, ← lg2 d default, asked_logOf]] at this
        exact this.given _
      · simp only [pt]
        rw [← lintegral_avg fun d => ms fun g => R (digOfDigest d) (putAt g (bytesOfBits x) (digOfDigest d)),
          ← lintegral_avg fun d => ms fun g => Ψ (putAt g (bytesOfBits x) (digOfDigest d)) ((bytesOfBits x, digOfDigest d) :: logOf h₀ xs)]
        refine lintegral_mono fun h => ?_
        exact (avg_equiv digEquiv fun d => R d (putAt _ _ d)).le.trans ((r2 _).trans
          (avg_equiv digEquiv fun d => Ψ (putAt _ _ d) ((bytesOfBits x, d) :: logOf h₀ xs)).ge)
  · by_cases t : short (fn h) ∈ T
    · rw [if_pos t]; exact le_self_add
    rw [tot_wt]
    refine le_trans ?_ le_add_self
    rcases good_or_hit (X := X) (h := h) ys with c | ⟨e, τ, s, z⟩
    · rw [sumL_add]; exact (cover h r ys q m t c).trans le_add_self
    · exact le_trans (by rw [if_pos z]; exact le_self_add) (le_sumL s)
  · have l := (length_logOf (h := h) ys).trans (len h r ys q)
    rw [tot_wt, sumL_add, sumL_len]
    refine add_le_add (ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _) (bound _ _)
    gcongr

theorem sumL_logOf {h : Hash} {φ : Log → ℝ≥0∞} {top : ℝ≥0∞} (t : ∀ τ, φ τ ≤ top) (xs : Qs) : ∀ t' : Qs,
    sumL φ (logOf h (t' ++ xs)) ≤ sumL φ (logOf h xs) + t'.length * top
  | [] => by simp
  | x :: t' => by
    have := sumL_logOf (h := h) t xs t'
    rw [List.cons_append, logOf_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    split
    · rw [sumL, add_comm]; exact add_le_add this (t _)
    · exact this.trans le_self_add

theorem sumL_reach {α : Type} {h : Hash} {φ : Log → ℝ≥0∞} {top : ℝ≥0∞} (t : ∀ τ, φ τ ≤ top) {a : Alg α} {n xs r ys}
    (q : a.QueryBound n) (e : Reach h a xs r ys) : sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + n * top := by
  obtain ⟨⟨t', rfl⟩, l⟩ := e.bound q
  refine (sumL_logOf t xs t').trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _))
  rw [List.length_append] at l; omega

theorem reach_asks {α : Type} {h : Hash} {r : α} {ys : Qs} : ∀ (a : DeterministicOracleAlgorithm α) (xs : Qs),
    Reach h a.asExperimentStep xs r ys → r = a.evaluate h ∧ Logged h (logOf h ys) (asks h a) ∧
      ∀ (φ : Log → ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, τ <:+ logOf h ys → φ τ ≤ w (site τ)) →
        sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + ((asks h a).map w).sum
  | .done _, _, e => ⟨e.1, logged_nil, fun _ _ _ => by rw [e.2]; exact le_self_add⟩
  | .query x k, xs, e => by
    obtain ⟨a, b, c⟩ := reach_asks (k (h x)) (x :: xs) e
    have s := suffix_logOf (h := h) (reach_suffix (a := (k (h x)).asExperimentStep) e)
    refine ⟨a, ?_, fun φ w p => (c φ w p).trans ?_⟩
    · rw [asks, logged_append]
      refine ⟨?_, b⟩
      split
      · next z =>
        rw [← z, logOf_bytes] at s
        exact logged_cons.2 ⟨s.subset ((of_logOf xs).mem_push _), logged_nil⟩
      · exact logged_nil
    · rw [asks, List.map_append, List.sum_append, ← add_assoc]
      refine add_le_add ?_ le_rfl
      rw [logOf_cons] at s ⊢
      split
      · next n =>
        rw [if_pos n] at s
        rw [if_pos n.1, sumL, add_comm]
        exact add_le_add le_rfl ((p _ s).trans (by simp [site]))
      · exact le_self_add

/-- What is known at the end of a run with a good log H, after q queries of the adversary and the honest inputs qs. -/
structure Ended (X : Bytes → List Dig) (q : ℕ) (h : Hash) (c : Commitment) (log : QueryLog) (qs : List Bytes) (H : Log) : Prop where
  good : Good X H
  of : Of (fn h) H
  logged : Logged h H qs
  first : ∃ L, L <:+ H ∧ preimage log = preAt L ∧ ∀ y, (y, digOfDigest c) ∈ H → (y, digOfDigest c) ∈ L
  account : ∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) → (∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) →
    (∀ τ, τ <:+ H → φ τ ≤ w (site τ)) → sumL φ H ≤ q * top + (qs.map w).sum

theorem collision_eq (n : ℕ) : (((5 + 11) * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 = collisionError n := by
  have : (5 + 11) * ((n + 1) * (n + 1 + 1) / 2) = 8 * (n + 1) * (n + 2) := by
    have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (n + 1))
    rw [mul_assoc, show n + 2 = n + 1 + 1 from rfl]
    generalize (n + 1) * (n + 1 + 1) = m at this ⊢; omega
  rw [this, collisionError]; push_cast; rfl

theorem both_places {X : Bytes → List Dig} (a b : Dig) :
    a ∈ places X (a.bytes ++ b.bytes) ∧ b ∈ places X (a.bytes ++ b.bytes) ∧ use (a.bytes ++ b.bytes) ≠ 2 := by
  have first := digAt_mem (X := X) ([] ++ (a.bytes ++ b.bytes)) (i := 0) (by omega)
  have second := digAt_mem (X := X) (a.bytes ++ (b.bytes ++ [])) (i := 1) (by omega)
  rw [Game.digAt_eq [] _ a (n := 32 * 0) rfl, List.nil_append] at first
  rw [Game.digAt_eq _ [] b (n := 32 * 1) (Dig.length_bytes _), List.append_nil] at second
  refine ⟨first, second, ?_⟩
  rw [use, List.length_append, Dig.length_bytes, Dig.length_bytes, if_pos (by omega)]
  omega

theorem game₂ {C β γ State ρ : Type} (one two : C → Commitment) {X : Bytes → List Dig} (few : ∀ x, (X x).length ≤ 5) {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞} {B : ℝ≥0∞}
    (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set _root_.HashCore.Game.Fn) {cq pq V : ℕ}
    {committer : Alg (C × State)} {second : State → Alg γ} {third : C → γ → DeterministicOracleAlgorithm β}
    {res : C → QueryLog → γ → β → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq) (hv : ∀ c v, (third c v).asExperimentStep.QueryBound V)
    (cover : ∀ h c log v H, (∀ d ∈ [one c, two c], Ended X (cq + pq) h d log (asks h (third c v)) H) → short (fn h) ∉ T →
      res c log v ((third c v).evaluate h) ∈ E → 1 ≤ sumL (Φ (short (fn h))) H) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r =>
        .done (res a.1.1 a.2 v r)) E
      ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + (collisionError (cq + pq + V) + B) := by
  let a' : Alg ρ := committer.withQueryLog.bind fun a =>
    .query (bitsOfBytes ((digOfDigest (one a.1.1)).bytes ++ (digOfDigest (two a.1.1)).bytes)) fun _ =>
      (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r => .done (res a.1.1 a.2 v r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log v xs zs u,
      Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h (second st) (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs) v zs ∧
      Reach h (third c v).asExperimentStep zs u ys ∧
      r = res c log v u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨v, zs, e2, e⟩ := reach_bind (a := second st) e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, v, xs, zs, u, e1, by rw [← preimage_eq, e0]; simp, e2, e3, rfl⟩
  rw [← collision_eq]
  refine fair_prob_le few fair bound T (fun h r ys e => ?_) fun h r ys e m nt k => ?_
  · obtain ⟨c, st, log, v, xs, zs, u, e1, -, e2, e3, -⟩ := cut h r ys e
    have := (e1.bound hc).2; have := (e2.bound (hp _)).2; have := (e3.bound (hv _ _)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, v, xs, zs, u, e1, e0, e2, e3, rfl⟩ := cut h r ys e
    obtain ⟨rfl, lg, ac⟩ := reach_asks _ _ e3
    have s1 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s1
    have s2 := s1.trans (suffix_logOf (h := h) (reach_suffix e3))
    refine cover h c log v _ (fun d md => ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩,
      fun φ top w t z p => ?_⟩) nt m
    · have pl : digOfDigest d ∈ places X ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) := by
        rcases List.mem_pair.1 md with rfl | rfl
        exacts [(both_places _ _).1, (both_places _ _).2.1]
      have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
      have k' := k.mono s2
      unfold push at q' k'
      split at q'
      · exact q'
      · next n =>
        rw [if_neg n] at k'
        refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
        rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
    · rw [Nat.cast_add, add_mul]
      refine (ac φ w p).trans (add_le_add ((sumL_reach t (hp _) e2).trans (add_le_add ?_ le_rfl)) le_rfl)
      have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
      rw [logOf_bytes, push]
      split
      · exact first
      · rw [sumL, z _ (by
          simp only [site, List.headD_cons]
          rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first

theorem game {β γ State ρ : Type} {X : Bytes → List Dig} (few : ∀ x, (X x).length ≤ 5) {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞} {B : ℝ≥0∞}
    (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set _root_.HashCore.Game.Fn) {cq pq V : ℕ}
    {committer : Alg (Commitment × State)} {second : State → Alg γ} {third : Commitment → γ → DeterministicOracleAlgorithm β}
    {res : Commitment → QueryLog → γ → β → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq) (hv : ∀ c v, (third c v).asExperimentStep.QueryBound V)
    (cover : ∀ h c log v H, Ended X (cq + pq) h c log (asks h (third c v)) H → short (fn h) ∉ T →
      res c log v ((third c v).evaluate h) ∈ E → 1 ≤ sumL (Φ (short (fn h))) H) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r =>
        .done (res a.1.1 a.2 v r)) E
      ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + (collisionError (cq + pq + V) + B) :=
  game₂ id id few fair bound T hc hp hv fun h c log v H e => cover h c log v H (e _ List.mem_cons_self)

end FlashProve.Compiler
