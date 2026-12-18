-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Game.lean: the game of a committer and a party that sees each answer, in which a query of the answers is priced once however often it is asked; and the count by kinds of file.
-/
import Face.ChargedOnce
import FaceProof.RoundMany

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference

/-- On some path the party sends this list, each item answered by f. -/
def AdaptiveParty.Sends {X R : Type} (f : X → R) : AdaptiveParty X R → List X → Prop
  | .stop, l => l = []
  | .query _ next, l => ∃ d, (next d).Sends f l
  | .sample _ next, l => ∃ d, (next d).Sends f l
  | .send x next, l => ∃ t, l = x :: t ∧ (next (f x)).Sends f t

/-- The unlike keys in a list. -/
def keysIn {X File : Type} (key : X → Option File) (sent : List X) : Finset File := (sent.filterMap key).toFinset

theorem mem_keysIn {X File : Type} {key : X → Option File} {sent : List X} {f : File} : f ∈ keysIn key sent ↔ ∃ x ∈ sent, key x = some f := by
  simp [keysIn]

theorem keysIn_cons {X File : Type} (key : X → Option File) (x : X) (t : List X) : keysIn key (x :: t) = (key x).toFinset ∪ keysIn key t := by
  ext f; simp [mem_keysIn]

theorem AdaptiveProverEach.HandsAtMost.sends' {P File : Type} {file : List Token → P → Option File} {most : ℕ} {f} :
    ∀ {a : AdaptiveProverEach P} {handed : Finset File} {sent}, a.HandsAtMost file most handed → handed.card ≤ most → a.toParty.Sends f sent →
      (handed ∪ keysIn (fun x => file x.1 x.2.2) sent).card ≤ most
  | .stop, _, _, _, l, s => by cases (show _ = [] from s); simpa [keysIn] using l
  | .query _ _, _, _, b, l, ⟨d, s⟩ => HandsAtMost.sends' (b d) l s
  | .sample _ _, _, _, b, l, ⟨d, s⟩ => HandsAtMost.sends' (b d) l s
  | .send _ _ _ _, _, _, b, _, ⟨t, e, s⟩ => by
    rw [e, keysIn_cons, ← Finset.union_assoc]
    exact HandsAtMost.sends' (b.2 _) b.1 s

/-- What a prover sends holds at most as many unlike files as it hands. -/
theorem AdaptiveProverEach.HandsAtMost.sends {P File : Type} {file : List Token → P → Option File} {most : ℕ} {f} {a : AdaptiveProverEach P} {sent}
    (b : a.HandsAtMost file most ∅) (s : a.toParty.Sends f sent) : (keysIn (fun x => file x.1 x.2.2) sent).card ≤ most := by
  simpa using b.sends' (by simp) s

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory

theorem sum_toFinset_le (W : Bytes → ℝ≥0∞) : ∀ l : List Bytes, ∑ y ∈ l.toFinset, W y ≤ (l.map W).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases m : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem m]; exact (sum_toFinset_le W l).trans le_add_self
    · rw [Finset.sum_insert m]; exact add_le_add le_rfl (sum_toFinset_le W l)

theorem sum_cover {ι : Type} (W : Bytes → ℝ≥0∞) (piece : ι → List Bytes) (price : ι → ℝ≥0∞) (I : Finset ι) (s : Finset Bytes)
    (paid : ∀ y ∈ s, W y = 0 ∨ ∃ i ∈ I, y ∈ piece i ∧ ((piece i).map W).sum ≤ price i) : ∑ y ∈ s, W y ≤ ∑ i ∈ I, price i := by
  have one : ∀ y ∈ s, W y ≤ ∑ i ∈ I, if y ∈ piece i ∧ ((piece i).map W).sum ≤ price i then W y else 0 := fun y m => by
    rcases paid y m with z | ⟨i, mi, q⟩
    · simp [z]
    · exact le_trans (le_of_eq (if_pos q).symm) (Finset.single_le_sum (f := fun i => if y ∈ piece i ∧ ((piece i).map W).sum ≤ price i then W y else 0) (fun _ _ => bot_le) mi)
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases c : ((piece i).map W).sum ≤ price i
  · simp only [c, and_true]
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset fun y m => List.mem_toFinset.2 (Finset.mem_filter.1 m).2).trans ((sum_toFinset_le W _).trans c)
  · simp [c]

/-- A priced query lies in the base, or in the part of some kind that has a key; base and part stay within their charges. -/
def PaidBy {Kind File : Type} (W : Bytes → ℝ≥0∞) (base : List Bytes) (B : ℝ≥0∞) (charge : Kind → ℝ≥0∞) (key : Kind → Option File) (part : Kind → List Bytes) (qs : List Bytes) : Prop :=
  ∀ y ∈ qs, W y = 0 ∨ (y ∈ base ∧ (base.map W).sum ≤ B) ∨ ∃ kind, (key kind).isSome ∧ y ∈ part kind ∧ ((part kind).map W).sum ≤ charge kind

/-- **The count**: where equal keys have equal parts, the queries of all items cost the base and each unlike key once. -/
theorem paid_once {X Kind File : Type} [Fintype Kind] {W : Bytes → ℝ≥0∞} {base : List Bytes} {B : ℝ≥0∞} {charge : Kind → ℝ≥0∞} {key : X → Kind → Option File}
    {part : X → Kind → List Bytes} {asked : X → List Bytes} {sent : List X} {most : Kind → ℕ}
    (same : ∀ kind, ∀ x ∈ sent, ∀ x' ∈ sent, (key x kind).isSome → key x kind = key x' kind → part x kind = part x' kind)
    (few : ∀ kind, (keysIn (key · kind) sent).card ≤ most kind) (paid : ∀ x ∈ sent, PaidBy W base B charge (key x) (part x) (asked x)) :
    ∑ y ∈ (sent.flatMap asked).toFinset, W y ≤ B + ∑ kind, most kind * charge kind := by
  let piece : Option (Σ _ : Kind, File) → List Bytes := fun i => i.elim base fun i => if e : ∃ x ∈ sent, key x i.1 = some i.2 then part e.choose i.1 else []
  refine (sum_cover W piece (fun i => i.elim B fun i => charge i.1) (Finset.univ.sigma fun kind => keysIn (key · kind) sent).insertNone _ fun y m => ?_).trans ?_
  · obtain ⟨x, mx, my⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 m)
    rcases paid x mx y my with z | b | ⟨kind, k, q⟩
    · exact .inl z
    · exact .inr ⟨none, by simp, b⟩
    · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 k
      have e : ∃ x ∈ sent, key x kind = some f := ⟨x, mx, ef⟩
      refine .inr ⟨some ⟨kind, f⟩, by simpa [mem_keysIn] using e, ?_⟩
      have : piece (some ⟨kind, f⟩) = part x kind := (dif_pos e).trans (same kind x mx _ e.choose_spec.1 k (ef.trans e.choose_spec.2.symm)).symm
      rw [this]; exact q
  · rw [Finset.sum_insertNone, Finset.sum_sigma]
    refine add_le_add le_rfl (Finset.sum_le_sum fun kind _ => ?_)
    simp only [Option.elim_some, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact few kind

theorem sumL_sites {X : Bytes → List Dig} {φ : Log → ℝ≥0∞} {w : Bytes → ℝ≥0∞} : ∀ {H : Log} (s : Finset Bytes), Good X H → (∀ τ, τ <:+ H → φ τ ≤ w (site τ)) →
    sumL (fun τ => if site τ ∈ s then φ τ else 0) H ≤ ∑ y ∈ s.filter (Asked H), w y
  | [], _, _, _ => bot_le
  | e :: L, s, g, p => by
    have ih := sumL_sites s g.2.2 fun τ q => p τ (q.trans (List.suffix_cons _ _))
    have sub : ∀ y, Asked L y → Asked (e :: L) y := fun y ⟨d, a⟩ => ⟨d, List.mem_cons_of_mem _ a⟩
    rw [sumL]
    split
    · next m =>
      have n : e.1 ∉ s.filter (Asked L) := fun q => g.1 (Finset.mem_filter.1 q).2
      refine (add_le_add (p _ List.suffix_rfl) ih).trans ((Finset.sum_insert n).ge.trans (Finset.sum_le_sum_of_subset fun y q => ?_))
      rcases Finset.mem_insert.1 q with rfl | q
      · exact Finset.mem_filter.2 ⟨m, e.2, List.mem_cons_self⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 q).1, sub _ (Finset.mem_filter.1 q).2⟩
    · rw [zero_add]
      exact ih.trans (Finset.sum_le_sum_of_subset fun y q => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 q).1, sub _ (Finset.mem_filter.1 q).2⟩)

/-- **The account with each honest input once.** -/
theorem Ended.once {X q h c log qs H} (e : Ended X q h c log qs H) (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞) (t : ∀ τ, φ τ ≤ top)
    (z : ∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) (p : ∀ τ, τ <:+ H → φ τ ≤ w (site τ)) : sumL φ H ≤ q * top + ∑ y ∈ qs.toFinset, w y := by
  have cut : φ = fun τ => (if site τ ∈ qs.toFinset then 0 else φ τ) + if site τ ∈ qs.toFinset then φ τ else 0 := by
    funext τ; split <;> simp
  rw [cut, sumL_add]
  refine add_le_add ?_ ((sumL_sites _ e.good p).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
  refine (e.account _ top (fun y => if y ∈ qs.toFinset then 0 else ⊤) (fun τ => ?_) (fun τ u => by simp [z τ u]) fun τ _ => ?_).trans (le_of_eq ?_)
  · split; exacts [bot_le, t τ]
  · split; exacts [le_rfl, le_top]
  · rw [List.sum_eq_zero, add_zero]
    intro x m
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact if_pos (List.mem_toFinset.2 m')

theorem party_sends {X R : Type} {h : Hash} {answer : X → DeterministicOracleAlgorithm R} : ∀ {a : AdaptiveParty X R} {xs : Qs} {r : List (X × R)} {ys : Qs},
    Reach h (a.interact answer) xs r ys → a.Sends (fun x => (answer x).evaluate h) (r.map (·.1))
  | .stop, _, _, _, e => by rw [e.1]; rfl
  | .query x next, _, _, _, e => ⟨h x, party_sends (a := next (h x)) e⟩
  | .sample _ next, _, _, _, ⟨i, e⟩ => ⟨i, party_sends (a := next i) e⟩
  | .send x next, xs, r, ys, e => by
    obtain ⟨d, zs, e1, e⟩ := reach_bind (a := (answer x).asExperimentStep) e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (next d).interact answer) e
    obtain ⟨rfl, -⟩ := reach_asks _ _ e1
    exact ⟨_, rfl, party_sends e2⟩

theorem collisionAt_eq (k n : ℕ) : (((max 5 k + 11) * ((n + 1) * (n + 1 + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256 = collisionErrorAt k n := by
  obtain ⟨m, e⟩ := Nat.even_mul_succ_self (n + 1)
  rw [collisionErrorAt, show (n + 1) * (n + 2) = m * 2 by rw [show n + 2 = n + 1 + 1 from rfl, e]; omega, show m * 2 / 2 = m by omega,
    show (2 : ℝ≥0∞) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]

/-- **The game at a family**: the event needs a bad moment, and then the answers' queries, each once, cost at most B. -/
theorem Family.gameOnce {Name : Type} [DecidableEq Name] (Z : Family Name) {k : ℕ} (few : ∀ x, (Z.X x).length ≤ max 5 k) {pieces : List Bytes} (brief : ∀ piece ∈ pieces, piece.length ≤ 62)
    {Fine : List Bytes → Prop} {string B : ℝ≥0∞} (rare : chance pieces (¬ Fine ·) ≤ string) {C X R State ρ : Type} (one two : C → Commitment) {cq pq V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ c s, (party c s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c s log (sent : List X) H, (party c s).Sends (fun x => (answer c x).evaluate h) sent →
      (∀ d ∈ [one c, two c], Ended Z.X (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) H) → Fine (stringAt (short (fn h)) pieces) →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E →
      ¬ Z.Clean (short (fn h)) H ∧ ∑ y ∈ (sent.flatMap fun x => asks h (answer c x)).toFinset, Z.weight (short (fn h)) H y ≤ B) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ ((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B + string + collisionErrorAt k (cq + pq + n * V) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := Z.fair (((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B)
  let a' : Alg ρ := committer.withQueryLog.bind fun a =>
    .query (bitsOfBytes ((digOfDigest (one a.1.1)).bytes ++ (digOfDigest (two a.1.1)).bytes)) fun _ =>
      ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log xs u,
      Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h ((party c st).interact (answer c)) (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs) u ys ∧
      r = res c log u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (party c st).interact (answer c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, xs, u, e1, by rw [← preimage_eq, e0]; simp, e2, rfl⟩
  refine (fair_prob_le (N := cq + pq + n * V + 1) few fair bound {g | ¬ Fine (stringAt g pieces)} (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨c, st, log, xs, u, e1, -, e2, -⟩ := cut h r ys e
    obtain ⟨-, -, -, len, -⟩ := party_path (hv c) (hp c st) e2
    have := (e1.bound hc).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, xs, u, e1, e0, e2, rfl⟩ := cut h r ys e
    obtain ⟨sent, rfl, l, -, lg, ac⟩ := party_path (hv c) (hp c st) e2
    have sends := party_sends e2
    rw [List.map_map, show ((fun x : X × R => x.1) ∘ fun x => (x, (answer c x).evaluate h)) = id from rfl, List.map_id] at sends
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    have both : ∀ d ∈ [one c, two c], Ended Z.X (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) (logOf h ys) := fun d md => by
      refine ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, fun φ top w t z p => ?_⟩
      · have pl : digOfDigest d ∈ places Z.X ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) := by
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
        refine (ac φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
        have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
        rw [logOf_bytes, push]
        split
        · exact first
        · rw [sumL, z _ (by
            simp only [site, List.headD_cons]
            rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first
    obtain ⟨shown, cost⟩ := cover h c st log sent _ sends both (not_not.1 nt) m
    have spent := ((both _ List.mem_cons_self).once _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl cost)
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · have s := (lintegral_string brief fun s => ¬ Fine s).le.trans rare
    rw [collisionAt_eq]
    refine (add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl).trans (le_of_eq ?_)
    ring

end FlashProve.Compiler
