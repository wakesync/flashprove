-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PolicyGame.lean: one log for several families and any number of told commitments. -/
import KL.VisitWalk
noncomputable section
namespace KL.OneLog
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N ι : Type} [DecidableEq N] (Z : ι → Family N)
theorem good_less {X Y : Bytes → List Dig} (sub : ∀ x, X x ⊆ Y x) : ∀ {H}, Game.Good Y H → Game.Good X H := by
  have p x : (places X x).toFinset ⊆ (places Y x).toFinset := fun _ m => List.mem_toFinset.2 (List.mem_append.2 ((List.mem_append.1 (List.mem_toFinset.1 m)).imp_right (sub x ·)))
  have s L : seen X L ⊆ seen Y L := by induction L; exacts [subset_rfl, Finset.insert_subset_insert _ (Finset.union_subset_union (p _) ‹_›)]
  intro H; induction H; exacts [id, fun k => ⟨k.1, fun m => k.2.1 (Finset.union_subset_union (p _) (s _) m), by apply_assumption; exact k.2.2⟩]
theorem fair_all (B : ℝ≥0∞) (s : Finset ι) : ∃ Φ Ψ, FairMean Φ Ψ ∧ (∀ g L, sumL (Ψ g) L ≤ s.card * B) ∧
    ∀ i ∈ s, ∀ g L τ, sumL ((Z i).price g) L ≤ B → τ <:+ L → (Z i).Bad g τ → 1 ≤ sumL (Φ g) L := by
  induction s using Finset.induction with
  | empty => exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ => le_rfl, fun _ => le_rfl⟩, fun _ L => by induction L <;> simp_all [sumL], nofun⟩
  | insert i s new ih =>
    obtain ⟨Φ, Ψ, a, b, c⟩ := ih; obtain ⟨Φ', Ψ', a', b', c'⟩ := (Z i).fair B
    refine ⟨fun g τ => Φ' g τ + Φ g τ, fun g τ => Ψ' g τ + Ψ g τ, fun x L => ?_, fun g L => ?_, fun j m g L τ u v w => ?_⟩
    · obtain ⟨R, u, v⟩ := a x L; obtain ⟨R', u', v'⟩ := a' x L
      exact ⟨fun d g => R' d g + R d g, fun d g => by rw [Game.avg_add, Game.avg_add]; exact add_le_add (u' d g) (u d g), fun g => by rw [Game.avg_add, Game.avg_add]; exact add_le_add (v' g) (v g)⟩
    · rw [sumL_add, Finset.card_insert_of_notMem new, Nat.cast_succ, add_mul, one_mul, add_comm]; exact add_le_add (b ..) (b' ..)
    · rw [sumL_add]; obtain rfl | m := Finset.mem_insert.1 m; exacts [le_add_right (c' _ _ _ u v w), le_add_left (c j m _ _ _ u v w)]
def row (l : List Commitment) : Bytes := l.flatMap (digOfDigest · |>.bytes)
theorem row_length (l) : (row l).length = 32 * l.length := by induction l <;> simp_all [row, Dig.length_bytes]; omega
theorem row_places {X : Bytes → List Dig} {t l d} (short : l.length ≤ 8 + t) (m : d ∈ l) : digOfDigest d ∈ places (fun x => X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (row l) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  rw [← Game.digAt_eq (row a) (row b) (digOfDigest d) (row_length a), show row a ++ (_ ++ row b) = row (a ++ d :: b) by simp [row]]
  by_cases low : a.length < 8; · exact digAt_mem _ low
  exact extra_mem (List.mem_append_right _ (List.mem_map.2 ⟨a.length - 8, List.mem_range.2 (by simp at short; omega), by rw [Nat.add_sub_cancel' (by omega)]⟩))
/-- Each family pays the adversary's queries and all answers. -/
theorem games [Fintype ι] {X : Bytes → List Dig} {k t round} (same : ∀ i, (Z i).bound = round) (few : ∀ x, (X x).length ≤ k)
    {Fine : Game.Fn → Prop} {string price} (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {C State Sent Seen : Type} (one : C → Commitment) (told : C → List Commitment) (brief : ∀ c, (told c).length ≤ 7 + t) {cq pq V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty Sent Seen} {answer : C → Sent → DeterministicOracleAlgorithm Seen} {Lost : C → QueryLog → Sent → Seen → Prop}
    (hc : committer.QueryBound cq) (hp : ∀ c s, (party c s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log x qs H, (∀ d ∈ one c :: told c, Ended X (cq + pq) h d log qs H) → Fine (short (fn h)) → Logged h H (Compiler.asks h (answer c x)) → Lost c log x ((answer c x).evaluate h) → ∃ i, ¬ (Z i).Clean (short (fn h)) H)
    (costs : ∀ i h c x H, Game.Good X H → ¬ (Z i).Clean (short (fn h)) H → Logged h H (Compiler.asks h (answer c x)) → ((Compiler.asks h (answer c x)).map ((Z i).weight (short (fn h)) H)).sum ≤ price) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (∃ y ∈ r, Lost a.1.1 a.2 y.1 y.2)) {p | p}
      ≤ Fintype.card ι * ((cq + pq : ℕ) * round + n * price) + string + collisionErrorAt (k + t) (cq + pq + n * V) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := fair_all Z ((cq + pq : ℕ) * round + n * price) Finset.univ
  let a' : Alg Prop := committer.withQueryLog.bind fun a => .query (bitsOfBytes (row (one a.1.1 :: told a.1.1))) fun _ => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (∃ y ∈ r, Lost a.1.1 a.2 y.1 y.2)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' {p | p}) ?_
  · refine congrArg (eventProbability · _) (run_congr (fun _ => ?_) _)
    rfl
  have cut h r ys (e : Game.Reach h a' [] r ys) : ∃ c st log xs u, Game.Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Game.Reach h ((party c st).interact (answer c)) (bitsOfBytes (row (one c :: told c)) :: xs) u ys ∧ r = ∃ y ∈ u, Lost c log y.1 y.2 := by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (party c st).interact (answer c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, xs, u, e1, by rw [← preimage_eq, e0]; simp, e2, rfl⟩
  refine (fair_prob_le (X := fun x => X x ++ (List.range t).map fun i => digAt x (32 * (8 + i))) (k := max 5 (k + t)) (N := cq + pq + n * V + 1) (fun x => le_max_of_le_right (by simpa using few x)) fair bound {g | ¬ Fine g}
    (fun h r ys e => ?_) fun h r ys e won nt k => ?_).trans ?_
  · obtain ⟨c, st, log, xs, u, e1, -, e2, -⟩ := cut h r ys e
    obtain ⟨-, -, -, len, -⟩ := party_path (hv c) (hp c st) e2
    have := (e1.bound hc).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, xs, u, e1, e0, e2, rfl⟩ := cut h r ys e
    obtain ⟨sent, rfl, l, -, lg, ac⟩ := party_path (hv c) (hp c st) e2
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    have good : Game.Good X _ := good_less (fun _ => List.subset_append_left ..) k
    have all : ∀ d ∈ one c :: told c, Ended X (cq + pq) h d log (sent.flatMap fun x => Compiler.asks h (answer c x)) (logOf h ys) := fun d md => by
      refine ⟨good, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, fun φ top w t z p => ?_⟩
      · have pl := row_places (X := X) (t := t) (by have := brief c; simp; omega) md
        have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
        have k' := k.mono s2
        unfold Game.push at q' k'
        split at q'; · exact q'
        rw [if_neg ‹_›] at k'
        refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
        rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
      · rw [Nat.cast_add, add_mul]
        refine (ac φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
        have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
        rw [logOf_bytes, Game.push]
        split; · exact first
        rw [sumL, z _ (by simp only [site, List.headD_cons]; rw [use_even (by rw [row_length]; omega)]; omega), zero_add]; exact first
    have each x (mx : x ∈ sent) : Logged h (logOf h ys) (Compiler.asks h (answer c x)) := fun y hy => lg y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨_, my, lost⟩ := won; obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my
    obtain ⟨i, shown⟩ := cover h c log x _ _ all (not_not.1 nt) (each x mx) lost
    refine by_contra fun no => shown fun τ s b => no (bad i (Finset.mem_univ i) _ _ τ ?_ s b)
    refine ((all _ List.mem_cons_self).account _ _ _ (fun τ => ((Z i).price_le _ τ).trans_eq (same i)) (fun _ => (Z i).price_silent _) fun _ => (Z i).price_le_weight _).trans (add_le_add le_rfl ?_)
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    exact (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => costs i h c x _ good shown (each x mx))).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr)
  · rw [collisionAt_eq]
    exact (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans_eq (by rw [Finset.card_univ]; ring)
end KL.OneLog
