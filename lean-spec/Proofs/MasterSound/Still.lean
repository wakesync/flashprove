-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BondKlv

/-! What is read under a commitment doesn't change with later queries, and a check ties it to what is read later under another. -/

noncomputable section
open scoped ENNReal
namespace Proofs.MasterSound
open KL.Bond FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit HashCore HashCore.Game
variable {α β N A W : Type} {a : KL.Bond.Alg α} {b : α → KL.Bond.Alg β} {m n : ℕ} (told : α → Commitment)

theorem rare_unless_good {ρ : Type} {g : KL.Bond.Alg ρ} {E q} (X : Compiler.Bytes → List Dig) (few : ∀ y, (X y).length ≤ 5)
    (short : g.QueryBound (q + 1)) (never : ∀ h r ys, Reach h g [] r ys → Good X (logOf h ys) → r ∉ E) : Prob g E ≤ Compiler.collisionError q :=
  (fair_prob_le (X := X) (k := 5) (N := q + 1) few (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (fun h r ys e => by simpa using (e.bound short).2)
    fun h r ys e bad _ good => (never h r ys e good bad).elim).trans (by rw [collision_eq]; simp)

theorem bound_log {a : KL.Bond.Alg α} {m} (ha : a.QueryBound m) : a.withQueryLog.QueryBound m := by
  induction a generalizing m with
  | done => trivial
  | query i k ih => cases m with
    | zero => exact ha.elim
    | succ m => exact fun x => qb_bind (n := 0) (ih x (ha x)) fun _ => trivial
  | sample c k ih => cases m <;> exact fun x => ih x (ha x)

variable (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n)
include ha hb

theorem found_stays (P : Committed N A) (x : Oracle → Option W) (ok : P.anchor.2.Regular) :
    Prob (stages a b) {z | preimage z.2.2.1 (Nat.ofBits (told z.1)) ≠ none ∧ P.extractor x (told z.1) z.2.2.1 ≠ P.extractor x (told z.1) z.2.2.2}
      ≤ Compiler.collisionError (m + n) := by
  refine rare_unless_good (fun y => [digAt y (P.frame.length + 32 * P.publicFiles.length)]) (fun _ => by simp)
    (qb_bind (n := n + 1) (bound_log ha) fun y => qb_bind (n := 1) (bound_log (hb _)) fun _ => trivial) fun h r ys e good ⟨found, bad⟩ => bad ?_
  obtain ⟨u, xs, e1, e⟩ := reach_bind e
  obtain ⟨v, zs, e2, rfl, rfl⟩ := reach_bind e
  obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
  have k1 : preimage u.2 = preAt (logOf h xs) := by rw [← preimage_eq, l1]; simp
  have k2 : preimage (u.2 ++ v.2) = preAt (logOf h ys) := by rw [← preimage_eq, l2, l1]; simp
  have s := suffix_logOf (h := h) (reach_suffix e2)
  dsimp only at found ⊢
  rw [k1, ofBits_digest, preAt_toNat] at found
  obtain ⟨y, found⟩ := Option.ne_none_iff_exists'.1 found
  rw [Committed.extractor, Committed.extractor, k1, k2, ofBits_digest, preAt_toNat, preAt_toNat, good.pre_stable s (seen_out (pre_some found))]
  refine Option.bind_congr fun y e => congrArg x ?_
  have := openAt_stable (part := P) good s (seen_place (pre_some e) (extra_mem List.mem_cons_self)) ok
  simp only [digestAt_eq, preAt_toNat]
  exact this.symm

theorem absent_stays :
    Prob (stages a b) {z | preimage z.2.2.1 (Nat.ofBits (told z.1)) = none ∧ preimage z.2.2.2 (Nat.ofBits (told z.1)) ≠ none}
      ≤ Compiler.collisionError (m + n) := by
  let g : KL.Bond.Alg (α × β × QueryLog × QueryLog) := a.withQueryLog.bind fun x =>
    (marked (told x.1, told x.1) (b x.1).withQueryLog).bind fun y => .done (x.1, y.1, x.2, x.2 ++ y.2)
  have same (E) : Prob (stages a b) E = Prob g E := by
    simp only [Prob, stages, g, ManyProofsKit.run_bind]; rfl
  rw [same]
  refine rare_unless_good (fun _ => []) (fun _ => by simp)
    (qb_bind (n := n + 1) (bound_log ha) fun y => qb_bind (m := n + 1) (n := 0) (fun _ => bound_log (hb _)) fun _ => trivial)
    fun h r ys e good ⟨absent, bad⟩ => bad ?_
  obtain ⟨u, xs, e1, e⟩ := reach_bind e
  obtain ⟨v, zs, e2, rfl, rfl⟩ := reach_bind e
  generalize mark : (digOfDigest (told u.1)).bytes ++ (digOfDigest (told u.1)).bytes = y
  replace e2 : Reach h (b u.1).withQueryLog (bitsOfBytes y :: xs) v ys := mark ▸ e2
  have pl : digOfDigest (told u.1) ∈ places (fun _ => []) y := mark ▸ (both_places _ _).1
  obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
  have s := suffix_logOf (h := h) (reach_suffix e2)
  obtain ⟨t, rfl⟩ := reach_suffix e2
  rw [List.map_append] at l2
  replace l2 := List.append_cancel_right l2
  have k1 : preimage u.2 = preAt (logOf h xs) := by rw [← preimage_eq, l1]; simp
  have k2 : preimage (u.2 ++ v.2) = preAt (logOf h (t ++ xs)) := by rw [← preimage_eq, List.map_append, l2, l1]; simp
  dsimp only at absent ⊢
  rw [k1, ofBits_digest, preAt_toNat] at absent
  rw [k2, ofBits_digest, preAt_toNat]
  rw [logOf_bytes] at s
  have later : pre (digOfDigest (told u.1)) (logOf h (t ++ bitsOfBytes y :: xs)) = none := by
    rw [good.pre_stable s (seen_place ((of_logOf xs).mem_push _) pl)]
    have k := good.mono s
    unfold push at k ⊢; split; exact absent
    rename_i n; rw [if_neg n] at k
    rw [pre, if_neg fun z : fn h _ = _ => k.2.1 (Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [← z] at pl; exact pl))), Option.or_none, absent]
  by_contra some
  obtain ⟨w, some⟩ := Option.ne_none_iff_exists'.1 some
  have mem := pre_some some
  obtain ⟨d, mem'⟩ := (asked_logOf (h := h) (xs := t ++ bitsOfBytes y :: xs)).2
    (((List.sublist_cons_self ..).append_left t).subset (asked_logOf.1 ⟨_, mem⟩))
  rw [of_logOf _ _ _ mem', ← of_logOf _ _ _ mem] at mem'
  exact pre_ne_none mem' later

/-- The rows are read when their commitment is told, and the secret when the check is run. -/
theorem holds_late {F ρ : Type} {hold : Commitment → Commitment → F → Test} {half} {e : Reader W} {Rel ε}
    (j : Holds hold (rowsOf half) e Rel ε) (own : β → Commitment × F) {g : KL.Bond.Alg ρ} {E} (k : Hash → α × β × QueryLog × QueryLog → ρ)
    (run : ∀ h, g.run h = ((stages a b).run h).bind fun z => PMF.pure (k h z))
    (bad : ∀ h z, k h z ∈ E → (hold (told z.1) (own z.2.1).1 (own z.2.1).2).evaluate h = true ∧
      ¬ ∀ w ∈ e (own z.2.1).1 z.2.2.2, ∃ x ∈ rowsOf half (told z.1) z.2.2.1, Rel x w) :
    Prob g E ≤ ε (m + n) + 2 * Compiler.collisionError (m + n) := by
  obtain ⟨x, reads⟩ : ∃ x, rowsOf half = (half.committed false).extractor x := ⟨_, rfl⟩
  rw [reads] at j bad
  refine (union (stages a b) _ (fun _ => PMF.pure)
    (fun h z => ((((told z.1, (own z.2.1).1), (own z.2.1).2), z.2.2.2), (hold (told z.1) (own z.2.1).1 (own z.2.1).2).evaluate h))
    run (fun h => (PMF.bind_pure _).symm) (fun h => ?_) fun h z p s => ?_).trans
    ((add_le_add (add_le_add (absent_stays told ha hb)
      (j _ (a.bind fun x => (b x).bind fun y => .done ((told x, (own y).1), (own y).2)) (qb_bind ha fun x => qb_bind (n := 0) (hb x) fun _ => trivial)))
      (found_stays told ha hb (half.committed false) x trivial)).trans_eq (by rw [two_mul, add_comm _ (ε _), add_assoc]; rfl))
  · simp only [ManyProofsKit.run_bind, run_joint, PMF.bind_map, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]; rfl
  · refine ep_pure_le fun lost => ?_
    obtain ⟨ok, no⟩ := bad h z lost
    have moved : (half.committed false).extractor x (told z.1) z.2.2.1 ≠ (half.committed false).extractor x (told z.1) z.2.2.2 :=
      fun same => p ⟨ok, same ▸ no⟩
    have absent := not_not.1 fun found => s ⟨found, moved⟩
    refine ⟨absent, fun absent' => moved ?_⟩
    simp only [Committed.extractor, absent, absent', Option.bind_none]

end Proofs.MasterSound
