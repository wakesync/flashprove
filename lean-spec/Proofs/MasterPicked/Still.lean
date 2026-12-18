-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalAnyRoots
import Proofs.MasterSound.Still

/-! The contents of two commitments don't change with later queries. -/

noncomputable section
open scoped ENNReal Classical
set_option maxRecDepth 20000
namespace Proofs.MasterPicked
open KL KL.Final KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit HashCore HashCore.Game
open Proofs.MasterSound (bound_log)

theorem seen_sublist {X} {L L' : Log} (s : L.Sublist L') : seen X L ⊆ seen X L' := by
  induction s with
  | slnil => exact subset_rfl
  | cons e _ ih => exact ih.trans (seen_mono (List.suffix_cons ..))
  | cons_cons e _ ih => exact Finset.insert_subset_insert _ (Finset.union_subset_union_right ih)

theorem good_sublist {X} {L L' : Log} (s : L.Sublist L') (c : Good X L') : Good X L := by
  induction s with
  | slnil => exact c
  | cons e _ ih => exact ih c.2.2
  | cons_cons e s ih => exact ⟨fun ⟨d, m⟩ => c.1 ⟨d, s.subset m⟩, fun m => c.2.1 (Finset.union_subset_union_right (seen_sublist s) m), ih c.2.2⟩

theorem pre_congr {X} {L L' : Log} (c : Good X L) {d} (a : ∀ x, (x, d) ∈ L' → (x, d) ∈ L) (b : pre d L' = none → pre d L = none) : pre d L = pre d L' := by
  cases e : pre d L' with
  | none => exact b e
  | some y => exact c.pre (a y (pre_some e))

theorem mem_logOf {h xs y d} : (y, d) ∈ logOf h xs ↔ bitsOfBytes y ∈ xs ∧ d = fn h y :=
  ⟨fun m => ⟨asked_logOf.1 ⟨_, m⟩, of_logOf _ _ _ m⟩, fun ⟨m, e⟩ => let ⟨_, k⟩ := asked_logOf.2 m; e ▸ of_logOf _ _ _ k ▸ k⟩

theorem rowsUnder_congr {c : Commitment} {Q Q' : QueryLog} {L L' : Log} (l1 : preimage Q = preAt L) (l2 : preimage Q' = preAt L')
    (good : Good (AnyFiles.places Tie.spelled) L') (s' : L <:+ L') (same : pre (digOfDigest c) L' = pre (digOfDigest c) L) : rowsUnder c Q = rowsUnder c Q' := by
  refine congrArg some (funext₃ fun P x t => ?_)
  have spelt {y u x} (e : pre (digOfDigest c) L = some y) (m : Tie.unhex u ∈ Tie.spelled y) : Tie.Spells Q u x ↔ Tie.Spells Q' u x := exists_congr fun d => and_congr_right fun q => by
    obtain ⟨d, rfl⟩ : ∃ u : Dig, u.bytes = d := ⟨_, bytes_ofBytes q.1⟩
    rw [q.2, show Tie.unhex (Bridge.hex d.bytes) = d from Tie.bytes_inj' (Tie.hex_inj (Classical.epsilon_spec (p := fun u : Dig => Bridge.hex u.bytes = _) ⟨d, rfl⟩))] at m
    rw [l1, l2, Tie.number_bytes, Tie.number_bytes, good.pre_stable s' (seen_place (pre_some e) (extra_mem (List.mem_append_right _ m)))]
  simp only [Tie.Beneath, l1, l2, ofBits_digest, preAt_toNat, same, and_assoc]
  refine if_ctx_congr (and_congr_right fun ⟨root, l, e⟩ => and_congr (spelt e (((Tie.marked (k := none) (a := [])).2.1 l).2 (.head _))) (forall₂_congr fun _ _ => spelt e (by simp [Tie.spelled, unH_tagged, l]))) (fun ⟨⟨root, l, e⟩, _⟩ => ?_) fun _ => rfl
  have any {F} (x : Oracle → Option F) : (P.committed false).extractor x c Q = (P.committed false).extractor x c Q' := ?_
  · exact any _
  rw [Committed.extractor, Committed.extractor, l1, l2, ofBits_digest, preAt_toNat, preAt_toNat, same, e]; refine congrArg x ?_
  have := openAt_stable (part := P.committed false) good s' (seen_place (pre_some e) (extra_mem (AnyFiles.last_mem (n := P.frame.length) (o := 32) (by decide) (by simp [unH_tagged, l])))) trivial
  simp only [digestAt_eq, preAt_toNat]
  exact this.symm

theorem rows_stay {α β : Type} (told : α → Ids) {a : KL.Bond.Alg α} {b : α → KL.Bond.Alg β} {m n} (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n) :
    Prob (stages a b) {z | ¬(rowsUnder (told z.1).1 z.2.2.1 = rowsUnder (told z.1).1 z.2.2.2 ∧ rowsUnder (told z.1).2 z.2.2.1 = rowsUnder (told z.1).2 z.2.2.2)}
      ≤ collisionErrorAt 52 (m + n) := by
  let g : KL.Bond.Alg (α × β × QueryLog × QueryLog) := a.withQueryLog.bind fun x =>
    (Bond.marked (told x.1) (b x.1).withQueryLog).bind fun y => .done (x.1, y.1, x.2, x.2 ++ y.2)
  have same (E) : Prob (stages a b) E = Prob g E := by
    simp only [Prob, stages, g, ManyProofsKit.run_bind]; rfl
  rw [same]
  have short : g.QueryBound (m + n + 1) :=
    qb_bind (n := n + 1) (bound_log ha) fun y => qb_bind (m := n + 1) (n := 0) (fun _ => bound_log (hb _)) fun _ => trivial
  let X := AnyFiles.places Tie.spelled
  refine (fair_prob_le (X := X) (k := max 5 52) (N := m + n + 1) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (Tie.spelled_few x))) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (fun h r ys e => by simpa using (e.bound short).2) fun h r ys e bad _ good => (bad ?_).elim).trans (by rw [collisionAt_eq]; simp)
  clear bad
  obtain ⟨u, xs, e1, e⟩ := reach_bind e
  obtain ⟨v, zs, e2, rfl, rfl⟩ := reach_bind e
  generalize mark : (digOfDigest (told u.1).1).bytes ++ (digOfDigest (told u.1).2).bytes = y
  replace e2 : Reach h (b u.1).withQueryLog (bitsOfBytes y :: xs) v ys := mark ▸ e2
  obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
  have s := suffix_logOf (h := h) (reach_suffix e2)
  obtain ⟨t, rfl⟩ := reach_suffix e2
  rw [List.map_append] at l2
  replace l2 := List.append_cancel_right l2
  have k1 : preimage u.2 = preAt (logOf h xs) := by rw [← preimage_eq, l1]; simp
  have k2 : preimage (u.2 ++ v.2) = preAt (logOf h (t ++ xs)) := by rw [← preimage_eq, List.map_append, l2, l1]; simp
  rw [logOf_bytes] at s
  let L := (logOf h (t ++ bitsOfBytes y :: xs)).filter fun e => bitsOfBytes e.1 ∈ t ++ xs
  have good' : Good X L := good_sublist List.filter_sublist good
  have mem {z d} : (z, d) ∈ L ↔ (z, d) ∈ logOf h (t ++ xs) := by
    rw [List.mem_filter, mem_logOf, mem_logOf, decide_eq_true_iff]
    exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨((List.sublist_cons_self ..).append_left t).subset k.1, k.2⟩, k.1⟩⟩
  have none {d} {A B : Log} (le : ∀ x, (x, d) ∈ A → (x, d) ∈ B) (e : pre d B = none) : pre d A = none :=
    by_contra fun no => let ⟨x, k⟩ := Option.ne_none_iff_exists'.1 no; pre_ne_none (le x (pre_some k)) e
  have k3 : preAt (logOf h (t ++ xs)) = preAt L := funext fun i => by
    unfold preAt; rw [pre_congr good' (fun _ => mem.2) (none fun _ => mem.1)]
  have s' : logOf h xs <:+ L := by
    have := ((suffix_push _ _ _).trans s).filter fun e => bitsOfBytes e.1 ∈ t ++ xs
    rwa [List.filter_eq_self.2 fun e m => decide_eq_true (List.mem_append_right _ (mem_logOf.1 m).1)] at this
  have one (c : Commitment) (pl : digOfDigest c ∈ Game.places X y) : rowsUnder c u.2 = rowsUnder c (u.2 ++ v.2) := by
    refine rowsUnder_congr k1 (k2.trans k3) good' s' (pre_congr good' (fun _ m => s'.subset m) fun absent => none (fun _ => List.mem_of_mem_filter) ?_)
    rw [good.pre_stable s (seen_place ((of_logOf xs).mem_push _) pl)]
    have k := good.mono s
    unfold push at k ⊢; split; exact absent
    rename_i n; rw [if_neg n] at k
    rw [pre, if_neg fun z : fn h _ = _ => k.2.1 (Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [← z] at pl; exact pl))), Option.or_none, absent]
  exact ⟨one _ (mark ▸ (both_places _ _).1), one _ (mark ▸ (both_places _ _).2.1)⟩

end Proofs.MasterPicked
