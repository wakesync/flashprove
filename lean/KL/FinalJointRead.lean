-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointRead.lean: different kits have secrets under common roots. The first proof is the end of KL.Bridge.pair_blank's. -/
import KL.FinalJointCheck
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
theorem zero_guards (T : Papers) (L : Setup) (c : pairBlank T L = []) : guards T L 0 := by
  have m : T.pair.modulus = HashCore.F128.p128 := by rfl
  simp only [pairBlank, m, List.flatten_eq_nil_iff, List.append_eq_nil_iff, need_nil] at c
  obtain ⟨s, -, c⟩ := c
  have fst : (plainest T L).map (·.1) = pair T L := by rw [plainest, List.map_append, List.map_map, List.map_map]; exact honesty_fst T L _
  have len : (pair T L).length = (plainest T L).length := by rw [← fst, List.length_map]
  have at' (d) (hd : d < (pair T L).length) : (pair T L)[d] = ((plainest T L)[d]'(len ▸ hd)).1 := by simp [← fst]
  have c (d) (hd : d < (pair T L).length) := List.append_eq_nil_iff.1 (c _ (List.mem_mapIdx.2 ⟨d, len ▸ hd, rfl⟩))
  have ends (d hd) := of_decide_eq_true (need_nil.1 (c d hd).2)
  replace c (d hd) := List.append_eq_nil_iff.1 (c d hd).1
  have : 0 < (pair T L).length := Lineup.length_members.1
  have zero (j) (hj : j < (pair T L).length) : tensors .guard (L.laid.getD j []) (0 : List ℕ → ZMod HashCore.F128.p128) = 0 := funext₃ fun i key l => by
    have := need_nil.1 (c j hj).2
    simp only [tensors, read]; cases k : List.find? _ (L.laid.getD j []) with
    | none => simp
    | some y =>
      have a := List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 this y (List.mem_of_find?_eq_some k)) (by have := List.find?_some k; rw [of_decide_eq_true this]))
      simp only [Option.elim]; split_ifs; swap; · simp
      rw [show sumT (fun _ => (0 : List ℕ → ZMod HashCore.F128.p128)) _ y.body 0 = 0 from List.sum_eq_zero (List.forall_mem_map.2 fun t m => ?_)]; · simp
      obtain ⟨f, b, d⟩ := List.any_eq_true.1 (a t m)
      rw [Term.val, show prodF (fun _ => (0 : List ℕ → ZMod HashCore.F128.p128)) 0 t.fs = fun _ => 0 from funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨f, b, by simp only [of_decide_eq_true d]; rfl⟩), sumOver_zero, mul_zero]
  have voc (j : ℕ) (S : Model) (m : S ∈ ((pairAt T L oneSlot).map (·.ends))[j]?) : j < (pair T L).length ∧ 0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20 := by
    have e : ((pair T L).map (·.ends.vocabulary))[j]? = some S.vocabulary := by
      rw [show (pair T L).map _ = (pairAt T L oneSlot).map (·.ends.vocabulary) from Lineup.same_words]; simpa using congrArg (Option.map (·.vocabulary)) (Option.mem_def.1 m)
    obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 e
    rw [List.length_map] at k; rw [List.getElem_map, at' j k] at e; exact ⟨k, e ▸ (ends j k).1⟩
  refine ⟨?_, fun j _ S m => ?_⟩
  · rw [zero 0 (by omega)]; have := voc 0; unfold guarding; generalize (pairAt T L oneSlot).map (·.ends) = l at this
    cases l; exacts [⟨0, ⟨by simp [Spec.prime], nofun⟩, rfl, fun _ _ => ⟨nofun, nofun, nofun⟩⟩, Model.raw_zero _ _ (this _ rfl).2]
  · rw [zero j (voc j S m).1]
    exact guard_blank S (W := 0) ⟨by simp [Spec.prime], by simp [Model.guardBlank]⟩ (voc j S m).2.1
end KL.Bridge
namespace KL.Final
open KL.Klv
/-- Without a further statement, zero rows are a safeguard. -/
theorem Site.zeroSafeguard (site : Site) (plain : site.rooms.further 0 = none) : ∃ safeguard : site.rooms.Safeguard, safeguard.1 = 0 := by
  obtain ⟨total, each⟩ := Rooms.Proof.sizes site.provider.accepted
  have k := (of_decide_eq_true (each 0).2).2
  simp only [plain, Option.map_none, Bool.eq_false_iff.2 total, Bool.false_eq_true, if_false, decide_eq_true_eq] at k
  refine ⟨⟨0, clip_zero _, ?_⟩, rfl⟩
  simp only [PublicFiles.meaning, Rooms.setup, plain]
  refine Bridge.zero_guards _ _ ?_
  split at k <;> exact (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2).2)).2
theorem Circle.commonRows (J : Circle) (own : ∀ i, (J.member i).Secrets) (twins : ∀ e, let e' := J.maker (J.rootOf e); J.guard e = false → (J.tie e).root.pairs = (J.tie e').root.pairs ∧ (own (J.memberOf e)).1.1 = (own (J.memberOf e')).1.1)
    (bonds : ∀ e, J.guard e → (own (J.memberOf e)).2.1 = 0) : ∃ x : J.Secrets, x.own = own := by
  refine ⟨⟨own, fun j => if J.guard (J.maker j) then 0 else (J.tie (J.maker j)).rows (own _), fun e => ?_⟩, rfl⟩
  have k := (J.tie (J.maker (J.rootOf e))).equal (own _); have h : (J.tie e).root.half _ = (J.tie _).root.half _ := congrArg (·.1) (J.same e).2
  unfold Joined.Matches; rw [h]
  by_cases g : J.guard e
  · rw [if_pos g, if_pos ((J.same e).1 ▸ g), bonds e g]; exact ⟨clip_zero _, fun _ _ _ _ => rfl⟩
  have g' := (J.same e).1 ▸ g; have t := twins e (Bool.eq_false_iff.2 g)
  rw [if_neg g'] at k; rw [if_neg g, if_neg g', t.1, t.2]; exact k
/-- **Different kits under common roots have secrets**, at any vector that all take as weights (carried): with safeguards' masters of their own, twins of one root on the same pairs, and bonds on kits without a further statement. -/
theorem Ring.secretsUnderRoots (J : Ring) (own : ∀ i, (J.owner (J.master i true)).1 = i) (twins : ∀ e, J.ties.guard e = false → (J.ties.tie e).root.pairs = (J.ties.tie (J.ties.maker (J.ties.rootOf e))).root.pairs)
    (bonds : ∀ e, J.ties.guard e → (J.site (J.ties.memberOf e)).rooms.further 0 = none) (weights : ∀ i, (J.site i).rooms.Weights) (one : ∀ i j, (weights i).1 = (weights j).1) :
    ∃ x : J.circle.Secrets, Tied x ∧ ∀ i, (x.own i).1 = weights i := by
  classical
  obtain ⟨x, e⟩ := J.circle.commonRows (fun i => (weights i, if p : (J.site i).rooms.further 0 = none then ((J.site i).zeroSafeguard p).choose else (J.site i).provider.tables.blank)) (fun e g => ⟨twins e g, one ..⟩)
    fun e g => by dsimp only; rw [dif_pos (bonds e g)]; exact (Site.zeroSafeguard _ (bonds e g)).choose_spec
  have k i : (x.own i).1 = weights i := by rw [e]
  exact ⟨x, fun i => ⟨by rw [k, k]; exact one .., fun s => congrArg (fun j => ((J.tables j).1.1.load s (x.own j)).2.1) (own i).symm⟩, k⟩
end KL.Final
