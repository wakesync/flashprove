-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsMember.lean: systems that are fixed ahead, under any tags and seals, are members of one family, whose checks are those under a key. -/
import KL.PathsRoster
import KL.PathsHonest
import KL.AnyAt
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
namespace Paths.Key
variable {W G V : Type} {P : Protocol W G V} {h : Hash} {name shape root} {r r' : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds P.Name P.Outcome} {cs files kept}
theorem batch_congr (e : r ((drawString P.randomString).evaluate h) = r' ((drawString P.randomString).evaluate h)) :
    Check.at h (batch ⟨name, shape, root, r⟩ cs files kept) = Check.at h (batch ⟨name, shape, root, r'⟩ cs files kept) := by
  rw [batch, batch, at_map, at_map, batchBy, batchBy, Check.at_bind, Check.at_bind]
  refine congrArg _ (Option.bind_congr fun q a => ?_)
  rw [← (front_at a).1] at e; simp only [e]
theorem batch_reject (e : ∀ o d d', r ((drawString P.randomString).evaluate h) o d d' = .reject) : Check.at h (batch ⟨name, shape, root, r⟩ cs files kept) = none := by
  rw [batch, at_map, Option.map_eq_none_iff]
  refine Option.eq_none_iff_forall_ne_some.2 fun x a => ?_
  obtain ⟨q, o, _, _, _, _, a, -, -, -, ⟨d, -⟩, -⟩ := by_does ⟨a, rfl⟩
  simp only [(front_at a).1, e] at d; cases d
end Paths.Key
namespace Guarded
theorem told_moved {S : Guarded p} (yes : S.passes) (free : S.toPair.unkeyed) {G : Ground p} {D D' : Leaves (ZMod p)} (same : ∀ i ∉ keyLeaves, D' i = D i) (zero : D' indexNought = 0 ∧ D' indexErrors = 0)
    (told : ∀ f ∈ S.index.sure ++ S.index.far, f.Says G D 0) : ∀ f ∈ S.index.sure ++ S.index.far, f.Says G D' 0 := fun f a => by
  obtain ⟨made, -, -, -, facts⟩ := of_decide_eq_true free
  have off (b : ∀ j ∈ f.ids, j ∉ keyLeaves) : f.Says G D' 0 := (f.congr (fun j n => same j (b j n)) fun _ _ => rfl).2 (told f a)
  have new {j} (a : j ∈ S.index.made.map (·.1)) : j ∉ keyLeaves := fun n => made j (List.mem_append_left _ (List.mem_append_left _ a)) (.tail _ n)
  rcases List.mem_append.1 a with a | a
  · rcases List.mem_append.1 a with a | a
    · obtain ⟨q, b, e⟩ := List.mem_filterMap.1 a
      split at e <;> cases e
      exact off (List.forall_mem_singleton.2 (new (List.mem_map_of_mem b)))
    exact (facts f a).elim (Public.holds_plain · zero.1 zero.2) off
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.1 f a)
    exact off fun j n => new (((watch_ids (Option.ite_none_right_eq_some.1 h).2).1 j n).resolve_right fun a => nomatch a.1)
section
variable {S : Guarded p} (F : S.Formed) {K : Type} {describe : S.Mode × K → Bytes} {points : K → List ℕ → ZMod p}
theorem Unfilled.pointed (none : S.Unfilled) : Guarded.Unfilled (S.pointed K describe points) := fun m =>
  ⟨(update_of_ne (show indexErrors ≠ indexZ by decide) (points m.2) (S.batchData m.1)).trans (none m.1).1, (update_of_ne (show indexNought ≠ indexZ by decide) (points m.2) (S.batchData m.1)).trans (none m.1).2⟩
include F
theorem Formed.pointed : (S.pointed K describe points).Formed :=
  ⟨F.sized, F.front, fun i a => ⟨(F.reads i a).1, fun m m' => have n : i ≠ indexZ := fun e => (F.reads i a).1 (by simp [e]); (update_of_ne n ..).trans (((F.reads i a).2 ..).trans (update_of_ne n ..).symm)⟩,
    F.based, F.free, F.none.pointed, F.words, F.deaf⟩
theorem Formed.rows_pointed (s m) : ((S.pointed K describe points).at s).trueRows m = (S.at s).trueRows m.1 :=
  Public.rows_congr (Public.sizes_rows F.sizes).1 (Public.sizes_rows F.sizes).2 fun i a => by
    show S.seen true (S.feed s (update _ _ _)) 0 0 i = S.seen true (S.feed s _) 0 0 i
    rw [F.feed_update s (.head _)]; unfold System.seen; rw [update_of_ne fun e => (F.reads i a).1 (by simp [e])]
end
variable {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (front : ℕ) (frame : I → Bytes)
/-- A system with a tag and a seal. -/
abbrev underSeal : I × Tag × Bytes → AnyFiles.Member ℕ (System.Outcome p) ℕ :=
  stamped (fun q => (S q.1).tagged front) (fun q => (m q.1, q.2.1)) (wide ·.1) (fun q => some ⟨frame q.1, q.2.1.1, q.2.2⟩) fun _ _ => True
def tagPlace (x : Bytes) : List HashCore.Dig := [HashCore.Game.digAt x (41 + front)]
variable {S m wide front frame} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (F : ∀ i, (S i).Formed) (long : ∀ i, front ≤ ((S i).describe (m i)).length)
include F long in
theorem Alike.tagged (k : Alike S m wide (fun _ => []) fun _ _ _ => True) :
    Alike (fun q : I × Tag × Bytes => (S q.1).tagged front) (fun q => (m q.1, q.2.1)) (wide ·.1) (tagPlace front) (fun _ _ _ => True) ∧
    ∀ i j : I × Tag × Bytes, ((S i.1).tagged front).describe (m i.1, i.2.1) = ((S j.1).tagged front).describe (m j.1, j.2.1) → i.2.1 = j.2.1 := by
  have cut (i j : I × Tag × Bytes) (e : ((S i.1).tagged front).describe (m i.1, i.2.1) = ((S j.1).tagged front).describe (m j.1, j.2.1)) : (S i.1).describe (m i.1) = (S j.1).describe (m j.1) ∧ i.2.1 = j.2.1 := by
    obtain ⟨a, b⟩ := List.append_inj e (by simp [long, i.2.1.2, j.2.1.2])
    obtain ⟨a, d⟩ := List.append_inj a (by simp [long])
    exact ⟨(List.take_append_drop front _).symm.trans ((congrArg₂ _ a b).trans (List.take_append_drop ..)), Subtype.ext d⟩
  refine ⟨⟨(k.wider ·.1), fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l _ _ _ _ => ?_, fun i j σ b _ _ _ _ => ?_, fun i j σ _ _ _ _ x y z => ?_⟩, (cut · · · |>.2)⟩
  · have := k.once i.1 j.1 σ b l [] trivial trivial trivial; cases b <;> exact this
  · have := k.point i.1 j.1 σ b [] trivial trivial trivial; cases b <;> exact this
  obtain ⟨x, t⟩ := cut i j x
  have q := k.batch i.1 j.1 σ [] trivial trivial trivial x y z
  exact ⟨q.1, q.2, q.3, q.4, ⟨(fed_update (F _).free _ (.head _) ..).trans ((congrArg₂ (update · indexZ ·) q.5.1 (congrArg (fun t : Tag => readLeaf [1] (t.1.drop 32)) t)).trans (fed_update (F _).free _ (.head _) ..).symm), q.5.2⟩, q.6⟩
include T proof c F long in
/-- **One family, under any tags and seals.** -/
theorem underSeal_roster (k : Alike S m wide (fun _ => []) fun _ _ _ => True) {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0)
    (one : ∀ i j, frame i = frame j → ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j))
    (small : 1 / 2 ^ 140 ≤ round) : Roster (underSeal S m wide front frame) (up round) (up (total + 1 / 2 ^ 140)) fine (tagPlace front) fun _ _ _ => True := by
  obtain ⟨a, tags⟩ := k.tagged F long
  refine stamped_roster (z := fun q : I × Tag × Bytes => some ⟨frame q.1, q.2.1.1, q.2.2⟩) (Knows := fun _ _ => True) T proof (fun q => (c q.1).pointed (F _).free (F _).none) a ⟨fun q => ⟨(F _).free, (F _).none.pointed⟩, ?_, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ => trivial,
    fun i j _ _ _ _ e _ _ => congrArg (fun t : Tag => some t.1) (tags i j e), ?_⟩ (fun q σ ok G => ?_) small
  · rintro q _ ⟨⟩
    refine ⟨(F _).pointed, update_self indexZ _ ((S q.1).batchData (m q.1)), fun r => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_)))⟩
    show HashCore.Game.digAt (firstInput "batch" (_ ++ q.2.1.1 ++ _ ++ r)) _ = _
    rw [← List.take_append_drop 32 q.2.1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long _)]; rfl) (List.length_take_of_le (by rw [q.2.1.2]; decide))
  · rintro i j _ _ _ _ _ ⟨⟩ _ ⟨⟩ e
    exact ⟨(one _ _ e).1, fun σ => ((F i.1).rows_pointed _ (m i.1, i.2.1)).trans (((one _ _ e).2 σ).trans ((F j.1).rows_pointed _ (m j.1, j.2.1)).symm)⟩
  have made := (of_decide_eq_true (F q.1).free).1
  refine told_moved (c _).passes (F _).free (fun i n => ?_) ⟨?_, ?_⟩ (told q.1 σ ok G)
  · exact (congrFun (fed_update (F _).free _ (.head _) ..) i).trans (update_of_ne (fun e => n (by simp [e])) ..)
  all_goals refine (make_old fun n => made _ (List.mem_append_left _ (List.mem_append_left _ n)) (by decide)).trans ?_
  exacts [((F _).none.pointed _).2, ((F _).none.pointed _).1]
include F
/-- The member's check of a batch is that under the key. -/
theorem underSeal_batch (h i tag sealed cs files links) : Check.at h ((underSeal S m wide front frame (i, tag, sealed)).batch cs files links) =
    Check.at h (((S i).sealing front (frame i) T proof).batch cs ((m i, tag), sealed, files, links)) := by
  let s := (drawString (S i).index.pieces).evaluate h
  have takes : (((S i).tagged front).at s).Takes (m i, tag) tag.1 sealed ↔ tag.1.drop 32 = (sealed.drop 32).take 32 ∧ sealed.length = 64 + 32 * (S i).indexSizes.2.2 ∧
      readLeaf [1, (S i).indexSizes.2.2 - 1] (sealed.drop 64) = (S i).indexAt s (m i) ((sealed.drop 32).take 32) indexAns := by
    rw [((F i).indexAt ..).2, Takes, trueAnswers, (F i).rows_pointed]; rfl
  rw [AnyFiles.Member.batch_keyed (fun _ => rfl) rfl]
  simp only [Paths.Sealing.batch, Paths.Sealing.front, sealing, unseals, AnyFiles.Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => ?_
  split <;> rename_i y
  · exact Option.bind_congr fun _ _ => Paths.Key.batch_congr (funext₃ fun _ _ _ => if_pos (takes.2 y))
  · exact Option.bind_eq_none_iff.2 fun _ _ => Paths.Key.batch_reject fun _ _ _ => if_neg fun z => y (takes.1 z)
include c T proof in
theorem underSeal_few (q cs files links) : Few ((underSeal S m wide front frame q).batch cs files links) ((S q.1).calls + 4 + 2 ^ 47) Any := by
  obtain ⟨n, l, a, b, le⟩ := ((S q.1).tagged front).spun_sized T proof (m q.1, q.2.1) (c _).passes
  have light := Paths.light_of a (small_salted ((S q.1).model.sizes (sides (c _).passes).1 true).1) (by rintro _ ⟨⟩; exact small_salted ((S q.1).safe.sizes (sides (c _).passes).2 true).1)
  change _ ≤ (S q.1).calls at le
  rw [AnyFiles.Member.batch_keyed (fun _ => rfl) rfl]
  refine Counted.step (a := 4) (P := Any) (Counted.step (guardC _) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_point ..)) (fun _ _ => few_le (guardC _) (Nat.zero_le _)) (by omega)) (by omega)) (by omega)) (Nat.zero_le _))
    (fun _ _ => Counted.step (a := n + 2 * l + 12) (P := Any) (few_le (a.resolve b ..) (by omega)) (fun _ _ => ?_) (by omega)) (by omega)
  rw [Paths.Key.batch, map_eq_pure_bind]
  refine Counted.step (a := n + 2 ^ 47) (few_le (Paths.few_by (P := (underSeal S m wide front frame q).protocol.toProtocol) light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..) (by omega)) (fun _ _ => done trivial) (by omega)
  show Few ((ite _ _ _ : Rounds _ _).run _ _) _ _
  split; swap; · exact failR
  obtain ⟨v, e, z, -⟩ := ((F q.1).calm q.2.2 (Iop.isSecond o) _).2
  exact e ▸ Costs.few' z (List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 ⟨Nat.clog_le_of_le_pow (F _).positive.2.1, nofun⟩⟩)
end Guarded
end KL
