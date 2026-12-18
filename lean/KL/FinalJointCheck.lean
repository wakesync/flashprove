-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointCheck.lean: the yes of klr beside and klo circle gives the premises for kits on common commitments under roots, and they can be met. -/
import KL.FinalJoint
import KL.FinalKitsCheck
import KL.FinalStarCheck
import KL.FinalRideRoom
namespace KL.Final
open KL.Klv KL.Bond KL.Klp.Rooms VerifiableInference
/-- With one twin and one bond at most, the limits that klo plans prints leave a member the room that is asked under common roots. -/
theorem Circle.printedRoom (J : Circle) (one : ∀ e e', J.memberOf e = J.memberOf e' → J.guard e = J.guard e' → e = e') (e) (some : 0 < (J.member (J.memberOf e)).budget.batches)
    (few : ∀ e, let M := J.member (J.memberOf e); M.budget.batches ≤ batchesBeside (J.guard e) M.base.schedules M.plans (J.tie e).root) : let M := J.member (J.memberOf e); let opens := Scrolls.opens M.base.schedules.pair
    ∃ places, (opens ≤ places ∧ ∀ g, ∑ a with J.memberOf a = J.memberOf e ∧ J.guard a = g, (J.tie a).places ≤ places) ∧ places * (M.budget.batches + 1) ≤ opens * M.plans.serves M.base.schedules.pair := by
  classical
  obtain ⟨p, ⟨a, b⟩, c⟩ := Proof.places (α := fun _ => Fin J.k) (o := Scrolls.opens (J.member (J.memberOf e)).base.schedules.pair) (fun g => (List.finRange _).find? fun a => J.memberOf a = J.memberOf e ∧ J.guard a = g) (fun _ a => (J.tie a).places) some (Proof.twoMore some (few e))
    fun g t m => by rw [← (of_decide_eq_true (List.find?_some m :)).1]; exact few t
  refine ⟨p, ⟨a, fun g => ?_⟩, (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans c⟩
  cases m : (List.finRange _).find? fun a => J.memberOf a = J.memberOf e ∧ J.guard a = g
  · exact (Finset.sum_eq_zero fun a u => absurd (decide_eq_true (Finset.mem_filter.1 u).2) (List.find?_eq_none.1 m a (List.mem_finRange a))).trans_le (Nat.zero_le _)
  have k := of_decide_eq_true (List.find?_some m :)
  exact (Finset.sum_le_sum_of_subset (t := {_}) fun a u => have u := (Finset.mem_filter.1 u).2; Finset.mem_singleton.2 (one _ _ (u.1.trans k.1.symm) (u.2.trans k.2.symm))).trans ((Finset.sum_singleton ..).trans_le (b g _ m))
namespace Beside
variable (J : Beside) (tables : J.Tables) (ties : Ties J.member tables)
/-- Kits on one commitment to the weights, under roots. -/
abbrev ring : Ring := ⟨_, _, J.site, J.master, J.owner, (Proof.ready tables).owns, fun i => fun | false => ⟨rfl, (J.alike i).1, nofun⟩ | true => ⟨rfl, (J.alike i).2.1, fun _ => (J.alike i).2.2⟩, tables, ties⟩
/-- Without roots, up to 16 kits have room. -/
theorem ringWithoutRoots (room : J.HasRoom) (few : J.last < 16) : (J.ring tables ⟨0, 0, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).HasRoom :=
  ⟨room.1, room.2, room.3, room.4, ⟨few, Nat.zero_le _⟩, nofun, fun i => ⟨_, 0, ⟨le_rfl, Nat.mul_le_mul_left _ (room.renews i).1.2.2⟩, ⟨Nat.zero_le _, nofun⟩, fun _ => Nat.zero_le _⟩, nofun⟩
end Beside
namespace Ring
/-- The room that a circle asks is enough. -/
theorem rooted {J : Ring} (room : J.circle.HasRoom) : J.Rooted := ⟨room.few, room.apart, fun i => let ⟨p, a, b⟩ := room.members i; ⟨p, 1, ⟨a.1, b⟩, ⟨by decide, fun _ _ => nofun⟩, fun g => (a.2 g).trans_eq (Nat.one_mul p).symm⟩, room.roots⟩
/-- **Behind klr beside**, on lists that hold all kits on a master (for a safeguard's, with any weights in their lines), **and klo circle** on all kits, rooms and bonds, kits within the printed numbers are a ring with room. The printed copies add up. A kit with twins or bonds serves circle's count, or they cost it as many batches a copy as it takes of circle's count, and one, to reach klr's. A safeguard's master is shared under one frame. -/
theorem checked {n masters m k} (site : Fin n → Site) (master : _ → _ → Fin masters) (owner) (owns : ∀ j, master (owner j).1 (owner j).2 = j) (sides : ∀ i guard, (owner (master i guard)).2 = guard)
    (frames : ∀ i j, master i true = master j true → (site i).papers.guard.frame = (site j).papers.guard.frame)
    {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (lined : ∀ i, ((site i).rooms.setup 0).Lined (plans i) (first i) (lines i) ∧ (plans i).map Klp.Rooms.wide = some ((site i).provider.plans 0))
    (batches : ∀ i, (site i).budget.batches ≤ min (lines i).serves (2 ^ 15)) (copies : ∑ i, ((site i).budget.links + 1) ≤ 2 ^ 16)
    (yes : ∀ i c, ∃ (kits : List (Fin n)) (model : Fin n → Stack), ((∀ j, master j c = master i c → j ∈ kits) ∧ (c = false → model = (lines · |>.model))) ∧ beside (kits.map fun j => ({ lines j with model := model j }, (site j).budget.links)))
    (tables) (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (guard maker) (makes : ∀ j, rootOf (maker j) = j) (tie : ∀ e, Joined ((site (memberOf e)).member.footing (tables _)) (guard e))
    (pin : Fin n → List UInt8) (plan : Fin k → List UInt8) {rooms} (more : ∀ i, (site i).member.Lined rooms) :
    let seat i := seatOf (pin i) (site i).papers ((site i).provider.plans 0); let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, strapOf (plan e) (guard e) (site (memberOf e)).papers (tie e).root (tie e).both)
    Bond.circle (List.ofFn seat) rooms bonds → (∀ e, let i := memberOf e; (site i).budget.batches ≤ batchesOf bonds i (seat i) ∨ ∃ more ∈ Set.Icc 1 64, (lines i).serves ≤ more * (batchesOf bonds i (seat i) + 1) ∧ (site i).budget.batches + more ≤ (lines i).serves) → ∃ alike same, HasRoom ⟨n, masters, site, master, owner, owns, alike, tables, m, k, memberOf, rootOf, guard, tie, maker, makes, same⟩ := by
  intro seat bonds round few
  obtain ⟨same, roots⟩ := checkedCircle memberOf rootOf guard maker makes pin plan (fun i => .rooms _ (site i).provider ⟨0, batchesOf bonds i (seat i)⟩) tables tie more round fun _ => le_rfl
  have line i : (∀ c, (lines i).side c = stack (site i).papers ((site i).provider.plans 0) c) ∧ (lines i).serves = (site i).provider.serves ∧ (lines i).links = ((site i).provider.plans 0).spare (site i).papers.pair / Scrolls.reads (site i).papers.pair := let ⟨⟨_, _, _, _, a, b⟩, e⟩ := lined i; room_side _ _ _ _ _ _ _ _ _ a.read b e
  choose kits model all yes using yes
  have each i : (site i).budget.links ≤ min (lines i).links (2 ^ 15) ∧ ∀ c, let s := (lines i).side c
      s.only ∧ spent ((kits i c).map fun j => (lines j, (site j).budget.links)) (lines i) c ≤ s.form.1.1.reach s.form.1.2.2.1 ∧ ∀ j ∈ kits i c, (lines i).shares (lines j) c → ((lines j).side c).form = s.form := by
    have k c := (of_decide_eq_true (yes i c)).2 _ (List.mem_map_of_mem ((all i c).1 i rfl))
    refine ⟨(k true).1, fun c => ?_⟩
    have := (k c).2 c; simp only [List.forall_mem_map, spent, List.map_map, Function.comp_def] at this ⊢
    cases c; exacts [by rwa [(all i _).2 rfl] at this, this]
  simp only [spent, List.map_map, Function.comp_def, fun i => (line i).1] at each
  have shares {i j c} (e : master j c = master i c) : j ∈ kits i c ∧ (lines i).shares (lines j) c := by
    cases c; · exact ⟨(all _ _).1 _ e, rfl⟩
    exact ⟨(all _ _).1 _ e, decide_eq_true fun _ => (congrArg (·.form.1.2.2.2) ((line i).1 true)).trans ((frames _ _ e).symm.trans (congrArg (·.form.1.2.2.2) ((line j).1 true)).symm)⟩
  have under i c : master i c = master (owner (master i c)).1 c := (owns _).symm.trans (congrArg _ (sides i c))
  have sum (g : Fin n → ℕ) (l : List (Fin n)) : ∑ i ∈ l.toFinset, g i ≤ (l.map g).sum := (List.sum_toFinset g l.nodup_dedup ▸ (congrArg (Finset.sum · g) (by ext; simp)).le).trans ((l.dedup_sublist.map g).sum_le_sum fun _ _ => Nat.zero_le _)
  refine ⟨fun i c => have k := Prod.mk.inj (((each _).2 c).2.2 i (shares (under i c)).1 (shares (under i c)).2); ⟨sides i c, k.1, by rintro rfl; exact k.2⟩, same, fun i => ⟨⟨?_, (le_min_iff.1 (each i).1).2, (le_min_iff.1 (batches i)).1.trans_eq (line i).2.1⟩,
    (le_min_iff.1 (batches i)).2⟩, copies, fun i c => @of_decide_eq_true _ (_) ((each i).2 c).1, fun j => le_trans (add_le_add (le_trans ?_ (sum ..)) le_rfl) ((each _).2 _).2.1, roots.few, roots.apart, fun i => ?_, roots.roots⟩; rotate_right
  · by_cases tied : ∃ e, memberOf e = i; swap
    · exact ⟨_, 0, ⟨le_rfl, Nat.mul_le_mul_left _ ((le_min_iff.1 (batches i)).1.trans_eq (line i).2.1)⟩, ⟨Nat.zero_le _, fun e u => absurd ⟨e, u⟩ tied⟩, fun _ => (Finset.sum_eq_zero fun e u => absurd ⟨e, (Finset.mem_filter.1 u).2.1⟩ tied).trans_le (Nat.zero_le _)⟩
    obtain ⟨e, rfl⟩ := tied; obtain ⟨p, u, v⟩ := roots.members (memberOf e); obtain d | ⟨s, ⟨a, b⟩, c, d⟩ := few e
    · exact ⟨p, 1, ⟨u.1, (Nat.mul_le_mul_left _ (Nat.succ_le_succ d)).trans v⟩, ⟨by decide, fun _ _ => nofun⟩, fun g => (u.2 g).trans_eq (Nat.one_mul p).symm⟩
    rw [(line _).2.1] at c d
    exact ⟨_, s, ⟨le_rfl, Nat.mul_le_mul_left _ d⟩, ⟨b, fun _ _ => Nat.ne_of_gt a⟩, fun g => (u.2 g).trans (Nat.le_of_mul_le_mul_right (v.trans ((Nat.mul_le_mul_left _ c).trans_eq (by rw [← Nat.mul_assoc, Nat.mul_comm s]; rfl))) (Nat.succ_pos _))⟩
  · exact (Nat.mul_le_mul_right _ ((le_min_iff.1 (each i).1).1.trans_eq (line i).2.2)).trans (Nat.div_mul_le_self ..)
  have one i : ∑ c with master i c = j, (site i).points c = if master i (owner j).2 = j then (site i).points (owner j).2 else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_eq_single _ (fun c _ ne => if_neg fun e => ne ((sides i c).symm.trans (congrArg (owner · |>.2) e))) (absurd (Finset.mem_univ _) ·)
  simp only [one]
  refine (Finset.sum_le_sum_of_ne_zero fun i _ ne => List.mem_toFinset.2 (shares ((by_contra fun e => ne (if_neg e) : _ = j).trans (owns j).symm)).1).trans (Finset.sum_le_sum fun i _ => ?_)
  split; swap; · exact Nat.zero_le _
  exact (if_pos (shares (‹_ = j›.trans (owns j).symm)).2).ge
variable {J : Ring}
/-- Without first rooms, all secrets may stand in. With a root for each twin or bond, all weights and safeguards have rows for the roots. -/
theorem standIns : ((∀ i room, ¬(J.site i).provider.first room) → ∀ x : J.circle.Secrets, x.Quiet) ∧ (J.ties.rootOf.Injective → ∀ own, ∃ x : J.circle.Secrets, x.own = own) :=
  ⟨fun total _ i room first => absurd first (total i room), fun one own => ⟨⟨own, fun j => (J.ties.tie (J.ties.maker j)).rows (own _), fun e => by rw [one (J.ties.makes (J.ties.rootOf e))]; exact (J.ties.tie e).equal _⟩, rfl⟩⟩
/-- **The premises can be met**: by services of one kit on one master of the weights and one root, at any weights and safeguard, with a stand-in. -/
theorem isNotEmpty (site : Site) {T guard} (t : Joined (site.member.footing T) guard) (n) (renews : site.member.Renews ∧ site.budget.batches ≤ 2 ^ 15) (few : (n + 1) * (site.budget.links + 1) ≤ 2 ^ 16 ∧ n < 16 ∧ n < t.plansOf.serves)
    (tails : ∀ guard, site.Spares guard ∧ (n + 1) * site.points guard + 2 ≤ (site.half guard).reach) (apart : site.member.Apart t.root.papers.describe)
    (room : let opens := Scrolls.opens site.papers.pair; max opens t.places * (site.budget.batches + 1) ≤ opens * site.provider.serves) :
    let J := Beside.ring ⟨n, n + 1, fun _ => site, id, id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ (fun _ => T) ⟨1, n + 1, id, 0, fun _ => guard, fun _ => t, 0, fun _ => Subsingleton.elim .., fun _ => ⟨rfl, rfl⟩⟩
    J.HasRoom ∧ (∀ own : site.member.Secrets, ∃ x : J.circle.Secrets, Tied x ∧ x.own = fun _ => own) ∧ ∃ standIn : J.circle.Secrets, standIn.Quiet ∧ Tied standIn :=
  have k := (Beside.isNotEmpty site n renews few.1 tails).1
  ⟨⟨k.1, k.2, k.3, k.4, rooted (Circle.isNotEmpty t renews.1 apart few.2 room).2.1⟩, fun x => ⟨⟨fun _ => x, fun _ => t.rows x, fun _ => t.equal x⟩, fun _ => ⟨rfl, fun _ => rfl⟩, rfl⟩,
    let ⟨x, quiet⟩ := site.member.someQuiet; ⟨⟨fun _ => x, fun _ => t.rows x, fun _ => t.equal x⟩, fun _ => quiet, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
end Ring
end KL.Final
