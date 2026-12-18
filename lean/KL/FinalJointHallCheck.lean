-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointHallCheck.lean: what klr beside and klo circle give for kits and judges on common masters, and that the premises can be met. -/
import KL.FinalJointHall
import KL.FinalKitsCheck
import KL.FinalStarCheck
namespace KL.Final
open KL.Klv KL.Klp.Rooms VerifiableInference
def Site.Lined (site : Site) (line : Line) : Prop := ∃ plans first, (site.rooms.setup 0).Lined plans first line ∧ plans.map Klp.Rooms.wide = some (site.provider.plans 0)
open KL.Bridge in
/-- Under one frame of the weights, a kit's weights are a judge's, short of a collision. -/
theorem Judge.carried (setup : Setup) (judge : Judge) (sameFrame : setup.schedules.model.frame = judge.schedules.model.frame)
    (noCollision : hexDigest (reading setup.schedules setup.layout false) = hexDigest (reading judge.schedules judge.layout false) → reading setup.schedules setup.layout false = reading judge.schedules judge.layout false)
    (w : setup.Weights) : ∃ v : judge.Weights, v.1 = w.1 :=
  have k := Final.Proof.format_read (noCollision (tied_eq (Final.Proof.tie setup) (of_decide_eq_true (Says.Judging.parts judge.accepted).1).2.1 false sameFrame)); have y := w.plain.2
  ⟨⟨w.1, (congrArg (clip · w.1) k.2).symm.trans y.1, (congrFun k.1 w.1).mp y.2⟩, rfl⟩
namespace Seat
def IsKit : Seat → Prop | kit _ => True | _ => False
/-- A kit has its own line. A judge has that of a kit with the same one-time texts and plans of the weights; no program checks the two counts on its safeguard's master. -/
def Lined (line : Line) (rooms : List Bond.Seat) : Seat → Prop
  | kit s => s.Lined line ∧ s.budget.batches ≤ line.serves ∧ s.member.Lined rooms
  | sealed .. => False
  | s@(judge j P ..) => (∃ site : Site, site.Lined line ∧ j.schedules.model = site.papers.model ∧ P.plans.model = (site.provider.plans 0).model) ∧ s.Spares true ∧ s.points true + 2 ≤ (s.half true).reach
theorem Lined.gives {s : Seat} {line rooms} (k : s.Lined line rooms) : (∀ c, line.side c = stack s.papers s.plans c ∨ (c = true ∧ ¬s.IsKit) ∧ s.Spares c ∧ s.points c + 2 ≤ (s.half c).reach) ∧
    (s.budget.links ≤ min line.links (2 ^ 15) → s.Renews) ∧ s.budget.batches ≤ s.plans.serves s.papers.pair ∧ ∀ a, Unrelated a s.papers.describe → (∀ x ∈ rooms, Unrelated a x.describe) → s.Apart a := by
  have own {site : Site} : site.Lined line → (∀ c, line.side c = stack site.papers (site.provider.plans 0) c) ∧ line.serves = site.provider.serves ∧ line.links = (site.provider.plans 0).spare site.papers.pair / Scrolls.reads site.papers.pair :=
    fun ⟨_, _, ⟨_, _, _, _, a, b⟩, e⟩ => room_side _ _ _ _ _ _ _ _ _ a.read b e
  obtain s | _ | ⟨j, P, b, r⟩ := s; on_goal 2 => exact k.elim
  · have u := own k.1; have v := k.2.1.trans_eq u.2.1
    exact ⟨fun c => .inl (u.1 c), fun few => ⟨(Nat.mul_le_mul_right _ ((le_min_iff.1 few).1.trans_eq u.2.2)).trans (Nat.div_mul_le_self ..), (le_min_iff.1 few).2, v⟩, v,
      fun a x y room => (eq_or_ne room 0).elim (· ▸ x) fun ne => let ⟨z, m, e⟩ := k.2.2 room ne; e ▸ y z m⟩
  obtain ⟨⟨site, u, v, w⟩, k⟩ := k
  have same {T T' : Papers} {X X' : Scrolls} (v : T.model = T'.model) (w : X.model = X'.model) : stack T' X' false = stack T X false := by
    have e (T : Papers) : (T.pair.side false).offline = (T'.programs T.model).offline ∧ (T.pair.side false).link = (T'.programs T.model).link := ⟨rfl, rfl⟩
    simp only [stack, cond, e, v, Option.any, w]
  exact ⟨fun | false => .inl (((own u).1 false).trans (same v w)) | true => .inr ⟨⟨rfl, id⟩, k⟩, fun _ => trivial, r.2.2.2, fun _ x _ => x⟩
theorem Lined.frame {s : Seat} {line rooms} (k : s.Lined line rooms) (c) : s.frame c = (s.half c).frame := by cases s; exacts [rfl, k.elim, rfl]
end Seat
namespace Hall
open KL.Bond (seatOf strapOf batchesOf Placed)
/-- **Behind klr beside and klo circle**, as Ring.checked: a judge counts by its kit's line once more, at its own number of links, and by a line of klo seat. -/
theorem checked {G : Floor} {n m k} (seat : Fin n → Seat) (master : _ → _ → Fin G.masters) (owner) (owns : ∀ j, master (owner j).1 (owner j).2 = j ∧ ((seat (owner j).1).half (owner j).2).code.n = G.leaves j) (sides : ∀ i guard, (owner (master i guard)).2 = guard)
    (frames : ∀ i j, master i true = master j true → i = j ∨ (seat i).IsKit ∧ (seat i).papers.guard.frame = (seat j).papers.guard.frame)
    {lines : _ → Line} {rooms} (lined : ∀ i, (seat i).Lined (lines i) rooms)
    (small : ∑ i, ((seat i).budget.links + 1) ≤ 2 ^ 16 ∧ ∀ i, (seat i).budget.batches ≤ 2 ^ 15 ∧ max (seat i).planned.size (seat i).planned.guard.size ≤ G.size)
    (yes : ∀ i, ∃ all : List (Fin n), (∀ j guard, master j guard = master i guard → j ∈ all) ∧ beside (all.map fun j => (lines j, (seat j).budget.links)))
    (tables) (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (guard maker) (makes : ∀ j, rootOf (maker j) = j) (tie : ∀ e, (seat (memberOf e)).Tie (tables _) (guard e)) (pin : Fin n → List UInt8) (plan : Fin k → List UInt8) :
    let line i := seatOf (pin i) (seat i).papers (seat i).plans; let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, strapOf (plan e) (guard e) (tie e).site.papers (tie e).joined.root (tie e).joined.both)
    (k = 0 ∧ n ≤ 16 ∨ Bond.circle (List.ofFn line) rooms bonds) → (∀ e, let i := memberOf e; ∃ more ∈ Set.Icc 1 64, (line i).serves ≤ more * (batchesOf bonds i (line i) + 1) ∧ (seat i).budget.batches + more ≤ (line i).serves) →
    ∃ alike same, HasRoom ⟨n, m, k, seat, master, owner, owns, alike, tables, memberOf, rootOf, guard, tie, maker, makes, same⟩ := by
  intro line bonds round few
  have most : n ≤ 16 ∧ k ≤ 32 := round.elim (fun u => ⟨u.2, by omega⟩) fun u => (Bond.circle_gives u).1
  replace round (e : Fin k) := (Bond.circle_gives (round.resolve_left fun u => by have := e.2; omega)).2
  have gives i := (lined i).gives
  choose kits all yes using yes
  have each i := (of_decide_eq_true (yes i)).2 _ (List.mem_map_of_mem (all i i false rfl))
  simp only [List.forall_mem_map, spent, List.map_map, Function.comp_def] at each
  have side {i j c} (e : master j c = master i c) (ne : j ≠ i) : (lines j).side c = stack (seat j).papers (seat j).plans c := ((gives j).1 c).resolve_right (by rintro ⟨⟨rfl, no⟩, -⟩; exact no ((frames _ _ e).resolve_left ne).1)
  have shares {i j c} (e : master j c = master i c) : j ∈ kits i ∧ (lines i).shares (lines j) c := by
    cases c; · exact ⟨all _ _ _ e, rfl⟩
    obtain rfl | ne := eq_or_ne j i; · exact ⟨all _ _ _ e, decide_eq_true fun _ => rfl⟩
    have k := ((frames _ _ e).resolve_left ne).2
    exact ⟨all _ _ _ e, decide_eq_true fun _ => (congrArg (·.form.1.2.2.2) (side e.symm ne.symm)).trans (k.symm.trans (congrArg (·.form.1.2.2.2) (side e ne)).symm)⟩
  have under i c : master i c = master (owner (master i c)).1 c := (owns _).1.symm.trans (congrArg _ (sides i c))
  have sum (g : Fin n → ℕ) (l : List (Fin n)) : ∑ i ∈ l.toFinset, g i ≤ (l.map g).sum := (List.sum_toFinset g l.nodup_dedup ▸ (congrArg (Finset.sum · g) (by ext; simp)).le).trans ((l.dedup_sublist.map g).sum_le_sum fun _ _ => Nat.zero_le _)
  refine ⟨fun i c => ⟨sides i c, ?_⟩, fun e => ((round e).2 e).2.2 _ (makes _), fun i => (gives i).2.1 (each i).1, ⟨most, small⟩,
    fun i c => ((gives i).1 c).elim (fun e => @of_decide_eq_true _ (_) (e ▸ ((each i).2 c).1 :)) (·.2.1), fun j => ?_, fun e i => (gives i).2.2.2 _ (((round e).2 e).1 _ (.inl ⟨i, rfl⟩)) fun x y => ((round e).2 e).1 _ (.inr y), fun i => ?_,
    fun j => by have := ((round (maker j)).2 (maker j)).2.1; rw [makes] at this; exact this⟩
  · have u := under i c; generalize (owner (master i c)).1 = o at u ⊢
    obtain rfl | ne := eq_or_ne i o; · exact ⟨rfl, fun _ => rfl⟩
    have k := ((each _).2 c).2.2 i (shares u).1 (shares u).2; rw [side u ne, side u.symm ne.symm] at k
    simp only [Seat.stamp, (lined _).frame]; exact (Prod.mk.inj k).imp_right (by rintro k rfl; exact k)
  · have one i : ∑ c with master i c = j, (seat i).points c = if master i (owner j).2 = j then (seat i).points (owner j).2 else 0 := by
      rw [Finset.sum_filter]; exact Finset.sum_eq_single _ (fun c _ ne => if_neg fun e => ne ((sides i c).symm.trans (congrArg (owner · |>.2) e))) (absurd (Finset.mem_univ _) ·)
    simp only [one]; have o := (owns j).1; generalize owner j = u at o ⊢; obtain ⟨u, c⟩ := u; subst o
    obtain e | ⟨⟨rfl, no⟩, -, k⟩ := (gives u).1 c; swap
    · rw [Finset.sum_eq_single u (fun i _ ne => if_neg fun e => no ((frames _ _ (Eq.symm e)).resolve_left ne.symm).1) (absurd (Finset.mem_univ _) ·), if_pos rfl]; exact k
    refine le_trans (add_le_add (le_trans ?_ (sum ..)) le_rfl) (((each u).2 c).2.1.trans_eq (congrArg (fun x => x.form.1.1.reach x.form.1.2.2.1) e))
    refine (Finset.sum_le_sum_of_ne_zero fun i _ ne => List.mem_toFinset.2 (shares (by_contra fun e => ne (if_neg e))).1).trans (Finset.sum_le_sum fun i _ => ?_)
    split; swap; · exact Nat.zero_le _
    rw [if_pos (shares ‹_›).2, (eq_or_ne i u).elim (· ▸ e) (side ‹_›)]; rfl
  by_cases tied : ∃ e, memberOf e = i; swap
  · exact ⟨_, 0, ⟨le_rfl, Nat.mul_le_mul_left _ (gives i).2.2.1⟩, ⟨Nat.zero_le _, fun e u => absurd ⟨e, u⟩ tied⟩, fun _ => (Finset.sum_eq_zero fun e u => absurd ⟨e, (Finset.mem_filter.1 u).2.1⟩ tied).trans_le (Nat.zero_le _)⟩
  obtain ⟨e, rfl⟩ := tied; obtain ⟨s, ⟨a, b⟩, c, d⟩ := few e; obtain ⟨p, u, v⟩ := (round e).1 (memberOf e) _ le_rfl
  exact ⟨_, s, ⟨le_rfl, Nat.mul_le_mul_left _ d⟩, ⟨b, fun _ _ => Nat.ne_of_gt a⟩, fun g => (u.2 g).trans (Nat.le_of_mul_le_mul_right (v.trans ((Nat.mul_le_mul_left _ c).trans_eq (by rw [← Nat.mul_assoc, Nat.mul_comm s]; rfl))) (Nat.succ_pos _))⟩
variable {G : Floor} {J : Hall G}
/-- **Secrets**: with safeguards' masters of their own and a root for each twin or bond, at any weights that are equal on each master. Without first rooms all secrets may stand in. -/
theorem standIns : (J.rootOf.Injective → (∀ i, (J.owner (J.master i true)).1 = i) → ∀ own : ∀ i, (J.seat i).Secrets, (∀ i, (own i).1.1 = (own (J.owner (J.master i false)).1).1.1) → ∃ x : J.Secrets, Tied x ∧ x.own = own) ∧
    ((∀ i site, J.seat i = .kit site ∨ (∃ bytes, J.seat i = .sealed site bytes) → ∀ room, ¬site.provider.first room) → ∀ x : J.Secrets, x.Quiet) := by
  refine ⟨fun one alone own same => ⟨⟨own, fun j => (J.joined (J.maker j)).rows ((J.tie _).own (own _)), fun e => by rw [one (J.makes (J.rootOf e))]; exact (J.joined e).equal _⟩,
    fun i => ⟨same i, congrArg (fun i string => (((J.seat i).troupe (J.tables i)).W.load string (own i)).2.1) (alone i).symm⟩, rfl⟩, fun total x i => ?_⟩
  have := total i; generalize x.own i = y; revert y; generalize J.seat i = s at this
  cases s; exacts [fun _ room first => absurd first (this _ (.inl rfl) room), fun _ room first => absurd first (this _ (.inr ⟨_, rfl⟩) room), fun _ => trivial]
end Hall
end KL.Final
