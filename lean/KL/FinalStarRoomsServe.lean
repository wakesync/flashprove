-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarRoomsServe.lean: setups and kits of rooms under common roots serve as before, and each bond or twin passes. -/
import KL.FinalStarRooms
import KL.FinalStarServe
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
namespace Member
/-- The places that were asked for, from those that proved a batch. -/
def standsFor : (M : Member) → Option M.Places → Option M.Places | setup .. => id | rooms _ P _ => Option.map P.standsFor
/-- As 4 with renewals, or 4 for rooms, in a view at the places that ran. -/
def Served : (M : Member) → M.Secrets → Hash → ServiceView (Ride.Linked M.Places ℕ) → Prop
  | setup _ P b, x => P.ServedWithLinks b x.2 x.1
  | rooms r P b, x => fun hash view => P.Served b x.2 x.1 hash (Routing.lifted (I := r.interfaceAsRun) (Option.map P.standsFor) view)
/-- The setup, or a room's. -/
def Has : Member → Setup → Prop | setup s .., other => other = s | rooms r .., other => ∃ room, other = r.setup room
/-- The check under roots says yes, without links, at the setup, or at each room whose texts pass, as room 0's do; for a safeguard's bond, at those with room 0's index. -/
def Takes (M : Member) {T guard} (t : Joined (M.footing T) guard) (hash : Hash) (y : Commitment × ProofFiles × Bytes) : Prop := let ids := order guard (y.1, y.2.1.safeguardCommitment)
  ∀ other, M.Has other → (guard → t.root.on M.base.schedules guard = t.root.on other.schedules guard) → (t.root.ahead other.schedules other.layout guard ()).isSome → (compares other (some t.root) guard ids.1 ids.2 (t.request.1, t.request.2, (y.2.1, none, none), [y.2.2])).evaluate hash = true
theorem found [Lifetime] (M : Member) (renews : M.Renews) (T x) : ∃ fits, (∀ m l, M.admits m l → fits (M.route x m l) l ∧ M.standsFor (M.route x m l) = m) ∧
    HoldsInEveryRun (M.unruled T x) ⟨fits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩ fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → M.Served x hash view := by
  obtain ⟨s, P, b⟩ | ⟨r, P, b⟩ := M; · exact ⟨_, fun _ _ a => ⟨a, rfl⟩, Proof.oneOfAll (provider := P.taking T) renews x⟩
  let P := P.taking T; let labels := Cards.Rooms.scores P.troupe P.firstClass x.1
  obtain ⟨u, q, p⟩ := Rooms.Proof.steady P.toStaff
  have a := HoldsInEveryRun.onRequests (I := r.interfaceAsRun) (change := labels.tag) (Cards.Rooms.found_of (first := P.somePlaces) u.1 u.2 q p (Rooms.Proof.idle _) renews.1 renews.2.2 Lifetime.turns (2 ^ 64) (2 ^ 64) x).1 fun _ _ => id
  refine ⟨fun m l => (Limits.withLinks ⟨P.troupe.Fits x, 0, 0, 0⟩).admits m (l.map (labels.tag m)), ?_, fun run h view seen finds hash e => Rooms.Proof.served_of P b x.2 x.1 hash _ ?_ (List.forall_mem_map.2 fun _ _ => rfl)⟩; swap
  · rw [show KL.asRun (Routing.lifted (I := r.interfaceAsRun) _ view) = view by simp only [KL.asRun, Routing.lifted, List.map_map, Function.comp_def, Routing.lift, List.map_id']; rfl, e]
    exact a run h view seen finds
  exact fun
    | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
    | some i, l, y => let m := P.pick x.1 x.2 i l; (Rooms.Proof.picks P x.2 x.1 i l y).imp (congrArg (P.troupe.Fits x m <| l.map ·) (Rooms.Proof.tag_eq _ x.1 _ m.2)).mpr (congrArg some)
theorem first (M : Member) (T x h) : let A := M.node T; let S : Spun p128 := M.base.kernel; let s := (drawString S.index.pieces).evaluate h
    (A.first.Name = ℕ ∧ A.first.randomString = S.index.pieces ∧ A.first.model.copies = 1 ∧ ∀ other, M.Has other → ∀ (R : Bond.Root) g, (g = true → R.on M.base.schedules g = R.on other.schedules g) → R.on M.base.schedules g = R.on other.schedules g) ∧ ∀ r ∈ (A.honest.sample.run h).support, r.2.Full 32 ∧
    let c := (S.workers (M.footing T).planned (M.footing T).tables S.bareKinds id id).committers x r.1
    (Ride.released A.honest x r).evaluate h ≍ ((S.stack _ c false s r.2).evaluate h, (S.stack _ c true s (upper r.2)).evaluate h) := by
  obtain ⟨s, P, b⟩ | ⟨r, P, b⟩ := M
  · exact ⟨⟨rfl, rfl, rfl, fun _ e _ _ _ => (congrArg (fun s : Setup => Bond.Root.on _ s.schedules _) e).symm⟩, fun _ m => ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, heq_of_eq (Ride.release_at (P := s.kernel.firstAt _ P.somePlaces) rfl _ _)⟩⟩
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, fun _ m => ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, heq_of_eq (Ride.release_at (P := (P.taking T).troupe.best.firstAt P.somePlaces) rfl _ _)⟩⟩
  rintro _ ⟨room, rfl⟩ _ _ same; exact Rooms.Proof.on_eq same
end Member
namespace Circle
variable {J : Circle} (x : J.Secrets)
/-- Each bond or twin passes, on the files of its root and the first files of its member. -/
def BondsPass (J : Circle) (hash : Hash) (published : J.interface.Published) : Prop := ∀ e, let own := published.1 (J.memberOf e); ∃ files, own.2 = [files] ∧
  (J.member _).Takes (J.tie e) hash (Star.filed (J.guard e) own.1 files (published.2.1 (J.rootOf e)) (published.2.2 e))
/-- And each member serves its clients and its bit check in what the view shows of it; a batch runs at the member that was asked, at places that stand for those asked. -/
def Served (hash : Hash) (view : ServiceView J.interface) : Prop :=
  ((∀ i, (J.member i).Served (x.own i) hash (ServiceView.only (I := Ride.Linked Unit ℕ) (asRun view).without i)) ∧ J.BondsPass hash view.published) ∧
  ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1
end Circle
end KL.Final
