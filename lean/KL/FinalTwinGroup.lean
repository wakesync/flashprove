-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalTwinGroup.lean: statements 4 and 5 beside common roots, for a group of kits or setups with twins alone, behind the programs' yeses. -/
import KL.TwinQuiet
import KL.FinalOwnStar
import KL.FinalKitsCommon
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal Classical
/-- klo seat gave this line on the pinned texts, at these plans of the one-time programs and links. -/
def PublicFiles.Stood (files : PublicFiles) (plans : Scrolls) (line : Stand) : Prop := ∃ pin texts statement tokens batch fills, files.Read pin texts statement tokens ∧
  standing statement tokens pin texts { plans with batch, fills } = some line
/-- klo plans gave this line on the pinned texts, for a twin to this root with plans of its own beside those of the weights' programs. -/
def PublicFiles.Twinned (files : PublicFiles) (plans : Scrolls) (root : Bond.Root) (own : Scrolls) (line : Twin) : Prop := ∃ pin texts statement tokens pin' texts', files.Read pin texts statement tokens ∧
  lined false statement tokens root.proofs pin pin' texts texts' own = some line ∧ (∀ B, papers texts' = .ok (B, true) → rootOf B (laidOf texts').1 root.proofs = root) ∧ own.model = plans.model ∧ own.link = plans.link
/-- Twins between members and roots. A root is committed once, by the plans of one of its twins. -/
structure Twins (members : ℕ) where
  (roots count : ℕ)
  memberOf : Fin count → Fin members
  rootOf : Fin count → Fin roots
  maker : Fin roots → Fin count
  makes : ∀ j, rootOf (maker j) = j
  root : Fin count → Bond.Root
  plans : Fin count → Scrolls
/-- **The yes of klo group** on the lines of these members, further rooms and twins. -/
structure Twins.Checked {n} (twins : Twins n) (setup : Fin n → Setup) (plans : Fin n → Scrolls) (rooms : List Bond.Seat) where
  stand : Fin n → Stand
  line : Fin twins.count → Twin
  stood : ∀ i, (setup i).Stood (plans i) (stand i)
  twinned : ∀ e, (setup (twins.memberOf e)).Twinned (plans (twins.memberOf e)) (twins.root e) (twins.plans e) (line e)
  group : Bond.group (List.ofFn stand) rooms (List.ofFn fun e => (twins.memberOf e, twins.rootOf e, line e))
namespace Twins.Checked
variable {n} {twins : Twins n} {setup : Fin n → Setup} {plans : Fin n → Scrolls} {rooms} (yes : twins.Checked setup plans rooms)
/-- **Its second yes**, and no two readings of the weights collide under BLAKE2b. -/
def Level : Prop := level (List.ofFn yes.stand) (List.ofFn fun e => (twins.memberOf e, twins.rootOf e, yes.line e)) ∧ Set.InjOn hexDigest (Set.range fun i => reading (setup i).schedules (setup i).layout false)
/-- **The count that it prints**: the coins of the shorter tail over the places that a batch or the member's twins read, the more of the two, less three. -/
def served (i : Fin n) : ℕ := Bond.served (List.ofFn fun e => (twins.memberOf e, twins.rootOf e, yes.line e)) i (yes.stand i)
theorem gives : let seat (i : Fin n) := seatOf (yes.stand i).seat.pin (setup i).schedules (plans i)
    let bonds : List Placed := List.ofFn fun e => (twins.memberOf e, twins.rootOf e, strapOf (yes.line e).strap.plan false (setup (twins.memberOf e)).schedules (twins.root e) (scrolls false (plans (twins.memberOf e)) (twins.plans e)))
    (circle (List.ofFn seat) rooms bonds ∧ ∀ i : Fin n, yes.served i ≤ batchesOf bonds i (seat i)) ∧ (yes.Level → OneReading setup ∧ ∀ e, (twins.root e).pairs = (twins.root (twins.maker (twins.rootOf e))).pairs) ∧
    ∀ e, ∃ t : Bound (setup (twins.memberOf e)) (plans (twins.memberOf e)) false, t.root = twins.root e ∧ t.plans = twins.plans e := by
  intro seat bonds
  have a i : (∃ pin, yes.stand i = standOf pin (setup i).schedules (plans i) (yes.stand i).loose) ∧ ((yes.stand i).loose → ∀ d, (setup i).Unfixed d) := by
    obtain ⟨pin, _, _, _, _, _, read, run⟩ := yes.stood i
    simp only [standing, Main.pinned, if_pos read.pinned, read.read.1, if_pos read.listed.2, read.read.2, Option.some.injEq] at run
    refine ⟨⟨_, by rw [← run]; rfl⟩, fun y d q m => ?_⟩
    have k := read.stated; rw [← run] at y; split_ifs at k with s; · rw [k] at m; cases m
    have := (Bool.or_eq_true_iff.1 y).resolve_left s; rw [← k.2, show (setup i).further = some q from m] at this
    unfold Says.Further.fixesAt; split; exacts [this, rfl]
  have b e : (∃ pin, yes.line e = twinOf pin false (setup (twins.memberOf e)).schedules (twins.root e) (scrolls false (plans (twins.memberOf e)) (twins.plans e))) ∧
      ∃ t : Bound (setup (twins.memberOf e)) (plans (twins.memberOf e)) false, t.root = twins.root e ∧ t.plans = twins.plans e := by
    obtain ⟨_, _, _, _, _, _, read, run, is, u, v⟩ := yes.twinned e
    obtain ⟨B, d, k⟩ := lined_gives _ _ _ _ _ _ _ _ _ read (X := plans (twins.memberOf e)) run (by simp only [scrolls, u, v]; rfl)
    rw [is B d] at k; exact ⟨⟨_, k.1⟩, ⟨_, _, _, k.2.1, k.2.2.1, k.2.2.2⟩, rfl, rfl⟩
  obtain ⟨round, each⟩ := group_gives.1 yes.group
  have s : (fun i => (yes.stand i).seat) = seat := funext fun i => by obtain ⟨_, e⟩ := (a i).1; simp only [seat]; rw [e]; rfl
  have t e : (yes.line e).strap = strapOf (yes.line e).strap.plan false (setup (twins.memberOf e)).schedules (twins.root e) (scrolls false (plans (twins.memberOf e)) (twins.plans e)) ∧ (yes.line e).pairs = (twins.root e).pairs := by
    obtain ⟨_, u⟩ := (b e).1; rw [u]; exact ⟨rfl, rfl⟩
  have u : (List.ofFn fun e => ((twins.memberOf e : ℕ), (twins.rootOf e : ℕ), (yes.line e).strap)) = bonds := congrArg _ (funext fun e => congrArg (_, _, ·) (t e).1)
  have laid i : (yes.stand i).laid = hexDigest (reading (setup i).schedules (setup i).layout false) := by
    obtain ⟨_, x⟩ := (a i).1; rw [x]; exact (of_decide_eq_true (Proof.tie (setup i))).2 false
  rw [u] at round each; rw [s] at round
  refine ⟨⟨round, fun i => congrFun s i ▸ each i⟩, fun ⟨flat, apart⟩ => ?_, fun e => (b e).2⟩
  obtain ⟨each, pairs⟩ := group_gives (rooms := rooms) |>.2 flat
  exact ⟨⟨fun i j => apart ⟨i, rfl⟩ ⟨j, rfl⟩ ((laid i).symm.trans (((each j).2 i).trans (laid j))), fun i => (a i).2 (each i).1⟩, fun e => (t e).2.symm.trans ((pairs _ e (twins.makes _).symm).trans (t _).2)⟩
end Twins.Checked
theorem Bound.rows {setup base} (t : Bound setup base false) : ∃ rows : setup.Weights × setup.Safeguard → Rows, ∀ x, clip (t.root.half false).shape (rows x) = rows x ∧ Bond.Equal t.root.pairs x.1.1 (rows x) :=
  Classical.axiomOfChoice (r := fun (x : setup.Weights × setup.Safeguard) y => clip (t.root.half false).shape y = y ∧ Bond.Equal t.root.pairs x.1.1 y) fun x => (some_root t.planned).2 x.1.1

/-! ## Kits; a lone setup is a kit of one room -/

/-- **A group of kits.** Each has rooms with their plans and a budget. A master holds weights or a safeguard, of one kit or of several; kits on a master have its frame. -/
structure Group where
  (last masters : ℕ)
  kinds : Fin (last + 1) → ℕ → Bool
  sets : ∀ kit, Rooms (kinds kit)
  plans : ∀ kit, (sets kit).Room → Scrolls
  first : ∀ kit, (sets kit).Room → Bool
  budget : Fin (last + 1) → LinkBudget
  master : Fin (last + 1) → Bool → Fin masters
  owner : Fin masters → Fin (last + 1) × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j
  sides : ∀ kit guard, (owner (master kit guard)).2 = guard
  frames : ∀ i j guard, let frame kit := let T := ((sets kit).files 0).schedules; (bif guard then T.guard else T.model).frame; master i guard = master j guard → frame i = frame j
  twins : Twins (last + 1)
namespace Group
variable (G : Group)
/-- **The yeses**: klr room and roster on each kit, klr beside once on all kits (also with frames=any), klo seat on each room, klo plans on each twin, and klo group; budgets keep the printed counts. Without klo group's second yes, weights must exist. -/
structure Checked where
  lines : ∀ kit, (G.sets kit).Room → Line
  lined : ∀ kit room, ((G.sets kit).setup room).Lined (G.plans kit room) (G.first kit room) (lines kit room)
  roster : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))
  beside : let all := List.ofFn fun kit => (lines kit 0, (G.budget kit).links); Klp.Rooms.beside all ∨ besideAny all
  /-- With safeguards=own, each kit owns its safeguard's master. -/
  common : (∀ kit, kit = (G.owner (G.master kit true)).1) ∨ Klp.Rooms.common (List.ofFn fun kit => lines kit 0)
  seats : List Bond.Seat
  seated : ∀ kit, ∀ room ≠ 0, ∃ plans line, ((G.sets kit).setup room).Stood plans line ∧ line.seat ∈ seats
  rooted : G.twins.Checked (fun kit => (G.sets kit).setup 0) (fun kit => Klp.Rooms.wide (G.plans kit 0)) seats
  batches : ∀ kit, (G.budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)
  /-- Beside a twin, a copy keeps klo group's count, or klr's count less so many batches that they outweigh the twins. The second also holds for a site that is linked later. -/
  fewer : ∀ e, let kit := G.twins.memberOf e; (G.budget kit).batches ≤ rooted.served kit ∨ ∃ less ∈ Set.Icc 1 64, (lines kit 0).serves ≤ less * (rooted.served kit + 1) ∧ (G.budget kit).batches + less ≤ (lines kit 0).serves
  some : rooted.Level ∨ ∀ kit, Nonempty (G.sets kit).Weights
abbrev site (staff : ∀ kit, (G.sets kit).Staff) (kit : Fin (G.last + 1)) : Site := ⟨G.sets kit, (staff kit).asAsked, G.budget kit⟩
/-- The group as a ring (KL/FinalJoint). -/
abbrev ring (staff : ∀ kit, (G.sets kit).Staff) := fun alike (tie : ∀ e, Joined ((G.site staff (G.twins.memberOf e)).member.footing (Member.ownTables _)) false) same =>
  (⟨_, G.masters, G.site staff, G.master, G.owner, G.owns, alike, fun _ => Member.ownTables _, G.twins.roots, G.twins.count, G.twins.memberOf, G.twins.rootOf, fun _ => false, tie, G.twins.maker, G.twins.makes, same⟩ : Ring)
/-- Staff and twins have the group's plans, first rooms and roots. -/
def Runs (staff : ∀ kit, (G.sets kit).Staff) (tie : ∀ e, Joined ((G.site staff (G.twins.memberOf e)).member.footing (Member.ownTables _)) false) : Prop :=
  (∀ kit, (staff kit).plans = (fun room => Klp.Rooms.wide (G.plans kit room)) ∧ (staff kit).first = G.first kit) ∧ ∀ e, (tie e).root = G.twins.root e ∧ (tie e).plans = G.twins.plans e
/-- The kit that owns a kit's safeguard's master. -/
abbrev keeper (kit : Fin (G.last + 1)) := (G.owner (G.master kit true)).1
/-- As Beside.Common. -/
def Kept : Prop := ∀ kit, let other := G.keeper kit; let files kit := (G.sets kit).setup 0
  let asked kit := ((G.plans kit 0).fills.getD 0 {}).knows.filter (· ∉ (files kit).schedules.index.here.claims)
  kit = other ∨ ((files kit).schedules.guard = (files other).schedules.guard ∧ (files kit).schedules.index.onWord = (files other).schedules.index.onWord ∧ (files kit).meaning.Shaped = (files other).meaning.Shaped) ∧
    (files kit).schedules.index.reads = [] ∧ asked kit = asked other
/-- No two texts on the safeguards collide under BLAKE2b. -/
def Apart : Prop := let bytes kit := let files := (G.sets kit).setup 0; write (Klp.Rooms.second files.schedules files.layout (files.further.map (·.1)))
  ∀ i j, L (Hash.blake false (bytes i)) = L (Hash.blake false (bytes j)) → bytes i = bytes j
variable {G}
theorem keeper_keeper (kit) : G.keeper (G.keeper kit) = G.keeper kit := by
  have := G.owns (G.master kit true); rw [G.sides] at this; exact congrArg (G.owner · |>.1) this
theorem Kept.shared (kept : G.Kept) {staff : ∀ kit, (G.sets kit).Staff} (planned : ∀ kit, (staff kit).plans = fun room => Klp.Rooms.wide (G.plans kit room)) :
    (∃ s : ∀ kit, (G.sets kit).Safeguard, ∀ kit, (s kit).1 = (s (G.keeper kit)).1) ∧ ∀ s : ∀ kit, (G.sets kit).Safeguard, (∀ kit, (s kit).1 = (s (G.keeper kit)).1) → ∀ w : ∀ kit, (G.sets kit).Weights,
      ∃ tables : ∀ kit, (G.sets kit).Staff, ∀ kit, (tables kit).plans = (staff kit).plans ∧ ∀ string, ((tables kit).tables.load string (w kit, s kit)).2.1 = ((tables (G.keeper kit)).tables.load string (w _, s _)).2.1 := by
  let S i := ((G.sets i).setup 0).kernel; let o := G.keeper
  have alike i : ((S i).toPair.bare = (S (o i)).toPair.bare ∧ (S i).full = (S (o i)).full) ∧ (S i).Shaped = (S (o i)).Shaped := by
    obtain e | ⟨⟨g, x, s⟩, -⟩ := kept i; · rw [show o i = i from e.symm]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    have b : (S i).toPair.bare = (S (o i)).toPair.bare := (congrArg₂ (fun (h : Half) (I : Index) => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g x :)
    refine ⟨⟨b, ?_⟩, s⟩
    funext _ _; unfold Guarded.full; rw [b, show (S i).guard.shape = (S (o i)).guard.shape from congrArg Half.shape g]
  refine ⟨⟨fun i => let y := (staff (o i)).tables.blank; ⟨y.1, (congrArg (clip · _) (alike i).1.1).trans y.2.1, (congrFun (alike i).2 _).mpr y.2.2⟩, fun i => congrArg (fun j => (staff j).tables.blank.1) (keeper_keeper i).symm⟩, fun s same w => ?_⟩
  let rows kit string := ((staff kit).tables.load string (w kit, s kit)).2.1
  have each kit : ∃ T : (G.sets kit).Staff, T.plans = (staff kit).plans ∧ ∀ string, (T.tables.load string (w kit, s kit)).2.1 = rows (G.keeper kit) string := by
    obtain e | ⟨⟨-, x, -⟩, none, knows⟩ := kept kit; · exact ⟨staff kit, rfl, fun _ => by rw [← e]⟩
    have here : (S kit).index.here = (S (o kit)).index.here := (congrArg Index.here x :)
    have e string : (S kit).full (s kit).1 ((staff _).tables.index string (w _, s (o kit))) = rows (o kit) string := by rw [same]; exact congrFun₂ (alike kit).1.2 _ _
    obtain ⟨V, meets, loads⟩ := Rooms.Proof.loads (staff kit) (s kit) _ fun string σ u _ c m => Rooms.Proof.keeps (staff _) (w _, s (o kit)) string σ (u.trans (e string))
      (fun _ r => by rw [show (S (o kit)).index.reads = [] from (congrArg Index.reads x :).symm.trans none] at r; cases r) c (by
        rw [planned] at m ⊢
        by_cases u : c ∈ (S kit).index.here.claims; · exact List.mem_append_left _ (here ▸ u)
        exact List.mem_append_right _ (List.mem_of_mem_filter ((congrArg (c ∈ ·) knows).mp (List.mem_filter.2 ⟨(List.mem_append.1 m).resolve_left u, decide_eq_true u⟩))))
    exact ⟨{ staff kit with tables := V, meets }, rfl, fun string => (loads ..).trans (e string)⟩
  choose T a b using each
  exact ⟨T, fun kit => ⟨a kit, fun string => by rw [b, b, keeper_keeper]⟩⟩
theorem Checked.kept (yes : G.Checked) (apart : G.Apart) : G.Kept := fun i => by
  obtain own | common := yes.common; · exact .inl (own i)
  have line i := let ⟨_, _, _, _, a, b⟩ := yes.lined i 0; And.intro (room_side _ _ _ _ _ _ _ _ _ a.read b rfl).1 (room_second _ _ _ _ _ _ _ _ _ a.read (Final.Proof.settled a) b rfl)
  refine (eq_or_ne i _).imp_right fun ne => ?_
  have mem i : (yes.lines i 0, i.1) ∈ (List.ofFn fun kit => yes.lines kit 0).zipIdx := List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_ofFn ..).trans (dif_pos i.2))
  have under : G.master i true = G.master (G.keeper i) true := (G.owns _).symm.trans (congrArg _ (G.sides i true))
  obtain ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true common _ (mem i) _ (mem (G.keeper i)) (Fin.val_ne_of_ne ne) (decide_eq_true fun _ =>
    (congrArg (·.form.1.2.2.2) ((line i).1 true)).trans ((G.frames _ _ true under).trans (congrArg (·.form.1.2.2.2) ((line _).1 true)).symm))
  simp only [(line _).2.1, (line _).2.2, Option.some.injEq] at a b d
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  have u := Option.ite_none_right_eq_some.1 a; have v := Option.ite_none_right_eq_some.1 (b.symm.trans a)
  exact ⟨Final.Proof.shaped_eq (Option.some.inj (u.1.symm.trans ((congrArg Klp.Rooms.read (apart _ _ ((Option.some.inj u.2).trans (Option.some.inj v.2).symm))).trans v.1))), (congrArg (·.form.2.reads) ((line i).1 true)).symm.trans c, d⟩
theorem Checked.ring (yes : G.Checked) : ∃ staff alike tie same, G.Runs staff tie ∧
    let J := G.ring staff alike tie same; J.HasRoom ∧ J.AsAsked ∧ (yes.rooted.Level → J.Twins ∧ OneReading fun kit => (G.sets kit).setup 0) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, standIn.Quiet ∧ ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets), Ring.Rules x → Ring.Tied standIn) := by
  obtain ⟨⟨round, few⟩, flat, bound⟩ := yes.rooted.gives
  choose staff a _ using fun kit => (roomsChecker_givesStaff (G.sets kit) (plans := (G.plans kit ·)) (yes.lined kit) (yes.roster kit)).1 (yes.some.imp (fun k => (flat k).1.free kit 0) (· kit)) fun _ => []
  have planned kit : (staff kit).plans = (fun room => Klp.Rooms.wide (G.plans kit room)) := funext fun r => (Option.some.inj ((a kit).1 r)).symm
  have joined e : ∃ t : Joined ((G.site staff (G.twins.memberOf e)).member.footing (Member.ownTables _)) false, t.root = G.twins.root e ∧ t.plans = G.twins.plans e := by
    have := bound e; rw [← congrFun (planned _) 0] at this; obtain ⟨t, k⟩ := this; obtain ⟨rows, equal⟩ := t.rows
    exact ⟨{ t with rows, equal }, k⟩
  choose tie is using joined
  have both e : (tie e).both = scrolls false (Klp.Rooms.wide (G.plans (G.twins.memberOf e) 0)) (G.twins.plans e) := congrArg₂ _ (congrFun (planned _) 0) (is e).2
  have frame kit : (yes.lines kit 0).model.form.1.2.2.2 = ((G.sets kit).files 0).schedules.model.frame := let ⟨_, _, _, _, u, v⟩ := yes.lined kit 0; congrArg (·.form.1.2.2.2) ((room_side _ _ _ _ _ _ _ _ _ u.read v rfl).1 false)
  have lists : ∑ kit, ((G.budget kit).links + 1) ≤ 2 ^ 16 ∧ ∀ i c, ∃ (kits : List (Fin (G.last + 1))) (model : _ → Stack), ((∀ j, G.master j c = G.master i c → j ∈ kits) ∧ (c = false → model = (yes.lines · 0 |>.model))) ∧
      Klp.Rooms.beside (kits.map fun j => ({ yes.lines j 0 with model := model j }, (G.budget j).links)) := by
    obtain k | k := yes.beside
    · exact ⟨by simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using (of_decide_eq_true k).1, fun _ _ => ⟨List.finRange _, _, ⟨fun _ _ => List.mem_finRange _, fun _ => rfl⟩, List.ofFn_eq_map ▸ k⟩⟩
    obtain ⟨u, v⟩ := of_decide_eq_true k; replace u := u (yes.lines 0 0, (G.budget 0).links) (by rw [List.ofFn_succ]; rfl)
    refine ⟨by simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using (of_decide_eq_true u).1, fun i c => ?_⟩
    rw [List.ofFn_eq_map] at u v; cases c; swap
    · exact ⟨List.finRange _, _, ⟨fun _ _ => List.mem_finRange _, nofun⟩, by rwa [List.map_map] at u⟩
    replace v := v _ (List.mem_map_of_mem (List.mem_finRange i)); rw [List.filter_map] at v
    exact ⟨_, _, ⟨fun j e => List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ((frame j).trans ((G.frames j i false e).trans (frame i).symm))⟩, fun _ => rfl⟩, v⟩
  obtain ⟨alike, same, room⟩ := Ring.checked (G.site staff) G.master G.owner G.owns G.sides (G.frames · · true) (fun kit => ⟨yes.lined kit 0, (a kit).1 0⟩) yes.batches lists.1 lists.2
    (fun _ => Member.ownTables _) G.twins.memberOf G.twins.rootOf (fun _ => false) G.twins.maker G.twins.makes tie (yes.rooted.stand · |>.seat.pin) (yes.rooted.line · |>.strap.plan) (rooms := yes.seats)
    (fun kit r ne => by
      obtain ⟨_, x, ⟨_, _, _, _, _, _, read, run⟩, m⟩ := yes.seated kit r ne
      simp only [standing, Main.pinned, if_pos read.pinned, read.read.1, if_pos read.listed.2, Option.some.injEq] at run
      exact ⟨_, m, by rw [← run]; rfl⟩)
    (by simp only [Rooms.Staff.asAsked, planned, both, fun e => (is e).1]; exact round) fun e => by
      simp only [Rooms.Staff.asAsked, planned, both, fun e => (is e).1]
      exact (yes.fewer e).imp (·.trans (few _)) fun ⟨m, a, b, c⟩ => ⟨m, a, b.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (few _))), c⟩
  refine ⟨staff, alike, tie, same, ⟨fun kit => ⟨planned kit, (a kit).2.1⟩, is⟩, ?_⟩
  intro J
  have asked : J.AsAsked := fun _ _ _ _ _ => rfl
  have twins k : J.Twins := fun e => ⟨rfl, show (tie e).root.pairs = (tie _).root.pairs by rw [(is e).1, (is _).1]; exact (flat k).2 e⟩
  refine ⟨room, asked, fun k => ⟨twins k, (flat k).1⟩, fun | .inl k => Ring.quietStandIn (twins k) asked (OneReading.quiet (site := G.site staff) (flat k).1) | .inr ⟨total, _, _, ⟨rules⟩⟩ => ?_⟩
  obtain ⟨T, y, tied⟩ := Ring.standing asked rules
  exact ⟨T, y, fun i r f => absurd ((congrFun (a i).2.1 r).symm.trans f) (total i r), fun _ _ _ => tied⟩
/-- **4 and 5 for a group of kits beside common roots, behind the programs' yeses.** One view sees all first proofs, roots, twins, batches of all rooms, renewals and bit checks.
One simulator serves all providers on these plans, all weights, safeguards and rows of the roots, and all rules to fill the tables, fixed or drawn, also where clients show their files later.
The error is (copies + 1) turns / 2^156. Behind klo group's second yes (short of a collision) the stand-in has attention off, and all weights of kit 0 and all safeguards, one for each master, are served.
Without it there must be no first room, and anyone who serves stands in. Roots and twins are made at the start. -/
theorem servesBesideRoots [Lifetime] (yes : G.Checked) : ∃ staff alike tie same, G.Runs staff tie ∧
    let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Serves service error := HoldsInEveryRun (I := J.circle.interface) service J.circle.limits (Ring.Served x :) ∧ ZeroKnowledgeBy (Ring.simulator standIn :) service (Circle.leak x :) J.circle.limits error ∧
        ZeroKnowledgeLater (Ring.opening standIn).simulator service (Ring.picked x :) (Ring.verdictsIn x :) (Ring.scoreIn x :) J.circle.limits (error + 1 / 2 ^ 192)
      (∀ rules : Ring.Rules x, Serves rules.service J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.drawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  refine ⟨staff, alike, tie, same, is, ?_⟩
  intro J
  refine ⟨fun level apart => ((yes.kept apart).shared (is.1 · |>.1)).imp_right fun k w s common => ?_, fun some => ?_⟩
  · obtain ⟨twins, one⟩ := flat level; obtain ⟨all, e⟩ := one.spread 0 w; obtain ⟨T, shared⟩ := k s common all
    obtain ⟨o, x, a, b⟩ := Ring.servedAt twins asked (staff := T) (x := fun i => (all i, s i)) shared all fun i j => (e i).trans (e j).symm
    exact ⟨o, x, a, fun i => by rw [b]; exact ⟨e i, rfl⟩⟩
  obtain ⟨T, y, quiet, tied⟩ := stands some
  refine ⟨T, y, fun other x => ?_⟩
  have k rules := Ring.rulesServe (J := J.taking T) ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied other x rules) (other := ⟨other.provider, other.tables, other.rule⟩) (x := x)
  exact ⟨fun rules => (k rules).1 rules, fun n rules keys => (k (rules 0)).2 n rules keys⟩
end Group
/-- Five kits with 42 renewals each have 215 copies, and with 84 each 425. -/
theorem Ring.error_le [Lifetime] {J : Ring} : (J.copies < 256 → J.error ≤ Lifetime.turns / 2 ^ 148) ∧ (J.copies < 512 → J.error ≤ Lifetime.turns / 2 ^ 147) ∧ (J.copies < 1024 → J.error ≤ Lifetime.turns / 2 ^ 146) := by
  have k {n : ℕ} (few : J.copies < n) : J.error ≤ n * Lifetime.turns / 2 ^ 156 := by rw [Ring.error]; gcongr; exact_mod_cast few
  refine ⟨fun few => (k few).trans ?_, fun few => (k few).trans ?_, fun few => (k few).trans ?_⟩ <;> over_turns
end KL.Final
