-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootChecked.lean: if the programs accept a group of kits under one root, the check of KL/KeyedRootPlanned holds. After KL/FinalTwinGroup (Checked.ring) and KL/KeyedKits. -/
import KL.KeyedRootPlanned
import KL.FinalGroupTies
import KL.FinalKeptFormed
noncomputable section
namespace KL.Keyed.UnderRoot
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Final FlashProve FlashProve.Compiler VerifiableInference Klp.Rooms
open OneSetup (Pinned)
open scoped ENNReal Classical
/-- If the programs accept the group, any staff and twins on its plans are a ring with room. -/
theorem ringOf {G : Group} (yes : G.Checked) (staff : ∀ kit, (G.sets kit).Staff) (tie) (runs : G.Runs staff tie) : ∃ alike same, (G.ring staff alike tie same).HasRoom := by
  obtain ⟨⟨round, few⟩, -⟩ := yes.rooted.gives
  have planned kit := (runs.1 kit).1; have is := runs.2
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
  exact Ring.checked (G.site staff) G.master G.owner G.owns G.sides (G.frames · · true) (fun kit => ⟨yes.lined kit 0, congrArg some (congrFun (planned kit) 0).symm⟩) yes.batches lists.1 lists.2
    (fun _ => Member.ownTables _) G.twins.memberOf G.twins.rootOf (fun _ => false) G.twins.maker G.twins.makes tie (yes.rooted.stand · |>.seat.pin) (yes.rooted.line · |>.strap.plan) (rooms := yes.seats)
    (fun kit r ne => by
      obtain ⟨_, x, ⟨_, _, _, _, _, _, read, run⟩, m⟩ := yes.seated kit r ne
      simp only [standing, Main.pinned, if_pos read.pinned, read.read.1, if_pos read.listed.2, Option.some.injEq] at run
      exact ⟨_, m, by rw [← run]; rfl⟩)
    (by simp only [Rooms.Staff.asAsked, planned, both, fun e => (is e).1]; exact round) fun e => by
      simp only [Rooms.Staff.asAsked, planned, both, fun e => (is e).1]
      exact (yes.fewer e).imp (·.trans (few _)) fun ⟨m, a, b, c⟩ => ⟨m, a, b.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (few _))), c⟩
/-- The masters of a group's safeguards, as a list. -/
structure Guards (G : Group) where
  count : ℕ
  of : Fin (G.last + 1) → Fin count
  keeper : Fin count → Fin (G.last + 1)
  keeps : ∀ j, of (keeper j) = j
  owned : ∀ kit, G.keeper kit = keeper (of kit)
variable [Lifetime]
/-- The public parameters of a group. -/
def ofGroup (G : Group) (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count) (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String) (requests links turns : ℕ) : PublicParameters :=
  ⟨⟨⟨G.last, guards.count, fun kit => let rooms := G.sets kit; ⟨rooms.last, G.kinds kit, pinned kit, rooms.files, rooms.further, fun room => Klp.Rooms.wide (G.plans kit room), G.first kit⟩, guards.of, guards.keeper⟩,
    G.masters, G.master, G.owner, G.twins, root, twinOf⟩, List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
set_option maxHeartbeats 800000 in
theorem checkers_givePasses {G : Group} (yes : G.Checked) (level : yes.rooted.Level) (apart : G.Apart) (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count)
    (twins : (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ ∀ e, G.twins.rootOf e = root) (all : ∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit)))
    (noCollision : let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, hexDigest (bytes kit) = hexDigest (bytes 0) → bytes kit = bytes 0)
    (frame : ∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame)
    (kept : Sets.Kept G.sets ∧ ∀ under : Sets.UnderRoot G.sets, (∀ kit, under.room kit = 0 ∧ under.root kit = G.twins.root (twinOf kit)) → under.Kept) (sealed : ∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAs build)
    (few : ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 36)
    (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i))
    {requests links turns : ℕ} (budget : ∀ kit, G.budget kit = ⟨links, requests⟩) (counts : 1 ≤ requests ∧ requests ≤ turns ∧ turns * (G.last + 1) ≤ Lifetime.turns) :
    let pp := ofGroup G guards root twinOf pinned spec parameters requests links turns
    pp.Passes ((G.last + 1) * (links + 1)) ∧ (Nonempty pp.kits.Safeguards ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.kits.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.kits.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬G.first kit i → pp.kits.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.kits.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request := by
  intro pp
  obtain ⟨staff₀, alike₀, tie₀, -, -, room₀, -⟩ := yes.ring
  obtain ⟨reading, pairs⟩ := yes.rooted.gives.2.1 level
  obtain ⟨w, e⟩ := reading.spread 0 (staff₀ 0).tables.model.blank
  have one : Sets.OneFrame G.sets := ⟨frame, fun kit _ => reading.read 0 kit, fun kit other v => (reading.spread kit v).elim fun a k => ⟨a other, k other⟩⟩
  choose checked planned _ _ each using fun kit => Rooms.checker_givesPasses (G.sets kit) (pinned kit) (spec kit) (parameters kit) (fun i => (read kit i).1) (fun i => (read kit i).2) (yes.roster kit) ⟨w kit⟩
  obtain rfl : checked = fun kit room => Klp.Rooms.wide (G.plans kit room) := funext₂ fun kit i => (Option.some.inj (planned kit i)).symm
  have few' kit : requests ≤ min (yes.lines kit 0).serves (2 ^ 15) := by have := yes.batches kit; rwa [budget] at this
  have linked kit : links ≤ min (yes.lines kit 0).links (2 ^ 15) := by
    have m : (yes.lines kit 0, (G.budget kit).links) ∈ List.ofFn fun kit => (yes.lines kit 0, (G.budget kit).links) := List.mem_ofFn.2 ⟨kit, rfl⟩
    rw [← show (G.budget kit).links = links from congrArg (·.links) (budget kit)]
    obtain k | k := yes.beside; · exact ((of_decide_eq_true k).2 _ m).1
    exact ((of_decide_eq_true ((of_decide_eq_true k).2 _ m)).2 _ (List.mem_filter.2 ⟨m, decide_eq_true rfl⟩)).1
  replace each kit := each kit requests links counts.1 (le_min (le_min_iff.1 (few' kit)).1 ((le_min_iff.1 (few' kit)).2.trans (by have := Lifetime.least; omega))) (linked kit)
  have e' (kit : Fin (G.last + 1)) : pp.kits.kit kit = ⟨⟨_, G.kinds kit, pinned kit, (G.sets kit).files, (G.sets kit).further, fun room => Klp.Rooms.wide (G.plans kit room), G.first kit⟩, spec kit, parameters kit, requests, links⟩ := by
    have at' {α : Type} {d : α} (f : Fin (G.last + 1) → α) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
    exact congrArg₂ (fun a b => (⟨_, a, b, requests, links⟩ : Rooms.PublicParameters)) (at' spec) (at' parameters)
  have passes kit : (pp.kits.kit kit).Passes := e' kit ▸ (each kit).1
  have staffed : pp.kits.Staffed := ⟨passes, ⟨⟨w, fun kit => (e kit).trans (e 0).symm⟩⟩⟩
  have stamp kit : (staffed.site kit).stamp false = (staffed.site 0).stamp false := by
    obtain ⟨⟨a, b, c, -⟩, -⟩ := Layout.bytes_apart (reading.read kit 0)
    exact Prod.ext a (Prod.ext b (Prod.ext c (frame kit)))
  have are : pp.kits.AreKits := ⟨staffed, guards.keeps, fun kit => have k := (alike₀ kit true).2; ⟨stamp kit, (congrArg (fun j => (staffed.site kit).stamp true = (staffed.site j).stamp true) (guards.owned kit)).mp k.1,
    (congrArg (fun j => (staffed.site kit).papers.index.onWord = (staffed.site j).papers.index.onWord) (guards.owned kit)).mp (k.2 rfl)⟩⟩
  have joined : pp.AreJoined := ⟨are, G.owns, alike₀, guards.owned, fun e => by
    obtain ⟨_, _, _, _, _, _, read, run, is, u, v⟩ := yes.rooted.twinned e
    obtain ⟨B, d, k⟩ := lined_gives _ _ _ _ _ _ _ _ _ read (X := Klp.Rooms.wide (G.plans (G.twins.memberOf e) 0)) run (by simp only [scrolls, u, v]; rfl)
    rw [is B d] at k; exact k.2⟩
  let staff kit : (G.sets kit).Staff := (passes kit).staff (staffed.weights.map (·.1 kit))
  let H : Group := { G with budget _ := ⟨links, requests⟩ }
  have yes' : H.Checked := { yes with
    beside := by have := yes.beside; simp only [budget] at this; exact this
    batches := few'
    fewer e := by have := yes.fewer e; simp only [budget] at this; exact this }
  let tie e : Final.Joined ((H.site staff (G.twins.memberOf e)).member.footing (Member.ownTables _)) false := { joined.bound e with rows := (joined.bound e).rows.choose, equal := (joined.bound e).rows.choose_spec }
  obtain ⟨alike, same, room⟩ := ringOf yes' staff tie ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have framed kit : (G.twins.root (twinOf kit)).papers.guard.frame = (G.twins.root (G.twins.maker root)).papers.guard.frame := twins.2 (twinOf kit) ▸ congrArg (·.1.frame) (same (twinOf kit)).2
  have twinned : pp.AreTwins := ⟨joined, fun e => (same e).2, twins.1, twins.2, pairs, fun kit => ⟨all kit, (framed kit).trans (framed 0).symm, noCollision kit⟩⟩
  have common : are.beside.Common := fun kit => (congrArg (fun other => let files kit := (G.sets kit).setup 0; let asked kit := ((G.plans kit 0).fills.getD 0 {}).knows.filter (· ∉ (files kit).schedules.index.here.claims)
    kit = other ∨ ((files kit).schedules.guard = (files other).schedules.guard ∧ (files kit).schedules.index.onWord = (files other).schedules.index.onWord ∧ (files kit).meaning.Shaped = (files other).meaning.Shaped) ∧
      (files kit).schedules.index.reads = [] ∧ asked kit = asked other) (guards.owned kit)).mp (yes.kept apart kit)
  have room' : (twinned.tree fun _ => Member.ownTables _).ring.HasRoom := room
  refine ⟨⟨twinned, ⟨List.length_ofFn, List.length_ofFn⟩, one, kept.1, common, room', kept.2 _ fun _ => ⟨rfl, rfl⟩, kept.1.formed sealed, few.1, counts.2, few.2, le_rfl⟩,
    ⟨⟨(Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s.1 kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
end KL.Keyed.UnderRoot
