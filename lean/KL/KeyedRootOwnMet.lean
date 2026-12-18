-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootOwnMet.lean: the programs' yeses on a group of kits under one root give the check of KL/KeyedRootOwn. After KL/KeyedRootChecked and KeyedGRootMet. -/
import KL.KeyedRootOwn
import KL.KeyedGRootMet
import KL.KeyedInOrderRooms
noncomputable section
namespace KL.Keyed.OwnRoot
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Final FlashProve FlashProve.Compiler VerifiableInference Klp.Rooms
open OneSetup (Pinned)
open UnderRoot (Guards ringOf)
open scoped ENNReal Classical
variable [Lifetime]
/-- The public parameters of a group, with its kits' budgets. -/
def ofGroup (G : Group) (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count) (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String) (turns : ℕ) : PublicParameters :=
  ⟨⟨⟨G.last, guards.count, fun kit => let rooms := G.sets kit; ⟨rooms.last, G.kinds kit, pinned kit, rooms.files, rooms.further, fun room => Klp.Rooms.wide (G.plans kit room), G.first kit⟩, guards.of, guards.keeper⟩,
    G.masters, G.master, G.owner, G.twins, root, twinOf⟩, List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, (G.budget kit).batches, (G.budget kit).links⟩, turns⟩
set_option maxHeartbeats 800000 in
theorem Proof.checkers_givePasses {G : Group} (yes : G.Checked) (level : yes.rooted.Level) (apart : G.Apart) (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count)
    (twins : (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ ∀ e, G.twins.rootOf e = root) (all : ∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit)))
    (noCollision : let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, hexDigest (bytes kit) = hexDigest (bytes 0) → bytes kit = bytes 0)
    (frame : ∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame)
    (kept : Sets.Kept G.sets ∧ ∀ under : Sets.UnderRoot G.sets, (∀ kit, under.room kit = 0 ∧ under.root kit = G.twins.root (twinOf kit)) → under.Kept) (formed : Sets.AllFormedOnce G.sets) (bare : ∀ kit, (G.twins.root (twinOf kit)).papers.guard.part.near = none)
    (few : ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35)
    (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i))
    {turns : ℕ} (counts : (∀ kit, 1 ≤ (G.budget kit).batches) ∧ 1 ≤ turns ∧ turns ≤ Lifetime.turns) :
    let pp := ofGroup G guards root twinOf pinned spec parameters turns
    pp.Passes (∑ kit, ((G.budget kit).links + 1)) ∧ (Nonempty pp.kits.Safeguards ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.kits.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.kits.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬G.first kit i → pp.kits.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.kits.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request := by
  intro pp; let requests kit := (G.budget kit).batches; let links kit := (G.budget kit).links
  obtain ⟨staff₀, alike₀, tie₀, -, -, room₀, -⟩ := yes.ring
  obtain ⟨reading, pairs⟩ := yes.rooted.gives.2.1 level
  obtain ⟨w, e⟩ := reading.spread 0 (staff₀ 0).tables.model.blank
  have one : Sets.OneFrame G.sets := ⟨frame, fun kit _ => reading.read 0 kit, fun kit other v => (reading.spread kit v).elim fun a k => ⟨a other, k other⟩⟩
  choose checked planned _ _ each using fun kit => Rooms.checker_givesPasses (G.sets kit) (pinned kit) (spec kit) (parameters kit) (fun i => (read kit i).1) (fun i => (read kit i).2) (yes.roster kit) ⟨w kit⟩
  obtain rfl : checked = fun kit room => Klp.Rooms.wide (G.plans kit room) := funext₂ fun kit i => (Option.some.inj (planned kit i)).symm
  have few' kit : requests kit ≤ min (yes.lines kit 0).serves (2 ^ 15) := yes.batches kit
  have linked kit : links kit ≤ min (yes.lines kit 0).links (2 ^ 15) := by
    have m : (yes.lines kit 0, (G.budget kit).links) ∈ List.ofFn fun kit => (yes.lines kit 0, (G.budget kit).links) := List.mem_ofFn.2 ⟨kit, rfl⟩
    obtain k | k := yes.beside; · exact ((of_decide_eq_true k).2 _ m).1
    exact ((of_decide_eq_true ((of_decide_eq_true k).2 _ m)).2 _ (List.mem_filter.2 ⟨m, decide_eq_true rfl⟩)).1
  replace each kit := each kit (requests kit) (links kit) (counts.1 kit) (le_min (le_min_iff.1 (few' kit)).1 ((le_min_iff.1 (few' kit)).2.trans (by have := Lifetime.least; omega))) (linked kit)
  have e' (kit : Fin (G.last + 1)) : pp.kits.kit kit = ⟨⟨_, G.kinds kit, pinned kit, (G.sets kit).files, (G.sets kit).further, fun room => Klp.Rooms.wide (G.plans kit room), G.first kit⟩, spec kit, parameters kit, requests kit, links kit⟩ := by
    have at' {α : Type} {d : α} (f : Fin (G.last + 1) → α) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
    exact congrArg₂ (fun a b => (⟨_, a, b⟩ : Rooms.PublicParameters)) (at' spec) (at' fun kit => (⟨parameters kit, requests kit, links kit⟩ : OneSetup.Par))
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
  have budget kit : G.budget kit = ⟨(pp.kits.kit kit).par.links, (pp.kits.kit kit).par.requests⟩ := by rw [show (pp.kits.kit kit).par = _ from congrArg (·.par) (e' kit)]
  let H : Group := { G with budget kit := ⟨(pp.kits.kit kit).par.links, (pp.kits.kit kit).par.requests⟩ }
  have yes' : H.Checked := { yes with
    beside := by have := yes.beside; simp only [budget] at this; exact this
    batches kit := by have := yes.batches kit; rwa [budget] at this
    fewer e := by have := yes.fewer e; simp only [budget] at this; exact this }
  let tie e : Final.Joined ((H.site staff (G.twins.memberOf e)).member.footing (Member.ownTables _)) false := { joined.bound e with rows := (joined.bound e).rows.choose, equal := (joined.bound e).rows.choose_spec }
  obtain ⟨alike, same, room⟩ := ringOf yes' staff tie ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have framed kit : (G.twins.root (twinOf kit)).papers.guard.frame = (G.twins.root (G.twins.maker root)).papers.guard.frame := twins.2 (twinOf kit) ▸ congrArg (·.1.frame) (same (twinOf kit)).2
  have twinned : pp.AreTwins := ⟨joined, fun e => (same e).2, twins.1, twins.2, pairs, fun kit => ⟨all kit, (framed kit).trans (framed 0).symm, noCollision kit⟩⟩
  have common : are.beside.Common := fun kit => (congrArg (fun other => let files kit := (G.sets kit).setup 0; let asked kit := ((G.plans kit 0).fills.getD 0 {}).knows.filter (· ∉ (files kit).schedules.index.here.claims)
    kit = other ∨ ((files kit).schedules.guard = (files other).schedules.guard ∧ (files kit).schedules.index.onWord = (files other).schedules.index.onWord ∧ (files kit).meaning.Shaped = (files other).meaning.Shaped) ∧
      (files kit).schedules.index.reads = [] ∧ asked kit = asked other) (guards.owned kit)).mp (yes.kept apart kit)
  have room' : (twinned.tree fun _ => Member.ownTables _).ring.HasRoom := room
  refine ⟨⟨twinned, ⟨List.length_ofFn, List.length_ofFn⟩, one, kept.1, common, room', kept.2 _ fun _ => ⟨rfl, rfl⟩, formed, bare, few.1, counts.2, few.2, (Finset.sum_congr rfl fun kit _ => by rw [budget]).le⟩,
    ⟨⟨(Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s.1 kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
theorem Proof.passes_ofPrograms : ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ klo : Fin (G.last + 1) → UnderRoot.Pinned.Given, (∀ kit, (klo kit).Yes (pinned kit 0) ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit, (∃ i, x ∈ Bridge.Tie.digested (pinned kit i).texts ((G.sets kit).files i).schedules ((G.sets kit).files i).layout) ∨
      x ∈ [1, 2].flatMap (Compiler.asks blake2b <| Bridge.Tie.firstDigest (klo kit).texts ((G.twins.root (twinOf kit)).on ((G.sets kit).setup 0).schedules false) ·)} →
    ∀ {turns : ℕ}, (∀ kit, 1 ≤ (G.budget kit).batches) ∧ 1 ≤ turns ∧ turns ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters turns
    (∃ passes : pp.Passes (∑ kit, ((G.budget kit).links + 1)), ∀ kit, InOrder.Rostered (passes.each kit).toAreRooms) ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request := by
  intro G yes level apart guards root twinOf twins noCollision frame sealed alike apart' few pinned spec parameters read klo said hashed turns counts pp
  have k kit := UnderRoot.Pinned.Proof.ofKlo (said kit) (read kit 0).1.1
  have kept : Sets.Kept G.sets := ⟨fun kit i => (pinned kit i).texts, fun kit i => ⟨_, _, _, (read kit i).1.1⟩, hashed.mono fun _ m => let ⟨kit, i, m⟩ := Set.mem_ofPred.1 m; Set.mem_ofPred.2 ⟨kit, .inl ⟨i, m⟩⟩⟩
  obtain ⟨passes, ⟨some, total⟩, each⟩ := Proof.checkers_givePasses yes level apart guards root twinOf twins (k · |>.1) noCollision frame ⟨kept, by
    rintro ⟨rooms, roots, taken, one⟩ is
    obtain rfl : rooms = fun _ => 0 := funext fun kit => (is kit).1
    obtain rfl : roots = fun kit => G.twins.root (twinOf kit) := funext fun kit => (is kit).2
    exact ⟨fun kit => (pinned kit 0).texts, fun kit => (klo kit).texts, fun kit => ⟨⟨_, _, _, (read kit 0).1.1⟩, (k kit).2.2⟩, hashed.mono fun _ m => let ⟨kit, m⟩ := Set.mem_ofPred.1 m; Set.mem_ofPred.2 ⟨kit, (List.mem_append.1 m).imp_left fun m => ⟨0, m⟩⟩⟩⟩
    (kept.formedOnce alike apart' sealed) (k · |>.2.1) few pinned spec parameters read counts
  have both := rowsAndWeights passes.toAreTwins
  refine ⟨⟨passes, fun kit => ⟨⟨fun i => .some (G.plans kit i), yes.lines kit, yes.lined kit, yes.roster kit⟩⟩⟩, ⟨⟨passes.weights.elim fun w => ⟨(both.2 w).choose⟩, some⟩, total⟩, fun kit i => (each kit i).imp fun places k => ⟨k.1, fun rows s => ?_⟩⟩
  obtain ⟨w, of⟩ := both.1 rows; have same := holds_atWeights passes.toAreTwins of
  obtain ⟨right, request, a, b, wrong⟩ := k.2 w s
  exact ⟨fun c => (right c).imp fun _ y => ⟨y.1, (same ..).2 y.2.1, y.2.2⟩, request, a, b, mt (same ..).1 wrong⟩
end KL.Keyed.OwnRoot
