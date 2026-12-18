-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeriveSound.lean: what Derive gives passes the indexer's check of the single theorems, and its commit keys follow their blocks. -/
import KL.Derive
import KL.ArchRoomsRuns
import KL.ArchRequestMet
import KL.PickedRooms
noncomputable section
namespace KL.Derive
open KL.Klv KL.Main KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup Files
open Keyed.OneSetup (Spec Par Pinned)
open Keyed.Rooms (PublicParameters)
open Dsl (bind_ok)
theorem need_ok {holds : Prop} [Decidable holds] {why u} : need holds why = .ok u ↔ holds := by unfold need; split <;> simp [*]
theorem some?_ok {α} {x : Option α} {why y} : some? x why = .ok y ↔ x = some y := by cases x <;> simp [some?]
theorem each_ok {n α} {f : Fin n → Except String α} {g} : each f = .ok g ↔ ∀ i, f i = .ok (g i) := by
  unfold each; split
  · rename_i all
    have k i y : (f i).toOption.get (all i) = y ↔ f i = .ok y := by have := all i; revert this; generalize_proofs a; revert a; cases f i <;> simp [Except.toOption]
    simp only [Except.ok.injEq, funext_iff, k]
  · rename_i all; exact ⟨nofun, fun k => absurd (fun i => by rw [k i]; rfl) all⟩
theorem then_ok {α β : Type} {a : Except String α} {f : α → Except String β} {y} : a >>= f = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := ⟨bind_ok, fun ⟨_, a, b⟩ => a ▸ b⟩
theorem headed {T model commitment} (h : Says.headed T model commitment) : let G := Says.generator T.model.frame
    (Says.front T.model.frame = "model".toUTF8.toList ++ Says.made commitment G ∧ Says.front T.guard.frame = "constraints, for ".toUTF8.toList ++ Says.digest model.toUTF8.toList ++ Says.made commitment G) ∧ plainIndexes T := by
  rw [Says.headed, decide_eq_true_eq] at h; exact h.2
namespace Program
variable {p : Program} {spec : Spec} {par : Par} {files : PublicFiles} {line : Klp.Rooms.Line}
abbrev Reads (p : Program) (files : PublicFiles) : Prop := files.Read p.pinned.pin p.texts (some p.statement) p.tokens ∧ files.Beside p.certificates p.oneTimeNames p.batchNames
theorem reads_iff : p.Reads files ↔ p.files = some files ∧ Entry.listed files.certificates files.schedules files.layout ∧ Entry.hashed p.texts files.schedules := by
  obtain ⟨⟨T, C, Y, a, b⟩, X, s⟩ := files
  refine ⟨fun ⟨r, e⟩ => ⟨?_, r.listed⟩, fun ⟨h, listed⟩ => ?_⟩
  · obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := e
    have k := r.stated; have y := r.read.2; have s := r.kind; dsimp only at k y s; subst s
    simp only [Program.files, r.read.1, y, Klp.settings]; split_ifs at k ⊢; · rw [k]; rfl
    rw [← k.2]; cases X; exacts [absurd rfl k.1, rfl]
  unfold Program.files at h; split at h; swap; · cases h
  obtain ⟨F, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  refine ⟨⟨rfl, parse_iff.2 ⟨‹_›, rfl⟩, .inr listed, ?_, rfl⟩, rfl, rfl, rfl⟩
  unfold Klp.settings at u; dsimp only; split_ifs at u ⊢; · exact (Option.some.inj u).symm
  obtain ⟨_, v, rfl⟩ := Option.map_eq_some_iff.1 u; exact ⟨nofun, v.symm⟩
/-- What the check of one program says. -/
structure Kept (p : Program) (spec : Spec) (par : Par) (files : PublicFiles) : Prop where
  reads : p.Reads files
  inputs : ∃ x ∈ Dsl.tiedKey p.pinned.pin p.texts p.statement spec par.text, p.tokens = x.tokens
  ready : ∃ R ∈ files.ahead (), Once.Proof.BatchFits files.schedules R ∧ (keptOf files.schedules R).formedOnce
structure Passes (p : Program) (spec : Spec) (par : Par) (files : PublicFiles) (line : Klp.Rooms.Line) : Prop extends p.Kept spec par files where
  lined : room p.certificates p.oneTimeNames p.batchNames p.plans p.first p.statement p.tokens p.pinned.pin p.texts = some line
theorem kept_iff : p.kept spec par = .ok files ↔ p.Kept spec par files := by
  simp only [kept, then_ok, need_ok, some?_ok, pure, Except.pure, Except.ok.injEq, exists_const]
  exact ⟨by rintro ⟨_, a, x, b, b', c, d, R, e, f, rfl⟩; exact ⟨reads_iff.2 ⟨a, c, d⟩, ⟨x, b, b'⟩, R, e, f⟩, fun ⟨a, ⟨x, b, b'⟩, R, e, f⟩ => have k := reads_iff.1 a; ⟨_, k.1, x, b, b', k.2.1, k.2.2, R, e, f, rfl⟩⟩
theorem check_iff : p.check spec par = .ok (files, line) ↔ p.Passes spec par files line := by
  simp only [check, then_ok, kept_iff, some?_ok, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, a, _, b, rfl, rfl⟩; exact ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, _, b, rfl, rfl⟩⟩
namespace Kept
variable (k : p.Kept spec par files)
include k
theorem accepted : files.Accepted := let ⟨_, e, _⟩ := k.ready; Option.isSome_of_mem e
abbrev setup : Setup := ⟨files, k.accepted, Final.Proof.listed _ k.reads.1.listed.1⟩
theorem tied : (Dsl.tiedKey p.pinned.pin p.texts p.statement spec par.text).isSome := let ⟨_, e, _⟩ := k.inputs; Option.isSome_of_mem e
theorem ties : ∃ x : Dsl.Inputs, x.Ties files.schedules files.layout p.statement ∧ x.Prepared spec par.text := let ⟨x, e, _⟩ := k.inputs; ⟨x, tiedKey_ties k.setup k.reads.1 e⟩
theorem plain : plainIndexes files.schedules := let ⟨_, tie, _⟩ := k.ties; let ⟨_, _, h⟩ := (Option.any_eq_true _ _).1 tie.headed; (headed h).2
theorem formed : files.FormedOnce ∧ files.Unlisted ∧ files.schedules.describe.length = 128 := by
  obtain ⟨_, e, a, b⟩ := k.ready
  have tied : firstTied p.texts files.schedules := by simpa [Entry.hashed, told, dbgTrace] using k.reads.1.listed.2
  have long := (of_decide_eq_true (Bool.and_eq_true_iff.1 tied).2).1; have f := Once.Proof.formed e a b
  exact ⟨f.1, f.2, (List.cons.inj (List.cons.inj (List.cons.inj long).2).2).1⟩
end Kept
namespace Passes
variable (k : p.Passes spec par files line)
include k
theorem run : room files.certificates files.oneTimeNames files.batchNames p.plans p.first p.statement p.tokens p.pinned.pin p.texts = some line := by
  obtain ⟨a, b, c⟩ := k.reads.2; rw [a, b, c]; exact k.lined
theorem made : line.length = files.schedules.terms.upTo (Says.rows files.schedules files.layout) ∧ line.plans.map (·.1) = some p.first ∧ Klp.roomy files.schedules files.layout := by
  have run := k.lined; have r := k.reads.1.read
  obtain e | ⟨-, T, e, u⟩ := pinned_eq none _ p.pinned.pin p.texts; · rw [room, e] at run; cases run
  obtain rfl : T = files.schedules := (Prod.mk.inj (Except.ok.inj (e.symm.trans r.1))).1
  rw [room, u, r.2] at run
  simp only [Option.map_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff, draft_eq, draft, Option.some.injEq] at run
  obtain ⟨_, -, _, -, ⟨-, -, -, roomy⟩, _, ⟨-, rfl⟩, rfl⟩ := run; exact ⟨rfl, rfl, roomy⟩
theorem length : line.length = files.schedules.terms.upTo (Says.rows files.schedules files.layout) := k.made.1
theorem total (h : line.plans.map (·.1) = some false) : ¬p.first := by simpa using k.made.2.1.symm.trans h
end Passes
end Program
namespace Description
variable {d : Description} {spec : Spec} {par : Par} {files : Fin (d.last + 1) → PublicFiles}
/-- What the check says. -/
structure Passes (d : Description) (spec : Spec) (par : Par) (files : Fin (d.last + 1) → PublicFiles) (lines : Fin (d.last + 1) → Klp.Rooms.Line) : Prop where
  each : ∀ i, (d.programs i).Passes spec par (files i) (lines i)
  roster : Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)
  same : ∀ i, shared (files i) = shared (files 0) ∧ ∀ part ∈ [none, some 0], d.part files i part = d.part files 0 part
  apart : ∀ i j, Apart (files i).schedules (files j).schedules
  covers : ∃ want ∈ wanted par.text, Klp.Rooms.covers (List.ofFn lines) want ∧ par.requests = want.1
  links : par.links ≤ min (lines 0).links (2 ^ 15)
theorem check_iff : d.check spec par = .ok files ↔ ∃ lines, d.Passes spec par files lines := by
  simp only [check, then_ok, need_ok, some?_ok, each_ok, pure, Except.pure, Except.ok.injEq, exists_const]
  exact ⟨by rintro ⟨all, a, b, c, e, w, f, g, h, rfl⟩; exact ⟨_, fun i => Program.check_iff.1 (a i), ⟨b.1, c⟩, b.2, e, ⟨w, f, g⟩, h⟩,
    fun ⟨lines, a, b, c, e, ⟨w, f, g⟩, h⟩ => ⟨fun i => (files i, lines i), fun i => Program.check_iff.2 (a i), ⟨b.1, c⟩, b.2, e, w, f, g, h, rfl⟩⟩
theorem room_eq (i) : PublicParameters.room ⟨d.planned files, spec, par⟩ i = files i := congrArg (PublicFiles.mk _ _) (dif_pos i.2)
namespace Passes
variable {lines} (k : d.Passes spec par files lines)
include k
theorem areRooms : PublicParameters.AreRooms ⟨d.planned files, spec, par⟩ := by
  obtain ⟨few, apart, -⟩ := (roster_eq (fun i => (k.each i).reads.1.read) (fun i => Final.Proof.settled (k.each i).reads.1) (fun i => (k.each i).lined) k.roster.1 fun i _ => congrArg write (k.same i).1).1
  exact ⟨fun i => room_eq i ▸ (k.each i).accepted, fun i => (k.each i).setup.listed, few, fun i j h => apart i j (h.elim (· ▸ List.prefix_rfl) And.right), fun i => (Final.Proof.alike_iff.2 (k.same i).1).1, fun i => (Final.Proof.alike_iff.2 (k.same i).1).2⟩
theorem setup_eq (i) : k.areRooms.rooms.setup i = (k.each i).setup := by
  have (a b : Setup) (e : a.toPublicFiles = b.toPublicFiles) : a = b := by cases a; cases b; cases e; rfl
  exact this _ _ (room_eq i)
theorem onePart (i part) : d.part files i part = d.part files 0 part := (k.same i).2 part (by rcases part with _ | ⟨_ | _, _⟩ <;> first | omega | simp)
theorem oneText : KL.Picked.Rooms.OneText ⟨d.planned files, spec, par⟩ := fun i => by
  have a := k.onePart i none; have b := k.onePart i (some 0)
  simp only [Description.part, commitPart, CommitPart.mk.injEq] at a b; rw [room_eq, room_eq]
  exact ⟨fun | 0, _ => a.1 | 1, _ => b.1, ⟨b.2.2.2.2.1, a.2.2.2.2.1⟩, funext fun | false => a.2.2.2.1 | true => b.2.2.2.1⟩
variable [Lifetime]
/-- The check of the single theorems passes, secrets exist, and each program has right and wrong requests. -/
theorem gives : let pp : PublicParameters := ⟨d.planned files, spec, par⟩
    KL.Picked.Rooms.Checked pp ∧ (Nonempty pp.Weights ∧ Nonempty pp.Safeguard) ∧ ∀ i, Arch.Met (Arch.Rooms.relation Arch.Rooms.alone pp) i (¬pp.first i) (pp.room i) ∧ Arch.Met (Arch.Rooms.relation Arch.Rooms.among pp) i (¬pp.first i) (pp.room i) := by
  intro pp
  let rooms := k.areRooms.rooms
  have tied i : let own := pp.pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec par.text).isSome := ⟨k.setup_eq i ▸ (k.each i).reads.1, (k.each i).tied⟩
  have some : (rooms.setup 0).Unfixed 0 ∨ Nonempty rooms.Weights := let ⟨_, e⟩ := Option.isSome_iff_exists.1 (tied 0).2; (tiedFiles_haveWeights _ (tied 0).1 _ (tiedKey_ties _ (tied 0).1 e).1).1
  have weights : Nonempty rooms.Weights := let ⟨staff, _⟩ := (roomsChecker_givesStaff rooms (first := pp.first) (fun i => ⟨_, _, _, _, (tied i).1, (k.each i).run⟩) k.roster).1 some fun _ => []; ⟨staff.tables.model.blank⟩
  obtain ⟨checked, a, -, c, z⟩ := Keyed.Rooms.checker_givesPasses rooms pp.pinned spec par.text tied (first := pp.first) (fun i => (k.each i).run) k.roster weights
  obtain rfl : pp.plans = checked := funext fun i => Option.some.inj (a i)
  obtain ⟨want, -, covers, n⟩ := k.covers
  have n' := (of_decide_eq_true covers).1; rw [← n] at n'
  have most := (n'.2 (lines 0) (by simp [List.ofFn_succ])).1
  obtain ⟨passes, z⟩ := z par.requests par.links n'.1 (most.trans (min_le_min_left _ Lifetime.least)) k.links
  have formed i := k.setup_eq i ▸ (show let s := (k.each i).setup; s.FormedOnce ∧ s.Unlisted ∧ s.schedules.describe.length = 128 from (k.each i).formed)
  refine ⟨⟨passes, ⟨rooms.formed_of (fun i => (k.each i).reads.1.named) (fun i => ⟨(formed i).1.1, (formed i).2.1, (formed i).2.2.trans (formed 0).2.2.symm⟩) k.apart, fun i => ⟨(formed i).1, funext fun g => ?_⟩⟩, fun i => (formed i).2.1⟩, ⟨weights, c⟩, fun i => ?_⟩
  · have e := (rooms.alike i).programs; cases g; exacts [congrArg Half.indexFrame e.1, congrArg Half.indexFrame e.2.1]
  obtain ⟨-, spot, m⟩ := z i
  have text w s : ∃ words reply, (pp.room i).WellFormed (0 :: words) reply := let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
  exact ⟨Arch.Proof.metInRoom passes.toAreRooms i id id (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨i, spot⟩, rfl, m.1 t x.score x.below fit⟩) text,
    Arch.Proof.metInRoom passes.toAreRooms i id id (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨i, spot⟩, rfl, (Keyed.AsRun.sameRelation.2 pp).2 _ _ (m.1 t x.score x.below fit)⟩) text⟩
end Passes
end Description
/-- **Equal commit files give one commit key.** -/
theorem key_ofPart {a b : Setup} {x y part part'} (same : commitPart x a part = commitPart y b part') : Arch.commitFiles a part = Arch.commitFiles b part' := by
  cases part <;> cases part' <;> simp only [commitPart, CommitPart.mk.injEq, Option.some.injEq, reduceCtorEq, and_false] at same
  · exact Arch.Proof.key_ext false ⟨same.2.1, same.2.2.1⟩ nofun ⟨fun _ => funext fun w => propext ⟨Arch.Proof.format same.2.2.2.1 (.inl fun _ _ _ => rfl) w, Arch.Proof.format same.2.2.2.1.symm (.inl fun _ _ _ => rfl) w⟩, nofun⟩
  obtain ⟨-, x, s⟩ := Final.Proof.shaped_eq same.2.2.2.2.2
  exact Arch.Proof.key_ext true ⟨same.2.1, same.2.2.1⟩ (fun _ => (congrArg Index.spare x :)) ⟨nofun, fun _ => s⟩
theorem block_part {spec par part spec' par' part'} (same : block spec par part = block spec' par' part') : part = part' := by
  have k := congrArg (·.constraints.isSome) same
  rcases part with _ | a <;> rcases part' with _ | b; exacts [rfl, (nomatch k), (nomatch k), congrArg some (Subsingleton.elim a b)]
namespace Generator
variable {G : Generator} {spec : Spec} {par : Par} {pp : PublicParameters}
theorem derive_iff : G.derive spec par = .ok pp ↔ ∃ d ∈ G.programs spec par, ∃ files lines, d.Passes spec par files lines ∧ (∀ part, d.part files 0 part = G.commit (block spec par part)) ∧ pp = ⟨d.planned files, spec, par⟩ := by
  simp only [derive, then_ok, need_ok, some?_ok, Description.check_iff, pure, Except.pure, Except.ok.injEq, exists_const]
  exact ⟨fun ⟨d, a, files, ⟨lines, b⟩, c, e, f⟩ => ⟨d, a, files, lines, b, fun | none => c | some 0 => e, f.symm⟩, fun ⟨d, a, files, lines, b, c, f⟩ => ⟨d, a, files, ⟨lines, b⟩, c _, c _, f.symm⟩⟩
theorem planned_eq (ok : G.derive spec par = .ok pp) : G.planner.derive spec par = pp := by
  obtain ⟨_, -, _, _, -, -, rfl⟩ := derive_iff.1 ok; simp only [Keyed.Rooms.Planner.derive, planner, ok]
theorem Accepts.requests (yes : G.Accepts spec par) (part) : par.requests ≤ (block spec par part).proofs := by
  obtain ⟨_, ok⟩ := yes; obtain ⟨_, -, _, _, k, -⟩ := derive_iff.1 ok; obtain ⟨_, a, -, b⟩ := k.covers; obtain ⟨x, -, y⟩ := (k.each 0).ties
  obtain ⟨_, r, -⟩ := (Dsl.Inputs.prepared_iff x).1 y; obtain ⟨_, u, v, -⟩ := y
  simp only [wanted, v, Except.toOption, Option.map_some, Option.mem_def, Option.some.injEq] at a
  simp only [block, Dsl.readTied, u, v, b, ← a]; split; exacts [le_rfl, min_le_right ..]
variable [Lifetime]
theorem checked (ok : G.derive spec par = .ok pp) : KL.Picked.Rooms.Checked pp := let ⟨_, _, _, _, k, _, e⟩ := derive_iff.1 ok; e ▸ k.gives.1
theorem accepts_of (passes : (G.planner.derive spec par).Passes) : G.Accepts spec par := by
  unfold Accepts; cases e : G.derive spec par; swap; · exact ⟨_, rfl⟩
  simp only [Keyed.Rooms.Planner.derive, planner, e] at passes
  exact absurd (congrArg ByteArray.size (Quick.Run.L_inj (passes.stated 0).read.pinned)) (by simp [nothing])
/-- **There are keys just if Derive gives no error.** -/
theorem accepts_iff : G.Accepts spec par ↔ Keyed.Once.Rooms.Passes (G.planner.derive spec par) :=
  ⟨fun ⟨_, ok⟩ => planned_eq ok ▸ ⟨(checked ok).toPasses, (checked ok).formed⟩, fun passes => accepts_of passes.toPasses⟩
theorem accepts_eq (G : Generator) : G.Accepts = fun spec par => Keyed.Once.Rooms.Passes (G.planner.derive spec par) := funext₂ fun _ _ => propext accepts_iff
omit [Lifetime] in
theorem part_eq (ok : G.derive spec par = .ok pp) (i part) : commitPart (pp.pinned i) (pp.room i) part = G.commit (block spec par part) := by
  obtain ⟨_, -, _, _, k, c, rfl⟩ := derive_iff.1 ok; rw [Description.room_eq]; exact (k.onePart i part).trans (c part)
/-- **Every generator is split.** -/
theorem split (G : Generator) : Arch.OfRooms.Split G.planner block := by
  classical
  let Has b (x : Setup × Part) := ∃ own, commitPart own x.1 x.2 = G.commit b
  refine ⟨fun b => if some : ∃ x, Has b x then Arch.commitFiles some.choose.1 some.choose.2 else Arch.commitFiles ⟨nothing.files 0, none, false⟩ none, fun spec par passes part => ?_⟩
  obtain ⟨pp, ok⟩ := accepts_iff.2 passes
  have e : Has (block spec par part) (passes.rooms.setup 0, part) := by obtain rfl := planned_eq ok; exact ⟨_, part_eq ok 0 part⟩
  have some : ∃ x, Has (block spec par part) x := ⟨_, e⟩
  dsimp only; rw [dif_pos some]; exact key_ofPart (a := passes.rooms.setup 0) (e.choose_spec.trans some.choose_spec.choose_spec.symm)
end Generator
end KL.Derive
