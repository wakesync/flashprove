-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootMet.lean: klo keep and klo seal on each kit's twin give what the check of KL/KeyedOnceRootPlanned asks of root and twins. -/
import KL.KeyedGRootScheme
noncomputable section
namespace KL.Keyed.UnderRoot.Pinned.Proof
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme CheatsAtMost)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open SeveralKits (Par)
open Quick.Run (L)
open scoped ENNReal Classical
attribute [local irreducible] readKept writeKept Entry.noteOf Hash.blake in
/-- The root lists all tensors and has no index, and klo read it from these texts. -/
theorem ofKlo {x : Given} {room : Pinned} {setup : Setup} {R : Bond.Root} (yes : x.Yes room setup R) (read : setup.Read room.pin room.texts (some room.statement) room.tokens) :
    ListsAll setup R ∧ R.papers.guard.part.near = none ∧ Main.papers x.texts = .ok (R.papers, true) ∧ Listed.listed (R.on setup.schedules false) R.proofs ∧ Bond.hashed false x.texts setup.schedules R := by
  obtain ⟨is, keeps, seals, named⟩ := yes
  obtain ⟨keeps, B, d, -, note, -, bare, -⟩ := Bond.keepTold_eq _ _ _ _ _ _ _ keeps
  obtain ⟨_, -, -, _, -, -, -, same⟩ := Bond.sealing_some seals
  have e : R.papers = B := by rw [← is B d]; rfl
  rw [is B d, ← same] at note
  refine ⟨named.imp_left fun y alone => (by rw [y, alone] at note; cases note), e ▸ bare, e ▸ d, ?_⟩
  unfold Bond.keep at keeps
  obtain u | ⟨-, -, T', B', b, d', -, -, ⟨-, k⟩, -⟩ := Bond.onTexts_eq false (some room.statement) room.tokens R.proofs room.pin x.pin room.texts x.texts none _
  · cases u.symm.trans keeps
  cases d.symm.trans d'; cases read.read.1.symm.trans b
  rwa [is B d] at k
variable [Lifetime] {copies : ℕ}
open Klp.Rooms in
theorem notEmpty : Nonempty (Rule copies) ∧ ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ klo : Fin (G.last + 1) → Given, (∀ kit, (klo kit).Yes (pinned kit 0) ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit, (∃ i, x ∈ Bridge.Tie.digested (pinned kit i).texts ((G.sets kit).files i).schedules ((G.sets kit).files i).layout) ∨
      x ∈ [1, 2].flatMap (Compiler.asks blake2b <| Bridge.Tie.firstDigest (klo kit).texts ((G.twins.root (twinOf kit)).on ((G.sets kit).setup 0).schedules false) ·)} →
    ∀ {requests links turns : ℕ}, (∀ kit, G.budget kit = ⟨links, requests⟩) → 1 ≤ requests ∧ requests ≤ turns ∧ turns * (G.last + 1) ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters requests links turns
    Once.Passes ((G.last + 1) * (links + 1)) pp ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request := by
  refine ⟨rulesExist, fun {G} yes level apart guards root twinOf twins noCollision frame sealed alike apart' few pinned spec parameters read klo said hashed _ _ _ budget counts => ?_⟩
  have k kit := ofKlo (said kit) (read kit 0).1.1
  refine (Once.notEmpty_underRoot (copies := 0)).2 yes level apart guards root twinOf twins (k · |>.1) noCollision frame ⟨⟨fun kit i => (pinned kit i).texts, fun kit i => ⟨_, _, _, (read kit i).1.1⟩, hashed.mono fun _ m => let ⟨kit, i, m⟩ := Set.mem_ofPred.1 m; Set.mem_ofPred.2 ⟨kit, .inl ⟨i, m⟩⟩⟩, ?_⟩
    sealed alike apart' (k · |>.2.1) few pinned spec parameters read budget counts
  rintro ⟨rooms, roots, taken, one⟩ is
  obtain rfl : rooms = fun _ => 0 := funext fun kit => (is kit).1
  obtain rfl : roots = fun kit => G.twins.root (twinOf kit) := funext fun kit => (is kit).2
  exact ⟨fun kit => (pinned kit 0).texts, fun kit => (klo kit).texts, fun kit => ⟨⟨_, _, _, (read kit 0).1.1⟩, (k kit).2.2⟩, hashed.mono fun _ m => let ⟨kit, m⟩ := Set.mem_ofPred.1 m; Set.mem_ofPred.2 ⟨kit, (List.mem_append.1 m).imp_left fun m => ⟨0, m⟩⟩⟩
end KL.Keyed.UnderRoot.Pinned.Proof
