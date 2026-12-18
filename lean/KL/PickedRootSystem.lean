-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootSystem.lean: the kits under one pinned root of KL/KeyedRootKeys, under any bytes for the digests of kits, root and twins. Programs, plans, rules and relation stay. Definitions. -/
import KL.PickedRootUnder
import KL.PickedRootWraps
import KL.PickedShared
import KL.PickedPinnedFalls
noncomputable section
namespace KL.Picked
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open CommitAndProve CommitAndProve.Preprocessing
open KL.Keyed (Request Seating)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Root
section
variable (setup : Setup) (root : Bond.Root) (own : Final.Seal) (r : RootSeal)
def half : Half := { root.half false with frame := r.frame, bound := r.oneTime }
/-- The papers of a twin, as Bonded.schedules. -/
def papers : Papers := let T := (setup.sealed own).schedules; { root.on T false with model := T.model, guard := half root r, describe := r.batch, indexFrame := root.papers.indexFrame }
abbrev kernel : Guarded p128 := (papers setup root own r).guarded (root.meaning setup.schedules false)
abbrev parts := let S := kernel setup root own r; Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun
abbrev Coins : Type := ((parts setup root own r).safeguard.get rfl).Randomness
/-- **The root's commitment.** -/
def commit (rows : RootRows root) (coins : Coins setup root own r) : Det Commitment := (((parts setup root own r).safeguard.get rfl).commit (parts setup root own r).randomString ⟨rows.1, rows.2, trivial⟩ coins).underRule endRule
/-- **The check of a twin**, as Bonded.bitCheckOnce, before the rule that ends a search for work. -/
def twinCheck (told brought : Commitment) (x : Bond.Given × Tag × Bytes) : Det Bool := let S := kernel setup root own r
  Bond.passes (Paths.bitCheckOnce (S.relinked setup.kernel.bareKinds id ()) (S.takeOnce (fun _ => (setup.sealed own).schedules.model.indexFrame) false) fun stamp => (S.onceKey false stamp, none))
    (brought, told) (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)
end
theorem released {X R : Type} (S : Spun p128) (H m text) (W : X → S.Witnesses) (mix) (f : R → _) (r : RootSeal) (a b z d σ u) :
    let D := Ridden.under (⟨S, H, m, text, false, (S.at []).safe, S.plansOf H true, fun x => (W x).safe [], fun x => ((W x).load [] (mix x)).2, W, mix, fun r d => (f r, d)⟩ : Ridden p128 X R) r
    let N : Names S.Mode := ⟨b, r.oneTime, a, r.frame, fun _ => r.batch⟩; let S' := S.named N; let c := (S'.workers H ((W z).named N) S'.bareKinds id id).committers (mix z) (u, d)
    D.rider.part.salted.release [] ((D.rider.committer z d).salted σ) = (S'.indexScheme.dress S'.spun.safeguard).salted.release [] (((c.safeguard _ rfl).dress _).salted σ) := rfl
theorem samePart (Z : Papers) (F F' G u u' v v' a b c f o d) : let S := Papers.guarded { Z with model := { Z.model with frame := a, bound := b, indexFrame := c }, guard := { Z.guard with frame := f, bound := o }, describe := d } ⟨F, G, u, v⟩
    let S' := Spun.named (Z.guarded ⟨F', G, u', v'⟩) ⟨b, o, a, f, fun _ => d⟩
    (S'.indexScheme.dress S'.spun.safeguard).salted = (Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun).safeguard.get rfl := rfl
set_option maxHeartbeats 800000 in
theorem opens {setup base g} (t : Bound setup base g) (no : g = false) (own r) (z : t.Hands) (d : t.wide.A.Drawn t.wide.plans × Salts) : let D := t.wide.under r; ∃ coins, ∀ h (rows : RootRows t.root), rows.1 = z.2.rows →
    ((D.rider.part.salted.release [] ((D.rider.committer z d.1).salted d.2)).evaluate (endRule.on h)).commitment = (commit setup t.root own r rows coins).evaluate h := by
  subst no
  intro D
  let N : Names t.kernel.Mode := ⟨own.oneTime, r.oneTime, own.frame, r.frame, fun _ => r.batch⟩
  let S := t.kernel.named N; let c := (S.workers _ (z.2.tables.named N) S.bareKinds id id).committers (t.wide.mix z) (fun _ _ => 0, d.1)
  have move {A} {P P' : Committed ℕ A} (e : P = P') {l'} (u : l' = []) (q : P.Prover) : ∃ coins, ∀ h, ((P.release [] q).evaluate h).commitment = (P'.commit l' q.secret coins).evaluate h := by
    subst e; subst u; exact ⟨_, fun h => Committed.release_commitment (h := h) P [] q⟩
  obtain ⟨coins, k⟩ := move (samePart (t.root.on setup.schedules false) _ _ _ _ _ _ _ own.frame own.oneTime (setup.sealed own).schedules.model.indexFrame r.frame r.oneTime r.batch) (l' := (parts setup t.root own r).randomString) t.form.2.2 (((c.safeguard _ rfl).dress _).salted d.2)
  refine ⟨coins, fun h rows e => ?_⟩
  rw [show rows = ⟨z.2.rows, z.2.equal.1⟩ from Subtype.ext e]
  exact (congrArg (fun x => (DeterministicOracleAlgorithm.evaluate (endRule.on h) x).commitment) (released t.kernel _ _ _ (fun x : t.Hands => x.2.tables) t.wide.mix _ r own.frame own.oneTime z d.1 d.2 fun _ _ => 0)).trans ((k _).trans (evaluate_underRule ..).symm)
/-- **The bytes**: those of the kits, frame and first bytes of the root, and the first bytes of each twin's batch. -/
structure Seal (T : Keyed.Tree) where
  kits : T.beside.Seal
  (frame oneTime : Bytes)
  batch : Fin T.ties.k → Bytes
variable {T : Keyed.Tree} (bytes : Seal T)
def Seal.at (e : Fin T.ties.k) : RootSeal := ⟨bytes.frame, bytes.oneTime, bytes.batch e⟩
/-- The first bytes of twins and of batches differ. -/
def Seal.Apart : Prop := ∀ e kit room, Unrelated (bytes.batch e) ((bytes.kits.1 kit).at room).batch
abbrev makerSeal : Final.Seal := (bytes.kits.1 (T.ties.memberOf T.maker)).at 0
def rooted : (Kits.kits bytes.kits).Root := { T.rooted with Coins := Coins T.base T.papers (makerSeal bytes) (bytes.at T.maker), commit rows := commit T.base T.papers (makerSeal bytes) (bytes.at T.maker) rows.1, compares _ _ _ _ := .done false }
def twins : Keyed.Kits.Root.Twinned (Kits.outers bytes.kits) := fun kit => let room := T.under.room kit
  twinCheck ((T.sets kit).setup room) (T.under.root kit) ((bytes.kits.1 kit).at room) (bytes.at (T.twinOf kit))
/-- **The extractor** of the model reads the root. -/
def rowsOf (digest : Commitment) (log : QueryLog) : Option T.Model := (Bond.rowsOf (half T.papers (bytes.at T.maker)) digest log).bind fun rows =>
  if paired : ∃ weights : T.beside.Weights, Bond.Equal T.papers.pairs (weights.1 0).1 (clip T.papers.papers.guard.shape rows) then some ⟨⟨clip _ rows, clip_clip ..⟩, paired⟩ else none
/-- The ring's bytes at these one-time indexes. -/
def ringSeal (made : T.ring.Made) : Ring.Seal T.ring := (fun kit => (T.sets kit).stamped (bytes.kits.1 kit) (made kit), bytes.at)
/-- Root and twins, from the sides of the kits' first copies and the twins' hands. -/
def twinFiles (side : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts → Det Star.Seen) (hand : ∀ e, (T.ring.circle.tie e).bound.Hands) (drawn : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts) :
    RandomizedOracleAlgorithm ((rooted bytes).Coins × T.ring.circle.Files) :=
  (Keyed.Root.strapDrawn (R := fun i => T.ring.circle.wheel.Drawn i × Salts) T.ties.memberOf T.ties.rootOf T.ties.maker (fun e => (T.ties.tie e).cut) (fun e => (((T.ring.circle.tie e).bound.wide.under (bytes.at e)).only (hand e)).via Prod.fst) side drawn).bind fun made =>
    .done ((opens (T.ring.circle.tie T.maker).bound (Keyed.Root.rootIsTwin T.toGrove) (makerSeal bytes) (bytes.at T.maker) (hand _) (made.1 T.root :)).choose, made.2)
section
variable (rule : T.Rule) (made : T.ring.Made)
abbrev names (kit : Fin (T.last + 1)) := Ring.namesAt (ringSeal bytes made) kit
def kitsAt : (Kits.kits bytes.kits).Provider := .ofEach (fun kit => Kits.serving bytes.kits rule.kits kit (made kit)) <| T.ring.draw.bind fun drawn => each fun kit =>
  (Kits.serving bytes.kits rule.kits kit (made kit)).sample.bind fun own => .done (Grove.written kit drawn own)
def releaseAt (weights : T.beside.Weights) (kit) (drawn : T.ring.circle.wheel.Drawn kit × Salts) := let staff := (T.site kit).provider.toStaff
  let C := staff.tagged.named (names bytes made kit); let first := C.firstAt staff.someTagged
  (drawString first.randomString).bind fun string => (first.model.release string (Keyed.Once.modelProver C.S C.H { rule.kits.model weights kit with } (weights.1 kit) drawn)).bind fun release => .done (string, release)
def namesAt (weights : T.beside.Weights) (drawn : (kitsAt bytes rule made).Randomness) (kit : Fin (T.last + 1)) : Det Bytes := (releaseAt bytes rule made weights kit (drawn kit)).bind fun out => .done (out.2.namesFile 1)
def sideAt (weights : T.beside.Weights) (kit : Fin (T.last + 1)) (drawn : T.ring.circle.wheel.Drawn kit × Salts) : Det Star.Seen :=
  (releaseAt bytes rule made weights kit drawn).bind fun out => (Star.sideOf out.2).bind fun side => .done (out.1, fun _ => side)
omit made in
/-- **The provider** at any one-time indexes, before pasting. -/
def providers : (rooted bytes).Providers T.ring.Made := ⟨kitsAt bytes rule, rule.weights, namesAt bytes rule, fun made rows => twinFiles bytes (sideAt bytes rule made (rule.weights rows)) fun e => ⟨_, rule.hand rows e⟩⟩
set_option maxHeartbeats 1600000 in
def outsetAt (weights : T.beside.Weights) (safeguards : Keyed.Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) (drawn : Fin T.masters → Compiler.Kits.Master (Slot p128 T.ring.size)) :
    RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((kitsAt bytes rule made).service weights safeguards kit).within (T.site kit).budget).State) := let staff := (T.site kit).provider.toStaff; let own := Final.Beside.secrets safeguards.1 weights kit
  Compiler.Kits.outset ((((rule.kits.routines weights safeguards kit).tagged.best.named (names bytes made kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own (Grove.written (G := T.toGrove) kit drawn)
variable (rows : T.Model) (safeguards : Keyed.Beside.Safeguards T.beside)
def moreAt (state : ((kitsAt bytes rule made).whole (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) (rule.weights rows) safeguards).State) : RandomizedOracleAlgorithm T.ring.circle.Files :=
  Ring.filesAt (ringSeal bytes made) (rule.rules rows safeguards) fun kit => (state.1 kit).2.2.1
set_option maxHeartbeats 1600000 in
/-- With its budgets, root and twins it is the service of KL/PickedRootUnder. -/
theorem whole_isRing : ((providers bytes rule).at made).whole (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) (moreAt bytes rule made) rows safeguards = Ring.served (ringSeal bytes made) (rule.rules rows safeguards) := by computes
end
variable {seating : Seating (Keyed.Beside.kits T.beside).Place} (run : T.Run seating) (keys : KeyPlan (Keyed.Beside.tagged T.beside).Turn)
def several : (rooted bytes).Several T.ring.Made run.kits.count := ⟨fun i => kitsAt bytes (run.rule i), run.weights, fun i => namesAt bytes (run.rule i), fun i => (providers bytes (run.rule i)).files⟩
def dealing : (rooted bytes).Providers T.ring.Made := (several bytes run).dealing (seating.on (Keyed.Beside.untagged T.beside)) fun w s m => run.kits.dealer.batch w s (Keyed.Beside.untagged T.beside m)
variable (standIn : T.ring.circle.Secrets)
/-- **The simulator of the service**, begun on given answers. -/
def slotsFrom (asked : QueryLog) : (rooted bytes).BySlot := .behind ((Kits.outers bytes.kits).make.asExperimentStep.withValues (asked.lookup ·)) fun made L => let t := ringSeal bytes made
  Compiler.Joint.from' (Compiler.Joint.slotsProgram ((Ring.fleetAt t).sites standIn.own) ((Ring.fleetAt t).firsts standIn.own) (Ring.ownFiles t standIn)) (Given.joined asked L)
/-- **The steps under a key**, ahead of tries. -/
def own [Lifetime] {Key : Type} (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ) : ByKeyAfter 256 Key T.Model (Keyed.Beside.Safeguards T.beside) Request Unit (Fin (T.last + 1)) := let Y := Kits.outers bytes.kits; let on := seating.on (Keyed.Beside.untagged T.beside)
  let I := Kits.index bytes.kits (Kits.roomOf key)
  madePinned (R := rooted bytes) (Y := Y) (twins bytes) (dealing bytes run) key I (rowsOf bytes) (Shared.someSafeguards bytes.kits)
    (Keyed.Kits.Root.pinnedProver (twins bytes) I ((several bytes run).fromKeys Y.make keys on (fun w s m => run.kits.dealer.batch w s (Keyed.Beside.untagged T.beside m)) _ _)) fun asked => Keyed.Kits.Root.seatedByKit _ _ (slotsFrom bytes standIn asked) on Lifetime.turns
end Root
end KL.Picked
