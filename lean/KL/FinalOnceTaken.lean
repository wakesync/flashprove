-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceTaken.lean: statement 4 at the programs: klv seal takes the indexers' seals (klv pair's yes: KL/RequestTaken). That a file reads back is a test of the programs, and a premise here. No yes shows that seals are the indexers'. -/
import KL.FinalOnceSeal
import KL.FinalOnceSeals
import KL.FinalOnceRun
import KL.FinalOnceMore
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.Paths.Indexing.markedBehind {Mode Tag M V Z : Type} {W S : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (W x) (S x) V} (X : ∀ x, Sealing (modes x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : M ≃ Mode × Tag) (d : DeterministicOracleAlgorithm Z)
    (s : Z → Service ((proofsOnly M (List ProofFiles) ℕ).withLinks (List ProofFiles))) (change limits) (lies : ∀ x, HoldsInEveryRun (s x) { limits with admits _ _ := True } fun _ => Keyed.Lies) :
    HoldsInEveryRun (((Service.after d.asExperimentStep s).recast (Sealing.behindLinked named ℕ X N z fun _ => id)).onRequests change) limits fun _ view => ∀ link ∈ ServiceView.links (I := sealedProofs Mode Tag ℕ) (LinkFile := List ProofFiles) view, ∀ one ∈ link.head?, one.weights.head? = some 1 := by
  let R := ℕ
  have k := HoldsInEveryRun.onRequests (change := change) (admits := limits.admits) (Recast.holdsBehind (R := fun x => ((X x).stamped (N x) named R (z x)).withLinks (List ProofFiles)) (back := Option.map fun m => (named m).1)
    (part := fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (same := fun _ => rfl) (kept := fun _ => id) (first := d.asExperimentStep) (limits := { limits with admits _ _ := True }) (admits := fun _ _ => True) (G := fun _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) (fun _ _ _ _ _ => trivial) lies) fun _ _ _ => trivial
  intro run h v seen link m
  obtain ⟨x, -, u, ⟨lies, -⟩, a⟩ := k run h v seen
  obtain ⟨y, m, e⟩ := List.mem_filterMap.1 m
  obtain ⟨⟨mode, f, l⟩, n, b⟩ := List.mem_map.1 (show _ ∈ ((((X x).stamped (N x) named R (z x)).withLinks _).view h u).batches by rw [← (congrArg ServiceView.batches a :)]; exact List.mem_map_of_mem m)
  have c := (congrArg (fun s => s.2.1.bind (·.getRight?)) b).trans e
  intro one first
  refine (lies.2 link (List.mem_filterMap.2 ⟨_, n, ?_⟩) one first).1
  rcases mode with _ | mode <;> rcases f with _ | f | f <;> simp only [Recast.shown, Recast.withLinks, Paths.Sealing.stamped, Paths.Sealing.recast, evaluate_bind, evaluate_pure] at c <;> exact c
namespace KL.Final
open KL.Klv KL.Hash KL.Main FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
/-- The rows of the batch's index don't read the code's points. klv keep doesn't test this; klv seal does. -/
def PublicFiles.RowsApart (files : PublicFiles) : Prop := dom ∉ Public.reads files.kernel.defined
namespace Once
/-- What klv seal writes, and its last test: the file reads back, with its note. -/
def written (kept : ByteArray) (k : Kept) : ByteArray := writeKept k ++ (Entry.onceNote (Entry.noteOf kept) k).toUTF8
def ReadsBack (build : String) (kept : ByteArray) (k : Kept) : Prop := let note := Entry.onceNote (Entry.noteOf kept) k
  readKept (written kept k) = some k ∧ Entry.noteOf (written kept k) = note ∧ Entry.checked note = Entry.checked (Entry.noteOf kept) ∧ Entry.farOf note = Entry.farOf (Entry.noteOf kept) ∧ Entry.fits none build note
/-- All tests of form and seals pass, so klv seal writes its file if the kept file is this build's and the new one reads back. -/
def SealTakes (build : String) (kept sealed : ByteArray) : Prop := ∃ k ∈ readKept kept, ∃ k' ∈ k.sealedAll (L sealed), Entry.sealsPass k sealed ∧
  (Entry.fits none build (Entry.noteOf kept) → ReadsBack build kept k' → Entry.sealingAll build (blake false kept) kept sealed = some (written kept k'))
/-- One-time files and links pass, so hold= writes its file if that reads back. -/
def HoldTakes (build : String) (out : ByteArray) (log : Bool) (ids : Commitment × Commitment) (shared : Shared) (links : Links) : Prop :=
  ∃ k heads, Entry.opening none log ids.1 ids.2 shared links build (blake false out) out = some (k, some heads) ∧ let thin := k.fused.thin ids.1 ids.2 heads; let held := writeThin thin ++ (Entry.noteOf out).toUTF8
    readThin held = some thin → Entry.noteOf held 3 = Entry.noteOf out → Entry.holding none log ids.1 ids.2 shared links build (blake false out) out = some held
variable {setup : Setup} {build : String} {kept sealed out : ByteArray}
namespace Proof
theorem sealed_any {k : Kept} {a} (b) (yes : (k.sealed a).isSome) : (k.sealed b).isSome := by
  have one {n rows A} (y : (keyedAhead n rows a A).isSome) : (keyedAhead n rows b A).isSome := by simp only [keyedAhead, Option.isSome_map] at y ⊢; exact Public.keyed_some ▸ y
  obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 yes
  simp only [Kept.sealed, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at s
  obtain ⟨q, x, y, u, v, w, z, -⟩ := s
  obtain ⟨u', v'⟩ := Option.isSome_iff_exists.1 (one (Option.isSome_iff_exists.2 ⟨_, v⟩))
  simp only [Kept.sealed, x, Option.bind_some, if_pos y, v', Option.isSome_map]
  split; · rfl
  rw [if_neg ‹_›] at z; exact one (Option.isSome_iff_exists.2 ⟨_, z⟩)
theorem half_takes {h : Half} {A link stamp} (fit : h.part.near.isSome → h.fit A ∧ stamp.take 64 = sealId h.indexFrame (stamp.drop 64) ++ ((stamp.drop 64).drop 32).take 32) : (h.sealed A link stamp).isSome := by
  unfold Half.sealed; split; · rfl
  rename_i x near; replace fit := fit (near ▸ rfl)
  have f := fit.1; simp only [Half.fit, Public.fitOnce, near, Option.any_some, decide_eq_true_eq] at f
  obtain ⟨-, -, -, -, -, a, b⟩ := f
  have deaf {e o} (y : Public.deafTo x.2.n x.1 e o) (ans) : (Public.keyed x.2.n x.1 ans o).isSome := Public.keyed_some ▸ (let ⟨_, y, _⟩ := (Option.any_eq_true ..).1 y; Option.isSome_iff_exists.2 ⟨_, y⟩)
  have all (s) : (h.keyed x.2.n x.1 (stamp.drop 64) A s).isSome := by
    rw [Half.keyed, Option.isSome_map]; cases s; · exact deaf a _
    exact b.elim (fun e => (show A.2.ops = A.1.ops from congrArg (·.1) e) ▸ deaf a _) (deaf · _)
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (all false)
  simp only [if_pos fit, e, Option.bind_some, Option.isSome_map]
  split; exacts [rfl, all true]
theorem read {setup : Setup} {build kept} (keeps : setup.KeptAs build kept) : ∃ R, setup.ahead () = some R ∧ readKept kept = some (keptOf setup.schedules R) := by
  obtain ⟨_, _, _, _, read, keeps⟩ := keeps
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Final.Proof.kept_ready keeps
  obtain rfl := Final.Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ read'.listed.1⟩) read read' beside
  exact ⟨R, ready, r⟩
theorem front {files : PublicFiles} {R a k} (ready : files.ahead () = some R) (s : (keptOf files.schedules R).sealed a = some k) : Public.front (keptOf files.schedules R).batch.1.ops = files.kernel.defined := by
  obtain ⟨_, _, _, -, -, ⟨-, -, z, -⟩, -⟩ := sealed_some s
  rw [Final.Proof.ahead_eq] at ready
  have a : (keptOf files.schedules R).batch.1.ops = R.batch.1.ops := if_pos (by rw [show _ = _ from z]; rfl)
  have e := a.trans (Pair.ahead_ok ((prepared_safe (M := files.meaning) (before_ok ready).1).2.2.2 false)).1.ops
  rw [e]; obtain ⟨_, _, _ | _⟩ := files <;> rfl
end Proof
attribute [local irreducible] blake in
theorem Proof.takes {R k₀} (ready : setup.ahead () = some R) (formed : setup.FormedOnce) (unlisted : setup.Unlisted) (s : (keptOf setup.schedules R).sealed [] = some k₀) (c : (keptOf setup.schedules R).formedOnce) (apart : setup.RowsApart) {places tag}
    (taken : Check.at (endRule.on blake2b) (setup.sealing.take (places, tag) (setup.outer.own places (L sealed))) = some () ∧ Check.at (endRule.on blake2b) (setup.outer.take places (L sealed)) = some ()) :
    ∃ k' ∈ (keptOf setup.schedules R).sealedAll (L sealed), Entry.sealsPass (keptOf setup.schedules R) sealed := by
  let K := keptOf setup.schedules R; let S := setup.kernel
  have front := Proof.front ready s
  have own : S.ownLength = K.ownLength := by rw [Kept.ownLength, front]; rfl
  have near g : S.hasIndex g = (K.half g).part.near.isSome := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> cases g <;> rfl
  have long g : S.stampLength g = (K.half g).stampLength := by
    have e : (Guarded.stack S g).once.near = (K.half g).part.near := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> cases g <;> rfl
    simp only [Guarded.stampLength, Guarded.hasIndex, Programs.onceSizes, Half.stampLength, e]
    cases (K.half g).part.near <;> rfl
  obtain ⟨batch, rest⟩ := taken
  simp only [PublicFiles.outer, Guarded.outer, Guarded.takePacked, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at batch rest
  obtain ⟨_, ⟨size, -⟩, _, one, two⟩ := rest
  have cut g : (L sealed |>.drop (S.ownLength + bif g then S.stampLength false else 0)).take (S.stampLength g) = K.stamp g (L sealed) := by rw [own, long, long]; rfl
  have each g (has : S.hasIndex g) : Check.at (hashBy true) (S.takeOnce setup.onceFrame g (S.stampAt S.ownLength g (L sealed))) = some () := by cases g; exacts [one, two]
  have frame g : setup.onceFrame g = (K.half g).indexFrame := by cases g <;> rfl
  have named g (has : (K.half g).part.near.isSome) : let x := K.stamp g (L sealed); x.take 64 = sealId (K.half g).indexFrame (x.drop 64) ++ ((x.drop 64).drop 32).take 32 := by
    have k := each g (near g ▸ has)
    simp only [Guarded.takeOnce, show S.hasIndex g = true from near g ▸ has, if_true, Guarded.stampAt, cut, System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, idOf_eq, frame] at k
    obtain ⟨_, ⟨l, -⟩, _, ⟨⟨x, -⟩, -⟩, ⟨y, -⟩, -⟩ := k
    rw [List.takeD_eq_take _ (by rw [List.length_drop] at l; omega)] at x y
    dsimp only; rw [x, ← y, List.take_append_drop]
  obtain ⟨k₁, s₁⟩ := Option.isSome_iff_exists.1 (Proof.sealed_any ((L sealed).take K.ownLength) (Option.isSome_iff_exists.2 ⟨_, s⟩))
  obtain ⟨u, fm, fg⟩ := of_decide_eq_true c
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (Proof.half_takes (h := K.papers.model) (A := K.model) (link := K.link) fun n => ⟨fm n, named false n⟩)
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (Proof.half_takes (h := K.papers.guard) (A := K.guard) (link := K.guardLink) fun n => ⟨fg n, named true n⟩)
  have all : (K.sealedAll (L sealed)).isSome := by
    rw [Kept.sealedAll, if_pos (by rw [size, own, long, long]; rfl), s₁, Option.bind_some]
    obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
    erw [Kept.sealedOnce, if_pos u, ex, Option.bind_some, ey]; rfl
  obtain ⟨k', s'⟩ := Option.isSome_iff_exists.1 all
  rw [Final.Proof.ahead_eq] at ready
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := setup.meaning) (before_ok ready).1
  have stamp g : Entry.stampPasses K.papers.kinds (K.half g) (bif g then K.guard else K.model) (Entry.piece K g sealed) := by
    rw [Entry.stampPasses, Bool.or_eq_true]; refine (em (S.hasIndex g)).elim (fun has => .inr ?_) fun no => .inl (by rw [near] at no; simpa using no)
    have e : L ((Entry.piece K g sealed).extract 64 (Entry.piece K g sealed).size) = (S.stampAt S.ownLength g (L sealed)).2 := by rw [Guarded.stampAt, cut, ← Klv.piece_eq]; simp [L]
    have k := takenSealPasses formed has (a := (Entry.piece K g sealed).extract 64 (Entry.piece K g sealed).size) (tag := (S.stampAt S.ownLength g (L sealed)).1) (by rw [e]; exact each g has)
    have d : Public.front (bif g then K.guard else K.model).1.ops = (Guarded.stack S g).onceDefined := by
      obtain ⟨z, n⟩ := Option.isSome_iff_exists.1 (show (K.half g).part.near.isSome from near g ▸ has)
      have o := (Programs.aheadTie_ok (A g false false)).2.ops
      cases g <;> refine (congrArg Public.front ((cut_ops n false).1.trans o)).trans ?_ <;> obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> rfl
    rw [d]; cases g <;> exact k
  have pass : Entry.sealsPass K sealed := by
    have k := Keyed.takenSealPasses (.of setup.accepted formed.1 unlisted) apart places (a := sealed.extract 0 K.ownLength) (tag := tag) (by rw [Proof.own_eq, ← own]; exact batch)
    simp only [Entry.sealsPass, told_eq, Bool.and_eq_true, Option.isSome_iff_exists, Option.filter_eq_some_iff]
    exact ⟨⟨⟨(), trivial, stamp false⟩, (), trivial, stamp true⟩, (), trivial, front ▸ k⟩
  exact ⟨k', s', pass⟩
variable (keeps : setup.KeptAs build kept)
include keeps
attribute [local irreducible] readKept writeKept Entry.noteOf Entry.checked Entry.farOf Entry.fits Entry.onceNote blake in
/-- **klv seal takes the packed seals that the verifier under keys takes**, behind keep's yes. -/
theorem sealTakesWhatIsTaken (yes : Entry.sealableAll kept) (indexed : ∃ guard, setup.kernel.hasIndex guard) (apart : setup.RowsApart) {places tag}
    (taken : Check.at (endRule.on blake2b) (setup.sealing.take (places, tag) (setup.outer.own places (L sealed))) = some () ∧ Check.at (endRule.on blake2b) (setup.outer.take places (L sealed)) = some ()) :
    SealTakes build kept sealed := by
  obtain ⟨formed, unlisted⟩ := keptSealable_isFormed keeps yes indexed
  obtain ⟨R, ready, r⟩ := Proof.read keeps
  simp only [Entry.sealableAll, r, Option.all_some, told_eq, Proof.waits indexed R, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists, Option.filter_eq_some_iff] at yes
  obtain ⟨a | ⟨_, s⟩, b, _, -, c⟩ := yes; · rw [a] at b; cases b
  obtain ⟨k', s', pass⟩ := Proof.takes ready formed unlisted s c apart taken
  refine ⟨_, r, k', s', pass, fun mine back => ?_⟩
  rw [Entry.sealingAll, if_pos ⟨mine, rfl⟩, r, Option.bind_some, told_eq, s', Option.bind_some, if_pos pass]
  exact if_pos back
omit keeps in
theorem Proof.ownTaken (formed : setup.FormedOnce) (h places) : let own := setup.ownSeals h places
    Check.at (endRule.on h) (setup.sealing.take (places, own.1) (setup.outer.own places own.2)) = some () ∧ Check.at (endRule.on h) (setup.outer.take places own.2) = some () := by
  have a : Check.at (endRule.on h) (setup.sealing.take (places, (setup.indexing.own h places).1) (setup.indexing.own h places).2) = some () :=
    (Guarded.Formed.honest formed.1 _ _ _ _ (endRule.on h) (Final.Proof.facts setup).2.1.some places).taken
  have k := (Guarded.FormedOnce.honest setup.onceFrame setup.schedules.describe.length setup.indexFrame setup.kernel.bareKinds id formed.2.1 (endRule.on h)).own _ _ a
  exact ⟨(congrArg (fun x => Check.at _ (setup.sealing.take _ x)) k.1).trans a, k.2.2⟩
/-- **So it takes the three seals of the indexers**, one file for all places. -/
theorem sealTakesTheIndexers (yes : Entry.sealableAll kept) (indexed : ∃ guard, setup.kernel.hasIndex guard) (apart : setup.RowsApart) {places}
    (made : L sealed = (setup.ownSeals blake2b places).2) : SealTakes build kept sealed ∧ ∀ other, setup.ownSeals blake2b other = setup.ownSeals blake2b places :=
  ⟨sealTakesWhatIsTaken keeps yes indexed apart (by rw [made]; exact Proof.ownTaken (keptSealable_isFormed keeps yes indexed).1 blake2b places), fun _ => rfl⟩
/-- One yes of klv seal, on any seals, shows that the rows are apart. -/
theorem sealed_rowsApart (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : setup.RowsApart := fun m => by
  obtain ⟨R, ready, r⟩ := Proof.read keeps
  obtain ⟨-, k, a, k', s, -, yes, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf setup.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain ⟨-, _, s₁, -⟩ := all_some s
  simp only [Entry.sealsPass, told_eq, Bool.and_eq_true, Option.isSome_iff_exists, Option.filter_eq_some_iff] at yes
  obtain ⟨_, -, y⟩ := (Option.any_eq_true ..).1 yes.2.choose_spec.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Proof.front ready s₁] at y
  obtain ⟨_, _, _, -, -, ⟨-, -, -, -, no⟩, -⟩ := sealed_some s₁
  exact no (y.1.1.2.2.2.1 m)
omit keeps in
theorem Proof.markedTaken (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) (budget limits) :
    HoldsInEveryRun (provider.onceRenewing routine budget) limits fun _ view => ∀ link ∈ view.links, ∀ one ∈ link.head?, one.weights.head? = some 1 := by
  exact Paths.Indexing.markedBehind (setup.sealingUnder <| setup.stamping.bytes ·) (setup.indexingUnder <| setup.stamping.bytes ·) setup.stamping.stamp (.refl _) setup.outer.make _ (setup.kernel.scores provider.firstClass weights).tag limits
    fun _ => Keyed.lies Spun.onCopies budget _
omit keeps in
/-- A batch on a renewed copy brings the last link before it. -/
theorem batchBringsTheLastLink [Lifetime] (formed : setup.FormedOnce) (provider : Provider setup) (safeguard weights) (routine : Routine setup provider.plans safeguard weights) (budget) (renews : provider.Renews budget) :
    HoldsInEveryRun (provider.onceServiceWithLinks routine budget) provider.limitsWithLinks fun _ view => ∃ first ∈ view.published.head?, ∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → ∀ link ∈ view.linkBefore turn,
      ∃ last ∈ link.head?, (besideSetup (first.weights, first.safeguardWeights) { file.2.1 with client := [] }).2 = (some last.weights, some last.safeguardWeights) := fun run _ view seen => by
  obtain ⟨first, m, -, -, on, -⟩ := (completeness formed provider safeguard weights routine).2 budget renews run _ view seen
  have mark := Compiler.Proof.underRule_of_found (service := provider.onceRenewing routine budget) (property := fun _ view => ∀ link ∈ view.links, ∀ one ∈ link.head?, one.weights.head? = some 1)
    (fun run h view seen _ => Proof.markedTaken provider routine budget _ run h view seen) (fun _ _ _ => id) run _ view seen
  refine ⟨first, m, fun turn p file own more e link l => ?_⟩
  have := on turn p file own more e; rw [show _ = _ from l] at this
  obtain ⟨last, n, rfl⟩ := this
  exact ⟨_, n, by rw [besideSetup, if_pos (by exact (mark link ((List.take_sublist turn _).filterMap _ |>.subset (List.mem_of_getLast? l)) _ n :))]⟩
omit keeps in
/-- All files have bytes, and all places too. -/
theorem filesHaveBytes (x : ProofFiles × LinkFiles) (places : setup.Places) : (∃ (shared : Shared) (links : Links) (own : ByteArray), (shared.files x.1.safeguardCommitment own, links.files) = x) ∧
    ∃ bytes : Option ByteArray, setup.shared = bytes.isSome ∧ setup.readPlaces (bytes.getD .empty) = some places := by
  refine ⟨⟨⟨x.1.weights.toByteArray, x.1.names.toByteArray, x.1.batch.toByteArray, x.1.safeguardWeights.toByteArray, x.1.safeguardNames.toByteArray⟩, (x.2.1.map (·.toByteArray), x.2.2.map (·.toByteArray)), x.1.client.toByteArray, ?_⟩, ?_⟩
  · simp only [Shared.files, Links.files, Option.map_map, Function.comp_def, Quick.Run.L_toByteArray, Option.map_id']
  obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup
  exacts [⟨none, rfl, rfl⟩, ⟨some places.1, rfl, dif_pos places.2⟩]
end Once
end KL.Final
namespace KL.Final.Rooms.Once
open KL.Klv KL.Hash KL.Main FlashProve FlashProve.Compiler VerifiableInference Final.Once
open Quick.Run (L)
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {build : rooms.Room → String} {kept sealed out : rooms.Room → ByteArray}
include formed
theorem Proof.ownTaken (h) (m : rooms.Places) : let own := rooms.ownSeals h m; let room := rooms.setup m.1
    Check.at (endRule.on h) (room.sealing.take (m.2, own.1) (room.outer.own m.2 own.2)) = some () ∧ Check.at (endRule.on h) (room.outer.take m.2 own.2) = some () := by
  have a := (Keyed.Proof.honest formed.1 (endRule.on h) m).taken
  have F := (formed.2 0).1.2.1; have k := F.packs (rooms.setup 0).onceFrame (endRule.on h) (Guarded.unseals_length a)
  have e := Guarded.packed_same (Final.Proof.checked (rooms.accepted 0)).1 (Final.Proof.checked (rooms.accepted m.1)).1 F (formed.2 m.1).1.2.1 (shared rooms 0 m.1) (rooms.setup m.1).kernel.ownLength (rooms.setup 0).onceFrame
  refine ⟨(congrArg (fun x => Check.at _ ((rooms.setup m.1).sealing.take _ x)) k.1).trans a, ?_⟩
  have z := k.2.2; erw [e.2] at z
  exact (congrArg (fun f => Check.at _ (Guarded.takePacked (rooms.setup m.1).kernel f _ _)) (formed.2 m.1).2).trans z
/-- **klv seal takes each room's packed seals**, with the one-time seals that all rooms share. -/
theorem sealTakesTheIndexers (m : rooms.Places) {build kept sealed} (keeps : (rooms.setup m.1).KeptAs build kept) (yes : Entry.sealableAll kept) (indexed : ∃ guard, (rooms.setup m.1).kernel.hasIndex guard) (apart : (rooms.setup m.1).RowsApart)
    (made : L sealed = (rooms.ownSeals blake2b m).2) : SealTakes build kept sealed := sealTakesWhatIsTaken keeps yes indexed apart (by rw [made]; exact Proof.ownTaken formed blake2b m)
end KL.Final.Rooms.Once
