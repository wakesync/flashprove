-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysOnceServe.lean: KL/FinalAnyKeysKeyedServe under keys for batch and one-time files. The one-time programs are indexed ahead, each batch's key when it is asked. -/
import KL.FinalAnyKeysKeyedServe
import KL.FinalAnyKeysOnce
import KL.FinalOnceRooms
noncomputable section
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag W S V M : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (named : M ≃ Mode × Tag) (R : Type) (z : Stamp Mode)
/-- The same as `stamped`, over `lately`. -/
def latelyStamped : Recast (proofsOnly M (List ProofFiles) R) M (List ProofFiles) (sealedProofs Mode Tag R).BatchFile := let A := X.lately named R
  { Known := A.Known × Bytes × Bytes
    start c p := do let k ← A.start c p; pure (k, ← z.paste (c, k.2.safeguardCommitment) (k.2.weights, k.2.safeguardWeights))
    shows p k := p.map (newly k.2)
    mode _ := id, back := id, back_mode _ _ := rfl
    file k m f := do let y ← A.file k.1 m f; pure (((y.1.1.1, z.pack (named m).1 y.1.1.2), newly k.2 y.1.2.1, y.1.2.2), y.2)
    part := A.part }
variable {X named R z}
theorem latelyStamped_view {h} {u : ServiceView ((proofsOnly M (List ProofFiles) R).withLinks (List ProofFiles))} (tags : ∀ y ∈ u.batches, ∀ m ∈ y.1, Tagged (X.madeAt h) named h m) : let v := ((X.latelyStamped named R z).withLinks _).view h u
    ({ v with batches := v.batches.map fun y => (y.1.map fun m => (named m).1, y.2) } : ServiceView ((sealedProofs Mode Tag R).withLinks (List ProofFiles))) = ((X.stamped (X.madeAt h) named R z).withLinks _).view h u := by
  have one (c f o) (y) (a : y ∈ u.batches) : let x := ((X.latelyStamped named R z).withLinks _).shown h ((c, f), o) y; (x.1.map fun m => (named m).1, x.2) = ((X.stamped (X.madeAt h) named R z).withLinks _).shown h ((c, f, ()), o) y := by
    obtain ⟨_ | m, _ | f | _, p⟩ := y <;> try rfl
    have t : (named m).2 = ((X.make (named m).1).evaluate h).tag := tags _ a m rfl
    simp only [Recast.shown, Recast.withLinks, latelyStamped, stamped, lately, recast, pasted, evaluate_bind, evaluate_pure, t]; rfl
  let f := u.published.headD CodeToy.Argument.noFiles; let o := (z.paste (u.commitment, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate h
  have a : (((X.latelyStamped named R z).withLinks (List ProofFiles)).start u.commitment u.published).evaluate h = ((u.commitment, f), o) := by simp only [Recast.withLinks, latelyStamped, lately, evaluate_bind, evaluate_pure]; rfl
  have b : (((X.stamped (X.madeAt h) named R z).withLinks (List ProofFiles)).start u.commitment u.published).evaluate h = ((u.commitment, f, ()), o) := Outer.started ..
  simp only [Recast.view, List.map_map, a, b]; congr 1
  · exact List.map_congr_left fun y a => one _ _ _ y a
  refine List.map_congr_left fun x _ => congrArg (fun o => (x.1, x.2.1, o)) ?_
  cases c : u.batches[x.1]?; · rfl
  exact congrArg (fun f => x.2.2.map (((X.stamped (X.madeAt h) named R z).withLinks _).part f)) (congrArg (·.2.1) (one _ _ _ _ (List.mem_of_getElem? c)))
theorem latelyStamped_asks {a b c} (few : (X.lately named R).Asks a b) (once : ∀ cs files, (z.paste cs files).asExperimentStep.QueryBound c) : (X.latelyStamped named R z).Asks (a + c) b :=
  ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (once ..)) _ _ (few.1 ..), fun _ _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (few.2 ..)⟩
end KL.Paths.Sealing
namespace KL.Final.Keys
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {Name : Type} (keys : Keys Name)
/-- The first bytes of the base with the tags of these indexes. -/
def stampedNames (made : Stamps) := let S := (keys.setup keys.base).kernel; S.ownNames.stamped (S.tagsOf made)
def namesAt (made : Stamps) : Names keys.Asked := let N := keys.stampedNames made; ⟨N.bound, N.guardBound, N.frame, N.guardFrame, fun m => (keys.setup m.1).taggedKernel.describe m.2⟩
/-- The verifier that holds the one-time words at these tags. -/
def heldAt (made : Stamps) := let M := (keys.setup keys.base).kernel.modesAt (keys.stampedNames made) (keys.fronts keys.base); keys.sealing.over M.model M.safeguard M.modelLink M.safeguardLink
/-- **What the provider adds**: the openings in the first files at the start, and in a batch the seal of its key's index, the openings and the packed seals. -/
abbrev pastingOnce := Recast.behind (fun made : Stamps => ((keys.heldAt made).latelyStamped keys.named ℕ (keys.outer.stamp made)).withLinks (List ProofFiles)) (Option.map id) (fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (fun _ => rfl) fun _ => id
variable {keys}
namespace Staff
variable (staff : keys.Staff) (budget : LinkBudget)
def onceSimulator : ServiceSimulator keys.askedTurns (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ServiceSimulator.grading (I := keys.askedTurns) (keys.pastingOnce.simulator (ServiceSimulator.after (I := turnsAt staff.tagged.Mode) keys.outer.make.asExperimentStep fun made => Cards.Rooms.simulatorUnder staff.tagged staff.links staff.someTagged staff.blank budget (keys.namesAt made)))
    { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
def bareAt (made : Stamps) (secrets : staff.troupe.Secrets) : Service (turnsAt staff.tagged.Mode) := Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (keys.namesAt made) secrets
variable (safeguard : keys.Safeguard) (weights : keys.Weights) (hash : Hash)
/-- As KeyedServed, for the verifier under all keys. -/
def OnceServed (asked : ServiceView keys.askedTurns) : Prop := (∀ y ∈ asked.batches, ∀ m ∈ y.1, m.2.2 = ((keys.sealing.make (keys.named m).1).evaluate (endRule.on hash)).tag) → let view := untagged asked
  ∃ first ∈ view.published.head?, Final.Provider.Opens (setup := keys.setup keys.base) safeguard weights hash (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  keys.outer.Batches (fun places member => (keys.setup places.1).WellFormed (0 :: member.prompt) member.output) (fun places => staff.score weights places.1) (fun places => (keys.files places.1).schedules.slots)
    (fun places => (keys.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash first view.withoutLinks
end Staff
def Routine.bareAt {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (budget : LinkBudget) (made : Stamps) : Service (turnsAt staff.tagged.Mode) :=
  Cards.Rooms.unruledUnder routine.tagged staff.links staff.someTagged (weights, safeguard) budget (keys.namesAt made) (weights, safeguard)
def Routine.onceUnruled {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (budget : LinkBudget) : Service keys.askedTurns :=
  Service.grading (I := keys.askedTurns) ((Service.after keys.outer.make.asExperimentStep (routine.bareAt budget)).recast keys.pastingOnce) (Cards.Rooms.scores staff.tagged staff.firstClass weights)
/-- **The service under all keys.** It first indexes the one-time programs, and proves each batch under the key that is asked for. -/
def Routine.onceService {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (budget : LinkBudget) : Service keys.askedTurns := (routine.onceUnruled budget).underRule endRule
namespace Once.Serve
open Keys.Proof Keys.Keyed.Proof
variable (formed : keys.FormedOnce) {staff : keys.Staff} {s : keys.Safeguard} {w : keys.Weights} (routine : Routine staff s w) {budget} (renews : staff.Renews budget)
theorem adopted (made) : routine.bareAt budget made = (adopting routine).bareAt budget made (w, s) :=
  (Cards.Rooms.adoptedUnder staff.tagged (keys.namesAt made) (w, s) staff.links staff.someTagged routine.tables staff.tables (fun s m => routine.fill s ⟨m.1, m.2.1⟩) (w, s) (adopting routine).blank).1 budget
theorem linkedAt (staff : keys.Staff) (made blank trees) (m : staff.tagged.Mode) : let C := staff.tagged.best.named (keys.namesAt made); let M := (keys.setup keys.base).kernel.modesAt (keys.stampedNames made) (keys.fronts keys.base)
    (⟨C.firstAt m, (C.later staff.links staff.someTagged blank (fun _ => True) trees).links m⟩ : LinkedProtocol _ _ _) =
      ({ keys.tagged with model := M.model, safeguard := M.safeguard, modelLink := M.modelLink, safeguardLink := M.safeguardLink } : Modes _ _ _ _).linked (keys.named m) := by
  intro C M
  have k {S S' : Spun HashCore.F128.p128} (e : S = S') {n x x'} (u : x ≍ x') : Spun.named (S.tagged n) x = Spun.named (S'.tagged n) x' := by cases e; cases u; rfl
  let Z := keys.stampedNames made
  let N : Names ((keys.setup m.1).Places × Tag) := ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, (keys.setup m.1).taggedKernel.describe⟩
  have room : C.room m.1 = Spun.named ((keys.setup m.1).kernel.tagged (keys.fronts m.1)) N := k (own staff m.1) (n := keys.fronts m.1) (x := N) (x' := N) .rfl
  have b := Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  have e : Rooms.Proof.linkedBy C.S ((Spun.named ((keys.setup m.1).kernel.tagged (keys.fronts m.1)) N).strings.batch m.2) ((Spun.named ((keys.setup m.1).kernel.tagged (keys.fronts m.1)) N).spun.batch m.2) =
    ({ keys.tagged with model := M.model, safeguard := M.safeguard, modelLink := M.modelLink, safeguardLink := M.safeguardLink } : Modes _ _ _ _).linked (keys.named m) := rfl
  exact (show _ = Rooms.Proof.linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans ((congrArg₂ (Rooms.Proof.linkedBy _) b.1 b.2).trans e)
abbrev namesOf (made : Stamps) (i : Name) : Names (keys.setup i).Places := let Z := keys.stampedNames made; ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, (keys.setup i).kernel.describe⟩
theorem onceAt {α} (made) (f : ∀ {P Q : _ → Prop}, KL.Once (Subtype P) (Subtype Q) → α) (i) : f ((keys.setup i).kernel.named (namesOf made i)).oneTime = f ((keys.setup keys.base).kernel.named (keys.stampedNames made)).oneTime := by
  let Z := keys.stampedNames made
  let C := (Keys.Proof.cast keys).named ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, fun m => (keys.setup m.1).kernel.describe m.2⟩
  have k {S S' : Spun HashCore.F128.p128} (e : S = S') {x x'} (u : x ≍ x') : f (S.named x).oneTime = f (S'.named x').oneTime := by cases e; cases u; rfl
  have a := (C.S.swap_once (C.shift i) ⟨(shares keys i).1, fun g l s => by have := (shares keys i).2 g l s; cases g <;> exact this⟩ (Pair.passes_named _ _ (Keys.Proof.passes keys))).1
  exact (k (room_eq keys i) (x := namesOf made i) (x' := namesOf made i) .rfl).symm.trans (congrArg f a)
theorem rewrite_at (made cs) (π : keys.KeyedProof) (own) : (keys.heldAt made).rewrite cs π own = ((keys.setup π.1.1.1).kernel.sealingAt (namesOf made π.1.1.1) (keys.fronts π.1.1.1) (keys.setup π.1.1.1).indexFrame).rewrite cs ((π.1.1.2, π.1.2), π.2) own := by
  let S := (keys.setup π.1.1.1).taggedKernel; let m : S.Mode := (π.1.1.2, π.1.2); let K := (keys.setup π.1.1.1).sealing.key m π.2.1
  exact (onceAt made (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (((keys.setup π.1.1.1).sealing.take m π.2.1 >>= fun _ => P.resolve P.links cs π.2.2.1 π.2.2.2).run >>= fun
      | none => pure π.2.2.1
      | some q => do pure { π.2.2.1 with batch := ← Key.rewrite (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 own } : DeterministicOracleAlgorithm ProofFiles)) π.1.1.1).symm
/-- From what a run under all keys shows to what is served. -/
theorem served {made hash} {view : ServiceView keys.askedTurns} (k : keys.outer.Serves (staff.troupe.relation w) (staff.troupe.right (w, s)) (fun m => (staff.troupe.room m.1).slots) (endRule.on hash) budget ((staff.tagged.best.named (keys.namesAt made)).Opens staff.someTagged (w, s) (endRule.on hash))
    ((untagged view).onRequests (Cards.Rooms.scores staff.troupe staff.firstClass w).tag)) : staff.OnceServed budget s w hash view := fun _ => by
  obtain ⟨first, m, a, b, c, d⟩ := k
  obtain ⟨u₁, u₂, u₃⟩ := Final.Proof.untagged (Cards.Rooms.scores staff.troupe staff.firstClass w).tag (untagged view)
  have o := Rooms.Proof.opened a
  refine ⟨first, m, Rooms.Proof.Opened.files (files := keys.setup keys.base) ⟨o.1, o.2⟩, fun t x e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)), ?_⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simp only [List.forall_mem_map] at this; exact this
  erw [u₂] at d
  exact Outer.batches (fun m r => congrFun (tag_eq staff w m.1 m.2) r) (fun ⟨room, y⟩ r => claimed staff w room y r) (fun ⟨room, y⟩ _ _ _ right => (Final.Proof.right_iff _ (w.at room) (s.at room) ..).1
    ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Keys.Proof.own staff room) (m := y) (m' := y) .rfl (w := w) (w' := w.at room) rfl).2 w.1 s.1) ..).mp right)) d
include formed
theorem bridged (h) : let made := keys.outer.make.evaluate h; keys.outer.Bridges (keys.heldAt made) (keys.outer.stamp made) h := by
  intro made
  let A := keys.setup keys.base; have F := (formed.2 keys.base).1.2.1
  have k := Guarded.FormedOnce.honest A.onceFrame (keys.fronts keys.base) A.indexFrame A.kernel.bareKinds id F h
  exact Outer.bridgesOver (Y := keys.outer) ⟨fun m _ yes => F.packs _ h (Guarded.unseals_length yes), k.2, k.3⟩ (Spun.heldAt A.kernel.ownNames (keys.fronts keys.base) A.indexFrame A.onceFrame made)
theorem adds (made) : ((keys.heldAt made).latelyStamped keys.named ℕ (keys.outer.stamp made)).Asks (0 + 2 ^ 49) (2 ^ 48 + (5 * 2 ^ 47 + 4)) :=
  Sealing.latelyStamped_asks (Sealing.lately_asks (fun m => (Final.Keyed.Proof.cheap (formed.1 m.1).1).1 _) fun _ _ m _ _ => by
    rw [Sealing.paste, rewrite_at]; exact (Spun.cheapAt _ _ (vouched m.1) (formed.1 m.1).1 _ (Final.Proof.checked (keys.accepted m.1)).2.1).2 ..) ((PublicFiles.cheap (formed.2 keys.base).1 (keys.accepted _)).2 made)
theorem keeps (T : keys.Staff) (q a) (x k) : ∀ m l, (Limits.withLinks ⟨fun m => T.troupe.Fits (w, s) (keys.named m).1, 0, 0, 0⟩).admits m l →
    (Limits.withLinks ⟨T.tagged.Fits (w, s), 0, q, a⟩).admits ((((keys.heldAt x).latelyStamped keys.named ℕ (keys.outer.stamp x)).withLinks (List ProofFiles)).mode k m) l
  | none, _, y => y
  | some _, _, y => (Keyed.Proof.fits formed.1 T ..).2 y
theorem bare (T : keys.Staff) (made x turns queries bitChecks) : HoldsInEveryRun (T.bareAt budget made x) (Limits.withLinks ⟨T.tagged.Fits x, turns, queries, bitChecks⟩) fun h view =>
    (SearchesFind h → (T.tagged.best.named (keys.namesAt made)).Shows T.links T.someTagged T.blank (fun _ => True) (2 ^ 26) x budget h view) ∧ KL.Keyed.Lies view :=
  let C := T.tagged.best; let N := keys.namesAt made; have u := steady formed.1 T
  HoldsInEveryRun.both (Troupe.Steady.servesFound (C := C.named N) T.someTagged T.blank (2 ^ 26) (V := fun _ => True) (u.1.named (C := C) N) (u.2.namedLink (C := C) N) x budget
    ⟨T.tagged.Fits x, turns, queries, bitChecks⟩ fun _ _ k => (congrFun₃ (Troupe.same_named (C := C) N).1 ..).mpr k.met) (T.tagged.liesUnder _ _ _ _ _ _ _)
set_option maxHeartbeats 800000 in
theorem found [Lifetime] : HoldsInEveryRun (routine.onceUnruled budget) staff.askedLimits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → staff.OnceServed budget s w hash view := by
  let T := adopting routine
  have added := Recast.holdsBehind (R := fun made : Stamps => ((keys.heldAt made).latelyStamped keys.named ℕ (keys.outer.stamp made)).withLinks (List ProofFiles)) (back := Option.map id) (part := fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (same := fun _ => rfl) (kept := fun _ => id)
    (first := keys.outer.make.asExperimentStep) (limits := Limits.withLinks ⟨T.tagged.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (keeps formed T 0 0) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) (G := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    fun made => bare (budget := budget) formed T made (w, s) Lifetime.turns (2 ^ 64) (2 ^ 64)
  have k := HoldsInEveryRun.onRequests (I := keys.askedTurns) (change := (Cards.Rooms.scores staff.tagged staff.firstClass w).tag) (admits := staff.askedLimits.admits) added (Keyed.Serve.admitted routine)
  rw [Routine.onceUnruled, funext (adopted routine)]
  rintro run _ view seen finds hash rfl tags
  obtain ⟨made, ran, u, ⟨⟨shows, lies⟩, -⟩, v⟩ := k run _ view seen
  obtain rfl : made = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ ran)
  let made := keys.outer.make.evaluate (endRule.on hash); let X := keys.heldAt made; let N := X.madeAt (endRule.on hash)
  have modes : u.batches.map (·.1) = view.batches.map (·.1) := by
    have := congrArg (fun x : ServiceView keys.askedTurns => x.batches.map (·.1)) v
    simp only [ServiceView.onRequests, Recast.view, List.map_map] at this
    exact Eq.trans (List.map_congr_left fun ⟨m, _⟩ _ => by cases m <;> rfl) this.symm
  have tags' : ∀ y ∈ u.batches, ∀ m ∈ y.1, Sealing.Tagged N keys.named (endRule.on hash) m := fun y a m b => by
    obtain ⟨z, c, e⟩ := List.mem_map.1 (modes ▸ List.mem_map_of_mem a : y.1 ∈ view.batches.map (·.1)); exact tags z c m (e ▸ b)
  have e : (untagged view).onRequests (Cards.Rooms.scores staff.troupe staff.firstClass w).tag = ((X.stamped N keys.named ℕ (keys.outer.stamp made)).withLinks _).view (endRule.on hash) u := by
    refine Eq.trans (b := untagged (view.onRequests (Cards.Rooms.scores staff.tagged staff.firstClass w).tag)) ?_ ?_
    · simp only [untagged, ServiceView.onRequests, List.map_map]; congr 1; exact List.map_congr_left fun ⟨m, _⟩ _ => by cases m <;> rfl
    exact (congrArg untagged v).trans (Sealing.latelyStamped_view tags')
  refine served (made := made) ?_ tags
  rw [e]
  have good m : X.Honest (endRule.on hash) (N.at (N.run.evaluate (endRule.on hash)) m) m := let k := Keyed.Late.Any.Proof.honest formed.1 (endRule.on hash) m
    ⟨k.1, ⟨k.2.1, k.2.2, by show given ≠ indexWord; decide, by rintro _ ⟨⟩; show guardWord ≠ indexWord; decide⟩, k.3, k.4, k.5⟩
  exact Outer.serves (u := u) (bridged formed _) (let ⟨_, _, _, b, _⟩ := shows finds; b) lies (Sealing.serves (T := T.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder T.tagged T.someTagged T.blank (keys.namesAt made)) (later := Cards.Rooms.renewalsUnder T.tagged T.links T.someTagged T.blank (keys.namesAt made)) (x := (w, s))
    (relation := staff.troupe.relation w) (right := staff.troupe.right (w, s)) (slots := fun m => (staff.troupe.room m.1).slots) (X := X) (named := keys.named) (N := N) (hash := endRule.on hash) (linkedAt T made _ _) good (fun _ => ⟨rfl, rfl, rfl⟩) tags' (shows finds))
include renews
theorem across (standIn : keys.Staff) (same : standIn.plans = staff.plans) (made turns queries bitChecks x n) :
    Sealed.FromTables (I := turnsAt staff.tagged.Mode) n (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (keys.namesAt made)) (staff.bareAt budget made x)
      (leakWithLinks (staff.tagged.best.tells x)) (Limits.withLinks ⟨staff.tagged.Fits x, turns, queries, bitChecks⟩) (linkBound budget.links turns (queries + n) (2 ^ 51)) := by
  obtain ⟨-, q, p⟩ := Keys.Proof.steady staff; have r := steady formed.1 staff; have r₀ := steady formed.1 standIn; have e := Keys.Keyed.Proof.idle formed.1 standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := staff.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := staff.tagged.verdict) r r₀ q p e renews.1 renews.2.2 _ turns queries bitChecks x n
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hides [Lifetime] (standIn : keys.Staff) (same : standIn.plans = staff.plans) : ZeroKnowledgeBy (standIn.onceSimulator budget) (routine.onceUnruled budget) (staff.askedLeak s w) staff.askedLimits
    (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (2 ^ 48 + (5 * 2 ^ 47 + 4)) + (0 + 2 ^ 49) + 2 ^ 42) (2 ^ 51)) := by
  let T := adopting routine; let labels := Cards.Rooms.scores staff.tagged staff.firstClass w
  have z := Sealed.hides (PublicFiles.cheap (formed.2 keys.base).1 (keys.accepted _)).1 fun made => across formed (staff := T) renews standIn same made Lifetime.turns (2 ^ 64 + Lifetime.turns * (2 ^ 48 + (5 * 2 ^ 47 + 4)) + (0 + 2 ^ 49)) (2 ^ 64) (w, s) (2 ^ 42)
  have added := Recast.hidesBehind (R := fun made : Stamps => ((keys.heldAt made).latelyStamped keys.named ℕ (keys.outer.stamp made)).withLinks (List ProofFiles)) (back := Option.map id) (part := fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (same := fun _ => rfl) (kept := fun _ => id)
    (limits := Limits.withLinks ⟨T.tagged.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (keeps formed T 0 0) (told := leakWithLinks (T.tagged.best.tells (w, s))) (by rintro _ _ ⟨_ | _, _⟩ <;> rfl) (fun made => (adds formed made).withLinks _) (by exact z)
  have k := Grading.zeroKnowledge (I := keys.askedTurns) labels (limits := Limits.withLinks ⟨fun m => T.troupe.Fits (w, s) (keys.named m).1, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (grading := staff.askedLimits) ⟨rfl, rfl, rfl, Keyed.Serve.admitted routine⟩ (fun _ _ _ _ _ => trivial) added
  have e : staff.askedLeak s w = labels.leak (leakWithLinks (T.tagged.best.tells (w, s))) := funext fun ⟨m, members⟩ => by
    rw [Staff.askedLeak, ← leak_eq, routedLeak, PMF.map_comp]; cases m <;> exact PMF.map_id _
  rw [Routine.onceUnruled, funext (adopted routine), e]; exact k
end Once.Serve
/-- **Statements 4 and 5 under all keys, for keys of no list**, with any routine, by the simulator of any staff on the same plans. One budget counts the batches under all keys. Statement 5 holds at all tags of batches. -/
theorem Once.routinesServe [Lifetime] (formed : keys.FormedOnce) (staff other : keys.Staff) (same : other.plans = staff.plans) (budget) (renews : staff.Renews budget) {safeguard weights} (routine : Routine staff safeguard weights) :
    HoldsInEveryRun (routine.onceService budget) staff.askedLimits (staff.OnceServed budget safeguard weights) ∧
    ZeroKnowledgeBy (other.onceSimulator budget) (routine.onceService budget) (staff.askedLeak safeguard weights) staff.askedLimits (Lifetime.error (2 ^ 52)) :=
  ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Once.Serve.found formed routine) (fun _ _ _ => id) run h view seen h rfl,
    fun run => ((Once.Serve.hides formed routine renews other same).underRule endRule_rare run).imp_left (·.trans (by simp only [linkBound]; grw [renews.2.1]; over_turns))⟩
end KL.Final.Keys
