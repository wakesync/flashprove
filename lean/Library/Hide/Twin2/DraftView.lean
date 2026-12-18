-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftView.lean: the public side of a draft in world I is rendered from the view, the labels, drawn salts and what is public of the start.
-/
import Hide.Twin2.MakerI
import Hide.Twin2.ViewBridge
import Hide.Twin2.DraftPlay
import Hide.Twin2.RunBlind

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type}

/-! ## 1. The render -/

/-- What is kept of the start for later batches, without secrets: the release without its trees, the labels, and the copies' salts by secret, copy and place. -/
structure Shelf where
  kept : Kept
  labels : At → Digest
  salts : ℕ → ℕ → ℕ → Bytes

def noTrees (kept : Kept) : Kept := { kept with model := { kept.model with trees := fun _ => [] }, safeguard := { kept.safeguard with trees := fun _ => [] } }

section
variable (protocol : Protocol Weights Safeguard Verdict) (shelf : Shelf)

/-- Name and shape of the copies of each secret. -/
def copiesOf : List (protocol.Name × TreeShape) := protocol.model.copy :: protocol.safeguard.toList.map (·.copy)

def seenOf (copy : ℕ) : List (protocol.Name × HashCore.Hide.Twin2.Shown) :=
  (copiesOf protocol).zipIdx.map fun o => (o.1.1, (TL.of shelf.labels (At.copy o.2 copy) 0).shown o.1.2 (shelf.salts o.2 copy))

def slotsA (seals : List Bytes) : Addr Bd (List (List Bytes)) := do
  let leaves ← seals.zipIdx.mapM fun sealed => ask (Bd.slot sealed.2) (tagged 22 sealed.1)
  levelsA Bd.slots 0 1 (Nat.clog 2 leaves.length) leaves

variable (ω : Bd → Digest) (σ : ℕ × ℕ → Bytes) (copy : ℕ) (shared : Shared protocol) (seals : List Bytes) (statements : Bytes × Bytes)

/-- The proof, replayed from the moves. -/
def proofOf : Addr.Out Bd Bytes :=
  Addr.labRun ω (attemptA Bd.proof (showsAt ω Bd.proof fun k p => σ (k, p)) protocol.label
    (protocol.configuration ++ shelf.kept.hashes ++ statements.1 ++ shared.2.1 ++ (top (Addr.labRun ω (slotsA seals)).1 ++ shared.1 ++ statements.2)) shared.2.2.1
    (seenOf protocol shelf copy))

def filesOf : ProofFiles :=
  ⟨shelf.kept.model.weightsFile, shelf.kept.model.namesFile copy, shared.2.1 ++ top (Addr.labRun ω (slotsA seals)).1 ++ shared.1 ++ (proofOf protocol shelf ω σ copy shared seals statements).1, [],
    shelf.kept.safeguard.commitment, shelf.kept.safeguard.weightsFile, shelf.kept.safeguard.namesFile copy⟩

/-- The proof's trees where they are opened. -/
def treesNow (moves : List (Move protocol.Name)) : List (Addr.Entry Bd) :=
  (oraclesOf moves).zipIdx.flatMap fun o => lift Bd.proof o.2 ((TL.of ω Bd.proof o.2).now o.1.2 (leavesAt moves o.1.1 fun p => σ (o.2, p)) (FlashProve.Compiler.opened moves o.1.1))

def nowOf : Entries :=
  logEntries ((Addr.labRun ω (slotsA seals)).2 ++ (proofOf protocol shelf ω σ copy shared seals statements).2 ++ treesNow protocol ω σ shared.2.2.1)

def copiesNow (moves : List (Move protocol.Name)) : Entries :=
  logEntries ((copiesOf protocol).zipIdx.flatMap fun o => lift (At.copy o.2 copy) 0
    ((TL.of shelf.labels (At.copy o.2 copy) 0).now o.1.2 (leavesAt moves o.1.1 (shelf.salts o.2 copy)) (copyOpened protocol moves o.2)))

end

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

def draftOf (mode : T.Mode) (shelf : Shelf) (ω : Bd → Digest) (σ : Salts) (copy : ℕ) (shared : Shared (protocol mode)) (drawn : ℕ → Bytes) (statements : Bytes × Bytes) :
    Draft (Σ mode, (protocol mode).Outcome) :=
  let seals := sealLeaves (protocol := protocol) mode drawn
  let slots := (Addr.labRun ω (slotsA seals)).1
  trim (protocol mode).slots ⟨filesOf (protocol mode) shelf ω σ.1 copy shared seals statements, top slots, ⟨mode, shared.2.2.2⟩, fun slot =>
    ⟨sealAt (protocol := protocol) mode drawn slot 0, sealAt (protocol := protocol) mode drawn slot 1, sealAt (protocol := protocol) mode drawn slot 2,
      sealAt (protocol := protocol) mode drawn slot 3, σ.2.1 slot, σ.2.2 slot, neighbours slots [slot]⟩⟩

/-- **Render.draft.** -/
def draftJ (oracles : ℕ) (values : BitString → Option Digest) (shelf : Shelf) (b : Batch T.Mode) (ω : Bd → Digest) (v : View (protocol := protocol) (Report := Report) b.mode) (t : Table) :
    PMF (Draft (Σ mode, (protocol mode).Outcome) × Table) :=
  (saltLaw oracles (protocol b.mode).slots).bind fun σ => (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun drawn =>
    (onTable ((statementsOf shelf.kept v.1).withValues values) t).map fun r => (draftOf b.mode shelf ω σ v.1 v.2.1 drawn r.1,
      add r.2 (nowOf (protocol b.mode) shelf ω σ.1 v.1 v.2.1 (sealLeaves (protocol := protocol) b.mode drawn) r.1 ++ copiesNow (protocol b.mode) shelf v.1 v.2.1.2.2.1))

/-! ## 2. A value and its shelf -/

/-- The trees that a batch on this copy is given. -/
def treesAt (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (copy : ℕ) : List (protocol.Name × Tree) :=
  (kept.model.trees copy).map ((copyNames protocol).1, ·) ++ (kept.safeguard.trees copy).map ((copyNames protocol).2, ·)

/-- The copies' contents under the shelf's salts. -/
def givenOf {Name : Type} (shelf : Shelf) (held : List (Held Name)) (copy : ℕ) : Oracles Name :=
  held.zipIdx.map fun h => ((h.1.copy copy).1, (h.1.copy copy).2.1, fun p => (shelf.salts h.2 copy p, ((h.1.copy copy).2.2 p).2))

/-- The value holds the copies of this randomness under the shelf's labels and salts. -/
structure Shelved (value : Value protocol Tape) (shelf : Shelf) (secrets : Secrets) (string : List Bytes) (coins : ℕ → SetupCoins) (randomness : T.Randomness) : Prop where
  kept : noTrees value.kept = noTrees shelf.kept
  drawn : value.kept.string = string
  provers : value.provers = fun mode => honest.strategy mode secrets randomness
  data : ∀ mode copy, 1 ≤ copy → copy ≤ (protocol mode).model.copies → let data := (honest.offline mode secrets string coins randomness).map (·.data copy)
    value.kept.model.data copy = data.getD 0 ([], []) ∧ value.kept.safeguard.data copy = data.getD 1 ([], [])
  trees : ∀ mode copy, 1 ≤ copy → copy ≤ (protocol mode).model.copies →
    List.Forall₂ (fun tree o => tree.1 = o.1.1 ∧ ∀ places, (∀ p ∈ places, p < o.1.2.1.leaves) →
      tree.2.opening places = (Addr.labRun shelf.labels (buildA (At.copy o.2 copy) 0 o.1.2.1 o.1.2.2)).1.opening places)
      (treesAt (protocol mode) value.kept copy) (givenOf shelf (honest.held mode secrets string coins randomness) copy).zipIdx
  log : ∀ mode copy, 1 ≤ copy → copy ≤ (protocol mode).model.copies → ∀ e s a, e.1 = At.copy s copy a → (e ∈ value.log ↔
    ∃ o ∈ (givenOf shelf (honest.held mode secrets string coins randomness) copy)[s]?, e ∈ lift (At.copy s copy) 0 ((TL.of shelf.labels (At.copy s copy) 0).log o.2.1 o.2.2))

/-! ## 3. Tools -/

section tools
variable {A Name : Type} (ω : A → Digest) (i : Ad → A)

theorem levelA_at (tree height : ℕ) : ∀ (k : ℕ) (level : List Bytes), ∀ e ∈ (Addr.labRun ω (levelA i tree height k level)).2, ∃ a, e.1 = i a
  | _, [], _, m | _, [_], _, m => nomatch m
  | k, _ :: _ :: rest, e, m => by
    simp only [levelA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.singleton_append, List.mem_cons] at m
    exact m.elim (fun q => ⟨_, congrArg Prod.fst q⟩) (levelA_at tree height (k + 1) rest e)

theorem levelsA_at (tree : ℕ) : ∀ (height up : ℕ) (level : List Bytes), ∀ e ∈ (Addr.labRun ω (levelsA i tree up height level)).2, ∃ a, e.1 = i a
  | 0, _, _, _, m => nomatch m
  | height + 1, up, level, e, m => by
    simp only [levelsA, labRun_bind, labRun_pure, List.append_nil, List.mem_append] at m
    exact m.elim (levelA_at ω i tree up 0 level e) (levelsA_at tree height _ _ e)

theorem locOf_ad (k : ℕ) (l : Loc) : locOf (l.ad k) = some l := by cases l <;> rfl

theorem seen_ad (shape : TreeShape) (P : Finset ℕ) (k : ℕ) (l : Loc) : Seen shape P (l.ad k) ↔ l.Shown shape P := by simp [Seen, locOf_ad]

theorem alike_built (labels : At → Digest) (copy : ℕ) : ∀ (given : Oracles Name) (k : ℕ),
    Alike ((given.zipIdx k).map fun o => (o.1.1, (Addr.labRun labels (buildA (At.copy o.2 copy) 0 o.1.2.1 o.1.2.2)).1))
      ((given.zipIdx k).map fun o => (o.1.1, (TL.of labels (At.copy o.2 copy) 0).shown o.1.2.1 fun p => (o.1.2.2 p).1)) given
  | [], _ => .nil
  | _ :: rest, k => .cons (shown_of ..) (alike_built labels copy rest (k + 1))

variable [DecidableEq Name]

theorem open_alike {build : (Name × TreeShape × Leaves) × ℕ → Tree} {places : List ℕ} {name : Name} : ∀ {trees : List (Name × Tree)} {given : Oracles Name} {k : ℕ},
    List.Forall₂ (fun tree o => tree.1 = o.1.1 ∧ ∀ places, (∀ p ∈ places, p < o.1.2.1.leaves) → tree.2.opening places = (build o).opening places) trees (given.zipIdx k) →
    (∀ o ∈ given.lookup name, ∀ p ∈ places, p < o.1.leaves) →
      (trees.lookup name).map (·.opening places) = (((given.zipIdx k).map fun o => (o.1.1, build o)).lookup name).map (·.opening places)
  | _, [], _, .nil, _ => rfl
  | (_, _) :: _, (n, o) :: rest, k, .cons ⟨rfl, same⟩ more, inside => by
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons] at inside ⊢
    cases e : name == n with
    | true => exact congrArg some (same places (inside o (by simp [e])))
    | false => exact open_alike more (by simpa [e] using inside)

theorem lookup_first {X : Type} : ∀ {l : List (Name × X)} {o}, l[0]? = some o → l.lookup o.1 = some o.2
  | (_, _) :: _, _, rfl => List.lookup_cons_self

theorem lookup_second {X : Type} : ∀ {l : List (Name × X)} {o}, l[1]? = some o → (∀ a, l[0]? = some a → o.1 ≠ a.1) → l.lookup o.1 = some o.2
  | (n, x) :: (_, _) :: _, _, rfl, other => by rw [List.lookup_cons, beq_false_of_ne (other (n, x) rfl)]; exact List.lookup_cons_self

theorem attempt_now (shows label statement) (moves : List (Move Name)) (seen) : ∀ e ∈ (Addr.labRun ω (attemptA i shows label statement moves seen)).2,
    ∃ a, e.1 = i a ∧ ∀ {α : Type} (play : Play Name α), proofClass play a = .now := by
  intro e m
  simp only [attemptA, labRun_bind, List.mem_append] at m
  rcases m with m | m
  · exact ⟨.state 0, congrArg Prod.fst (List.mem_singleton.1 m), fun _ => rfl⟩
  · obtain ⟨l, e', -, within⟩ := replay_addresses ω i shows moves _ seen [] ⟨0, 1, 0, 0⟩ _ le_rfl
    obtain ⟨a, mem, q⟩ := List.mem_map.1 (e' ▸ List.mem_map_of_mem (f := Prod.fst) m)
    refine ⟨a, q.symm, fun _ => ?_⟩
    have := within a mem
    cases a <;> first | rfl | exact this.elim

theorem proofClass_ad {α : Type} (play : Play Name α) {k : ℕ} {o} (found : play.sent[k]? = some o) (l : Loc) :
    proofClass play (l.ad k) = .now ↔ l.Shown o.2.1 (FlashProve.Compiler.opened play.moves o.1) := by
  rw [← seen_ad _ _ k]
  cases l <;> simp [proofClass, Loc.ad, found]

end tools

theorem slotsA_now (ω : Bd → Digest) (seals) (protocol : Protocol Weights Safeguard Verdict) (kept prover) :
    ∀ e ∈ (Addr.labRun ω (slotsA seals)).2, draftClass protocol kept prover ω e.1 = .now := fun e m => by
  simp only [slotsA, labRun_bind, labRun_mapM, labRun_ask, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
  rcases m with ⟨_, -, rfl⟩ | m
  · rfl
  · obtain ⟨a, q⟩ := levelsA_at ω _ _ _ _ _ e m
    rw [q]; rfl

theorem held_copies (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (string coins copy) :
    (committers.held string coins).map (fun h => ((h.copy copy).1, (h.copy copy).2.1)) = copiesOf protocol := by
  have rest : ∀ (o : Option (Committed protocol.Name Safeguard)) (f : ∀ part, o = some part → part.Prover),
      (o.pelim [] fun part mem => [(f part mem).held string (coins 1)]).map (fun h => ((h.copy copy).1, (h.copy copy).2.1)) = o.toList.map (·.copy) := by
    rintro (_ | _) _ <;> rfl
  exact congrArg (_ :: ·) (rest _ _)

theorem copiesOf_at (protocol : Protocol Weights Safeguard Verdict) {s o} (found : (copiesOf protocol)[s]? = some o) :
    o.2 = copyShape protocol s ∧ (s = 0 ∧ o.1 = (copyNames protocol).1 ∨ s = 1 ∧ o.1 = (copyNames protocol).2) := by
  unfold copiesOf copyShape copyNames at *
  cases e : protocol.safeguard <;> rcases s with _ | _ | s <;> simp_all

theorem draftA_run (protocol : Protocol Weights Safeguard Verdict) (kept prover seals statements) (ω : Bd → Digest) :
    Addr.labRun ω (draftA protocol kept prover seals statements) =
      let slots := Addr.labRun ω (slotsA seals)
      let written := Addr.labRun ω (writeA (fun _ => Bd.proof) (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) false protocol.label
        (protocol.configuration ++ kept.hashes ++ statements.1 ++ · ++ (top slots.1 ++ prover.free ++ statements.2)) (treesAt protocol kept prover.copy))
      (((⟨kept.model.weightsFile, kept.model.namesFile prover.copy, written.1.1 ++ top slots.1 ++ prover.free ++ written.1.2.1, [],
        kept.safeguard.commitment, kept.safeguard.weightsFile, kept.safeguard.namesFile prover.copy⟩, slots.1, written.1.2.2.1), written.1.2.2.2), slots.2 ++ written.2) := by
  simp only [draftA, slotsA, labRun_bind, labRun_pure, List.append_nil, treesAt]
  exact Prod.ext rfl (List.append_assoc ..).symm

theorem treeKeys_mem (oracles k p : ℕ) : (k, p) ∈ treeKeys oracles ↔ k < oracles ∧ p < 2 ^ 40 := by
  rw [treeKeys, List.mem_product, List.mem_range, List.mem_range]

attribute [local irreducible] treeKeys

/-! ## 4. The file at drawn salts is the render of the view -/

section
variable {honest} {admits sizes} (small : honest.Small admits sizes) {before : Before T Secrets} (runs : honest.Runs before admits) {value : Value protocol Tape} {shelf : Shelf}
  (h : Shelved honest value shelf before.secrets before.string before.coins before.randomness) {tape} (drawnTape : tape ∈ (lawOf (honest.seededTape before.batch.mode)).support)
  {S v} {σ : Salts} {drawn ω} {P} (hP : salted sizes.oracles σ (honest.prover before tape) = P) (ok : DraftOk S v before.batch.mode value.kept P drawn ω)
include small runs h drawnTape hP ok

set_option maxHeartbeats 400000 in
theorem filed_render (told : Told Report) (statements) :
    let view := honest.view before tape (tossesAt ω Bd.proof)
    let file := draftFiled before.batch.mode value P told drawn ω statements
    (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true ∧
    trim (protocol before.batch.mode).slots file.result.1 = draftOf before.batch.mode shelf ω σ view.1 view.2.1 drawn statements ∧
    (∀ e, e ∈ file.now ↔ e ∈ nowOf _ shelf ω σ.1 view.1 view.2.1 (sealLeaves (protocol := protocol) before.batch.mode drawn) statements) ∧
    ∀ e, e ∈ file.again ↔ e ∈ copiesNow _ shelf view.1 view.2.1.2.2.1 := by
  intro view file
  obtain ⟨one, le, kept, finds, -, -⟩ := ok
  obtain ⟨copyEq, freeEq⟩ := salted_copy sizes.oracles σ (honest.prover before tape)
  rw [hP] at copyEq freeEq
  rw [copyEq] at one le
  obtain ⟨⟨-, regular, few⟩, -⟩ := small.online before runs tape drawnTape
  set s0 := (honest.attempts before tape false).2
  set G := givenOf shelf (honest.held before.batch.mode before.secrets before.string before.coins before.randomness) (honest.prover before tape).copy
  have shapes : G.map (fun o => (o.1, o.2.1)) = (honest.copies before tape).map fun o => (o.1, o.2.1) := by
    simp only [G, givenOf, Honest.copies, List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (honest.held ..), List.map_map]
    rfl
  have named : G.map (fun o => (o.1, o.2.1)) = copiesOf (protocol before.batch.mode) := by
    rw [shapes, Honest.copies, List.map_map]
    exact held_copies ..
  have along : s0.play (tossesAt ω Bd.proof) G [] [] = honest.play before tape (tossesAt ω Bd.proof) := by
    obtain ⟨more, a, b⟩ := Twin.play_congr (tossesAt ω Bd.proof) (given := honest.copies before tape) (given' := G) (by
      simp only [G, givenOf, Honest.copies, List.map_map]
      conv_lhs => rw [← List.zipIdx_map_fst 0 (honest.held ..), List.map_map]
      rfl) s0 [] [] [] rfl
    rw [b, ← a]
    rfl
  rw [← shapes] at regular
  set play := honest.play before tape (tossesAt ω Bd.proof)
  have attempt : P.attempts value.kept.string (value.kept.model.data P.copy) (value.kept.safeguard.data P.copy) false =
      ((honest.attempt before tape).1, saltAll (treeKeys sizes.oracles) σ.1 s0) := by
    obtain ⟨a, b⟩ := h.data _ _ one le
    rw [copyEq, h.drawn, a, b, ← hP, salted_attempt]
    rfl
  have saltedPlay : (saltAll (treeKeys sizes.oracles) σ.1 s0).play (tossesAt ω Bd.proof) G [] [] = { play with sent := sentAll (treeKeys sizes.oracles) σ.1 play.sent } := by rw [play_saltAll, along]
  obtain ⟨moves, result, sent⟩ := play_blind (tossesAt ω Bd.proof) [] G (saltAll (treeKeys sizes.oracles) σ.1 s0) [] [] [] rfl
  have drafted : draftPlay (protocol before.batch.mode) value.kept P ω = (saltAll (treeKeys sizes.oracles) σ.1 s0).play (tossesAt ω Bd.proof) [] [] [] := by rw [draftPlay, attempt]
  rw [← drafted, saltedPlay] at moves result sent
  have openedEq (name) : FlashProve.Compiler.opened (draftPlay (protocol before.batch.mode) value.kept P ω).moves name = FlashProve.Compiler.opened play.moves name := by
    rw [← opened_blind, moves, opened_blind]
  replace finds : HashCore.Hide.Twin2.Finds ω Bd.proof play.moves 0 := (finds_blind ..).1 (moves ▸ (finds_blind ..).2 finds)
  obtain ⟨carries, inside⟩ := inside_play (tossesAt ω Bd.proof) G s0 [] [] 0 regular nofun (by simp [FlashProve.Compiler.opened])
  obtain ⟨mine, theirs⟩ := names_nodup (tossesAt ω Bd.proof) G s0 [] [] 0 regular nofun
  have told' := fun name o found place mem => contentAt_play (τ := (tossesAt ω Bd.proof)) (name := name) (o := o) (place := place) regular found mem
  rw [along] at carries inside mine theirs told'
  have own {k} {o : _ × TreeShape × Leaves} (found : play.sent[k]? = some o) {p} (mem : p ∈ FlashProve.Compiler.opened play.moves o.1) :
      p < o.2.1.leaves ∧ (k, p) ∈ treeKeys sizes.oracles ∧ contentAt play.moves o.1 p = (o.2.2 p).2 := by
    have look := mine o (List.mem_of_getElem? found)
    obtain ⟨o', ho', lt⟩ := inside _ p mem
    obtain rfl : o.2 = o' := Option.some.inj (look.symm.trans ho')
    refine ⟨lt, (treeKeys_mem ..).2 ⟨?_, lt.trans_le (carries o (List.mem_of_getElem? found)).2.1⟩, told' _ _ look p mem⟩
    exact (List.getElem?_eq_some_iff.1 found).1.trans_le (few (tossesAt ω Bd.proof)).2.2
  have sentShapes : play.sent.map (fun o => (o.1, o.2.1)) = oraclesOf play.moves := by rw [← along]; exact play_sent (tossesAt ω Bd.proof) G s0 [] [] rfl
  have seenEq : (G.zipIdx.map fun o => (o.1.1, (TL.of shelf.labels (At.copy o.2 (honest.prover before tape).copy) 0).shown o.1.2.1 fun p => (o.1.2.2 p).1)) =
      seenOf (protocol before.batch.mode) shelf (honest.prover before tape).copy := by
    rw [seenOf, ← named]
    exact List.ext_getElem (by simp) fun i _ _ => by simp [G, givenOf]
  have written (statement : Bytes → Bytes) :
      let out := Addr.labRun ω (writeA (fun _ => Bd.proof) (P.attempts value.kept.string (value.kept.model.data P.copy) (value.kept.safeguard.data P.copy)) false
        (protocol before.batch.mode).label statement (treesAt (protocol before.batch.mode) value.kept P.copy))
      let replay := Addr.labRun ω (attemptA Bd.proof (showsAt ω Bd.proof fun k p => σ.1 (k, p)) (protocol before.batch.mode).label (statement (honest.attempt before tape).1) play.moves
        (seenOf (protocol before.batch.mode) shelf (honest.prover before tape).copy))
      out.1 = ((honest.attempt before tape).1, replay.1, play.result) ∧ out.2.Perm (replay.2 ++ treeLogs ω Bd.proof (sentAll (treeKeys sizes.oracles) σ.1 play.sent) 0) := by
    intro out replay
    have alike := alike_built shelf.labels (honest.prover before tape).copy G 0
    have same := write_inside ω (fun _ => Bd.proof) (P.attempts value.kept.string (value.kept.model.data P.copy) (value.kept.safeguard.data P.copy)) (protocol before.batch.mode).label statement
      (trees := treesAt (protocol before.batch.mode) value.kept P.copy) (trees' := G.zipIdx.map fun o => (o.1.1, (Addr.labRun shelf.labels (buildA (At.copy o.2 (honest.prover before tape).copy) 0 o.1.2.1 o.1.2.2)).1)) G
    have base := write_replay ω (fun _ => Bd.proof) (P.attempts value.kept.string (value.kept.model.data P.copy) (value.kept.safeguard.data P.copy)) false (protocol before.batch.mode).label statement alike
    simp only [attempt, saltedPlay] at same base
    have moved := same finds fun names places marked found mem name named' => open_alike (by rw [copyEq]; exact h.trees _ _ one le) fun o ho p mp => by
      obtain ⟨o', ho', lt⟩ := inside name p (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨.answer names places marked found, mem, by simpa [named'] using mp⟩))
      obtain rfl : o = o' := Option.some.inj ((theirs name o ho).symm.trans ho')
      exact lt
    have resalted := attempt_blind (ω := ω) (ω' := ω) (i := Bd.proof) (fun _ _ => rfl) (shows := showsAt ω Bd.proof (saltsOf (sentAll (treeKeys sizes.oracles) σ.1 play.sent)))
      (shows' := showsAt ω Bd.proof fun k p => σ.1 (k, p)) (protocol before.batch.mode).label (statement (honest.attempt before tape).1) play.moves
      (seen := seenOf (protocol before.batch.mode) shelf (honest.prover before tape).copy) (List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ _ _ _ _ _ => rfl⟩) fun o mem => by
        have at_ := List.mem_zipIdx_iff_getElem?.1 mem
        rw [← sentShapes, List.getElem?_map] at at_
        obtain ⟨o', found, e⟩ := Option.map_eq_some_iff.1 at_
        refine shown_same (fun _ _ => rfl) fun salty p mp => ?_
        rw [← e] at salty mp
        obtain ⟨lt, key, -⟩ := own found mp
        simp only [saltsOf, sentAll_get, found, Option.map_some, Option.getD_some, saltsAt, if_pos (And.intro key (And.intro salty lt))]
    simp only [out, replay, moved, ← resalted, ← seenEq]
    exact base finds nofun
  have kepts : value.kept.hashes = shelf.kept.hashes ∧ value.kept.model.weightsFile = shelf.kept.model.weightsFile ∧ value.kept.model.namesFile = shelf.kept.model.namesFile ∧
      value.kept.safeguard.commitment = shelf.kept.safeguard.commitment ∧ value.kept.safeguard.weightsFile = shelf.kept.safeguard.weightsFile ∧
      value.kept.safeguard.namesFile = shelf.kept.safeguard.namesFile :=
    ⟨congrArg (·.hashes) h.kept, congrArg (·.model.weightsFile) h.kept, congrArg (·.model.namesFile) h.kept, congrArg (·.safeguard.commitment) h.kept,
      congrArg (·.safeguard.weightsFile) h.kept, congrArg (·.safeguard.namesFile) h.kept⟩
  have run : let out := draftRun before.batch.mode value.kept P drawn ω statements
      let seals := sealLeaves (protocol := protocol) before.batch.mode drawn
      out.1.1 = (filesOf _ shelf ω σ.1 view.1 view.2.1 seals statements, (Addr.labRun ω (slotsA seals)).1, play.result.1) ∧
      out.2.Perm ((Addr.labRun ω (slotsA seals)).2 ++ ((proofOf _ shelf ω σ.1 view.1 view.2.1 seals statements).2 ++ treeLogs ω Bd.proof (sentAll (treeKeys sizes.oracles) σ.1 play.sent) 0)) := by
    intro out seals
    obtain ⟨a, b⟩ := written ((protocol before.batch.mode).configuration ++ value.kept.hashes ++ statements.1 ++ · ++ (top (Addr.labRun ω (slotsA seals)).1 ++ P.free ++ statements.2))
    simp only [out, draftRun, draftA_run]
    refine ⟨?_, (b.append_left _).trans (by rw [freeEq, kepts.1]; exact .refl _)⟩
    rw [a, freeEq, copyEq, kepts.1, kepts.2.1, kepts.2.2.1, kepts.2.2.2.1, kepts.2.2.2.2.1, kepts.2.2.2.2.2]
    rfl
  refine ⟨result ▸ kept, ?_, fun e => ?_, fun e => ?_⟩
  · simp only [file, draftFiled, run.1, draftOf, trim, Draft.mk.injEq, true_and]
    refine ⟨rfl, funext fun slot => ?_⟩
    by_cases lt : slot < (protocol before.batch.mode).slots
    · simp only [if_pos lt, ← hP, salted_seat _ _ _ lt]
    · simp only [if_neg lt]
  · simp only [file, draftFiled, nowOf, logEntries, List.mem_map, List.mem_filter, run.2.mem_iff, List.mem_append, decide_eq_true_eq]
    refine exists_congr fun x => and_congr_left fun _ => ?_
    have trees : x ∈ treeLogs ω Bd.proof (sentAll (treeKeys sizes.oracles) σ.1 play.sent) 0 ∧ draftClass _ value.kept P ω x.1 = .now ↔ x ∈ treesNow _ ω σ.1 play.moves := by
      have shown {k} {o : _ × TreeShape × Leaves} (found : play.sent[k]? = some o) : (TL.of ω Bd.proof k).now o.2.1 (saltsAt (treeKeys sizes.oracles) σ.1 k o).2.2 (FlashProve.Compiler.opened play.moves o.1) =
          (TL.of ω Bd.proof k).now o.2.1 (leavesAt play.moves o.1 fun p => σ.1 (k, p)) (FlashProve.Compiler.opened play.moves o.1) := now_salts _ _ fun p mp _ => by
        obtain ⟨lt, key, content⟩ := own found mp
        refine ⟨?_, fun salty => by simp only [saltsAt, leavesAt, if_pos (And.intro key (And.intro salty lt))]⟩
        simp only [saltsAt, leavesAt, content]
        split_ifs <;> rfl
      have cls {k} {o : _ × TreeShape × Leaves} (found : play.sent[k]? = some o) (l : Loc) : draftClass _ value.kept P ω (.proof (l.ad k)) = .now ↔ l.Shown o.2.1 (FlashProve.Compiler.opened play.moves o.1) := by
        rw [draftClass, proofClass_ad _ (o := saltsAt (treeKeys sizes.oracles) σ.1 k o) (by rw [sent, sentAll_get, found]; rfl), openedEq]
        rfl
      simp only [treeLogs_eq, treesNow, ← sentShapes, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, sentAll_get, List.getElem?_map, Option.map_eq_some_iff, lift, List.mem_map]
      constructor
      · rintro ⟨⟨⟨a, k⟩, ⟨o, found, e⟩, y, mem, rfl⟩, now⟩
        dsimp only at found e mem now
        subst e
        refine ⟨(_, k), ⟨o, found, rfl⟩, y, ?_, rfl⟩
        rw [← shown found]
        exact List.mem_filter.2 ⟨mem, decide_eq_true ((cls found _).1 now)⟩
      · rintro ⟨⟨a, k⟩, ⟨o, found, e⟩, y, mem, rfl⟩
        dsimp only at found e mem
        subst e
        rw [← shown found] at mem
        have both := List.mem_filter.1 mem
        exact ⟨⟨(saltsAt (treeKeys sizes.oracles) σ.1 k o, k), ⟨o, found, rfl⟩, y, both.1, rfl⟩, (cls found y.1).2 (of_decide_eq_true both.2)⟩
    constructor
    · rintro ⟨a | a | a, now⟩
      exacts [.inl (.inl a), .inl (.inr a), .inr (trees.1 ⟨a, now⟩)]
    · rintro ((a | a) | a)
      · exact ⟨.inl a, slotsA_now ω _ _ _ _ x a⟩
      · obtain ⟨y, q, now⟩ := attempt_now ω Bd.proof _ _ _ _ _ x a
        exact ⟨.inr (.inl a), q ▸ now _⟩
      · exact ⟨.inr (.inr (trees.2 a).1), (trees.2 a).2⟩
  · have places (s) : copyOpened _ (draftPlay (protocol before.batch.mode) value.kept P ω).moves s = copyOpened _ play.moves s := by simp only [copyOpened, openedSecond, openedEq]
    have shown {s} {o : _ × TreeShape × Leaves} (found : G[s]? = some o) : o.2.1 = copyShape (protocol before.batch.mode) s ∧ ∀ t : TL, t.now o.2.1 o.2.2 (copyOpened _ play.moves s) =
        t.now o.2.1 (leavesAt play.moves o.1 (shelf.salts s (honest.prover before tape).copy)) (copyOpened _ play.moves s) := by
      have at_ (s) (o : _ × TreeShape × Leaves) (found : G[s]? = some o) := copiesOf_at (protocol before.batch.mode) (s := s) (o := (o.1, o.2.1)) (by rw [← named, List.getElem?_map, found]; rfl)
      refine ⟨(at_ s o found).1, fun t => t.now_congr _ fun p mp => Prod.ext ?_ ?_⟩
      · simp only [G, givenOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at found
        obtain ⟨_, -, rfl⟩ := found
        simp [leavesAt]
      · have look : G.lookup o.1 = some o.2 ∧ p ∈ FlashProve.Compiler.opened play.moves o.1 := by
          rcases (at_ s o found).2 with ⟨rfl, name⟩ | ⟨rfl, name⟩
          · refine ⟨?_, by simpa [copyOpened, show o.1 = _ from name] using mp⟩
            exact lookup_first found
          · simp only [copyOpened, one_ne_zero, if_false, openedSecond] at mp
            split_ifs at mp with same
            · cases mp
            refine ⟨?_, by simpa [show o.1 = _ from name] using mp⟩
            exact lookup_second found fun a first e => same ((show o.1 = _ from name).symm.trans (e.trans ((at_ 0 a first).2.resolve_right (by simp)).2))
        exact (told' _ _ (theirs _ _ look.1) p look.2).symm
    simp only [file, draftFiled, shownAgain, copiesNow, logEntries, List.mem_map, List.mem_filter, decide_eq_true_eq, places, copyEq, ← named, List.mem_flatMap,
      List.mem_zipIdx_iff_getElem?, List.getElem?_map, Option.map_eq_some_iff]
    refine exists_congr fun x => and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨mem, s, a, q, seen⟩
      obtain ⟨o, found, mem⟩ := (h.log _ _ one le x s a q).1 mem
      obtain ⟨y, inLog, rfl⟩ := List.mem_map.1 mem
      obtain rfl : y.1.ad 0 = a := by injection q
      refine ⟨(_, s), ⟨o, found, rfl⟩, List.mem_map.2 ⟨y, ?_, rfl⟩⟩
      rw [seen_ad, ← (shown found).1] at seen
      exact (congrArg (y ∈ ·) ((shown found).2 _)).mp (List.mem_filter.2 ⟨inLog, decide_eq_true seen⟩)
    · rintro ⟨⟨a, s⟩, ⟨o, found, e⟩, mem⟩
      dsimp only at found e mem
      subst e
      obtain ⟨y, inNow, rfl⟩ := List.mem_map.1 mem
      have both := List.mem_filter.1 ((congrArg (y ∈ ·) ((shown found).2 _)).mpr inNow)
      refine ⟨(h.log _ _ one le _ s _ rfl).2 ⟨o, found, List.mem_map.2 ⟨y, both.1, rfl⟩⟩, s, _, rfl, (seen_ad ..).2 ?_⟩
      rw [← (shown found).1]
      exact of_decide_eq_true both.2

end

/-! ## 5. The law of a draft -/

/-- The honest views on given members, with what is told drawn by the slots. -/
def seenBy (string : List Bytes) (secrets : Secrets) (members : Batch T.Mode → List (ClientRequest × Bool)) (told : Batch T.Mode → (ℕ → ℕ) → PMF (Told Report))
    (coins : ℕ → SetupCoins) (randomness : T.Randomness) (b : Batch T.Mode) (tosses : Tosses) : PMF (Option (View (protocol := protocol) (Report := Report) b.mode)) :=
  let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
  (lawOf (honest.seededTape b.mode)).bind fun tape => (told b (honest.slot tape)).map fun told =>
    if (honest.play before tape tosses).result.2 then some ((honest.view before tape tosses).1, (honest.view before tape tosses).2.1, told) else none

/-- What a batch tells, from the slots. -/
def toldAt (secrets : Secrets) (b : Batch T.Mode) (slot : ℕ → ℕ) : Told Report :=
  let corrupted := b.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun member => honest.relation secrets b.mode member.1.1.prompt member.1.1.output, corrupted.map fun member => slot member.2),
    honest.reports secrets b.mode (b.members.map (·.1)) slot)

theorem realSeen_eq (string secrets) : realSeen (honest := honest) string secrets = seenBy honest string secrets (·.members) fun b slot => PMF.pure (toldAt honest secrets b slot) := by
  funext coins randomness b tosses
  simp only [realSeen, seenBy, keptLaw, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun tape => congrArg PMF.pure ?_)
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl

theorem blankSeen_eq (string told) : blankSeen (honest := honest) string told = seenBy honest string honest.blank (fun _ => []) fun b _ => told b := by
  funext coins randomness b tosses
  simp only [blankSeen, realSeen, seenBy, keptLaw, obind]
  refine (PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun tape => ?_))
  dsimp only [Function.comp]
  split_ifs
  · rfl
  · exact (PMF.map_const _ _).symm

variable {honest} in
/-- **MakerViews.draft** at a value and its shelf. -/
theorem draft_views {admits sizes} (form : honest.Form admits sizes) {string secrets coins randomness} {value : Value protocol Tape} {shelf : Shelf}
    (h : Shelved honest value shelf secrets string coins randomness) (S v) (side : Side protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool)) (b : Batch T.Mode)
    (texts : side.texts b = (members b).map fun member => (member.1.prompt, member.1.output))
    (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ admits) (t : Table) :
    UnderA ((fileP t (draftLaw honest S v side value b)).map (Option.map fun r => ((trim (protocol b.mode).slots r.1.1, r.1.2), r.2)))
      ((Addr.labLaw (S b.mode)).bind fun ω => obind (seenBy honest string secrets members side.told coins randomness b (tossesAt ω Bd.proof)) fun view =>
        (draftJ sizes.oracles v shelf b ω view t).map fun made => some ((made.1, view.2.2), made.2)) := by
  let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
  have fresh : seatedAt honest side value b = (lawOf (honest.seededTape b.mode)).bind fun tape => (saltLaw sizes.oracles (protocol b.mode).slots).map fun σ =>
      (salted sizes.oracles σ (honest.prover before tape), honest.slot tape) := by
    rw [seatedAt, h.provers, texts]
    exact salted_law sizes.oracles _ _ (form.saltsOnline b.mode secrets randomness _)
  let last (ω : Bd → Digest) (tape : Tape b.mode) (told : Told Report) (σ : Salts) (drawn : ℕ → Bytes) : PMF (Option ((Draft (Σ mode, (protocol mode).Outcome) × Told Report) × Table)) :=
    let view := honest.view before tape (tossesAt ω Bd.proof)
    if (honest.play before tape (tossesAt ω Bd.proof)).result.2 then (onTable ((statementsOf shelf.kept view.1).withValues v) t).map fun r =>
      some ((draftOf b.mode shelf ω σ view.1 view.2.1 drawn r.1, told), add r.2 (nowOf (protocol b.mode) shelf ω σ.1 view.1 view.2.1 (sealLeaves (protocol := protocol) b.mode drawn) r.1 ++
        copiesNow (protocol b.mode) shelf view.1 view.2.1.2.2.1)) else PMF.pure none
  have right : ((Addr.labLaw (S b.mode)).bind fun ω => obind (seenBy honest string secrets members side.told coins randomness b (tossesAt ω Bd.proof)) fun view =>
        (draftJ sizes.oracles v shelf b ω view t).map fun made => some ((made.1, view.2.2), made.2)) =
      (lawOf (honest.seededTape b.mode)).bind fun tape => (saltLaw sizes.oracles (protocol b.mode).slots).bind fun σ => (side.told b (honest.slot tape)).bind fun told =>
        (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun drawn => (Addr.labLaw (S b.mode)).bind fun ω => last ω tape told σ drawn := by
    have inner (ω) : (obind (seenBy honest string secrets members side.told coins randomness b (tossesAt ω Bd.proof)) fun view =>
        (draftJ sizes.oracles v shelf b ω view t).map fun made => some ((made.1, view.2.2), made.2)) = (lawOf (honest.seededTape b.mode)).bind fun tape =>
          (side.told b (honest.slot tape)).bind fun told => (saltLaw sizes.oracles (protocol b.mode).slots).bind fun σ =>
            (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun drawn => last ω tape told σ drawn := by
      simp only [obind, seenBy, PMF.bind_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun tape => congrArg (PMF.bind _) (funext fun told => ?_))
      simp only [Function.comp, last, before]
      split_ifs
      · simp only [Option.elim, draftJ, PMF.map_bind, PMF.map_comp]
        rfl
      · simp only [Option.elim, PMF.bind_const]
    simp only [inner]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun tape => ?_)
    rw [PMF.bind_comm, PMF.bind_comm (saltLaw _ _)]
    refine congrArg (PMF.bind _) (funext fun told => ?_)
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun σ => PMF.bind_comm _ _ _)
  rw [right, draftLaw, fresh, fileP, draftFrom]
  simp only [obind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp]
  refine Twin.UnderA.bind _ fun tape drawnTape => Twin.UnderA.bind _ fun σ _ => Twin.UnderA.bind _ fun told _ => Twin.UnderA.bind _ fun drawn _ => Twin.UnderA.bind _ fun ω _ => ?_
  split_ifs with ok
  · have render := filed_render (before := before) form.toSmall runs h drawnTape rfl ok.1 told
    have copy : statementsOf value.kept (salted sizes.oracles σ (honest.prover before tape)).copy = statementsOf shelf.kept (honest.view before tape (tossesAt ω Bd.proof)).1 := by
      rw [(salted_copy ..).1]
      exact (congrArg (statementsOf · (honest.prover before tape).copy) h.kept :)
    simp only [Option.elim, last, if_pos (render default).1, onTable_bind, onTable_pure, copy, PMF.map_bind, PMF.pure_map]
    refine Twin.UnderA.bind _ fun r _ => ?_
    split_ifs with functional
    · obtain ⟨-, a, now, again⟩ := render r.1
      refine le_of_eq_underA (congrArg PMF.pure (congrArg some (Prod.ext (Prod.ext a rfl) (add_same functional (fun e => ?_) _))))
      rw [List.mem_append, List.mem_append, now, again]
    · exact UnderA.abort _
  · simp only [Option.elim, PMF.pure_map]
    exact UnderA.abort _

end FlashProve.Compiler.Twin2
