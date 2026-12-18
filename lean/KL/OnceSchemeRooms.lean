-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeRooms.lean: the single theorem for rooms, with a key for each commitment. Inputs, planner, rules and relation are those of KL/KeyedRooms. -/
import KL.OnceSchemeSpun
import KL.PathsSchemeRooms
import KL.FinalOnceRooms
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- The first bytes of room 0 with the tags of these indexes. -/
def stampedNames (made : Stamps) := let S := (rooms.setup 0).kernel; S.ownNames.stamped (S.tagsOf made)
def namesAt (made : Stamps) : Names (Σ room, (rooms.setup room).Places × Tag) := let N := rooms.stampedNames made; ⟨N.bound, N.guardBound, N.frame, N.guardFrame, fun m => (rooms.setup m.1).taggedKernel.describe m.2⟩
variable {rooms}
def Staff.bareAt (staff : rooms.Staff) (budget : LinkBudget) (made : Stamps) (secrets : staff.troupe.Secrets) : Service (turnsAt staff.tagged.Mode) := Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesAt made) secrets
def Routine.bareAt {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (budget : LinkBudget) (made : Stamps) : Service (turnsAt staff.tagged.Mode) :=
  Cards.Rooms.unruledUnder routine.tagged staff.links staff.someTagged (weights, safeguard) budget (rooms.namesAt made) (weights, safeguard)
namespace Once.At
open Rooms.Proof
variable {staff : rooms.Staff} {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine staff s w) {budget : LinkBudget}
theorem adopted (made) : routine.bareAt budget made = (adopting routine).bareAt budget made (w, s) :=
  (Cards.Rooms.adoptedUnder staff.tagged (rooms.namesAt made) (w, s) staff.links staff.someTagged routine.tables staff.tables (fun s m => routine.fill s ⟨m.1, m.2.1⟩) (w, s) (adopting routine).blank).1 budget
theorem linkedAt (staff : rooms.Staff) (made blank trees) (m : staff.tagged.Mode) : let C := staff.tagged.best.named (rooms.namesAt made); let M := (rooms.setup 0).kernel.modesAt (rooms.stampedNames made) (rooms.fronts 0)
    (⟨C.firstAt m, (C.later staff.links staff.someTagged blank (fun _ => True) trees).links m⟩ : LinkedProtocol _ _ _) =
      ({ rooms.tagged with model := M.model, safeguard := M.safeguard, modelLink := M.modelLink, safeguardLink := M.safeguardLink } : Modes _ _ _ _).linked (rooms.named m) := by
  intro C M
  have k {S S' : Spun HashCore.F128.p128} (e : S = S') {n x x'} (u : x ≍ x') : Spun.named (S.tagged n) x = Spun.named (S'.tagged n) x' := by cases e; cases u; rfl
  let Z := rooms.stampedNames made
  let N : Names ((rooms.setup m.1).Places × Tag) := ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, (rooms.setup m.1).taggedKernel.describe⟩
  have room : C.room m.1 = Spun.named ((rooms.setup m.1).kernel.tagged (rooms.fronts m.1)) N := k (Rooms.Proof.own staff m.1) (n := rooms.fronts m.1) (x := N) (x' := N) .rfl
  have b := Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  have e : Rooms.Proof.linkedBy C.S ((Spun.named ((rooms.setup m.1).kernel.tagged (rooms.fronts m.1)) N).strings.batch m.2) ((Spun.named ((rooms.setup m.1).kernel.tagged (rooms.fronts m.1)) N).spun.batch m.2) =
    ({ rooms.tagged with model := M.model, safeguard := M.safeguard, modelLink := M.modelLink, safeguardLink := M.safeguardLink } : Modes _ _ _ _).linked (rooms.named m) := rfl
  exact (show _ = Rooms.Proof.linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans ((congrArg₂ (Rooms.Proof.linkedBy _) b.1 b.2).trans e)
abbrev namesOf (made : Stamps) (i : rooms.Room) : Names (rooms.setup i).Places := let Z := rooms.stampedNames made; ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, (rooms.setup i).kernel.describe⟩
theorem onceAt {α} (made) (f : ∀ {P Q : _ → Prop}, KL.Once (Subtype P) (Subtype Q) → α) (i) : f ((rooms.setup i).kernel.named (namesOf made i)).oneTime = f ((rooms.setup 0).kernel.named (rooms.stampedNames made)).oneTime := by
  let Z := rooms.stampedNames made
  let C := (Rooms.Proof.cast rooms).named ⟨Z.bound, Z.guardBound, Z.frame, Z.guardFrame, fun m => (rooms.setup m.1).kernel.describe m.2⟩
  have k {S S' : Spun HashCore.F128.p128} (e : S = S') {x x'} (u : x ≍ x') : f (S.named x).oneTime = f (S'.named x').oneTime := by cases e; cases u; rfl
  have a := (C.S.swap_once (C.shift i) ⟨(shares rooms i).1, fun g l s => by have := (shares rooms i).2 g l s; cases g <;> exact this⟩ (Pair.passes_named _ _ (Rooms.Proof.passes rooms))).1
  exact (k (room_eq rooms i) (x := namesOf made i) (x' := namesOf made i) .rfl).symm.trans (congrArg f a)
end Once.At
end KL.Final.Rooms
namespace KL.Keyed.Once.Rooms
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Keyed.Rooms (Planner PublicParameters Routines claims)
open Indexed.Rooms (Tagged place modes)
open Lifetime (turns)
open scoped ENNReal Classical
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} {staff : rooms.Staff}
/-- **The provider** at these one-time indexes, before pasting: commit proofs and links hash their tags, and batches the tag of their key. -/
def provider (routines : Routines staff) (made : Stamps) : Keyed.Provider (Tagged rooms) rooms.Weights rooms.Safeguard ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) :=
  let N := rooms.namesAt made; let C := staff.tagged.named N
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguard => Cards.Rooms.sideUnder (routines.routine weights safeguard).tagged staff.someTagged (weights, safeguard) N)
    (fun weights safeguard => Cards.Rooms.renewalsUnder (routines.routine weights safeguard).tagged staff.links staff.someTagged (weights, safeguard) N) Prod.mk
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => modelProver C.S C.H { routines.model weights with } weights) ((C.firstAt staff.someTagged).safeguard.get rfl) rfl
/-- The simulator of the service. It makes the one-time indexes on answers of its own, and opens the first slot alone. -/
def innerBy (staff : rooms.Staff) : LinkingSimulator (face (Tagged rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  .behind rooms.outer.make.asExperimentStep fun made table => (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesAt made)).firstSlotsSimulator (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (rooms.namesAt made)) table 1
end
variable [Lifetime]
/-- **The indexer's check**: that of KL/KeyedRooms and the form that keys ask of batch and one-time programs. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreRooms.rooms.FormedOnce
variable {pp : PublicParameters} (passes : pp.Passes)
def serving (rule : passes.Rule) (made : Stamps) : Keyed.Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes passes.rooms).model.Randomness (pp.room 0).safeguardPart.Randomness :=
  if some : Nonempty pp.Weights then provider (rule some) made else Keyed.Rooms.nobody some
/-- It reads no rule. -/
def inner : LinkingSimulator (face (Tagged passes.rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) := if some : Nonempty pp.Weights then innerBy (passes.staff some) else Keyed.OneSetup.idle
def keyed (rule : passes.Rule) : Named 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.rooms) (place _)) := passes.rooms.outer; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed
  let P := Once.serving Y part (serving passes rule); let index := Indexed.Rooms.index passes.rooms fun name : pp.Key => name.1.1
  (ahead Y part Fits (serving passes rule) pp.key index).named (Indexed.extractor Y.inner part Fits P pp.key index passes.rooms.extractor passes.rooms.safeguardExtractor)
    (Indexed.simulator Y.inner part Fits P pp.key index (Keyed.simulator (modes passes.rooms) part Fits P _ (inner passes) turns))
def named (rule : Keyed.Rooms.Rule) (pp : PublicParameters) : Named 256 pp.Key pp.Weights pp.Safeguard Request Unit := .ifPasses (Passes pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses)
namespace Proof
open Keyed.Rooms.Proof (right slots)
open Indexed.Rooms.Proof (told counted)
open Final.Rooms.Once.At (onceAt namesOf)
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce) {w : rooms.Weights} {s : rooms.Safeguard} {staff : rooms.Staff} (routines : Routines staff) (made : Stamps)
omit [Lifetime] in
theorem parts : let A := rooms.setup 0; let M := A.kernel.modesAt (rooms.stampedNames made) (rooms.fronts 0); let H := Paths.held (modes rooms) (rooms.outer.direct made)
    (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (M.model, M.safeguard, M.modelLink, M.safeguardLink) := Spun.heldAt (rooms.setup 0).kernel.ownNames (rooms.fronts 0) [] (fun _ => []) made
omit [Lifetime] in
theorem starts : Starts (provider routines made) :=
  starts_ofHonest (fun _ _ => rfl) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (rooms.namesAt made); (congrArg (fun t : Witness (rooms.setup 0).kernel.model => modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
omit [Lifetime] in
theorem opens : Opens (modes := modes rooms) (part := (rooms.setup 0).safeguardPart) (provider routines made) := fun w s r h =>
  let C := staff.tagged.named (rooms.namesAt made); let P := provider routines made; let S := (rooms.setup 0).kernel
  have k : Opens (modes := { S.modesAt (rooms.stampedNames made) (rooms.fronts 0) with Name := ℕ, Proof := ProofFiles, batch := (modes rooms).batch }) (part := partAt S (rooms.stampedNames made) (rooms.fronts 0)) P :=
    opens_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (first := staff.someTagged) (fun _ _ => rfl) fun _ _ _ => rfl
  have e := Once.Proof.heldParts (x := S.ownNames) (n := rooms.fronts 0) made
  ⟨(k w s r h).1.trans (congrArg _ (Once.Proof.commit_eq e.1 (HEq.refl (P.modelCoins w r)))), (k w s r h).2.trans (congrArg _ (Once.Proof.commit_eq e.2 (HEq.refl (P.safeguardCoins w s r))))⟩
include formed
theorem serves (C : rooms.Staff) {budget} {Valid IsVerdict} (count) (valid : ∀ (m : Tagged rooms) p o, Valid m w p o → (rooms.setup m.1).ValidOutput (w.at m.1) p o)
    (verdict : ∀ (m : Tagged rooms) p o v, (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1) p o v → IsVerdict m w s p o v) : let D := rooms.outer.direct made
    HoldsInEveryRun ((C.bareAt budget made (w, s)).underRule endRule) (limits (C.tagged.Fits (w, s)) count) fun hash =>
      Serves (Paths.held (modes rooms) D) (Paths.Direct.part (D true) (rooms.setup 0).safeguardPart) Valid IsVerdict budget w s (endRule.on hash) := by
  intro D
  let N := rooms.namesAt made; let B := C.tagged.best.named N; let M := Paths.held (modes rooms) D; let G := Paths.Direct.part (D true) (rooms.setup 0).safeguardPart; let S := (rooms.setup 0).kernel
  have u := Final.Keyed.Proof.steady formed.1 C
  have same a b c d (m : Tagged rooms) : ({ rooms.tagged with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ rooms.Weights rooms.Safeguard ℕ).linked (rooms.named m) =
    ({ modes rooms with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ rooms.Weights rooms.Safeguard ℕ).linked m := rfl
  have back := Once.Proof.linked_held (modes rooms) D (parts made)
  have checks hash : ChecksAs (T := B.dressedTypes) (Cards.Rooms.renewalsUnder C.tagged C.links C.someTagged C.blank N) M hash :=
    Once.Proof.checksBy (T := B.dressedTypes) (protocol := B.firstAt) (fun m => ((Final.Rooms.Once.At.linkedAt C made C.blank (2 ^ 26) m).trans (same _ _ _ _ m)).trans (back m)) hash
  have e := Once.Proof.heldParts (x := S.ownNames) (n := rooms.fronts 0) made
  have opens g a b (y : B.Opens C.someTagged (w, s) g a b) : (∃ r, a = (M.model.commit M.randomString w r).evaluate g) ∧ ∃ r, b = (G.commit M.randomString s r).evaluate g :=
    ⟨(congrArg (fun p : Committed ℕ _ => ∃ r, a = (p.commit S.index.pieces w r).evaluate g) e.1).mpr y.1, (congrArg (fun p : Committed ℕ _ => ∃ r, b = (p.commit S.index.pieces s r).evaluate g) e.2).mpr (y.2 _ rfl)⟩
  have fits m p o (v : Valid m w p o) : (Cards.Rooms.sideUnder C.tagged C.someTagged C.blank N).relation (w, s) m p o := (Rooms.Proof.relation_iff C w m.1 m.2.1 p o).2 (valid m p o v)
  have rights m p o v (k : B.right (w, s) m p o v) : IsVerdict m w s p o v := verdict m p o v (right C (y := m.2.1) k)
  have k := Cards.Rooms.servesUnder (J := C.links) (blank := C.blank) (budget := budget) C.someTagged N u.1 u.2 count (2 ^ 64) (2 ^ 64) (w, s)
  have := serves_inRuns (T := B.dressedTypes) (modes := M) (part := G) (Once.Proof.onCopiesBy B C.links C.someTagged C.blank _ _ (w, s)) (fun _ => checks _) (fun _ => opens _) fits (fun m p o v _ => rights m p o v) k
  exact this
omit made
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hides (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (q) {t} (mix : Mix.Real rooms.outer.make.asExperimentStep t fun made => C.bareAt budget made (w, s)) :
    ZeroKnowledgeBy ((innerBy standIn).within budget) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, q⟩)
      (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51) + 1 / 2 ^ 250 + q * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) (2 ^ 42) (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (rooms.namesAt made)) (C.bareAt budget made (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, q⟩) (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Rooms.Proof.steady C; have r := Final.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keyed.Proof.steady formed.1 standIn; have e := Final.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q q (w, s) _
  have k := Sealed.hides (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 across
  have b : Mix.Ideal rooms.outer.make.asExperimentStep ((LinkingSimulator.behind rooms.outer.make.asExperimentStep fun made => (Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (rooms.namesAt made)).linkingSimulator
    (Cards.Rooms.renewalsUnder standIn.tagged standIn.links standIn.someTagged standIn.blank (rooms.namesAt made))).within budget) fun made => Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (rooms.namesAt made) := Mix.ideal_within _ budget
  have k := (Mix.hides (I := turnsAt C.tagged.Mode) mix b k).underRule endRule_rare
  exact Mix.firstSlots (U := standIn.tagged.best.dressedTypes) (G := rooms.Safeguard) (V := ℕ) (Z := standIn.troupe.Secrets) (Tape := fun _ => standIn.troupe.S.Reel standIn.troupe.H × Salts) (protocol := fun made => (standIn.tagged.best.named (rooms.namesAt made)).firstAt) (fun made => Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder standIn.tagged standIn.links standIn.someTagged standIn.blank (rooms.namesAt made))
    budget 1 (most := 2 ^ 24) (fun _ m => (slots standIn ⟨m.1, m.2.1⟩).2) k
omit [Lifetime] in
theorem honest (h) : rooms.outer.Honest h (rooms.outer.make.evaluate h) ∧ Check.at h (Paths.takeBoth ((rooms.setup 0).kernel.takeOnce (rooms.setup 0).onceFrame) (rooms.outer.make.evaluate h)) = some () :=
  let A := rooms.setup 0; have F := (formed.2 0).1.2.1; have k := Once.Proof.honestAt (n := rooms.fronts 0) F A.onceFrame A.indexFrame A.kernel.bareKinds id h
  ⟨⟨fun _ _ yes => F.packs _ h (Guarded.unseals_length yes), k.1.2, k.1.3⟩, k.2⟩
omit [Lifetime] in
theorem fewHeld (made) (m : rooms.Places × Tag) (sealed cs one kept word tree) : FewAlg (((rooms.sealing.held (rooms.outer.direct made)).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  have c := Final.Proof.checked (rooms.accepted m.1.1)
  have := Once.Proof.fewPasteAt (x := namesOf made m.1.1) (n := rooms.fronts m.1.1) c.1.passes c.2.1 (formed.1 m.1.1).1 (rooms.setup m.1.1).indexFrame (m.1.2, m.2) sealed cs one kept word tree
  let S := (rooms.setup m.1.1).taggedKernel; let K := (rooms.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  refine (congrArg (fun t : _ × _ × _ × _ => FewAlg (((rooms.sealing.over t.1 t.2.1 t.2.2.1 t.2.2.2).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any) (parts made)).mpr ?_
  exact (congrArg (FewAlg · _ Any) (onceAt made (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
theorem fewIndex {Key} (room : Key → rooms.Room) : FewAlg (Indexed.Rooms.index rooms room) (2 ^ 53) Any := by
  refine (Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (c := fun _ => 2 ^ 48) (fun i => (Indexed.Proof.fewIndex (formed.1 i).1 _).mono (fun _ => id) ?_) _)).mono (fun _ => id) (by have := rooms.few; simp; omega)
  have := (Guarded.Formed.positive (formed.1 i).1).2.1; have := (rooms.setup i).kernel.index.length_pieces; have : _ + 2 * (rooms.setup i).kernel.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked (rooms.accepted i)).2.1; omega
theorem after {Key} (room : Key → rooms.Room) : let first := rooms.setup 0; AnyFiles.After (both (Indexed.Rooms.index rooms room) rooms.outer.make) (rooms.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart rooms.extractor rooms.safeguardExtractor
    (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError :=
  Final.Once.Proof.afterRooms rooms formed (made := List.finRange _) (by simpa using rooms.few) _ ((Once.Proof.few_both (fewIndex formed room) (Once.Proof.fewOnce (formed.2 0).1.2.1 _).1).mono (fun _ => id) (by norm_num))
    fun h => (Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans ((List.append_nil _).trans (asks_mapM ..))))
end
theorem givesKeys (rule : passes.Rule) : (keyed passes rule).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩
theorem secure (passes : Passes pp) (rule : passes.toPasses.Rule) : (keyed passes.toPasses rule).Secure pp.relation pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes.toPasses rule; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat (m : Tagged rooms) : pp.Mode := ⟨m.1, m.2.1⟩; let Admitted := pp.Admitted
  have e some x : P x = provider (rule some) x := dif_pos some
  have e' some : inner passes.toPasses = _ := dif_pos some
  have renews some : (passes.toPasses.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ starts (rule ⟨w⟩) x : Starts (P x)) w
  have first x : FirstSlot (P x) := fun w => (e ⟨w⟩ x ▸ firstSlot_ofHonest fun _ _ _ _ => rfl : FirstSlot (P x)) w
  have opened x : Opens (modes := modes rooms) (part := part) (P x) := fun w => (congrArg (Opens (modes := modes rooms) (part := part)) (e ⟨w⟩ x)).mpr (opens (rule ⟨w⟩) x) w
  let own w s := Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareAt budget x (w, s) := by rw [e ⟨w⟩, ← Final.Rooms.Once.At.adopted]; rfl
  have fit w s (m : Tagged rooms) l (k : Admitted (flat m) l) := Rooms.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  have complete x := Keyed.completeness (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (part := Paths.Direct.part (rooms.outer.direct x true) part) (provider := P x) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) ⟨rfl, id, fun _ _ => rfl⟩
    (begins x) (opened x) (first x) ⟨passes.requests.1, by omega, by omega⟩ takes
    (fun w s => ⟨(names ((passes.toPasses.first, 0), someTag)).1, (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names ((passes.toPasses.first, 0), someTag)).1 _ ⟨(Rooms.Proof.sizes passes.toPasses.planned).1, Keyed.OneSetup.Proof.idle _⟩)⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun w s => by
      rw [running, service]; exact serves (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) formed x (own w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreRooms, v⟩
  have hidden := Indexed.Proof.hiddenUpTo (modes := modes rooms) (part := part) (provider := .behind rooms.outer.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := Indexed.Proof.most) (inner := inner passes.toPasses)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold Indexed.Proof.most; omega) takes
    (fun w s name request v ok => (told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact hides formed (own w s) (passes.toPasses.staff ⟨w⟩) rfl (renews ⟨w⟩) _ (funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget)
  let A := rooms.setup 0
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  refine secureAhead (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (model := rooms.extractor) (safeguard := rooms.safeguardExtractor) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (honest formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (le_min_iff.1 passes.requests.2).2 (Once.Proof.fewOnce F A.onceFrame)
    (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) opened complete
    ⟨oneModel (modes := modes rooms) (model := rooms.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes rooms) once.2⟩ hidden ⟨fewIndex formed _, (counted formed.1 fun name : pp.Key => name.1.1).2⟩
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (place := place rooms) (X := rooms.sealing.held _) (fewHeld formed x)) 
    (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (formed.1 i).1 _).seq fun _ _ => trivial)) (fun h name => Indexed.Rooms.Proof.honest formed.1 (fun name : pp.Key => name.1.1) h name name.1.2) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
    exact after formed _
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact Once.Proof.sums passes.links.2 (.inr rfl)
end Proof
end KL.Keyed.Once.Rooms
