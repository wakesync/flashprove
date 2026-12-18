-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSealedRooms.lean: statements 4 to 6 for rooms whose files are first sealed under the hash function of the game, under keys. After KL/FinalKeyedRooms and KL/FinalSealedRoomsArgument. -/
import KL.FinalKeyedSealed
import KL.FinalKeyedRooms
import KL.FinalSealedRoomsKeys
import KL.GlueSealedRooms
import KL.GlueSealedAdopt
noncomputable section
open FlashProve FlashProve.Compiler in
set_option maxHeartbeats 1000000 in
theorem KL.Troupe.adoptedOnceUnder {p I} [Big p] (C : Troupe p I) (N : Names C.Mode) (x : C.Secrets) (L : PairLinks) (first : C.Mode) (trees) (W W₀ : Spun.Witnesses C.S) (t) (blank blank' : C.Secrets) :
    let h := (C.taking W t C.verdict).best.dressedUnder first blank trees N; let h' := (C.taking (W.adopt W₀ x) t C.verdict).best.dressedUnder first blank' trees N
    h.service x = h'.service x ∧ (∀ m r, h.release m x r = h'.release m x r) ∧ ∀ m r tape texts names, h.prove m x r tape texts names = h'.prove m x r tape texts names := by
  let T := List Bytes → (C.named N).Mode → (C.named N).Secrets → Texts → Leaves (ZMod p); let n (W : Spun.Witnesses C.S) : Spun.Witnesses (C.named N).S := W.named _
  let f (V) (u : T) : (C.named N).Acts := ((C.named N).taking V u C.verdict).acts x L first trees; let g (V) : T := ((C.named N).taking V t C.verdict).best.tables
  have k : f ((n W).adopt (n W₀) x) (g ((n W).adopt (n W₀) x)) = f (n W) (g (n W)) := (C.named N).acts_adopt x L first trees (n W) (n W₀) t C.verdict
  have best (D : Troupe p I) (y) : (D.named y).best = D.best.named y := by unfold Troupe.best Troupe.Serve; rfl
  have c W : g (n W) = (C.taking W t C.verdict).best.tables := eq_of_heq (congr_arg_heq Troupe.tables (best (C.taking W t C.verdict) N) :)
  rw [show (n W).adopt (n W₀) x = n (W.adopt W₀ x) from Spun.adopt_named .., c, c] at k
  have a W u blank : let h := (C.taking W u C.verdict).dressedUnder first blank trees N; let h' := (C.named N).acting x first trees (f (n W) u)
    h.service x = h'.service x ∧ (∀ m r, h.release m x r = h'.release m x r) ∧ ∀ m r tape texts names, h.prove m x r tape texts names = h'.prove m x r tape texts names := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨u, v, w⟩ := a W (C.taking W t C.verdict).best.tables blank; obtain ⟨u', v', w'⟩ := a (W.adopt W₀ x) (C.taking (W.adopt W₀ x) t C.verdict).best.tables blank'
  rw [k] at u' v' w'
  exact ⟨u.trans u'.symm, fun _ _ => (v ..).trans (v' ..).symm, fun _ _ _ _ _ => (w ..).trans (w' ..).symm⟩
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve HashCore.F128
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (bytes : rooms.Seal)
abbrev roomUnder (room : rooms.Room) : Spun p128 := (rooms.setup room).kernel.under ((rooms.setup room).names (bytes.at room)) (bytes.at room).batch.length
def modesUnder : Modes (rooms.Places × Tag) rooms.Weights rooms.Safeguard ℕ :=
  { (rooms.setup 0).modesUnder (bytes.at 0) with Name := ℕ, Proof := ProofFiles, batch m := ((rooms.setup m.1.1).modesUnder (bytes.at m.1.1)).batch (m.1.2, m.2) }
/-- Check, key and indexer of each room's sealed files. -/
def sealingUnder : Sealing (rooms.modesUnder bytes) where
  key m sealed := let own := ((rooms.setup m.1.1).sealingUnder (bytes.at m.1.1)).key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩
  take m := ((rooms.setup m.1.1).sealingUnder (bytes.at m.1.1)).take (m.1.2, m.2)
  make places := ((rooms.setup places.1).sealingUnder (bytes.at places.1)).make places.2
def indexingUnder : Indexing rooms.Places Tag :=
  ⟨_, (List.finRange _).mapM fun room => ((rooms.setup room).sealingUnder (bytes.at room)).make (Final.Proof.facts _).2.1.some, fun made places => made.getD places.1 ⟨someTag, [], fun _ => [], default⟩⟩
abbrev addingUnder := (rooms.sealingUnder bytes).recast (rooms.indexingUnder bytes) rooms.named ℕ
def namesTagged : Names (Σ room, (rooms.setup room).Places × Tag) := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, fun m => (rooms.roomUnder bytes m.1).describe m.2⟩
def noBytes : rooms.Seal := ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩
variable {rooms}
def Staff.bareUnder (staff : rooms.Staff) (budget : LinkBudget) (secrets : staff.troupe.Secrets) : Service (turnsAt staff.tagged.Mode) :=
  Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged bytes) secrets
def Routine.bareUnder {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (budget : LinkBudget) : Service (turnsAt staff.tagged.Mode) :=
  Cards.Rooms.unruledUnder routine.tagged staff.links staff.someTagged (weights, safeguard) budget (rooms.namesTagged bytes) (weights, safeguard)
namespace Provider
variable (provider : rooms.Provider) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
/-- KeyedServedAsRun, under these bytes. -/
def KeyedAsRunUnder (view : ServiceView (keyedTurns rooms.Places)) : Prop :=
  ∃ first ∈ view.published.head?, (rooms.sealed bytes 0).Opens safeguard weights hash (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  (rooms.sealingUnder bytes).Batches (fun places member => (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output) (provider.score weights ·.1) (fun places => (rooms.files places.1).schedules.slots)
    (fun places => (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash first view.withoutLinks
end Provider
section
omit bytes
variable (staff : rooms.Staff) (sealer : DeterministicOracleAlgorithm rooms.Seal) (seat : List Token × List Token → rooms.Places)
abbrev Staff.aloneUnder (bytes : rooms.Seal) := staff.tagged.best.dressedUnder staff.someTagged staff.blank (2 ^ 26) (rooms.namesTagged bytes)
end

/-! ## Proofs -/

namespace Keyed.Proof
open Final.Keyed.Proof Rooms.Proof
theorem onceUnder {α} (f : ∀ {P Q : _ → Prop}, Once (Subtype P) (Subtype Q) → α) (i) : f ((rooms.setup i).sealedKernel (bytes.at i)).oneTime = f ((rooms.setup 0).sealedKernel (bytes.at 0)).oneTime := by
  let C := (Rooms.Proof.cast rooms).named (rooms.names bytes)
  have k {S S' : Spun p128} (e : S = S') {x x'} (u : x ≍ x') : f (S.named x).oneTime = f (S'.named x').oneTime := by cases e; cases u; rfl
  have a := (C.S.swap_once (C.shift i) ⟨(shares rooms i).1, fun g l s => by have := (shares rooms i).2 g l s; cases g <;> exact this⟩ (Pair.passes_named _ _ (Rooms.Proof.passes rooms))).1
  exact (k (room_eq rooms i) (x := (rooms.setup i).names (bytes.at i)) (x' := (rooms.setup i).names (bytes.at i)) .rfl).symm.trans (congrArg f a)
theorem linkedUnder (staff : rooms.Staff) (blank trees) (m : staff.tagged.Mode) : let C := staff.tagged.best.named (rooms.namesTagged bytes)
    (⟨C.firstAt m, (C.later staff.links staff.someTagged blank (fun _ => True) trees).links m⟩ : LinkedProtocol _ _ _) = (rooms.modesUnder bytes).linked (rooms.named m) := by
  intro C
  have k {S S' : Spun p128} (e : S = S') {n x x'} (u : x ≍ x') : Spun.named (S.tagged n) x = Spun.named (S'.tagged n) x' := by cases e; cases u; rfl
  let N : Names ((rooms.setup m.1).Places × Tag) := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, (rooms.roomUnder bytes m.1).describe⟩
  have room : C.room m.1 = rooms.roomUnder bytes m.1 := k (own staff m.1) (n := rooms.fronts m.1) (x := N) (x' := N) .rfl
  have b := Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  have e : linkedBy C.S ((rooms.roomUnder bytes m.1).strings.batch m.2) ((rooms.roomUnder bytes m.1).spun.batch m.2) = (rooms.modesUnder bytes).linked (rooms.named m) := rfl
  exact (show _ = linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans ((congrArg₂ (linkedBy _) b.1 b.2).trans e)
theorem rewriteUnder (cs) (π : rooms.KeyedProof) (own) : (rooms.sealingUnder bytes).rewrite cs π own = ((rooms.setup π.1.1.1).sealingUnder (bytes.at π.1.1.1)).rewrite cs ((π.1.1.2, π.1.2), π.2) own := by
  let S := rooms.roomUnder bytes π.1.1.1; let m : S.Mode := (π.1.1.2, π.1.2); let X := (rooms.setup π.1.1.1).sealingUnder (bytes.at π.1.1.1); let K := X.key m π.2.1
  exact (onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    ((X.take m π.2.1 >>= fun _ => P.resolve P.links cs π.2.2.1 π.2.2.2).run >>= fun
      | none => pure π.2.2.1
      | some q => do pure { π.2.2.1 with batch := ← Key.rewrite (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 own } : DeterministicOracleAlgorithm ProofFiles)) π.1.1.1).symm
omit bytes in
theorem staffWork (T : rooms.Staff) (i) : let C := T.tagged.best; 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 := by
  have cost {T X proofs most} (h : Klv.honest T X proofs most) : let S := T.pair; 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 ≤ 4 * most :=
    le_trans (by unfold Pair.batchEffort; omega) (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2).2.2.1
  exact (Nat.add_le_add_right (Nat.add_le_add_left (congrArg (·.counts.sum) (rooms.alike i).programs.2.2 : (rooms.files i).schedules.index.counts.sum = (rooms.files 0).schedules.index.counts.sum).ge _) _).trans (cost (Rooms.Proof.parts ((Rooms.Proof.sizes T.accepted).2 i).2).2.1)
variable (formed : rooms.Formed)
include formed
theorem honestAll (h mode) : (rooms.sealingUnder bytes).Honest h ((rooms.indexingUnder bytes).at ((rooms.indexingUnder bytes).run.evaluate h) mode) mode := by
  have k := Spun.honestAt ((rooms.setup mode.1).names (bytes.at mode.1)) (bytes.at mode.1).batch.length (formed mode.1).1 (bytes.at mode.1).indexFrame h (Final.Proof.facts (rooms.setup mode.1)).2.1.some mode.2
  have e : (rooms.indexingUnder bytes).at ((rooms.indexingUnder bytes).run.evaluate h) mode = (((rooms.setup mode.1).sealingUnder (bytes.at mode.1)).make (Final.Proof.facts _).2.1.some).evaluate h := by
    simp only [indexingUnder, evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map]; erw [List.getElem?_eq_getElem (by simpa using mode.1.2), List.getElem_finRange]; rfl
  have one : ((rooms.setup mode.1).modesUnder (bytes.at mode.1)).randomString = (rooms.modesUnder bytes).randomString := Rooms.Proof.once rooms (·.pieces) mode.1
  rw [e]; exact ⟨k.1, ⟨one ▸ k.2.1, one ▸ k.2.2, by show given ≠ indexWord; decide, by rintro _ ⟨⟩; show guardWord ≠ indexWord; decide⟩, k.3, k.4, k.5⟩
theorem addsAll : (rooms.addingUnder bytes).Asks (2 ^ 53) (5 * 2 ^ 47 + 4) := by
  refine Sealing.asks (ManyProofsKit.qb_mono ?_ (Ride.qb_mapM (fun room => (cheapUnder (formed room).1 _).1 _) _)) fun made cs mode files links => ?_
  · have := rooms.few; rw [List.length_finRange]; omega
  · rw [Sealing.paste, rewriteUnder]; exact (cheapUnder (formed mode.1).1 _).2 ..
omit formed in
theorem adoptedUnder {staff : rooms.Staff} {s w} (routine : Routine staff s w) (budget) : routine.bareUnder bytes budget = (adopting routine).bareUnder bytes budget (w, s) :=
  (Cards.Rooms.adoptedUnder staff.tagged (rooms.namesTagged bytes) (w, s) staff.links staff.someTagged routine.tables staff.tables (fun s m => routine.fill s ⟨m.1, m.2.1⟩) (w, s) (adopting routine).blank).1 budget
theorem acrossUnder (staff standIn : rooms.Staff) (same : standIn.plans = staff.plans) {budget} (renews : staff.Renews budget) (turns queries bitChecks x n) :
    Sealed.FromTables (I := turnsAt staff.tagged.Mode) n (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (rooms.namesTagged bytes)) (staff.bareUnder bytes budget x)
      (leakWithLinks (staff.tagged.best.tells x)) (Limits.withLinks ⟨staff.tagged.Fits x, turns, queries, bitChecks⟩) (linkBound budget.links turns (queries + n) (2 ^ 51)) := by
  obtain ⟨-, q, p⟩ := Rooms.Proof.steady staff; have r := steady formed staff; have r₀ := steady formed standIn; have e := Final.Keyed.Proof.idle formed standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := staff.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := staff.tagged.verdict) r r₀ q p e renews.1 renews.2.2 _ turns queries bitChecks x n
end Keyed.Proof
end KL.Final.Rooms
