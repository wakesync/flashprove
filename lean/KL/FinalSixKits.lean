-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixKits.lean: statement 6 on requests with bits, for kits on common masters. After KL/FinalOnceWhole and KL/FinalOncePickKits. -/
import KL.FinalSix
import KL.FinalRequestKits
import KL.FinalOnceWhole
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
open scoped ENNReal Classical
variable {J : Beside}
variable (J) in
/-- The weights, and a safeguard for each kit whose commitment has one. -/
abbrev Index : Type := J.Weights × ∀ kit, Option (J.sets kit).Safeguard
/-- Who works at an index. Where no team holds just these secrets, any team. -/
abbrev Teams (J : Beside) : Type := J.Index → Σ weights, J.Team weights
/-- **The relation**: the request holds in the kit and room that its key names. -/
def requestRelation {X : Type} (key : X → Sets.Places J.sets) (request : X → Request) : IndexedRelation J.Index X Unit Unit := ⟨fun secrets x _ => Sets.Holds J.sets (key x) secrets.1 secrets.2 (request x), fun _ => ()⟩
section
variable {Y : Type} (first : RandomizedOracleAlgorithm Y) (bytes : Y → J.Seal) (z : Y → J.Stamps)
/-- The service of 4 and 5, for clients that name score, kit and room themselves. -/
def Team.asAsked {weights} (team : J.Team weights) : Service (J.showing J.interface.Published) :=
  (Service.recast (behind bytes z fun _ => id) (.after first fun y => Routines.besideTagged (J := J.runBy team.others) team.routines (bytes y)) :)
variable {X : Type} (P : Placing (Sets.Places J.sets) X Unit)
/-- The key is the commitment to the weights and each kit's commitment to its safeguard. -/
abbrev allCommitments : Dress J.interface.Published (Fin (J.last + 1) → Commitment × List ProofFiles) (Commitment × (Fin (J.last + 1) → Commitment)) X (Σ kit, (J.sets kit).KeyedProof × Bytes) (Σ kit, (J.sets kit).KeyedProof × Bytes) :=
  ⟨id, fun y => ((y.2 0).1, fun kit => (bothOf default (y.2 kit).2).2), fun _ _ => id⟩
/-- The proof lies in the kit and room that the instance names. -/
abbrev InItsRoom (x : X) (key : Sets.Places J.sets) : Prop := (⟨key.1, key.2.1⟩ : Σ kit, (J.sets kit).Room) = ⟨(P.key x).1, (P.key x).2.1⟩
/-- **The argument** and **the simulator.** -/
def Teams.argumentOn (teams : J.Teams) := Kits.withBits someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links) (testing (Sets.requestVerifier J.sets) P.request (InItsRoom P))
  fun secrets => ((teams secrets).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).underRule endRule
def StandIn.simulatorOn (standIn : J.StandIn) (formed : J.Formed) := Kits.simulator someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links) (opensBelow formed first bytes z (fun _ => id) standIn.tables standIn.secrets)
/-- The team holds these secrets, and its tables can prove the request at the key. -/
def Teams.Takes (teams : J.Teams) (secrets : J.Index) (x : X) (_ : Unit) : Prop := let team := (teams secrets).2; let key := P.key x; let request := P.request x
  secrets = ((teams secrets).1, (some <| team.safeguards ·)) ∧ ((J.sets key.1).setup key.2.1).WellFormed request.prompt request.reply ∧
    (team.routines key.1).troupe.Fits ((teams secrets).1.1 key.1, team.safeguards key.1) key.2 [sent request]
end
def onFirstCopies [Lifetime] (J : Beside) (error : ℝ≥0∞) (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ ∀ kit, proofs ≤ (J.site kit).budget.batches then error + Lifetime.turns / 2 ^ 166 else 1

/-! ## Proofs -/

namespace Six
open Proof Final.Six
variable {X Y : Type} {first : RandomizedOracleAlgorithm Y} {bytes : Y → J.Seal} {z : Y → J.Stamps} {w : J.Weights} (formed : J.Formed) (team : J.Team w)
abbrev secretsOf : (J.runBy team.others).Secrets := secrets (J := J.runBy team.others) team.safeguards w
abbrev staffOf (kit) := staff (J := J.runBy team.others) (adopting _ team.fit) kit
theorem adopted : team.asAsked first bytes z = (Service.recast (behind bytes z fun _ => id) (.after first fun y => taggedBesideUnder (J := J.runBy team.others) (adopting _ team.fit) (bytes y) (secretsOf team)) :) :=
  congrArg (fun s => (Service.recast (behind bytes z fun _ => id) (.after first s) :)) (funext fun y => sameTagged (J := J.runBy team.others) _ (bytes y) team.fit)
theorem even : ((team.asAsked first bytes z).underRule endRule).Even (I := J.showing J.interface.Published) () (·.1) (·.2.isNone) (J.site · |>.budget) := by
  unfold Team.asAsked Routines.besideTagged Whole.beside
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (I := J.taggedFace.also Y) (who := (·.1)) (renews := (·.2.isNone)) (Service.EvenFrom.after (fun _ => ?_) _) (behind bytes z fun _ => id) fun _ ⟨_, m⟩ => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenBeside _ _ _ _
include formed in
set_option maxHeartbeats 1600000 in
theorem servedAsAsked [Lifetime] {tables : J.Tables} {x} (k : Tied tables x) {W S : Y → Fin (J.last + 1) → Type} {modes : ∀ y i, Modes ((J.sets i).Places × Tag) (W y i) (S y i) ℕ} {O : ∀ y i, Outer (modes y i)}
    (bridge : ∀ h, ∀ y ∈ (first.run h).support, ∀ i, (O y i).Bridges ((J.sets i).sealingUnder ((bytes y).1 i)) (z y i) h) :
    HoldsInEveryRun (I := J.showing J.interface.Published) (Service.underRule endRule (Service.recast (behind bytes z fun _ => id) (.after first fun y => taggedBesideUnder tables (bytes y) x) :)) (inner tables x) fun h v =>
      ∃ y, (y ∈ (first.run (endRule.on h)).support ∧ OneId v.published) ∧ ∀ i, let S := staff tables i
        (O y i).Serves (S.troupe.relation (x i).1) (S.troupe.right (x i)) (fun m => (S.troupe.room m.1).slots) (endRule.on h) (J.site i).budget (fun _ _ => True) (ServiceView.only (I := keyedTurns Unit) v i) := by
  have added := Recast.holdsBehind (R := fun y => stamping (bytes y) (z y)) (same := fun _ => stampingBack ..) (kept := fun _ => id) (first := first) (limits := taggedLimits tables x (2 ^ 64)) (admits := (inner tables x).admits) (fun y => keepsStamped formed tables x _ _ _) (fun _ => rfl)
    (G := fun y h m => ∀ u ∈ m.2, Sealing.Tagged ((J.sets m.1).indexingUnder ((bytes y).1 m.1)) (J.sets m.1).named h u)
    (by
      rintro y h c p ⟨i, _ | m⟩ _ ⟨⟩
      simp only [stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
      exact congrArg (fun k => (((J.sets i).indexingUnder ((bytes y).1 i)).at k m).tag) (stampedStart ..)) fun y => besideFound formed k (bytes y)
  refine Compiler.Proof.underRule_of_found (property := fun h (v : ServiceView (J.showing J.interface.Published)) => ∃ y, (y ∈ (first.run h).support ∧ OneId v.published) ∧ ∀ i, let S := staff tables i
    (O y i).Serves (S.troupe.relation (x i).1) (S.troupe.right (x i)) (fun m => (S.troupe.room m.1).slots) h (J.site i).budget (fun _ _ => True) (ServiceView.only (I := keyedTurns Unit) v i)) (fun run h view seen finds => ?_) fun _ _ _ => id
  obtain ⟨y, m, u, ⟨⟨shows, id, e⟩, tags⟩, rfl⟩ := added run h view seen
  refine ⟨y, ⟨m, id, fun i => ⟨(e i).1, Eq.trans ?_ (e i).2⟩⟩, fun i => ?_⟩
  · refine List.map_map.trans (List.map_congr_left fun f _ => ?_)
    dsimp only [Function.comp]; unfold newly; split <;> rfl
  intro S
  have tagged : ∀ s ∈ (ServiceView.only (I := Ride.Linked Unit ℕ) u i).batches, ∀ m ∈ s.1, Sealing.Tagged ((J.sets i).indexingUnder ((bytes y).1 i)) (J.sets i).named h m := fun s m => by
    obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
    split at c <;> cases c
    obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n
  erw [Recast.only_view (I := Ride.Linked Unit ℕ) (T := fun kit => Option (J.Tagged kit)) (R := fun kit => (stampingAt (bytes y) (z y) kit).withLinks _) (part := keyedPart) (stampingPart (bytes y) (z y)) h u i]
  have k := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank (namesTagged (bytes y) i)) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank (namesTagged (bytes y) i)) (x := x i)
    (relation := S.troupe.relation (x i).1) (right := S.troupe.right (x i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder ((bytes y).1 i) S _ _) (Rooms.Keyed.Proof.honestAll ((bytes y).1 i) (formed i) _) (fun _ => ⟨rfl, rfl, rfl⟩) tagged ((shows i).1 finds)
  obtain ⟨one, a, -, b⟩ := Outer.serves (bridge h y m i) ((shows i).1 finds).choose_spec.2.2.1 (shows i).2 k
  exact ⟨one, a, trivial, b⟩
variable {key : X → Sets.Places J.sets} {request : X → Request} {copy : X → ℕ} {teams : J.Teams}
theorem inRoom {i : J.Index} {x} (k : (requestRelation key request).rel i x ()) (takes : teams.Takes (.alone key request copy) i x ()) :
    InRoom (.alone (fun _ : Unit => (key x).2) (fun _ => request x) fun _ => 0) (staffOf (teams i).2 (key x).1) (secretsOf (teams i).2 (key x).1) () () := by
  obtain ⟨same, a, b⟩ := takes; obtain ⟨-, s, e, k⟩ := k
  generalize teams i = t at *; subst same; cases e
  exact ⟨k, a, rfl, fitsOwn' _ b⟩
variable [Lifetime] (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) {s : J.Index → Service (J.showing J.interface.Published)} {V : Commitment × (Fin (J.last + 1) → Commitment) → X → (Σ kit, (J.sets kit).KeyedProof × Bytes) → OracleAlgorithm 256 Bool}
include room
theorem fewLinks : J.links ≤ 2 ^ 16 := (Finset.sum_le_sum fun _ _ => Nat.le_succ _).trans room.few
include serves in
attribute [local irreducible] HasCompletenessError HoldsInEveryRun in
theorem complete {T : Type} {W S : T → Fin (J.last + 1) → Type} {modes : ∀ y i, Modes ((J.sets i).Places × Tag) (W y i) (S y i) ℕ} {O : ∀ y i, Outer (modes y i)} {G : Hash → T → Prop}
    (checks : ∀ h y, G h y → ∀ (c : Commitment × (Fin (J.last + 1) → Commitment)) x (π : (J.sets (key x).1).KeyedProof × Bytes), π.1.1.1 = (key x).2 →
      Check.at (endRule.on h) ((O y _).verifyRequest (fun m => ((J.sets _).setup m.1).allows) (c.1, c.2 (key x).1) (request x) π.1 π.2) = some () → (V c x ⟨_, π⟩).run h = PMF.pure true)
    (k : ∀ i, let t := (teams i).2; HoldsInEveryRun (s i) (inner (J := J.runBy t.others) (adopting _ t.fit) (secretsOf t)) fun h v => ∃ y, (G h y ∧ OneId v.published) ∧ ∀ i, let S := staffOf t i; let x := secretsOf t i
      (O y i).Serves (S.troupe.relation x.1) (S.troupe.right x) (fun m => (S.troupe.room m.1).slots) (endRule.on h) (J.site i).budget (fun _ _ => True) (ServiceView.only (I := keyedTurns Unit) v i)) :
    HasCompletenessError ⟨fun i x y => (requestRelation key request).rel i x y ∧ teams.Takes (.alone key request copy) i x y, fun _ => ()⟩
      (Kits.withBits someTag (J.sets · |>.sealing) (.alone key request copy) allCommitments (J.site · |>.budget.links) V s) 0 := by
  have := fewLinks room; have := Lifetime.least; have := Lifetime.most
  refine Kits.complete (Y := O) (G := fun h y c => G h y ∧ OneId c.2) (budget := (J.site · |>.budget)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64) (rule := endRule) (slots := fun kit m => ((J.site kit).provider.troupe.room m.1).slots)
    (relation := fun i kit => (staffOf (teams i).2 kit).troupe.relation (secretsOf (teams i).2 kit).1) (right := fun i kit => (staffOf (teams i).2 kit).troupe.right (secretsOf (teams i).2 kit))
    (admits := fun i kit => (staffOf (teams i).2 kit).troupe.Fits (secretsOf (teams i).2 kit)) (allows := fun kit m => ((J.sets kit).setup m.1).allows) (fun i x _ ok => ?_) (fun h y c g x π _ e yes => ?_)
    (fun kit => ⟨serves kit, (Finset.single_le_sum (f := fun kit => (J.site kit).budget.links) (fun _ _ => Nat.zero_le _) (Finset.mem_univ kit)).trans_lt (by unfold links at *; omega)⟩) (by omega) fun i _ => k i
  · have k := inRoom ok.1 ok.2
    have := InRoom.fits (T := fun _ => staffOf (teams i).2 (key x).1) (i := secretsOf (teams i).2 (key x).1) k
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  obtain ⟨id, ids⟩ := g.2
  exact checks h y g.1 _ x π e (by rw [show (c.2 0).1 = (c.2 (key x).1).1 from (ids 0).1.trans (ids _).1.symm]; exact yes)
attribute [local irreducible] PrivacyFor ZeroKnowledgeBy in
theorem hides {R i E S ε} (g : SealedInTurns S id) (valid : ∀ v x y, E v = some (x, y) → (requestRelation key request).rel i x y ∧ teams.Takes (.alone key request copy) i x y) (even : (s i).Even () (·.1) (·.2.isNone) (J.site · |>.budget))
    (zk : let t := (teams i).2; ZeroKnowledgeBy S (s i) (leakOfAll fun kit => leakWithLinks ((staffOf t kit).troupe.best.tells (secretsOf t kit))) (inner (J := J.runBy t.others) (adopting _ t.fit) (secretsOf t)) ε) :
    let P := Placing.alone key request copy; let A := Kits.withBits someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links) V s
    let S := Kits.simulator someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links) g
    ((copy = fun _ => 0) → PrivacyFor R A S (onFirstCopies J ε) i E) ∧ ((∀ v x y, E v = some (x, y) → InTurns (key · |>.1) copy (J.site · |>.budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies ε J.links) i E) := by
  intro P A S
  have := fewLinks room; have := Lifetime.least; have most := Lifetime.most; let t := (teams i).2
  have all {ζ} := Kits.hides (blank := someTag) (K := (J.sets · |>.sealing)) (P := P) (D := allCommitments) (V := V) (R := R) (s := s) (budget := (J.site · |>.budget)) (i := i) (ζ := ζ) (ε := ε)
    (admits := fun _ kit => (staffOf t kit).troupe.Fits (secretsOf t kit)) (leak := fun kit => (staffOf t kit).troupe.best.tells (secretsOf t kit)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64)
    (fun kit => troupeInOrder (staffOf t kit).troupe.best _) (fun v x y e => (inRoom (valid v x y e).1 (valid v x y e).2).told) g even (by omega) zk
  refine ⟨fun first => all (.inl first) fun q N => ?_, fun keeps => all (.inr keeps) fun q N => ?_⟩
  · unfold onFirstCopies; split_ifs with y; swap; · exact .inl rfl
    have := (y.2 0).trans (room.renews 0).2
    exact .inr ⟨⟨by unfold links at *; omega, y.1⟩, .inl y.2, add_le_add le_rfl (price most)⟩
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add le_rfl (price most)⟩, .inl rfl]
omit room [Lifetime] in
theorem sameRoom {a b : Sets.Places J.sets} (e : (⟨a.1, a.2.1⟩ : Σ kit, (J.sets kit).Room) = ⟨b.1, b.2.1⟩) : Sets.Holds J.sets a = Sets.Holds J.sets b := by obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; cases e; rfl
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidden (formed : J.FormedOnce) (standIn : J.StandIn) {n} (few : first.QueryBound n) (le : n ≤ (J.last + 2) * 2 ^ 42) (once : ∀ y i cs files, ((z y i).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) :
    ZeroKnowledgeBy (I := J.showing J.interface.Published) ((behind bytes z fun _ => id).simulator (belowBehind first bytes standIn.tables standIn.secrets)) (team.asAsked first bytes z)
      (leakOfAll fun kit => leakWithLinks ((staffOf team kit).troupe.best.tells (secretsOf team kit))) (inner (J := J.runBy team.others) (adopting _ team.fit) (secretsOf team)) (J.errorBehind n) := by
  have := fewKits room
  rw [adopted]; exact addedBehind (kept := fun _ => id) (formedOfOnce formed) few (by omega) (fun y => stampedAdds formed (bytes y) (once y)) room standIn (tiedAdopting _ team.fit)
include serves in
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun Rooms.outer in
theorem argues (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) (standIn : J.StandIn) : let P := Placing.alone key request copy
    let With := IsZKCPArgWhereTaken (requestRelation key request) (teams.Takes P) (teams.argumentOn P) (bothExtracted (Sets.extractor J.sets) (Sets.safeguardExtractor J.sets) fun _ => ())
      (standIn.simulatorOn J.making.asExperimentStep (stamped J.own) J.ownStamps P (formedOfOnce formed.2.1)); let ε a b := errorForKits J.last (a + b) 1
    ((copy = fun _ => 0) → With (fun _ _ => True) 0 ε (onFirstCopies J J.onceError)) ∧ With (InTurns (key · |>.1) copy (J.site · |>.budget)) 0 ε (withOpeningsOnCopies J.onceError J.links) := by
  intro P With ε
  have f : J.FormedOnce := formed.2.1; have c := cheapOwn f; have := fewKits room
  have a := complete (key := key) (request := request) (copy := copy) (teams := teams) room serves (V := testing (Sets.requestVerifier J.sets) request (InItsRoom P)) (O := fun _ i => (J.sets i).outer)
    (s := fun i => ((teams i).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).underRule endRule) (G := fun h y => y ∈ (J.making.asExperimentStep.run (endRule.on h)).support)
    (fun h y _ c x π e yes => (Final.Six.runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) (congrArg (fun m : (J.sets (key x).1).Places => (⟨_, m.1⟩ : Σ kit, (J.sets kit).Room)) e), (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 yes)⟩)))
    fun i => by rw [adopted]; exact servedAsAsked (J := J.runBy (teams i).2.others) (formedOfOnce f) (tiedAdopting _ (teams i).2.fit) (bridgedOwn f)
  have b := binds (R := requestRelation key request) (B := teams.argumentOn P) (filler := fun _ => ()) (Sets.OnRequests.soundness kept formed one).1 (InItsRoom P) rfl fun w s x k u e => (congrFun₃ (sameRoom e) ..).mp u
  have d i E valid := hides (key := key) (request := request) (copy := copy) (teams := teams) (R := requestRelation key request) (i := i) (E := E) room (V := testing (Sets.requestVerifier J.sets) request (InItsRoom P))
    (s := fun i => ((teams i).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).underRule endRule) (opensBelow (formedOfOnce f) _ _ _ (fun _ => id) standIn.tables standIn.secrets) valid (even _)
    (((hidden (teams i).2 room f standIn c.1 (by omega) c.2).underRule endRule_rare).mono' (onceSmall room (by omega)))
  exact ⟨fun e => ⟨a, b, fun i E valid k => (d i E fun v x y u => ⟨valid v x y u, (k v x y u).1⟩).1 e⟩, a, b, fun i E valid k => (d i E fun v x y u => ⟨valid v x y u, (k v x y u).1⟩).2 fun v x y u => (k v x y u).2⟩
end Six

/-! ## The statements -/

/-- **6 for kept kits**, of one function or several, on first and on renewed copies. An instance names kit, room and places, first rooms too, however they were picked.
Completeness and privacy are for the instances that the tables of a team with these secrets can prove. -/
theorem isCommitAndProveArgumentOnRequests [Lifetime] (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) (standIn : J.StandIn) (teams : J.Teams) :
    let With {X : Type} (P : Placing (Sets.Places J.sets) X Unit) := IsZKCPArgWhereTaken (requestRelation P.key P.request) (teams.Takes P) (teams.argumentOn P) (bothExtracted (Sets.extractor J.sets) (Sets.safeguardExtractor J.sets) fun _ => ())
      (standIn.simulatorOn J.making.asExperimentStep (stamped J.own) J.ownStamps P (Proof.formedOfOnce formed.2.1))
    let error committerQueries proverQueries := errorForKits J.last (committerQueries + proverQueries) 1
    With (X := Sets.Places J.sets × Request) (.alone (·.1) (·.2) fun _ => 0) (fun _ _ => True) 0 error (onFirstCopies J J.onceError) ∧
    With (X := (Sets.Places J.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 error (withOpeningsOnCopies J.onceError J.links) :=
  ⟨(Six.argues room serves one kept formed standIn).1 rfl, (Six.argues room serves one kept formed standIn).2⟩
/-- **A total room takes each request that it admits.** -/
theorem Teams.takes_total (teams : J.Teams) {X} (P : Placing (Sets.Places J.sets) X Unit) {secrets x} (served : secrets = ((teams secrets).1, (some <| (teams secrets).2.safeguards ·))) :
    let key := P.key x; let room := (J.sets key.1).setup key.2.1; let request := P.request x
    ¬((J.runBy (teams secrets).2.others).site key.1).provider.first key.2.1 → room.WellFormed request.prompt request.reply → room.Admitted key.2.2 [sent request] → teams.Takes P secrets x () := fun total fit takes =>
  ⟨served, fit, Final.Six.fitsTotal _ total takes⟩
end KL.Final.Beside
