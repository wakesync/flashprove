-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWhole.lean: statement 6 for several kits on one commitment to the weights, on first and on renewed copies. -/
import KL.FinalSetsMany
import KL.SingleLinks
import KL.WholeTroupe
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable (J : Beside)
abbrev sets (kit : Fin (J.last + 1)) := (J.site kit).rooms
abbrev Weights : Type := Sets.Weights J.sets
abbrev Safeguards : Type := ∀ kit, (J.sets kit).Safeguard
abbrev Seat : Type := List Token × List Token → Sets.Places J.sets
/-- The client's own number may name kit and room. -/
abbrev Seating : Type := ℕ → J.Seat
/-- The relation, for requests with a number that it doesn't read. -/
def relationAsAsked : IndexedRelation J.Weights ClientRequest Unit Unit := ⟨fun weights request _ => Sets.ValidOutput J.sets weights request.prompt request.output, fun _ => ()⟩
/-- The renewals of all kits. -/
def links : ℕ := ∑ kit, (J.site kit).budget.links
def privacyErrorOnCopies [Lifetime] (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs + J.links ≤ Lifetime.turns then J.error else 1
def privacyError [Lifetime] (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ ∀ kit, proofs ≤ (J.site kit).budget.batches then J.error else 1
/-- The error of one kit for files that klv kept, else the sum. -/
def bindingError (committerQueries proverQueries : ℕ) : ℝ≥0∞ := (if Sets.Kept J.sets then Rooms.soundnessError else Sets.soundnessError J.last) (committerQueries + proverQueries)
def argumentExtractor (X : Type) : Extractor 256 J.Weights X Unit Commitment (Sets.Proof J.sets) := ⟨Sets.extractor J.sets, fun _ _ _ _ _ => ()⟩
variable {J} (tables : J.Tables) (seat : J.Seat) (seating : J.Seating) (safeguards : J.Safeguards)
/-- Each text that some room takes has places in a total room of some kit. -/
def Seats : Prop := ∀ text, Sets.Takes J.sets text.1 text.2 → let kit := (seat text).1; let places := (seat text).2; let room := (J.sets kit).setup places.1
  ¬(J.site kit).provider.first places.1 ∧ room.WellFormed text.1 text.2 ∧ room.Admitted places.2 [⟨0, text.1, text.2⟩]
def secrets (weights : J.Weights) : J.Secrets := fun kit => (weights.1 kit, safeguards kit)
abbrev provers (kit) := (J.member kit).node (tables kit)
/-- The masters take the place of a kit's own draws. -/
def written (kit) (drawn : Fin (J.guards + 1) → _) := ((J.site kit).troupe (tables kit)).written J.size (drawn ∘ J.master kit)
def named (place : Sets.Places J.sets) (files : ProofFiles × LinkFiles) : Sets.Proof J.sets := ⟨place.1, place.2, files⟩
def Seating.of (request : ClientRequest) : Sets.Places J.sets := seating request.nonce (request.prompt, request.output)
section
variable {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
/-- The committer begins all kits and draws the randomness of all links; the prover works at the request's seat, on the instance's copy; the verifier takes proofs from any room of any kit. -/
def argumentFor : Argument 256 J.Weights X Unit Commitment (Compiler.Whole.Keys (provers tables)) (Sets.Proof J.sets) :=
  Compiler.Whole.argument (provers tables) J.masters (written tables) seating.of named ask copy endRule (secrets safeguards) fun commitment x proof =>
    (Sets.verify J.sets commitment (ask x).prompt (ask x).output proof).asExperimentStep.toCommitAndProve
/-- The simulator of 5, without classes. It is told "passes" and slot 0. -/
def simulatorFor (standIn : J.Secrets) : Simulator 256 Unit Commitment X (Sets.Proof J.sets) :=
  (Compiler.Whole.desk (provers tables) seating.of named ask copy join).simulator ((fleet tables).sites standIn).simulator J.links none (some ([true], [0]))
end
def argument := argumentFor tables (fun _ => seat) safeguards (fun text : _ × _ => ⟨0, text.1, text.2⟩) fun _ => 0
def argumentSimulator := simulatorFor tables (fun _ => seat) (fun text : _ × _ => ⟨0, text.1, text.2⟩) (fun _ => 0) fun request _ => (request.prompt, request.output)
/-- An instance names the copy, among those of the kit that its text picks. -/
def argumentOnCopies := argumentFor tables (fun _ => seat) safeguards (fun x : (_ × _) × ℕ => ⟨0, x.1.1, x.1.2⟩) Prod.snd
def simulatorOnCopies := simulatorFor tables (fun _ => seat) (fun x : (_ × _) × ℕ => ⟨0, x.1.1, x.1.2⟩) Prod.snd fun request copy => ((request.prompt, request.output), copy)
namespace Proof
variable {tables seating safeguards}
set_option maxHeartbeats 800000 in
theorem bare [Lifetime] (room : J.HasRoom) {standIn x} (quiet : Quiet standIn) (k' : Tied tables standIn) (k : Tied tables x) :
    ZeroKnowledgeBy (I := Star.nodes (provers tables)) ((fleet tables).sites standIn).simulator ((Compiler.Whole.beside (provers tables) J.masters (written tables) x).underRule endRule) (leakOfAll fun i => (provers tables i).leak (x i))
      (.all (fun i => ((provers tables i).narrow (· = x i) (((J.site i).provider.taking (tables i)).troupe.Fits (x i))).takes) Lifetime.turns (2 ^ 64) (2 ^ 64)) J.error := by
  let S := (fleet tables).sites standIn; let P i := (J.site i).provider.taking (tables i)
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨a, -⟩ := Fleet.hides (ready tables) (tied k) (tied k') (fun | i, false => (le_max_left ..).trans (size i) | i, true => (le_max_right ..).trans (size i))
    (fun j => (room.tails j).trans_eq (congrArg Stamp.reach (stamp ..)).symm) (admits := fun i => (P i).troupe.Fits (x i)) (fun i m l => ⟨(·.met), (Rooms.Proof.fitted (P i).toStaff m _ [] (quiet i _) (idle _)).met⟩)
    (fun i r c => show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r)) (fun i => (room.renews i).imp_left (·.2.2)) (fun | i, false => room.spares i false | i, true => room.spares i true) room.few
  rw [show Compiler.Whole.beside (provers tables) J.masters (written tables) x = S.service x by rw [← masters tables standIn]; rfl]
  exact fun run => (a.underRule endRule_rare run).imp_left (·.trans ruled)
theorem begun {x} (k : Tied tables x) {h} : ∀ ν ∈ (J.masters.run h).support, ∀ a : ∀ j, _, (∀ j, a j ∈ ((Kits.outset (provers tables j) (x j) (written tables j ν)).run h).support) → ∀ j, let A := (provers tables j).honest; let r := (a j).2.2.2.2.1
    r ∈ (A.sample.run h).support ∧ (a 0).1 = ((A.release A.first (x j) r).evaluate h).1 := fun ν d a m j => by
  rw [← masters tables fun i : Fin (J.last + 1) => ((J.site i).provider.taking (tables i)).blank] at d
  obtain ⟨u, id, v⟩ := Fleet.begins _ (ready tables) (tied k) h ν d a m
  obtain ⟨r, c, e⟩ := Ride.mem_bind (outset_own (provers tables j) (x j) ▸ u j :); obtain ⟨z, y, e⟩ := Ride.mem_map_run e
  rw [Ride.run_step, PMF.mem_support_pure_iff] at y
  refine ⟨by rw [e]; exact c, ((v (0 : Fin (J.last + 1))).1.trans (v j).1.symm).trans ?_⟩
  rw [e, y]
variable (seats : ∀ number, Seats (seating number))
include seats
theorem seated {w : J.Weights} {x : ClientRequest} (v : Sets.ValidOutput J.sets w x.prompt x.output) (n) : let C := ((J.site (seating.of x).1).provider.taking (tables _)).troupe
    C.best.relation (w.1 _) (seating.of x).2 x.prompt x.output ∧ C.Fits (secrets safeguards w _) (seating.of x).2 [⟨n, x.prompt, x.output⟩] :=
  have any {f : PublicFiles} {m : f.Places} (k : f.Admitted m [⟨0, x.prompt, x.output⟩]) : f.Admitted m [⟨n, x.prompt, x.output⟩] := by
    obtain ⟨_, _, _ | _⟩ := f; exacts [⟨k.1, List.forall_mem_singleton.2 (k.2 _ (.head _) :)⟩, k]
  let ⟨total, fit, takes⟩ := seats x.nonce (x.prompt, x.output) v.1
  ⟨(Rooms.Proof.relation_iff ((J.site _).provider.taking (tables _)).toStaff ..).2 (v.2 _ _ fit), Rooms.Proof.fitted _ _ _ _ (absurd · total) (any takes)⟩
variable {X : Type} {ask : X → ClientRequest} {copy : X → ℕ} {join : ClientRequest → ℕ → X} {R : IndexedRelation J.Weights X Unit Unit} (rel : ∀ w x, R.rel w x () ↔ Sets.ValidOutput J.sets w (ask x).prompt (ask x).output) (tied : ∀ weights, Tied tables (secrets safeguards weights))
include rel tied
theorem passes : HasCompletenessError R (argumentFor tables seating safeguards ask copy) 0 := Compiler.Whole.complete fun w x ok h ν d a m ahead c π made => by
  obtain ⟨u, v⟩ := seated (tables := tables) (safeguards := safeguards) seats ((rel ..).1 ok) 0; obtain ⟨y, e⟩ := begun (tied w) ν d a m (seating.of (ask x)).1
  let staff := ((J.site (seating.of (ask x)).1).provider.taking (tables _)).toStaff; have k := (Rooms.Proof.steady staff).1
  refine (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans ((DeterministicOracleAlgorithm.run_asExperimentStep ..).trans (congrArg _ ((Rooms.Proof.linked_at staff h ((a 0).1, (a 0).1) _ _ ((seating.of (ask x)).2, π) []).1.trans ?_)))
  rw [e]; exact congrArg Option.isSome (k.1.passesOnCopy k.2 u v.met y c made)
omit seats tied in
theorem binds (one : Sets.OneModel J.sets) : HasIndexBindingWith R (argumentFor tables seating safeguards ask copy) (J.argumentExtractor X) J.bindingError :=
  WithLinks.binds (system := Sets.system J.sets ⟨.done (fun _ => 0, fun _ => []), fun _ _ p o => .done (named (seating 0 (p, o)) (CodeToy.Argument.noFiles, none, none))⟩) (fun x => ((ask x).prompt, (ask x).output)) (fun _ => True)
    (fun _ _ _ _ => (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans ((DeterministicOracleAlgorithm.run_asExperimentStep ..).trans (congrArg _ (Single.passes_test trivial _).symm))) (fun _ _ v _ => (rel ..).2 v) (by split; exacts [(Sets.soundness_kept one ‹_› _).1, (Sets.soundness one _).1])
variable (returns : ∀ x, join (ask x) (copy x) = x) {standIn : J.Secrets} {w} {Z : ViewEnv 256 Commitment X Unit (Sets.Proof J.sets)} (valid : Z.IsValid R w) {n q : ℕ} {U : Commitment → AdvVerifier 256 X (Sets.Proof J.sets)} (asks : ∀ c, (U c).QueryBound q)
include returns valid asks
theorem veils [Lifetime] (room : J.HasRoom) (quiet : Quiet standIn) (stands : Tied tables standIn) (keeps : ∀ v x y, v.sessions.length < n → Z v = some (x, y) → InTurns (fun x => (seating.of (ask x)).1) copy (J.site · |>.budget) v.sessions x) (few : n + J.links ≤ Lifetime.turns ∧ q ≤ 2 ^ 64) :
    SD (fun E => CommitAndProve.Pr (realExp (argumentFor tables seating safeguards ask copy) U Z w n) fun _ => E) (fun E => prob (idealExp R (simulatorFor tables seating ask copy join standIn) U Z w n) E) ≤ J.error := by
  have := Compiler.Whole.hidesAll (node := provers tables) (seat := seating.of) (wrap := named) (V := (argumentFor tables seating safeguards ask copy).V) (secrets := secrets safeguards) (fun j => by obtain ⟨a, b, c⟩ := Troupe.plainly (C := (J.site j).troupe (tables j)) (secrets safeguards w j); exact ⟨a, b, c⟩) returns (by exact fun _ => ⟨rfl, _, rfl⟩)
    (by exact fun y ok => let ⟨u, v⟩ := seated seats ((rel ..).1 ok) (ask y).nonce; ⟨u, v, _, (PMF.pure_map ..).trans (congrArg (fun bit => PMF.pure (some ([bit], [0]), _)) (decide_eq_true u))⟩) valid keeps asks (bare room quiet stands (tied w) :) few
  exact this.1
omit seats rel tied in
theorem agrees (batches : _ → ℕ) (keeps : ∀ v x y, v.sessions.length < n → Z v = some (x, y) → InTurns (fun x => (seating.of (ask x)).1) copy (fun i => ⟨(J.site i).budget.links, batches i⟩) v.sessions x) :
    prob (idealExp R (simulatorFor tables seating ask copy join standIn) U Z w n) {v | ¬ v.trace.Consistent} = 0 :=
  Desk.consistent (Compiler.Whole.marks (node := provers tables) (seat := seating.of) returns) keeps valid asks (leak := fun b => PMF.pure (b.mode.2.map fun _ => ([true], [0]), none)) ⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩ (remembering_consistent _ _ _)
omit valid asks returns
variable (one : Sets.OneModel J.sets) (room : J.HasRoom) (quiet : Quiet standIn) (stands : Tied tables standIn)
include one room quiet stands
theorem onFirst [Lifetime] (returns : ∀ x, join (ask x) 0 = x) : IsZKCPArgWith R (argumentFor tables seating safeguards ask fun _ => 0) (J.argumentExtractor _) (simulatorFor tables seating ask (fun _ => 0) join standIn) 0 J.bindingError J.privacyError := by
  refine ⟨passes seats rel tied, binds rel one, fun w Z valid q U n asks => ?_⟩
  have first {budget : _ → LinkBudget} (le : ∀ i, n ≤ (budget i).batches) (v : CommitAndProve.View 256 Commitment _ (Sets.Proof J.sets)) x (lt : v.sessions.length < n) : InTurns (fun x => (seating.of (ask x)).1) (fun _ => 0) budget v.sessions x :=
    ⟨.inl (by cases List.getLast? _ <;> rfl), Nat.zero_le _, ((List.countP_le_length.trans (List.length_filter_le ..)).trans_lt lt).trans_le (le _)⟩
  refine ⟨?_, agrees returns valid asks (fun _ => n) fun v x _ lt _ => first (fun _ => le_rfl) v x lt⟩
  unfold privacyError; split_ifs with h; swap; · exact Single.trivially
  refine veils seats rel tied returns valid asks room quiet stands (fun v x _ lt _ => first h.2 v x lt) ⟨?_, h.1⟩
  have := (h.2 0).trans (room.renews 0).2; have := Lifetime.least; have : J.links ≤ 2 ^ 16 := (Finset.sum_le_sum fun _ _ => Nat.le_succ _).trans room.few; omega
theorem onAll [Lifetime] (returns : ∀ x, join (ask x) (copy x) = x) : IsZKCPArgUnderQuotas R (argumentFor tables seating safeguards ask copy) (J.argumentExtractor _) (simulatorFor tables seating ask copy join standIn)
    (fun x => (seating.of (ask x)).1) copy (fun kit => (J.site kit).budget) 0 J.bindingError J.privacyErrorOnCopies := by
  refine ⟨passes seats rel tied, binds rel one, fun w Z valid keeps q U n asks => ⟨?_, agrees returns valid asks _ fun v x y _ => keeps v x y⟩⟩
  unfold privacyErrorOnCopies; split_ifs with h; swap; · exact Single.trivially
  exact veils seats rel tied returns valid asks room quiet stands (fun v x y _ => keeps v x y) h.symm
end Proof
/-- The committer begins as the service of 4 and 5, which also scores requests and may pick other rooms. -/
theorem service_isBeside (x : J.Secrets) : unruled tables x = routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun) (Compiler.Whole.beside (provers tables) J.masters (written tables) x)
    { Member.classes with label move := (J.member move.1).score (x _) move.2 }) := rfl
variable {tables seat safeguards} (one : Sets.OneModel J.sets) (room : J.HasRoom) (seats : Seats seat) (tied : ∀ weights, Tied tables (secrets safeguards weights)) {standIn : J.Secrets} (quiet : Quiet standIn) (stands : Tied tables standIn)
include one room seats tied quiet stands
/-- **For kits on one commitment to the weights**: one commit-and-prove argument for all their rooms, on the first copies, for as many proofs in all as the smallest budget. Weaker form: the simulator reads the provider's rule for its tables. -/
theorem isCommitAndProveArgument [Lifetime] : IsZKCPArgWith (Sets.relation J.sets) (argument tables seat safeguards) (J.argumentExtractor _) (argumentSimulator tables seat standIn) 0 J.bindingError J.privacyError :=
  Proof.onFirst (fun _ => seats) (fun _ _ => .rfl) tied one room quiet stands fun _ => rfl
/-- **The same on renewed copies.** Privacy is asked only of environments that take each kit's copies in turn and keep its budget, which is less than the definition asks.
The simulator is told the copy's number, and the verifier checks no link's age. Weaker form: the simulator reads the provider's rule for its tables. -/
theorem isCommitAndProveArgument_onCopies [Lifetime] : IsZKCPArgUnderQuotas (Single.namingCopy (Sets.relation J.sets)) (argumentOnCopies tables seat safeguards) (J.argumentExtractor _) (simulatorOnCopies tables seat standIn)
    (fun x => (seat x.1).1) (·.2) (fun kit => (J.site kit).budget) 0 J.bindingError J.privacyErrorOnCopies :=
  Proof.onAll (fun _ => seats) (fun _ _ => .rfl) tied one room quiet stands fun _ => rfl
omit seats in
/-- **Both, where the client picks kit and room** by its number, which the simulator is told. Relation and verifier don't read the number. Weaker form: the simulator reads the provider's rule for its tables. -/
theorem isCommitAndProveArgument_asAsked [Lifetime] {seating : J.Seating} (seats : ∀ number, Seats (seating number)) :
    IsZKCPArgWith J.relationAsAsked (argumentFor tables seating safeguards id fun _ => 0) (J.argumentExtractor _) (simulatorFor tables seating id (fun _ => 0) (fun request _ => request) standIn) 0 J.bindingError J.privacyError ∧
    IsZKCPArgUnderQuotas (Single.namingCopy J.relationAsAsked) (argumentFor tables seating safeguards Prod.fst Prod.snd) (J.argumentExtractor _) (simulatorFor tables seating Prod.fst Prod.snd Prod.mk standIn)
      (fun x => (seating.of x.1).1) (·.2) (fun kit => (J.site kit).budget) 0 J.bindingError J.privacyErrorOnCopies :=
  ⟨Proof.onFirst seats (fun _ _ => .rfl) tied one room quiet stands fun _ => rfl, Proof.onAll seats (fun _ _ => .rfl) tied one room quiet stands fun _ => rfl⟩
end KL.Final.Beside
