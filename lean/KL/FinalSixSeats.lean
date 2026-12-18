-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixSeats.lean: statement 6 on requests with bits in the full definition, where an instance names a total key: for rooms, and for kits with one commitment for each safeguard's master. -/
import KL.FinalSixGrove
import KL.FinalSixMore
import KL.KeyedGOwnSecure
import KL.KeyedRootGrove
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
open Keyed.Beside (someSafeguards)
open scoped ENNReal Classical
/-- The verifier is told less, and makes the rest. -/
def toldBy {A B : Type} (V : Verifier A) (make : B → A) : Verifier B := { V with verify told := V.verify (told.1, make told.2) }
/-- A public test: the key's room is total, takes the request and has places for it. -/
def Rooms.Staff.Total {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (places : rooms.Places) (request : Request) : Prop :=
  ¬staff.first places.1 ∧ (rooms.setup places.1).WellFormed request.prompt request.reply ∧ (rooms.setup places.1).Admitted places.2 [sent request]
/-- **The relation**: the request holds at the total key that the instance names. -/
def Rooms.Staff.totalRelation {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {X : Type} (key : X → rooms.Places) (request : X → Request) : IndexedRelation rooms.Index X Unit Unit :=
  ⟨fun secrets x _ => rooms.Holds (key x) secrets.1 secrets.2 (request x) ∧ staff.Total (key x) (request x), fun _ => ()⟩
namespace Beside
variable (J : Beside) {X : Type} (P : Placing (Sets.Places J.sets) X Unit)
/-- The weights, and one vector for each safeguard's master. -/
abbrev Secret : Type := J.Weights × Keyed.Beside.Safeguards J
def totalRelation : IndexedRelation J.Secret X Unit Unit := ⟨fun secrets x _ => let key := P.key x
  Sets.Holds J.sets key secrets.1 (some <| secrets.2.1 ·) (P.request x) ∧ (J.site key.1).provider.toStaff.Total key.2 (P.request x), fun _ => ()⟩
/-- For all secrets a team. -/
abbrev TeamsForAll : Type := ∀ secrets : J.Secret, {team : J.Team secrets.1 // team.safeguards = secrets.2.1}
/-- The key: the commitment to the weights, and one for each master. -/
def byMasters (first : Fin (J.last + 1) → Commitment × List ProofFiles) (master : Fin J.guards) : Commitment := (bothOf default (first (J.keeper master)).2).2
abbrev mastersTold : Dress J.interface.Published (Fin (J.last + 1) → Commitment × List ProofFiles) (Commitment × (Fin J.guards → Commitment)) X (Σ kit, (J.sets kit).KeyedProof × Bytes) (Σ kit, (J.sets kit).KeyedProof × Bytes) :=
  ⟨id, fun y => ((y.2 0).1, J.byMasters y.2), fun _ _ => id⟩
abbrev AtTotal (x : X) (key : Sets.Places J.sets) : Prop := InItsRoom P x key ∧ (J.site (P.key x).1).provider.toStaff.Total (P.key x).2 (P.request x)
variable {J} (teams : J.TeamsForAll)
/-- **The arguments**, for files as they are and for sealed ones, and **the simulator**. -/
def TeamsForAll.argumentOn := Kits.withBits someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links) (testing (toldBy (Sets.requestVerifier J.sets) (· ∘ J.guardOf)) P.request (J.AtTotal P))
  fun secrets => ((teams secrets).1.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).underRule endRule
def TeamsForAll.sealedArgumentOn (sealer : DeterministicOracleAlgorithm J.Seal) := Kits.withBits someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links) (testing (toldBy (sealedRequestVerifier sealer) (· ∘ J.guardOf)) P.request (J.AtTotal P)) fun secrets =>
  (sealedFirst sealer (fun bytes => makingAfter (.done bytes)) (behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id) fun y => Routines.besideTagged (J := J.runBy (teams secrets).1.others) (teams secrets).1.routines (stamped y.1 y.2) :)
/-- With hashed coins and drawn teams. -/
def seededByMasters {count} (teams : Fin (count + 1) → J.TeamsForAll) := (Kits.counter someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links)).seeded () openingAt seatInTurn endRule
  (fun c secrets => (teams c secrets).1.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps) (testing (toldBy (Sets.requestVerifier J.sets) (· ∘ J.guardOf)) P.request (J.AtTotal P))
def StandIn.simulatorByMasters {Y : Type} (first : RandomizedOracleAlgorithm Y) (bytes : Y → J.Seal) (z : Y → J.Stamps) (standIn : J.StandIn) (formed : J.Formed) :=
  Kits.simulator someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links) (opensBelow formed first bytes z (fun _ => id) standIn.tables standIn.secrets)
variable (J) in
def someSealedSafeguards (told : Fin J.guards → Commitment) (log : QueryLog) : Option (Keyed.Beside.Safeguards J) :=
  if all : ∃ safeguards : Keyed.Beside.Safeguards J, ∀ kit, ∀ own ∈ (J.sets kit).sealedSafeguardExtractor (told (J.guardOf kit)) log, safeguards.1 kit = own then some all.choose else none
end Beside
namespace Grove
variable (T : Keyed.Tree) {X : Type} (P : Placing (Sets.Places T.beside.sets) X Unit)
/-- For all secrets a crew. -/
abbrev CrewsForAll : Type := ∀ secrets : T.beside.Secret, {crew : T.toGrove.Crew secrets.1 // ∀ kit, (crew.secrets.own kit).2 = secrets.2.1 kit}
abbrev rootAndMasters : Dress T.toGrove.Shown (Fin (T.last + 1) → Commitment × List ProofFiles) (Commitment × (Fin T.guards → Commitment)) X (Σ kit, (T.toGrove.sets kit).KeyedProof × Bytes) T.under.requestVerifier.Proof :=
  ⟨(·.1.1.1), fun y => (toldOnce y.2.1, T.beside.byMasters y.2.1.1.1), fun y _ proof => ⟨proof.1, carriedOnce y.2.1 proof.1, proof.2⟩⟩
variable {T}
def CrewsForAll.argumentOn (crews : CrewsForAll T) := Kits.withBits someTag (T.toGrove.sets · |>.sealing) P (rootAndMasters T) (T.site · |>.budget.links) (testing (toldBy T.under.requestVerifier (· ∘ T.guardOf)) P.request (T.beside.AtTotal P))
  fun secrets => (crews secrets).1.asAsked.underRule endRule
def simulatorByMasters (formed : T.toGrove.ring.FormedOnce) (standIn : T.toGrove.ring.circle.Secrets) := Kits.simulator someTag (T.toGrove.sets · |>.sealing) P (rootAndMasters T) (T.site · |>.budget.links) (opensUnderRoot formed standIn)
end Grove

/-! ## Proofs -/

namespace Six
theorem soundTold {A B W S S'} {V : Verifier A} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option S} {H ε} (k : V.Sound e e' H ε) (make : B → A) {d : B → QueryLog → Option S'} {H'}
    (gives : ∀ b log key w s r, s ∈ e' (make b) log → H key w s r → ∃ t ∈ d b log, H' key w t r) : (toldBy V make).Sound e d H' ε := fun a b St c bc p bp => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k a b (St × B) (c.bind fun x => .done ((x.1.1, make x.1.2), x.2, x.1.2)) (queryBound_map _ _ _ bc) (fun s => p s.1) fun s => bp s.1)
  simp only [bind, pure, Final.Proof.logged, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact Bond.ep_bind_le fun x => Bond.ep_bind_le fun y => ManyProofsKit.ep_pure_le fun ⟨yes, no⟩ => ⟨yes, fun ⟨w, a, s, b, c⟩ => let ⟨t, u, v⟩ := gives _ _ _ w s _ b c; no ⟨w, a, t, u, v⟩⟩
end Six
namespace Beside.Six
open Proof Final.Six
variable {J : Beside} {X : Type} {key : X → Sets.Places J.sets} {request : X → Request} {copy : X → ℕ} (teams : J.TeamsForAll)
theorem atTotal {i x} (k : (J.totalRelation (.alone key request copy)).rel i x ()) :
    InRoom (.alone (fun _ : Unit => (key x).2) (fun _ => request x) fun _ => 0) (staffOf (teams i).1 (key x).1) (secretsOf (teams i).1 (key x).1) () () := by
  obtain ⟨⟨-, s, e, k⟩, total, fit, takes⟩ := k
  obtain ⟨t, same⟩ := teams i; rw [← same] at e; cases e
  exact ⟨k, fit, rfl, fitsOwn' _ (fitsTotal _ total takes)⟩
theorem sameMaster {p : J.interface.Published} (ids : OneId p) (kit) : ((p 0).1, J.byMasters p (J.guardOf kit)) = bothOf (p kit).1 (p kit).2 := by
  obtain ⟨id, ids⟩ := ids
  have one k : (bothOf default (p k).2).2 = id (J.guardOf k).succ := by have := (ids k).2; revert this; rcases (p k).2 with _ | ⟨f, _ | _⟩ <;> simp [bothOf]
  exact Prod.ext ((ids 0).1.trans (ids kit).1.symm) ((one _).trans ((congrArg (id ·.succ) (J.keeps _)).trans (one kit).symm))
theorem joined (common : J.Common) {found : ∀ kit, Commitment → QueryLog → Option (J.sets kit).Safeguard} (one : ∀ c log i j, J.guardOf i = J.guardOf j → (found i c log).map (·.1) = (found j c log).map (·.1)) (d : Fin J.guards → Commitment) (log) :
    ∃ all : Keyed.Beside.Safeguards J, ∀ kit, ∀ own ∈ found kit (d (J.guardOf kit)) log, all.1 kit = own := by
  obtain ⟨all, e⟩ := Keyed.Beside.spread common fun j => (found (J.keeper j) (d j) log).getD (J.site _).provider.tables.blank
  refine ⟨all, fun i own y => Subtype.ext ?_⟩
  obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 ((one _ log _ _ (J.keeps (J.guardOf i))).trans (congrArg (Option.map _) y))
  rw [all.2 i, e, a]; exact b
theorem oneSealed (common : J.Common) (c log i j) (same : J.guardOf i = J.guardOf j) : ((J.sets i).sealedSafeguardExtractor c log).map (·.1) = ((J.sets j).sealedSafeguardExtractor c log).map (·.1) := by
  have k i j (same : J.guardOf i = J.guardOf j) v (m : ((J.sets i).sealedSafeguardExtractor c log).map (·.1) = some v) : ((J.sets j).sealedSafeguardExtractor c log).map (·.1) = some v := by
    obtain ⟨s, m', rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨found, e⟩ := Option.dite_none_right_eq_some.1 m'; cases e
    obtain ⟨x, u⟩ := found.choose_spec; obtain ⟨t, u, z⟩ := Option.map_eq_some_iff.1 u
    let S i := ((J.sets i).setup 0).kernel; let o i := J.keeper (J.guardOf i)
    have alike i : (S i).toPair.bare = (S (o i)).toPair.bare ∧ (S i).Shaped = (S (o i)).Shaped := by
      obtain e | ⟨⟨g, x, s⟩, -⟩ := common i; · rw [show o i = i from e.symm]; exact ⟨rfl, rfl⟩
      exact ⟨(congrArg₂ (fun (h : Half) I => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g x :), s⟩
    have both : (S j).toPair.bare = (S i).toPair.bare ∧ (S j).Shaped = (S i).Shaped := by have a := alike i; have b := alike j; simp only [o, same] at a b; exact ⟨b.1.trans a.1.symm, b.2.trans a.2.symm⟩
    exact congrArg (Option.map _) (sameGuard u ⟨found.choose.1, (congrArg (clip · _) both.1).trans found.choose.2.1, (congrFun both.2 _).mpr found.choose.2.2⟩ z.symm)
  exact Option.ext fun v => ⟨k i j same v, k j i same.symm v⟩
variable [Lifetime] (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches)
include room serves
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun in
theorem full {U : Verifier (Fin (J.last + 1) → Commitment)} {s : J.Secret → Service (J.showing J.interface.Published)} {S E ε} (g : SealedInTurns S id) {T : Type} {W G' : T → Fin (J.last + 1) → Type} {modes : ∀ y i, Modes ((J.sets i).Places × Tag) (W y i) (G' y i) ℕ} {O : ∀ y i, Outer (modes y i)} {G : Hash → T → Prop}
    {V : Commitment × (Fin J.guards → Commitment) → X → (Σ kit, (J.sets kit).KeyedProof × Bytes) → OracleAlgorithm 256 Bool} : let P := Placing.alone key request copy; let R := J.totalRelation P
    let A := Kits.withBits someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links) V s; let S' := Kits.simulator someTag (J.sets · |>.sealing) P J.mastersTold (J.site · |>.budget.links) g
    (∀ h y, G h y → ∀ (c : Commitment × (Fin J.guards → Commitment)) x (π : (J.sets (key x).1).KeyedProof × Bytes), J.AtTotal P x ⟨_, π.1.1.1⟩ →
      Check.at (endRule.on h) ((O y _).verifyRequest (fun m => ((J.sets _).setup m.1).allows) (c.1, c.2 (J.guardOf (key x).1)) (request x) π.1 π.2) = some () → (V c x ⟨_, π⟩).run h = PMF.pure true) →
    (∀ i, let t := (teams i).1; HoldsInEveryRun (s i) (inner (J := J.runBy t.others) (adopting _ t.fit) (secretsOf t)) fun h v => ∃ y, (G h y ∧ OneId v.published) ∧ ∀ i, let S := staffOf t i; let x := secretsOf t i
      (O y i).Serves (S.troupe.relation x.1) (S.troupe.right x) (fun m => (S.troupe.room m.1).slots) (endRule.on h) (J.site i).budget (fun _ _ => True) (ServiceView.only (I := keyedTurns Unit) v i)) →
    (∀ i, (s i).Even () (·.1) (·.2.isNone) (J.site · |>.budget)) →
    (∀ i, let t := (teams i).1; ZeroKnowledgeBy S (s i) (leakOfAll fun kit => leakWithLinks ((staffOf t kit).troupe.best.tells (secretsOf t kit))) (inner (J := J.runBy t.others) (adopting _ t.fit) (secretsOf t)) J.onceError) → HasIndexBindingWith R A E ε →
    ((copy = fun _ => 0) → IsZKCPArgWith R A E S' 0 ε (onFirstCopies J J.onceError)) ∧ IsZKCPArgUnderQuotas R A E S' (key · |>.1) copy (J.site · |>.budget) 0 ε (withOpeningsOnCopies J.onceError J.links) := by
  intro P R A S' checks k even zk b
  have := fewLinks room; have := Lifetime.least; have most := Lifetime.most
  have a : HasCompletenessError R A 0 := by
    refine Kits.complete (Y := O) (G := fun h y c => G h y ∧ OneId c.2) (budget := (J.site · |>.budget)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64) (rule := endRule) (slots := fun kit m => ((J.site kit).provider.troupe.room m.1).slots)
      (relation := fun i kit => (staffOf (teams i).1 kit).troupe.relation (secretsOf (teams i).1 kit).1) (right := fun i kit => (staffOf (teams i).1 kit).troupe.right (secretsOf (teams i).1 kit))
      (admits := fun i kit => (staffOf (teams i).1 kit).troupe.Fits (secretsOf (teams i).1 kit)) (allows := fun kit m => ((J.sets kit).setup m.1).allows) (fun i x _ ok => ?_) (fun h y c g x π ⟨_, _, ok⟩ e yes => ?_)
      (fun kit => ⟨serves kit, (Finset.single_le_sum (f := fun kit => (J.site kit).budget.links) (fun _ _ => Nat.zero_le _) (Finset.mem_univ kit)).trans_lt (by unfold links at *; omega)⟩) (by omega) fun i _ => k i
    · have k := atTotal teams ok
      have := InRoom.fits (T := fun _ => staffOf (teams i).1 (key x).1) (i := secretsOf (teams i).1 (key x).1) k
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    exact checks h y g.1 _ x π ⟨congrArg (fun m : (J.sets (key x).1).Places => (⟨_, m.1⟩ : Σ kit, (J.sets kit).Room)) e, ok.2⟩ (by rw [sameMaster g.2]; exact yes)
  have all i (Z : ViewEnv 256 _ X Unit _) (valid : Z.IsValid R i) {ζ} := let t := (teams i).1
    Kits.hides (blank := someTag) (K := (J.sets · |>.sealing)) (P := P) (D := J.mastersTold) (V := V) (R := R) (s := s) (budget := (J.site · |>.budget)) (i := i) (ζ := ζ) (ε := J.onceError) (E := Z)
      (admits := fun _ kit => (staffOf t kit).troupe.Fits (secretsOf t kit)) (leak := fun kit => (staffOf t kit).troupe.best.tells (secretsOf t kit)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64)
      (fun kit => troupeInOrder (staffOf t kit).troupe.best _) (fun v x y e => (atTotal teams (valid v x y e)).told) g (even i) (by omega) (zk i)
  refine ⟨fun first => ⟨a, b, fun i Z valid => all i Z valid (.inl first) fun q N => ?_⟩, a, b, fun i Z valid keeps => all i Z valid (.inr keeps) fun q N => ?_⟩
  · unfold onFirstCopies; split_ifs with y; swap; · exact .inl rfl
    have := (y.2 0).trans (room.renews 0).2
    exact .inr ⟨⟨by unfold links at *; omega, y.1⟩, .inl y.2, add_le_add le_rfl (price most)⟩
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add le_rfl (price most)⟩, .inl rfl]
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun Rooms.outer Rooms.outerUnder Outer.verifyRequest
theorem fullOwn (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) (common : J.Common) (standIn : J.StandIn) : let P := Placing.alone key request copy
    let E := bothExtracted (Sets.extractor J.sets) (someSafeguards J) fun _ => (); let S := standIn.simulatorByMasters P J.making.asExperimentStep (stamped J.own) J.ownStamps (formedOfOnce formed.2.1); let ε a b := errorForKits J.last (a + b) 1
    ((copy = fun _ => 0) → IsZKCPArgWith (J.totalRelation P) (teams.argumentOn P) E S 0 ε (onFirstCopies J J.onceError)) ∧
    IsZKCPArgUnderQuotas (J.totalRelation P) (teams.argumentOn P) E S (key · |>.1) copy (J.site · |>.budget) 0 ε (withOpeningsOnCopies J.onceError J.links) := by
  intro P E S ε
  have f : J.FormedOnce := formed.2.1; have c := cheapOwn f; have := fewKits room
  have sound := soundTold (Sets.OnRequests.soundness kept formed one).1 (· ∘ J.guardOf) (d := someSafeguards J) (H' := fun key w s => Sets.Holds J.sets key w (some <| s.1 ·)) <| by
    rintro d log key w _ r ⟨⟩ ⟨v, g, m, k⟩; obtain ⟨t, u, e⟩ := (Keyed.Beside.joinsAlone common).2 key.1 d log g m; exact ⟨t, u, v, g, congrArg some e, k⟩
  exact full teams room serves (U := Sets.requestVerifier J.sets) _ (O := fun _ i => (J.sets i).outer) (G := fun h y => y ∈ (J.making.asExperimentStep.run (endRule.on h)).support)
    (fun h y _ c x π e yes => (Final.Six.runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) e, (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 yes)⟩)))
    (fun i => by rw [adopted]; exact servedAsAsked (J := J.runBy (teams i).1.others) (formedOfOnce f) (tiedAdopting _ (teams i).1.fit) (bridgedOwn f)) (fun _ => even _)
    (fun i => ((hidden (teams i).1 room f standIn c.1 (by omega) c.2).underRule endRule_rare).mono' (onceSmall room (by omega)))
    (Final.Six.binds (R := J.totalRelation P) (filler := fun _ => ()) sound (J.AtTotal P) rfl fun w s x k u e => ⟨(congrFun₃ (sameRoom e.1) ..).mp u, e.2⟩)
theorem fullSealed (one : Sets.OneFrame J.sets) (formed : J.FormedOnce) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) (common : J.Common) (standIn : J.StandIn)
    (sealer : DeterministicOracleAlgorithm J.Seal) {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32) (ties : Sets.OnceTies (bare sealer)) : let P := Placing.alone key request copy
    let E := bothExtracted (Sets.sealedExtractor J.sets) J.someSealedSafeguards fun _ => (); let S := standIn.simulatorByMasters P (makingAfter sealer.asExperimentStep) (fun y => stamped y.1 y.2) stampsUnder (formedOfOnce formed)
    let ε a b := OnRequests.errorForBrought J.last (a + b + asks) 1
    ((copy = fun _ => 0) → IsZKCPArgWith (J.totalRelation P) (teams.sealedArgumentOn P sealer) E S 0 ε (onFirstCopies J J.onceError)) ∧
    IsZKCPArgUnderQuotas (J.totalRelation P) (teams.sealedArgumentOn P sealer) E S (key · |>.1) copy (J.site · |>.budget) 0 ε (withOpeningsOnCopies J.onceError J.links) := by
  intro P E S ε
  have c := cheapAfter formed few; have := fewKits room
  have sound := soundTold (soundSealedKits one formed unlisted few ties) (· ∘ J.guardOf) (d := J.someSealedSafeguards) (H' := fun key w s => Sets.Holds J.sets key w (some <| s.1 ·)) <| by
    rintro d log key w _ r ⟨⟩ ⟨v, g, m, k⟩; have all := Six.joined common (oneSealed common) d log; exact ⟨_, dif_pos all, v, g, congrArg some (all.choose_spec _ g m), k⟩
  let s i : Service (J.showing J.interface.Published) := (sealedFirst sealer (fun bytes => makingAfter (.done bytes)) (behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id) fun y => Routines.besideTagged (J := J.runBy (teams i).1.others) (teams i).1.routines (stamped y.1 y.2) :)
  exact full teams room serves (U := sealedRequestVerifier sealer) (s := s) _ (O := fun (y : J.Seal × J.Made) i => (J.sets i).outerUnder (y.1.1 i)) (G := fun h y => y ∈ ((makingAfter (.done (sealer.evaluate h))).run (endRule.on h)).support)
    (fun h y u c x π e yes => (Final.Six.runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) e, (evaluate_bind ..).trans ((PMF.mem_support_pure_iff ..).1 (made u).1 ▸ (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 yes))⟩)))
    (fun i => by
      have k := holdsSealed (sealer := sealer) (next := fun bytes => makingAfter (.done bytes)) (adding := behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id)
        (provers := fun y => taggedBesideUnder (J := J.runBy (teams i).1.others) (adopting _ (teams i).1.fit) (stamped y.1 y.2) (secretsOf (teams i).1)) fun y =>
        servedAsAsked (J := J.runBy (teams i).1.others) (first := makingAfter (.done y)) (bytes := fun y => stamped y.1 y.2) (z := stampsUnder) (formedOfOnce formed) (tiedAdopting _ (teams i).1.fit) (bridgedAfter formed)
      simp only [s, sameTagged (J := J.runBy (teams i).1.others) _ _ (teams i).1.fit]; exact k)
    (fun _ => evenSealed fun y => even (first := makingAfter (.done y)) _)
    (fun i => (hidesSealed (fun h => by simp only [makingAfter, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]) (hidden (teams i).1 room formed standIn c.1 (by omega) c.2)).mono' (onceSmall room (by omega)))
    (Final.Six.binds (R := J.totalRelation P) (filler := fun _ => ()) sound (J.AtTotal P) rfl fun w s x k u e => ⟨(congrFun₃ (sameRoom e.1) ..).mp u, e.2⟩)
end Beside.Six
namespace Grove.Six
open Final.Six Ring.Proof
variable {T : Keyed.Tree} {X : Type} {key : X → Sets.Places T.beside.sets} {request : X → Request} {copy : X → ℕ} (crews : CrewsForAll T)
theorem atTotal {i x} (k : (T.beside.totalRelation (.alone key request copy)).rel i x ()) :
    InRoom (.alone (fun _ : Unit => (key x).2) (fun _ => request x) fun _ => 0) (staffOf (crews i).1 (key x).1) ((crews i).1.secrets.own (key x).1) () () := by
  obtain ⟨⟨-, s, e, k⟩, total, fit, takes⟩ := k
  obtain ⟨t, same⟩ := crews i; cases e
  exact ⟨by erw [t.holds, same]; exact k, fit, rfl, fitsOwn' _ (fitsTotal _ total takes)⟩
theorem sameMaster {p : T.toGrove.ring.circle.interface.Published} (ids : Ring.OneId p) (kit) : T.beside.byMasters p.1 (T.guardOf kit) = (bothOf default (p.1 kit).2).2 := by
  obtain ⟨id, ids⟩ := ids
  have one k : (bothOf default (p.1 k).2).2 = id (T.master k true) := by have := (ids k).2; revert this; rcases (p.1 k).2 with _ | ⟨f, _ | _⟩ <;> simp [bothOf]
  have e := T.owns (T.master kit true); rw [(T.alike kit true).1, T.owned] at e
  exact (one _).trans ((congrArg id e).trans (one kit).symm)
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun Rooms.outer in
theorem full [Lifetime] (formed : T.toGrove.ring.FormedOnce) (twins : T.under.TwinsFormed) (one : Sets.OneFrame T.toGrove.sets) (common : T.beside.Common) (room : T.toGrove.ring.HasRoom) (serves : ∀ kit, 0 < (T.site kit).budget.batches)
    {standIn : T.toGrove.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) : let P := Placing.alone key request copy; let ε a b := (T.last + 1) * withTwinOnce keyedErrorForMany (a + b) 1
    let R := T.beside.totalRelation P; let A := crews.argumentOn P; let E := bothExtracted (weightsUnder T.under) (someSafeguards T.beside) fun _ => (); let S := simulatorByMasters P formed standIn
    ((copy = fun _ => 0) → IsZKCPArgWith R A E S 0 ε T.toGrove.onFirstCopies) ∧ IsZKCPArgUnderQuotas R A E S (key · |>.1) copy (T.site · |>.budget) 0 ε (withOpeningsOnCopies T.toGrove.ring.error T.toGrove.links) := by
  intro P ε R A E S
  let G := T.toGrove; let under := T.under
  have few : G.links ≤ 2 ^ 16 := (Finset.sum_le_sum fun _ _ => Nat.le_succ _).trans room.few
  have := Lifetime.least; have most := Lifetime.most
  have a : HasCompletenessError R A 0 := by
    refine Kits.complete (Y := fun (_ : Unit) kit => (G.sets kit).outer) (G := fun h _ c => (∀ kit π, (checksTwinOnce under (toldOnce c.2.1) (carriedOnce c.2.1 kit, ⟨kit, π⟩)).evaluate h = true) ∧ Ring.OneId (J := G.ring) (c.2.1.1.1, c.2.1.1.2.1))
      (budget := (G.site · |>.budget)) (rule := endRule) (slots := fun kit m => ((G.site kit).provider.troupe.room m.1).slots) (relation := fun i kit => (staffOf (crews i).1 kit).troupe.relation ((crews i).1.secrets.own kit).1)
      (right := fun i kit => (staffOf (crews i).1 kit).troupe.right ((crews i).1.secrets.own kit)) (admits := fun i kit => (staffOf (crews i).1 kit).troupe.Fits ((crews i).1.secrets.own kit)) (allows := fun kit m => ((G.sets kit).setup m.1).allows)
      (fun i x _ ok => ?_) (fun h _ c g x π ⟨_, _, ok⟩ e yes => ?_)
      (fun kit => ⟨serves kit, (Finset.single_le_sum (f := fun kit => (G.site kit).budget.links) (fun _ _ => Nat.zero_le _) (Finset.mem_univ kit)).trans_lt (by unfold links at *; omega)⟩) (by omega) fun i _ => served formed (crews i).1 T.checks
    · have k := atTotal crews ok
      have := InRoom.fits (T := fun _ => staffOf (crews i).1 (key x).1) (i := (crews i).1.secrets.own (key x).1) k
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    have same := sameMaster g.2 (key x).1
    refine (Final.Six.runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) ⟨congrArg (fun m : (G.sets (key x).1).Places => (⟨_, m.1⟩ : Σ kit, (G.sets kit).Room)) e, ok.2⟩,
      (Verifier.underRoot_eq ..).trans (Bool.and_eq_true_iff.2 ⟨g.1 _ π.1, (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 ?_)⟩)⟩))
    exact (congrArg (fun d => Check.at (endRule.on h) ((G.sets (key x).1).outer.verifyRequest (fun m => ((G.sets _).setup m.1).allows) ((c.2.1.1.1 (key x).1).1, d) (request x) π.1 π.2) = some ()) same).mpr yes
  have sound := soundTold (sound formed T.checks twins one) (· ∘ T.guardOf) (d := someSafeguards T.beside) (H' := fun key w s => Sets.Holds G.sets key w (some <| s.1 ·)) <| by
    rintro d log key w _ r ⟨⟩ ⟨v, g, m, k⟩; obtain ⟨t, u, e⟩ := (Keyed.Beside.joinsAlone common).2 key.1 d log g m; exact ⟨t, u, v, g, congrArg some e, k⟩
  have b : HasIndexBindingWith R A E ε := Final.Six.binds (R := R) (filler := fun _ => ()) sound (T.beside.AtTotal P) rfl fun w s x k u e => ⟨(congrFun₃ (sameRoom (G := G) e.1) ..).mp u, e.2⟩
  have d i (Z : ViewEnv 256 _ X Unit under.requestVerifier.Proof) (valid : Z.IsValid R i) {ζ} := let t := (crews i).1
    Kits.hides (blank := someTag) (K := (G.sets · |>.sealing)) (P := P) (D := rootAndMasters T) (V := testing (toldBy under.requestVerifier (· ∘ T.guardOf)) request (T.beside.AtTotal P)) (R := R) (s := fun i => (crews i).1.asAsked.underRule endRule) (E := Z)
      (budget := (G.site · |>.budget)) (i := i) (ζ := ζ) (admits := fun _ kit => (staffOf t kit).troupe.Fits (t.secrets.own kit)) (leak := fun kit => (staffOf t kit).troupe.best.tells (t.secrets.own kit)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64)
      (fun kit => troupeInOrder (staffOf t kit).troupe.best _) (fun v x y e => (atTotal crews (valid v x y e)).told) (opensUnderRoot formed standIn) (even t) (by omega)
      (((Twinned.hidesOnce formed t.rules room quiet stands).underRule endRule_rare).mono' (Ring.Once.ruled (J := G.ring)))
  refine ⟨fun first => ⟨a, b, fun i Z valid => d i Z valid (.inl first) fun q N => ?_⟩, a, b, fun i Z valid keeps => d i Z valid (.inr keeps) fun q N => ?_⟩
  · unfold onFirstCopies; split_ifs with y; swap; · exact .inl rfl
    have := (y.2 0).trans (room.renews 0).2
    exact .inr ⟨⟨by unfold links at *; omega, y.1⟩, .inl y.2, add_le_add le_rfl (price most)⟩
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add le_rfl (price most)⟩, .inl rfl]
end Grove.Six

/-! ## The statements -/

/-- **6 for rooms, at named total keys**, in the full definition on the first copy, and on renewed ones. The verifier is that of the named room, after a public test of the instance. -/
theorem Rooms.OnRequests.isCommitAndProveArgument_atTotalKeys {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (staff : rooms.Staff) (routines : staff.RoutinesForAll) :
    let error committerQueries proverQueries := keyedError (committerQueries + proverQueries)
    (∀ count, 0 < count ∧ count ≤ staff.serves → let P : Placing _ (rooms.Places × Request) _ := .alone (·.1) (·.2) fun _ => 0
      IsZKCPArgWith (staff.totalRelation P.key P.request) (argumentOn P ⟨0, count⟩ routines fun x => staff.Total x.1 x.2) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P ⟨0, count⟩ formed.1) 0 error
        (withOpenings (1 / 2 ^ 146) (min count (2 ^ 15)))) ∧
    ∀ [Lifetime] budget, staff.Renews budget → 0 < budget.batches → let P : Placing _ ((rooms.Places × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
      IsZKCPArgUnderQuota (staff.totalRelation P.key P.request) (argumentOn P budget routines fun x => staff.Total x.1.1 x.1.2) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P budget formed.1) (·.2) budget 0 error
        (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) := by
  have good {X} (key : X → rooms.Places) (request copy i x z) (k : (staff.totalRelation key request).rel i x z) : Six.InRoom (.alone key request copy) (Rooms.Proof.adopting (routines i)) i x z := ⟨k.1, k.2.2.1, rfl, Six.fitsOwn routines i (Six.fitsTotal _ k.2.1 k.2.2.2)⟩
  refine ⟨fun count serves => ?_, @fun _ budget renews serves => ?_⟩ <;> intro P
  · obtain ⟨a, b, c⟩ := Six.inRooms formed routines P (budget := ⟨0, count⟩) ⟨by simp, Nat.zero_le _, serves.2⟩ serves.1 (R := staff.totalRelation P.key P.request) (filler := fun _ => ()) (enters := fun x => staff.Total x.1 x.2) fun _ _ _ k e => ⟨k, e⟩
    exact ⟨b _ fun i x z k => ⟨good _ _ _ i x z k, k.2⟩, a, fun i E valid => (c i E fun v x z e => good _ _ _ i x z (valid v x z e)).1 rfl rfl⟩
  obtain ⟨a, b, c⟩ := Six.inRooms formed routines P renews serves (R := staff.totalRelation P.key P.request) (filler := fun _ => ()) (enters := fun x => staff.Total x.1.1 x.1.2) fun _ _ _ k e => ⟨k, e⟩
  exact Six.quota (b _ fun i x z k => ⟨good _ _ _ i x z k, k.2⟩) a fun i E valid => (c i E fun v x z e => good _ _ _ i x z (valid v x z e)).2
namespace Beside
variable [Lifetime] {J : Beside} (one : Sets.OneFrame J.sets) (common : J.Common) (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) (standIn : J.StandIn) (teams : J.TeamsForAll)
include one common room serves
/-- **6 for kept kits, at named total keys**, in the full definition on first copies, and on renewed ones. The index has one vector for each safeguard's master, and the key one commitment. -/
theorem isCommitAndProveArgument_atTotalKeys (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) : let error committerQueries proverQueries := errorForKits J.last (committerQueries + proverQueries) 1
    (let P : Placing _ (Sets.Places J.sets × Request) _ := .alone (·.1) (·.2) fun _ => 0;
      IsZKCPArgWith (J.totalRelation P) (teams.argumentOn P) (bothExtracted (Sets.extractor J.sets) (someSafeguards J) fun _ => ()) (standIn.simulatorByMasters P J.making.asExperimentStep (stamped J.own) J.ownStamps (Proof.formedOfOnce formed.2.1)) 0 error
        (onFirstCopies J J.onceError)) ∧
    let P : Placing _ ((Sets.Places J.sets × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    IsZKCPArgUnderQuotas (J.totalRelation P) (teams.argumentOn P) (bothExtracted (Sets.extractor J.sets) (someSafeguards J) fun _ => ()) (standIn.simulatorByMasters P J.making.asExperimentStep (stamped J.own) J.ownStamps (Proof.formedOfOnce formed.2.1))
      (·.1.1.1) (·.2) (J.site · |>.budget) 0 error (withOpeningsOnCopies J.onceError J.links) :=
  ⟨(Six.fullOwn teams room serves one kept formed common standIn).1 rfl, (Six.fullOwn teams room serves one kept formed common standIn).2⟩
omit teams in
attribute [local irreducible] Service.AsksAtMost HasCompletenessError HasIndexBindingWith PrivacyFor HasStrongIndexPrivacyWith in
/-- **With hashed coins and drawn teams.** -/
theorem isCommitAndProveArgument_seeded_atTotalKeys (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) {count} (teams : Fin (count + 1) → J.TeamsForAll) : let error committerQueries proverQueries := errorForKits J.last (committerQueries + proverQueries) 1
    (∀ plan, let P : Placing _ (Sets.Places J.sets × Request) _ := .alone (·.1) (·.2) fun _ => 0;
      IsZKCPArgWith (J.totalRelation P) (seededByMasters P teams plan) (bothExtracted (Sets.extractor J.sets) (someSafeguards J) fun _ => ()) (standIn.simulatorByMasters P J.making.asExperimentStep (stamped J.own) J.ownStamps (Proof.formedOfOnce formed.2.1)) 0 error
        (withSeeds (onFirstCopies J J.onceError))) ∧
    ∀ plan, let P : Placing _ ((Sets.Places J.sets × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    IsZKCPArgUnderQuotas (J.totalRelation P) (seededByMasters P teams plan) (bothExtracted (Sets.extractor J.sets) (someSafeguards J) fun _ => ()) (standIn.simulatorByMasters P J.making.asExperimentStep (stamped J.own) J.ownStamps (Proof.formedOfOnce formed.2.1))
      (·.1.1.1) (·.2) (J.site · |>.budget) 0 error (withSeeds (withOpeningsOnCopies J.onceError J.links)) := by
  have each c := isCommitAndProveArgument_atTotalKeys one common room serves standIn (teams c) kept formed
  obtain ⟨a, b, few, small⟩ : ∃ a b, (∀ c i, ((teams c i).1.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).AsksAtMost a b 0) ∧ a + (∑ kit, (J.site kit).budget.links) * b ≤ 2 ^ 73 ∧ b ≤ 2 ^ 55 := by
    have few : ∑ kit, (J.site kit).budget.links ≤ _ := Six.fewLinks room
    exact ⟨_, _, fun c i => Final.Six.asksKits formed.2.1 room (teams c i).1, by omega, by norm_num⟩
  exact ⟨Counter.seeded_argues few small (fun _ _ => Jobs.within <| .imp_right fun y => ((y 0).trans (room.renews 0).2).trans Lifetime.le) (each · |>.1), Counter.seeded_arguesUnderQuotas few small Final.Six.shortOnCopies (each · |>.2)⟩
/-- **The same for sealed kits.** -/
theorem isCommitAndProveArgumentForSealedFiles_atTotalKeys (formed : J.FormedOnce) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) (sealer : DeterministicOracleAlgorithm J.Seal) {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32)
    (ties : Sets.OnceTies (bare sealer)) : let error committerQueries proverQueries := OnRequests.errorForBrought J.last (committerQueries + proverQueries + asks) 1
    let simulator {X : Type} (P : Placing (Sets.Places J.sets) X Unit) := standIn.simulatorByMasters P (makingAfter sealer.asExperimentStep) (fun y => stamped y.1 y.2) stampsUnder (Proof.formedOfOnce formed)
    (let P : Placing _ (Sets.Places J.sets × Request) _ := .alone (·.1) (·.2) fun _ => 0;
      IsZKCPArgWith (J.totalRelation P) (teams.sealedArgumentOn P sealer) (bothExtracted (Sets.sealedExtractor J.sets) J.someSealedSafeguards fun _ => ()) (simulator P) 0 error (onFirstCopies J J.onceError)) ∧
    let P : Placing _ ((Sets.Places J.sets × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    IsZKCPArgUnderQuotas (J.totalRelation P) (teams.sealedArgumentOn P sealer) (bothExtracted (Sets.sealedExtractor J.sets) J.someSealedSafeguards fun _ => ()) (simulator P) (·.1.1.1) (·.2) (J.site · |>.budget) 0 error (withOpeningsOnCopies J.onceError J.links) :=
  ⟨(Six.fullSealed teams room serves one formed unlisted common standIn sealer few small ties).1 rfl, (Six.fullSealed teams room serves one formed unlisted common standIn sealer few small ties).2⟩
end Beside
/-- **And for kits under one root.** -/
theorem Grove.isCommitAndProveArgument_atTotalKeys [Lifetime] {T : Keyed.Tree} (formed : T.toGrove.ring.FormedOnce) (twins : T.under.TwinsFormed) (one : Sets.OneFrame T.toGrove.sets) (common : T.beside.Common) (room : T.toGrove.ring.HasRoom)
    (serves : ∀ kit, 0 < (T.site kit).budget.batches) {standIn : T.toGrove.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) (crews : CrewsForAll T) :
    let error committerQueries proverQueries := (T.last + 1) * withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
    (let P : Placing _ (Sets.Places T.beside.sets × Request) _ := .alone (·.1) (·.2) fun _ => 0;
      IsZKCPArgWith (T.beside.totalRelation P) (crews.argumentOn P) (bothExtracted (weightsUnder T.under) (someSafeguards T.beside) fun _ => ()) (simulatorByMasters P formed standIn) 0 error T.toGrove.onFirstCopies) ∧
    let P : Placing _ ((Sets.Places T.beside.sets × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    IsZKCPArgUnderQuotas (T.beside.totalRelation P) (crews.argumentOn P) (bothExtracted (weightsUnder T.under) (someSafeguards T.beside) fun _ => ()) (simulatorByMasters P formed standIn) (·.1.1.1) (·.2) (T.site · |>.budget) 0 error
      (withOpeningsOnCopies T.toGrove.ring.error T.toGrove.links) :=
  ⟨(Six.full crews formed twins one common room serves quiet stands).1 rfl, (Six.full crews formed twins one common room serves quiet stands).2⟩
/-- Not empty. -/
theorem Beside.HasTeams.forAll {J : Beside} (teams : J.HasTeams) : Nonempty J.TeamsForAll :=
  ⟨fun i => let k := teams.1 i.1 fun j => i.2.1 (J.keeper j); ⟨k.choose, funext fun kit => Subtype.ext ((k.choose_spec kit).trans (i.2.2 kit).symm)⟩⟩
end KL.Final
