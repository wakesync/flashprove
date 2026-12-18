-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/OneRequestCore.lean: the compiled system as an argument for one request, from the compiler's theorems. They are applied to a second service on the same
proof system, provers and salts, which publishes nothing, claims each request as it is sent and gives its slots fixed names.
-/
import Face.CompileOneRequest
import Face.ArgumentSimulator
import Face.Final.FurtherIopCompileHides
import Face.ProofServiceArgument

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open VerifiableInference VerifiableInference.AtEveryRequest

namespace FlashProve.Iop.Proof.Solo
open Compiler

abbrev types (T : ServiceTypes) : ServiceTypes :=
  { T with
    Announcement := Unit, ClientAnnouncement := Unit, announcement := fun _ => (), toClients := id, Published := fun _ => Unit, Posted := fun _ => Unit
    posted := id, BatchFile := Bytes, Package := T.Proof, Ask := Empty, Part := Unit, proof := id }

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (mode : T.Mode)

abbrev proversAt : Provers (T := types T) family Secrets Tape := { provers with }

abbrev drawsAt (sample : RandomizedOracleAlgorithm T.Randomness) (tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode))
    (seeded : sample.AsksOnly (HasUse [14]) ∧ ∀ mode, (tape mode).AsksOnly (HasUse [14])) : Draws (types T) Tape :=
  ⟨sample, tape, draws.salts, draws.batchSalts, seeded⟩

/-- One request in the relation at these weights. -/
def Alone (weights : T.Weights) (named : T.Mode) (requests : List ClientRequest) : Prop :=
  named = mode ∧ ∃ prompt output, requests = [⟨0, prompt, output⟩] ∧ claims.relation mode weights prompt output

abbrev claimsAt (admits : T.Mode → List ClientRequest → Prop) (batches queries : ℕ) : ServiceClaims (types T) where
  relation := claims.relation
  variants _ prompt := [prompt]
  ClaimChoice := Unit
  claimChoice _ := ()
  claimed _ _ _ := id
  InBatch _ _ _ := True
  IsReceipt _ := True
  limits := ⟨admits, batches, queries, 0⟩
  ClientLeak := List Bool
  clientLeak _ _ batch := PMF.pure (batch.corrupted.map fun _ => true, ())

variable {sample : RandomizedOracleAlgorithm T.Randomness} {tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode)}
  (seeded : sample.AsksOnly (HasUse [14]) ∧ ∀ mode, (tape mode).AsksOnly (HasUse [14]))

abbrev otherAt (names : ℕ → Bytes) : OtherFiles (laidOut (T := types T) family layout (proversAt (T := T) provers) (drawsAt (T := T) draws sample tape seeded)) Tape where
  additions _ _ := ⟨Unit, fun _ => pure ((), ()), fun _ _ _ _ => pure (names, [], fun _ => other.noProof, ()), fun _ _ ask => ask.elim⟩
  names _ _ _ _ _ _ _ := pure names
  writers := ⟨fun _ _ => (), fun _ file => file, fun _ files => other.asProof files, fun _ _ => ()⟩
  asProof := other.asProof
  noProof := other.noProof
  written _ _ := rfl
  readBack := other.readBack

abbrev service (admits : T.Mode → List ClientRequest → Prop) (batches queries : ℕ) (names : ℕ → Bytes) : ProofService :=
  compile (T := types T) family layout (proversAt (T := T) provers) (drawsAt (T := T) draws sample tape seeded) nextToken (claimsAt (T := T) claims admits batches queries)
    (otherAt (T := T) provers draws other seeded names)

/-! ## The premises of zero knowledge, at the other types and fewer batches -/

variable {provers} (laws : Hiding provers Report) (uniform : laws.honest.Draws)

abbrev lawsAt : Iop.Hiding (T := types T) (proversAt (T := T) provers) Report := { laws with }

abbrev uniformAt : (lawsAt (T := T) laws).honest.Draws := ⟨uniform.sample, uniform.tape, uniform.laws⟩

section
variable {admits fewer : T.Mode → List ClientRequest → Prop} (le : ∀ mode requests, fewer mode requests → admits mode requests)
include le

theorem runs {before : Before (types T) Secrets} (run : (lawsAt (T := T) laws).honest.Runs before fewer) :
    laws.honest.Runs ⟨before.secrets, before.string, before.batch, before.coins, before.randomness⟩ admits :=
  ⟨run.1.imp_left (And.imp_right (le _ _)), run.2⟩

def hidesAt {leak opens serves spare abort} (hides : laws.honest.Hides leak admits opens serves spare abort) :
    (lawsAt (T := T) laws).honest.Hides leak fewer opens serves spare abort where
  offline := hides.offline
  places := hides.places
  online := hides.online
  abort := hides.abort
  commitments := hides.commitments
  batch _ tosses run := hides.batch _ tosses (runs laws le run)
  few := hides.few
  masks _ tosses run := hides.masks _ tosses (runs laws le run)
  rare := hides.rare
  abortOffline := hides.abortOffline
  abortOnline _ run := hides.abortOnline _ (runs laws le run)

theorem unguessableAt {guess} (h : laws.honest.LeavesUnguessable (layout.at family) admits guess) :
    (lawsAt (T := T) laws).honest.LeavesUnguessable (layout.at (T := types T) family) fewer guess :=
  ⟨h.offline, fun _ tosses run => h.online _ tosses (runs laws le run)⟩

theorem formAt {sizes} (form : (laws.laidOut layout draws uniform).honest.Form admits sizes) :
    ((lawsAt (T := T) laws).laidOut layout (drawsAt (T := T) draws sample tape seeded) (uniformAt (T := T) laws uniform)).honest.Form fewer sizes where
  draws := form.draws
  oneRelease := form.oneRelease
  slots := form.slots
  offline := form.offline
  online before run := form.online ⟨before.secrets, before.string, before.batch, before.coins, before.randomness⟩ ⟨run.1.imp_left (And.imp_right (le _ _)), run.2⟩
  saltsOffline := form.saltsOffline
  saltsOnline := form.saltsOnline
end

theorem apartAt (h : laws.honest.Apart (layout.at family)) : (lawsAt (T := T) laws).honest.Apart (layout.at (T := types T) family) := ⟨h.pieces, h.cells, h.names, h.seals⟩

/-! ## The extension -/

/-- It writes a client's file into the files of its batch. -/
def packing (asProof : ProofFiles → T.Proof) : Extension (proofsOnly T.Mode (List ProofFiles) Report) { (types T).interface () with Published := Unit } where
  State := Unit
  mode := id
  start _ _ := .done ((), ())
  query state input := .query input fun answer => .done (answer, state)
  batch _ shown := .done (shown.2.1.1.batch, fun i => asProof ((shown.2.2[i]?.bind (·.2.2)).elim ⟨[], [], [], [], fun _ => false, [], []⟩
    fun client => { shown.2.1.1 with client }), ())
  asks _ _ _ := none
  part _ _ ask := ask.elim

theorem packing_few (asProof : ProofFiles → T.Proof) : (packing (Report := Report) asProof).AsksAtMost 0 :=
  ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ ask => ask.elim⟩

theorem handedOn : (laidOut (T := types T) family layout (proversAt (T := T) provers) (drawsAt (T := T) draws sample tape seeded)).HandedOn (announced := ())
    (packing (Report := Report) other.asProof) (fun _ file => file) fun _ => none := fun named =>
  { proofs := fun _ shown => ⟨rfl, fun entry mem => by
      have back (files) := congrArg (laidOut family layout provers draws).read (other.readBack named files)
      have twice (files : ProofFiles) : (laidOut family layout provers draws).read (if (laidOut family layout provers draws).offline.safeguard.isSome then files
          else { files with safeguardCommitment := fun _ => false, safeguardWeights := [], safeguardNames := [] }) = (laidOut family layout provers draws).read files := by
        unfold Protocols.read
        split <;> simp only [*]
      refine ((back _).trans (twice _)).trans ?_
      rw [List.mem_zipIdx_iff_getElem?.1 mem]
      rcases entry with ⟨⟨_, _, _ | _⟩, _⟩ <;> rfl⟩
    bitChecks := fun _ _ ask => ask.elim
    noOther := fun _ _ ask => ask.elim }

theorem steady {protocol : T.Mode → Compiler.Protocol T.Weights Safeguard Verdict} (honest : Compiler.Honest protocol Secrets Tape Report) :
    Steady (honest.simulator.showing id) (·.1) where
  learns s x r hr := by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact Table.answer_learns s.1 x z hz
  query s x r hr := by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact Table.answer_within s.1 x z hz
  batch := fun (t, kept, drafts) mode requests (passes, seats) r hr => by
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    exact (answeredBy_within Table.answer id Table.answer_within _ _ z hz).trans (within_programAll _ _)
  part := fun (t, kept, drafts) i _ reports r hr => by
    dsimp only [ServiceSimulator.showing, Compiler.Honest.simulator, Drafter.simulatorFrom, Drafter.simulator] at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact .refl _
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact .refl _
    · obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact (answeredBy_within Table.answer id Table.answer_within _ _ z hz).trans (within_programAll _ _)

/-! ## At drawn values and the name 0 the second service is the compiled files, packed -/

variable (free : uniform.sample.AsksOnly (HasUse [14]) ∧ ∀ mode, (uniform.tape mode).AsksOnly (HasUse [14]))

abbrev plainDraws := drawsAt draws uniform.sample uniform.tape free
abbrev core := ((lawsAt (T := T) laws).laidOut layout (plainDraws draws laws uniform free) (uniformAt (T := T) laws uniform)).honest
abbrev zero : ℕ → Bytes := fun _ => littleEndian 32 0

theorem alike (provider : T.Provider) (weights : T.Weights) (relation : laws.relation (provers.secrets provider weights) mode = claims.relation mode weights)
    {admits batches queries} (h : Hash) :
    Drawn.Alike ((((laidOut (T := types T) family layout (proversAt (T := T) provers) (plainDraws draws laws uniform free)).served (Provers.laidOut (T := types T) family layout (proversAt (T := T) provers) (plainDraws draws laws uniform free))
        (claimsAt (T := T) claims admits batches queries) (otherAt (T := T) provers draws other free zero) provider weights).showing id).world.at h)
      ((World.extend (I := proofsOnly T.Mode (List ProofFiles) Report) (((core (layout := layout) draws laws uniform free).service (provers.secrets provider weights)).showing id).world
        (packing other.asProof)).at h) (fun a b => a.1 = b.2.1)
      fun batch => Alone claims mode weights batch.mode (batch.members.map (·.1)) where
  start F G next := by
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind, Compiler.Proof.publish_shared _ laws.first]
    refine congrArg _ (funext fun t => ?_)
    exact Eq.symm ((PMF.pure_bind _ _).trans (next _ _ (t, [], ()) ((), t, []) rfl).symm)
  draw _ := rfl
  query a b x F G r next := (PMF.pure_bind _ _).trans (Eq.trans (next _ _ _ r) (PMF.pure_bind _ _).symm)
  part _ _ _ ask := ask.elim
  batch a b batch F G ok r next := by
    obtain ⟨t, bitChecks, ⟨⟩⟩ := a
    obtain ⟨⟨⟩, t', bitChecks'⟩ := b
    obtain rfl : t = t' := r
    obtain ⟨named, members⟩ := batch
    obtain ⟨rfl, prompt, output, one, related⟩ := ok
    obtain ⟨shown, rfl⟩ : ∃ shown, members = [(⟨0, prompt, output⟩, shown)] := by
      obtain ⟨⟨_, shown⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 one
      exact ⟨shown, rfl⟩
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind]
    refine congrArg _ (funext fun tape => ?_)
    refine Eq.symm ((PMF.pure_bind _ _).trans (Eq.symm ?_))
    have key : ∀ s s' a b, s = s' → a.1 = b.2.1 → F (s, a) = G (s', b) := fun s _ a b e r => e ▸ next s a b r
    refine key _ _ _ _ (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    cases shown
    · rfl
    · have shared := Protocol.proved_shared _ ((core (layout := layout) draws laws uniform free).committers named (provers.secrets provider weights) t)
        ((core (layout := layout) draws laws uniform free).strategy named (provers.secrets provider weights) t tape [(prompt, output)]) zero h
        ((core (layout := layout) draws laws uniform free).slot tape 0)
      refine congrArg (fun proof => [((⟨0, prompt, output⟩ : ClientRequest), other.asProof proof)]) ((if_pos ⟨_, rfl, related⟩).trans (shared.trans ?_))
      have key : ∀ (own : Option Bytes) (client : Bytes) (empty : ProofFiles) (f : Bytes → ProofFiles), own = some client → own.elim empty f = f client := by
        rintro _ _ _ _ rfl; rfl
      refine ((key _ ?_ _ _ ?_).trans ?_).symm
      rotate_left
      · refine if_pos ?_
        exact ⟨_, rfl, (congrFun₂ relation prompt output).mpr related⟩
      · rfl

abbrev plain := service provers draws nextToken claims other free (fun _ _ => True) 1 0 zero

theorem oneByOne (provider : T.Provider) : (plain draws nextToken claims other laws uniform free).ProvesOneByOne provider mode (fun _ state => state.1) fun _ => [true] where
  someBatch := Nat.one_pos
  admitted _ _ _ _ := trivial
  unchanged _ _ _ _ := rfl
  leaks _ _ _ _ := rfl
  starts weights hash := by
    refine (congrArg (PMF.map _) (run_bind _ _ _)).trans ((PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun randomness => ?_)))
    refine (congrArg (PMF.map _) ((run_bind _ _ _).trans ((congrArg (PMF.bind · _) (Compiler.Proof.run_step _ _)).trans (PMF.pure_bind _ _)))).trans ((PMF.pure_map _ _).trans ?_)
    exact congrArg (fun commitment => PMF.pure (commitment, randomness)) (Compiler.Proof.publish_commitment (provers.laidOut family layout draws) provider weights hash randomness)
  proves := fun weights (t, bitChecks, ()) prompt output hash related => by
    have unfolded : (plain draws nextToken claims other laws uniform free).prove provider mode weights t prompt output = _ := if_pos related
    rw [unfolded]
    simp only [Service.onRequests, Compiler.Provers.service, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun tape => ?_)
    exact congrArg (fun files => PMF.pure (other.asProof files, t)) (if_pos ⟨_, rfl, related⟩)

/-- The simulator of the second service. -/
def simulator (seat : PMF ℕ) : ServiceSimulator ((types T).clientInterface ()) (List Bool) Unit :=
  (ServiceSimulator.extend (I := proofsOnly T.Mode (List ProofFiles) Report) ((core (layout := layout) draws laws uniform free).simulator.showing id)
    (packing other.asProof)).drawing fun _ count => seat.map (List.replicate count)

variable {admits : T.Mode → List ClientRequest → Prop} {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {sizes : ProverSizes} {bounds : HidingBounds} {seat : PMF ℕ}
  (hides : laws.honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
  (unguessable : laws.honest.LeavesUnguessable (layout.at family) admits bounds.guess) (apart : laws.honest.Apart (layout.at family))
  (form : (laws.laidOut layout draws uniform).honest.Form admits sizes)
  (valid : ∀ provider weights, laws.Valid (provers.secrets provider weights))
  (relation : ∀ provider weights, laws.relation (provers.secrets provider weights) mode = claims.relation mode weights)
  (alone : ∀ weights prompt output, claims.relation mode weights prompt output → admits mode [⟨0, prompt, output⟩])
  (told : ∀ provider weights prompt output, claims.relation mode weights prompt output → ∀ shown,
    (leak (provers.secrets provider weights) ⟨mode, [(⟨0, prompt, output⟩, shown)]⟩).map (·.1) =
      seat.map fun slot => if shown then ([true], [slot]) else ([], []))
include hides unguessable apart form valid relation alone told

theorem plainHides (provider : T.Provider) (weights : T.Weights) (queries proofs : ℕ) :
    let S := plain draws nextToken claims other laws uniform free
    ZeroKnowledgeBy (simulator draws other laws uniform free seat) ((S.service provider weights).showing S.posted) (S.clientLeak () weights)
      ⟨Alone (T := T) claims mode weights, proofs, queries, 0⟩ (hidingError bounds sizes family.model.copies proofs queries) := by
  intro S
  have le : ∀ named requests, Alone (T := T) claims mode weights named requests → admits named requests := by
    rintro _ _ ⟨rfl, prompt, output, rfl, related⟩
    exact alone _ _ _ related
  obtain ⟨_, steadily⟩ := (packing (Report := Report) other.asProof).steadies_passOn (fun _ _ => rfl) _ _ _ _ (steady (core (layout := layout) draws laws uniform free))
  have compiled := compile_zeroKnowledge (T := types T) (proversAt (T := T) provers) (plainDraws draws laws uniform free) (claimsAt (T := T) claims (fun _ _ => True) 1 0)
    (otherAt (T := T) provers draws other free zero) () (lawsAt (T := T) laws) (uniformAt (T := T) laws uniform) ⟨Alone (T := T) claims mode weights, proofs, queries, 0⟩
    (hidesAt laws le hides) (unguessableAt laws le unguessable) (apartAt laws apart) (formAt draws free laws uniform le form) (.inl rfl) valid id id
    (packing other.asProof) rfl (handedOn draws other free) (packing_few _) (each := 0) (fun _ _ ask => ask.elim) (distance := 0) provider rfl weights
    (Drawn.near_of_alike (fun h => ⟨_, alike draws claims other mode laws uniform free provider weights (relation provider weights) h⟩) 0)
    (steadily.answersConsistently _ _)
  simp only [Nat.mul_zero, Nat.add_zero, add_zero] at compiled
  have unchanged {I : Interface} (service : Service I) : service.onRequests (fun _ => id) = service := by
    simp only [Service.onRequests, List.map_id]
  have drawn := ZeroKnowledgeBy.drawing (I := (types T).clientInterface ()) (limits := ⟨Alone (T := T) claims mode weights, proofs, queries, 0⟩) (fun batch => batch.corrupted.map fun _ => true)
    (fun _ count => seat.map (List.replicate count)) (fun ⟨named, members⟩ ⟨same, prompt, output, one, related⟩ => by
      obtain rfl : named = mode := same
      obtain ⟨⟨_, shown⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 one
      refine (told provider weights prompt output related shown).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
      cases shown <;> rfl) compiled
  exact (congrArg (fun service => ZeroKnowledgeBy _ (Service.showing service id) _ _ _) (unchanged _)).mpr drawn

omit hides unguessable apart form valid relation alone told in
theorem verifierBound_mono {P : Type} : ∀ (verifier : MaliciousVerifier P) {q q' : ℕ}, verifier.QueryBound q → q ≤ q' → verifier.QueryBound q'
  | .stop, _, _, _, _ => trivial
  | .query _ _, 0, _, h, _ => h.elim
  | .query _ _, _ + 1, 0, _, le => absurd le (Nat.not_succ_le_zero _)
  | .query _ next, _ + 1, _ + 1, h, le => fun d => verifierBound_mono (next d) (h d) (Nat.le_of_succ_le_succ le)
  | .sample _ next, _, _, h, le => fun d => verifierBound_mono (next d) (h d) le
  | .requestProof next, _, _, h, le => fun r p => verifierBound_mono (next r p) (h r p) le

theorem indexPrivacy (provider : T.Provider) {queries proofs : ℕ} {distance : ℝ≥0∞}
    (near : ((compile family layout provers draws nextToken claims other).system provider mode).ProvesNear uniform.sample
      ((provers.laidOut family layout draws).proveOne claims other provider mode (uniform.tape mode) noNames) queries proofs distance) :
    let S := compile family layout provers draws nextToken claims other
    CommitAndProve.HasStrongIndexPrivacyWith (S.relationAt provider mode) (S.argumentAt provider mode)
      (ProofService.repeating (ProofService.argumentSimulator (S := plain draws nextToken claims other laws uniform free) (told := ())
        (simulator draws other laws uniform free seat) mode fun _ => [true]))
      fun asked made => if asked ≤ queries ∧ made ≤ proofs then hidingError bounds sizes family.model.copies proofs queries + distance else 1 := by
  intro S
  let P := plain draws nextToken claims other laws uniform free
  let X := simulator draws other laws uniform free seat
  refine ArgumentSystem.strongIndexPrivacyWith_of_inClaim (S.system provider mode) (S.relation mode)
    (ProofService.repeatingWith (ProofService.simulatorOf (S := P) (told := ()) mode X fun _ => [true])) (fun _ _ => ()) () (fun _ _ _ _ => rfl) _ ?_
  intro weights chooser picks asked verifier made bounded
  refine ⟨?_, ProofService.repeatingExperiment_consistent _ _ _ _ _ _ _⟩
  split_ifs with within
  swap
  · exact ProofService.statisticalDistance_le_one _ _
  let run : Run ((types T).clientInterface ()) ⟨Alone (T := T) claims mode weights, proofs, queries, 0⟩ :=
    { scheduler := ProofService.schedulerOf (S := P) (told := ()) mode chooser
      adversary := fun commitment _ => ProofService.adversaryOf (S := P) (told := ()) (verifier commitment)
      batchCount := made
      fits := by
        intro view batch chosen
        obtain ⟨text, picked, rfl⟩ := Option.map_eq_some_iff.1 chosen
        exact ⟨rfl, _, _, rfl, picks _ _ picked⟩
      bounded := fun commitment _ => ProofService.adversaryOf_bounded _ asked _ 0 (bounded commitment) within.1
      few := within.2 }
  obtain ⟨distant, consistent⟩ := plainHides draws nextToken claims other mode laws uniform free hides unguessable apart form valid relation alone told provider weights queries proofs run
  have ideal := ProofService.idealExperiment_eq (S := P) (told := ()) (mode := mode) (leaked := fun _ => [true]) X provider weights chooser (fun _ _ _ => rfl) made verifier
  have real : Prob (realExperiment (P.system provider mode) verifier chooser weights made) =
      Prob ((((P.service provider weights).showing P.posted).world.experiment run.scheduler run.adversary made).mapResult (ProofService.viewOf (S := P) (told := ()))) :=
    funext fun event => Prob_congr_run (fun hash => ((RandomizedOracleAlgorithm.run_mapResult hash (ProofService.viewOf (S := P) (told := ())) _).trans
      (ProofService.realExperiment_eq (oneByOne draws nextToken claims other mode laws uniform free provider) weights chooser picks hash verifier made)).symm) event
  have first := near weights chooser verifier (fun commitment => verifierBound_mono _ (bounded commitment) within.1) made within.2
  rw [ProofService.repeatingExperiment_eq (S.system provider mode) _ _ _ _ _ _ (ideal ▸ (eventProbability_map _ (ProofService.viewOf (S := P) (told := ())) _).trans consistent)]
  refine (Extending.triangle _ (Prob (realExperiment (P.system provider mode) verifier chooser weights made)) _).trans ((add_comm _ _).le.trans (add_le_add ?_ first))
  rw [real]
  exact ideal ▸ (statisticalDistance_images_le _ _ (ProofService.viewOf (S := P) (told := ()))).trans distant

/-! ## The simulator by its name -/

section named
open CommitAndProve
omit hides unguessable apart form valid relation alone told

theorem idealLoop_along {PP IVK X W Pf : Type} {S S' : Simulator 256 PP IVK X Pf} (f : S.St → S'.St)
    (answer : ∀ s q, S'.answer (f s) q = (S.answer s q).map fun out => (out.1, f out.2)) (prove : ∀ s x, S'.prove (f s) x = (S.prove s x).map fun out => (out.1, f out.2))
    (Z : ViewEnv 256 IVK X W Pf) : ∀ (V : AdvVerifier 256 X Pf) n v s, idealLoop S' Z V n v (f s) = idealLoop S Z V n v s
  | .halt, _, _, _ => by simp only [idealLoop]
  | .query q k, n, v, s => by
    rw [idealLoop, idealLoop, answer, PMF.bind_map]
    exact congrArg _ (funext fun out => idealLoop_along f answer prove Z (k out.1) n _ out.2)
  | .sample m k, n, v, s => by
    rw [idealLoop, idealLoop]
    exact congrArg _ (funext fun r => idealLoop_along f answer prove Z (k r) n _ s)
  | .request _, 0, _, _ => by simp only [idealLoop]
  | .request k, n + 1, v, s => by
    rw [idealLoop, idealLoop]
    cases Z v with
    | none => rfl
    | some xw =>
      show (S'.prove (f s) xw.1).bind _ = (S.prove s xw.1).bind _
      rw [prove, PMF.bind_map]
      exact congrArg _ (funext fun out => idealLoop_along f answer prove Z (k xw.1 out.1) n _ out.2)

theorem privacy_along {I PP IVK ISK X W Pf : Type} {R : IndexedRelation I X W PP} {A : Argument 256 I X W IVK ISK Pf} {S S' : Simulator 256 PP IVK X Pf} (f : S.St → S'.St)
    (init : ∀ pp n, S'.init pp n = (S.init pp n).map fun out => (out.1, f out.2))
    (answer : ∀ s q, S'.answer (f s) q = (S.answer s q).map fun out => (out.1, f out.2)) (prove : ∀ s x, S'.prove (f s) x = (S.prove s x).map fun out => (out.1, f out.2))
    {ζ} (hidden : HasStrongIndexPrivacyWith R A (ProofService.repeating S') ζ) : HasStrongIndexPrivacyWith R A (ProofService.repeating S) ζ := by
  intro i Z valid q V n few
  have same : idealExp R (ProofService.repeating S') V Z i n = idealExp R (ProofService.repeating S) V Z i n := by
    simp only [idealExp, ProofService.repeating, init, PMF.bind_map, PMF.map_comp]
    refine congrArg _ (funext fun out => ?_)
    refine idealLoop_along (S := ProofService.repeating S) (S' := ProofService.repeating S') (fun s => (f s.1, s.2)) (fun s q => ?_) (fun s x => ?_) Z _ n _ (out.2, [])
    · simp only [ProofService.repeating, answer, PMF.map_comp]; rfl
    · simp only [ProofService.repeating, prove, PMF.map_comp]; rfl
  exact same ▸ hidden i Z valid q V n few

theorem named {I ISK W : Type} {R : IndexedRelation I (List Token × List Token) W Unit} {A : Argument 256 I (List Token × List Token) W Commitment ISK T.Proof} {ζ}
    (hidden : HasStrongIndexPrivacyWith R A (ProofService.repeating (ProofService.argumentSimulator (S := plain draws nextToken claims other laws uniform free) (told := ())
      (simulator draws other laws uniform free seat) mode fun _ => [true])) ζ) :
    HasStrongIndexPrivacyWith R A ((laws.laidOut layout draws uniform).honest.argumentSimulator other.asProof mode seat) ζ := by
  refine privacy_along (S' := ProofService.argumentSimulator (S := plain draws nextToken claims other laws uniform free) (told := ())
    (simulator draws other laws uniform free seat) mode fun _ => [true]) (fun s => ((), s)) (fun _ n => ?_) (fun s q => ?_) (fun s x => ?_) hidden
  · refine (congrArg (PMF.map _) (PMF.bind_map _ _ _)).trans ((PMF.map_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun started => ?_)) (PMF.map_comp _ _ _).symm))
    exact (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans (PMF.pure_map _ _)
  · exact (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun out => PMF.pure_bind _ _))
  · refine (congrArg (PMF.map _) (PMF.bind_map _ _ _)).trans ((PMF.map_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun slot => ?_)) (PMF.map_bind _ _ _).symm))
    refine (PMF.map_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun made => ?_)) (PMF.map_comp _ _ _).symm)
    exact (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans (PMF.pure_map _ _)

end named

end FlashProve.Iop.Proof.Solo
