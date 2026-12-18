-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysServe.lean: the service of troupes on one commitment to the weights serves in every run, and writes what its shadows write. -/
import KL.KeysTroupe
import KL.KeysRuns
import KL.KitsTroupe
import KL.IndexTwoRuns
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Keys (Desk Data)
open _root_.KL.Guarded
variable {p : ℕ} [Big p]
theorem Stack.Firm.fit {D : Stack p} {a b ε} (f : D.Firm a b ε) (h x) (d : D.Drawn × Salts) (full : d.2.Full 32) : D.store.Fit x d.1 (((D.store.release x d).evaluate h).data 1) := by
  have := (System.shows f.yes f.plans f.one f.total (D.root x) d.1 (part := D.store.part) (q := D.store.committer x d.1) (s := []) h D.name full ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩).2
  simp only [Star.sideOf, evaluate_bind, evaluate_pure] at this; exact this
theorem unlinked {W S V : Type} {P : Protocol W S V} {links : P.Links} {h} (f : ProofFiles) (a : f.weights.head? = .some 0) (b : f.safeguardWeights.head? = .some 0) (c) :
    (∀ l, Check.at h (P.bitCheckLinked links c f (none, none) l) = Check.at h (P.bitCheck c f l)) ∧ ∀ p o, Check.at h (P.checkLinked links false c.1 p o f (none, none)) = Check.at h (P.checkClient false c.1 p o f) :=
  ⟨fun _ => by rw [Protocol.bitCheckLinked, Check.at_bind, resolve_none _ _ a b, Option.bind_some], fun _ _ => by rw [Protocol.checkLinked, Check.at_bind, resolve_none _ _ a b, Option.bind_some]⟩
namespace Troupe
variable {I : Type} (C : Troupe p I)
/-- The files of a batch under these commitments: the bit check reads a verdict off every slot, and a request in the relation passes at its slot, whose verdict is right. -/
def Wrote (x : C.Secrets) (h : Hash) (c : Commitment × Commitment) (m : C.Mode) (requests : List ClientRequest) (files : ℕ → ProofFiles × Bytes) : Prop := let P := C.firstAt m; let shared := { (files 0).1 with client := [] }
  (shared.safeguardCommitment = c.2 ∧ shared.weights.head? = some 0 ∧ shared.safeguardWeights.head? = some 0) ∧ ∃ verdicts : ℕ → ℕ,
    Check.at h (P.bitCheck c shared ((List.range P.slots).map fun i => (files i).2)) = some ((List.range P.slots).map fun i => (i, verdicts i)) ∧
    ∀ i request, requests[i]? = some request → C.relation x.1 m request.prompt request.output → (i < P.slots ∧ RightReport (C.reports x m requests) i (C.right x m request.prompt request.output)) ∧ C.right x m request.prompt request.output (verdicts i) ∧ number (((files i).1.client.drop 1).take 4) = i ∧
      Check.at h (P.checkClient false c.1 request.prompt request.output { shared with client := (files i).1.client }) = some ()
theorem batch_eq (s) (m : C.Mode) (c a b) : ((C.fed s).at m.1).proofBatch m.2 c a b = ((C.room m.1).at s).proofBatch m.2 c a b := by
  have e : ((C.fed s).at m.1).toPair = ((C.room m.1).at s).toPair := rfl
  have f : ((C.fed s).at m.1).seenBoth m.2 a b = ((C.room m.1).at s).seenBoth m.2 a b := by unfold seenBoth; rfl
  have g : ((C.fed s).at m.1).toGround = ((C.room m.1).at s).toGround := rfl
  unfold proofBatch; rw [e, f, g]; rfl
variable {C} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε)
include r
theorem Steady.handed {c x d m requests} (k : Spun.Hands C.S C.H C.W c x d) (met : C.Met x m requests) (t) (property : System.Outcome p → Prop)
    (hp : ∀ out, ((C.crew [] x).at m.1).Served (C.plan m.1) ((C.crew [] x).wit m.1) m.2 (C.W.load [] x) t (System.texts requests) out → property out) :
    (C.strings.at (T := C.kinds (C.S.Both C.H)) m).AcceptsBatch ⟨c.model, c.safeguard⟩ (C.workers.prover m x d t (System.texts requests)) property := by
  have more {A : Type} {u : Iop.Scheme ℕ A} {s q n n'} (a : u.Accepts s q 1 n) (b : ∀ x y, n x y → n' x y) : u.Accepts s q 1 n' :=
    ⟨a.1, a.2.1, fun z t e => ⟨(a.2.2 z t e).1, Iop.Proof.Found.accepts_more (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, b _ _ h.2.2.2.2⟩) _ (a.2.2 z t e).2⟩⟩
  refine fun s _ => more (k s (fun a u b v => ∀ later : Bool, (((C.room m.1).at s).proofBatch m.2 (Iop.isSecond [0, later.toUInt8]) u.1 v.1).Accepts (¬later) (fun _ => property) (C.real m x d t (System.texts requests) s u.1 v.1 later) (a ++ b))
    fun a b u v e ab later => ?_) fun _ _ h => ⟨nofun, by rintro _ ⟨⟩; exact more h fun _ _ h later => ⟨rfl, h later⟩⟩
  rw [← e, show Iop.isSecond [0, later.toUInt8] = later by cases later <;> rfl, ← batch_eq]
  refine r.takes met ab t later fun out y => hp out ?_
  rw [Guarded.Served] at y; erw [r.entry_at s m x] at y; exact y
set_option maxHeartbeats 1000000 in
theorem Steady.wrote {h} (finds : SearchesFind h) {c x d m requests} (k : Spun.Hands C.S C.H C.W c x d) (met : C.Met x m requests) (t : C.S.Reel C.H × Salts) {τ : Salts} (full : τ.Full 32 ∧ t.2.Full 40) :
    let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ; let made := ((C.firstAt m).release c').evaluate h
    C.Wrote x h (made.1.commitment, made.2.commitment) m requests (((C.firstAt m).prove c' (((C.workers.prover m x d t.1 (System.texts requests)).dress (C.laidAll m)).salted t.2) fun _ => zeros).evaluate h) := by
  intro c' made
  let q := ((C.workers.prover m x d t.1 (System.texts requests)).dress (C.laidAll m)).salted t.2
  have key := r.handed k met t.1
  have fit slot := r.fitsBare m x d t.1 (System.texts requests) slot
  have few : (C.room m.1).slots < 2 ^ 32 := r.one.slots m.1
  have same := (prove_files (h := h) (C.firstAt m) c' q (fun _ => zeros) 0).2.2
  obtain ⟨outcome, holds, reads⟩ := (Iop.Proof.laidOutFoundBatch (key _ fun _ y slot lt => (y slot lt).2) (fit 0 (Nat.zero_le _)) full fun _ => id).bitCheck h finds rfl few.le
    (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) (fun _ => zeros) 0
  refine ⟨⟨same, files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩, C.verdict m x (System.texts requests), ?_, fun i request entry rel => ?_⟩
  · have (l : List ℕ) (f : ℕ → Option ℕ) (v : ℕ → ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    rw [show made.1.commitment = _ from release_commitments.1, ← show _ = made.2.commitment from same]
    exact Eq.trans (by exact reads) (this _ _ _ fun i m => holds i (List.mem_range.1 m))
  have lt : i < (C.room m.1).slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (met []).1
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, entry]
  have a : (q.seat i).prompt = request.prompt := congrArg Prod.fst text; have b : (q.seat i).output = request.output := congrArg Prod.snd text
  refine ⟨⟨lt, r.reportIsRight met entry rel⟩, ?_, Proof.files_slot _ _ _ h (lt.trans few), ?_⟩
  · have u := r.1 [] x; have z := u.each m.1
    have := ((C.crew [] x).at m.1).verdict_at (C.plan m.1) ((C.crew [] x).wit m.1) z.passes z.rights (u.branch m.1 x.1) (met []) lt (by rw [text]; exact rel)
    have e := (r.2 m.1 (C.S.full x.2.1 (C.W.index [] x)) (clip_clip _ _)).2 m.2 x.1.1
    erw [bare_full x.2] at e
    rw [text] at this
    exact Eq.mp (congrFun₃ e _ _ _).symm this
  · have := (Iop.Proof.laidOutFound ⟨lt, key _ fun out y => ⟨writeLeaf_length _ _, (y i lt).1 (by simp only [Guarded.entry, text]; exact rel)⟩⟩ (fit i lt.le) full).checkClient h finds fun _ => zeros
    have e := congrArg (fun f : ProofFiles => { f with client := (((C.firstAt m).prove c' q fun _ => zeros).evaluate h i).1.client }) (Proof.files_shared c' q (fun _ => zeros) h i)
    rw [show made.1.commitment = _ from release_commitments.1, ← a, ← b]
    exact (congrArg (fun f => Check.at h ((C.firstAt m).checkClient false _ _ _ f)) e).symm.trans this
end Troupe
theorem proveOn_on {W G V A B A' B' : Type} {Q : Protocol W G V} {rounds rounds' : List Bytes → Bytes → Data → Data → Rounds ℕ Q.Outcome} {p p' p''} {a : Committed ℕ A} {b : Committed ℕ B} {a' : Committed ℕ A'} {b' : Committed ℕ B'} {u v none lengths both s s' seat} {tries tries' : List Bytes → Data → Data → Attempts ℕ Q.Outcome} (e : tries s = tries' s') :
    Kits.proveOn (Kits.on (Kits.on Q none p'' u v : Protocol Unit Unit V) rounds p a b).salted lengths both s ⟨1, zeros, seat, tries⟩ = Kits.proveOn (Kits.on Q rounds' p' a' b').salted lengths both s' ⟨1, zeros, seat, tries'⟩ := by
  simp only [Kits.proveOn, Kits.writeOn, e]; rfl
namespace Band
variable {B : Band p} (lends : B.Lends) {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε)
  {x : B.model.Root × ∀ k, (B.guard k).Root} (met : ∀ k m l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l)
variable (B admits) in
abbrev real := B.keys admits fun k => (B.C k).real
variable (B admits) in
abbrev shade := B.keys admits fun k => (B.C k).shade
include lends r firm met
/-- **The honest provers write what their shadows write**, so one simulator serves both. -/
theorem Lends.simulated {q a n' X leak e} (k : ((B.shade admits).service x).world.SimulatedBy (AtBatch := List Bool × List ℕ) (AtPart := List ℕ) X leak ⟨(B.shade admits).admits, n', q, a⟩ e) :
    ((B.real admits).service x).world.SimulatedBy X leak ⟨(B.real admits).admits, n', q, a⟩ e := fun run => by
  refine le_of_eq_of_le (congrArg (statisticalDistance · _) (funext fun E => congrArg (MeasureTheory.lintegral _) (funext fun h => congrArg (eventProbability · E) ?_))) (k run)
  refine Keys.alike ((B.shade admits).service x) run h ((B.real admits).service x).batch (fun σ => (B.shade admits).Begun x h σ.1)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact Keys.begun (K := B.shade admits) ⟨fun _ => trivial, fun _ _ => trivial⟩ u) (fun ⟨y, bitChecks⟩ m l ok z => ⟨?_, fun _ u => ?_⟩) fun ⟨y, _⟩ _ _ z _ u => by obtain rfl := Proof.mem_done u; exact z
  swap; · obtain ⟨_, -, u⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact z
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind _) (funext fun t => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_step ..).trans ((congrArg PMF.pure ?_).trans (Ride.run_step ..).symm))).trans (Ride.run_bind ..).symm))).trans (Ride.run_bind ..).symm)
  have fit := lends.index m.1 (x.1, x.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1) (B.pick m.1 y.1) _ _ (z.2.1.2 ▸ firm.1.fit h x.1 _ z.2.1.1 : B.model.store.Fit x.1 _ (y.2.1.2.data 1))
    ((z.2.2 m.1).2 ▸ (firm.2 m.1).fit h (x.2 m.1) _ (z.2.2 m.1).1 : (B.guard m.1).store.Fit _ _ ((y.2.2 m.1).2.data 1))
  exact Keys.proveOn_twin ((B.shade admits).prover x y m t (Desk.texts l)) (tries := ((B.real admits).prover x y m t (Desk.texts l)).attempts) h fun _ _ _ =>
    Keys.write_twin (fun c => ⟨by rfl, ((r m.1).near.same m.2 _ _ t.1 l _ _ _ c (met _ _ _ ok) fit).salted _⟩) h ..
variable (B x) in
/-- A batch lies on the posted files of the model and of its safeguard, whose commitments open to the secrets, and passes. -/
def Wrote (h : Hash) (shown : Commitment × Star.Posted × (Fin B.n → Star.Posted)) (k : Fin B.n) (m : (B.C k).Mode) (requests : List ClientRequest) (files : ℕ → ProofFiles × Bytes) : Prop := let f := (files 0).1; let z := B.mix k (x.1, x.2 k)
  (shown.2.1 = (shown.1, f.weights, f.names) ∧ shown.2.2 k = (f.safeguardCommitment, f.safeguardWeights, f.safeguardNames)) ∧ (B.C k).Wrote z h (shown.1, (shown.2.2 k).1) m requests files
omit met in
set_option maxHeartbeats 1000000 in
theorem Lends.held {h y} (z : (B.real admits).Begun x h y) (k) : ∃ c τ, Spun.Hands (B.C k).S (B.C k).H (B.C k).W c (B.mix k (x.1, x.2 k)) (B.join k (y.2.1.1.1, (y.2.2 k).1.1)) ∧ Salts.Full τ 32 ∧ ∀ m, let C := B.C k
    let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ
    ((C.firstAt m).release c').evaluate h = (y.2.1.2, (y.2.2 k).2) ∧ C.Opens m (B.mix k (x.1, x.2 k)) h y.2.1.2.commitment (y.2.2 k).2.commitment := by
  obtain ⟨c, hands, secret, made⟩ := lends.hands k (x.1, x.2 k) (y.2.1.1.1, (y.2.2 k).1.1)
  let σ := y.2.1.1.2; let σ' := (y.2.2 k).1.2
  let τ : Salts := fun i => if i.1 < 4 then σ i else σ' (i.1 - 4, i.2)
  refine ⟨c, τ, hands, fun i => ?_, fun m => ?_⟩
  · have u {b : Salts} (u : b.Full 32) (j) : (b j).length = (zeroSalts 32 i).length := (u j).trans (by simp [zeroSalts])
    simp only [τ]; split; exacts [u z.2.1.1 _, u (z.2.2 k).1 _]
  intro C c'
  have e : ((C.firstAt m).release c').evaluate h = (y.2.1.2, (y.2.2 k).2) := by
    rw [z.2.1.2, (z.2.2 k).2]
    exact (release_at (P := C.firstAt m) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      ((release_low (N := ℕ) (σ := τ) (σ' := σ) _ (fun _ lt _ => if_pos lt) _).trans (made _ σ).1) ((release_low (N := ℕ) (σ := upper τ) (σ' := σ') _ (fun n _ _ => by simp [upper, τ]) _).trans (made _ σ').2))
  have u := (release_commitments (h := h) (c := c')).imp_right (· _ rfl)
  rw [e] at u
  refine ⟨e, ?_, ?_⟩
  · rw [← secret.1]; exact ⟨_, u.1⟩
  · rintro _ ⟨⟩; rw [← secret.2]; exact ⟨_, u.2⟩
set_option maxHeartbeats 1000000 in
/-- **Complete in every run**, where searches find. -/
theorem Lends.serves {n' q a} : HoldsInEveryRun ((B.real admits).service x) ⟨(B.real admits).admits, n', q, a⟩ fun h view => SearchesFind h → (B.real admits).Shows x h (fun y m => B.Wrote x h y.shown m.1 m.2) view := by
  refine Keys.showing (K := B.real admits) ⟨⟨fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩ fun h y ⟨k, m⟩ t l finds z full ok => ?_
  obtain ⟨c, τ, hands, whole, made⟩ := lends.held r firm z k
  obtain ⟨made, -⟩ := made m
  have key := (r k).wrote finds hands (met _ _ _ ok) t ⟨whole, full⟩
  dsimp only at key
  have rows := lends.copies k (x.1, x.2 k) (y.2.1.1.1, (y.2.2 k).1.1) []
  have lengths : (B.real admits).lengths k = (((B.C k).firstAt m).model.indexLength, ((B.C k).S.indexScheme.dress (B.C k).S.guardLayout).salted.indexLength) := by
    have a : 16 * B.model.A.rows = 16 * (B.C k).S.rows := congrArg (fun l : Oracles ℕ => (l.map fun o : ℕ × TreeShape × Compiler.Leaves => o.2.1.leafLength).getD 0 0) rows
    have b : 16 * (B.guard k).A.rows = 16 * (B.C k).S.guard.rows := congrArg (fun l : Oracles ℕ => (l.map fun o : ℕ × TreeShape × Compiler.Leaves => o.2.1.leafLength).getD 1 0) rows
    exact Prod.ext (show 32 + 32 * B.model.A.rows = 32 + 32 * (B.C k).S.rows by omega) (show 32 + 32 * (B.guard k).A.rows = 32 + 32 * (B.C k).S.guard.rows by omega)
  rw [Kits.prove_on (P := (B.C k).firstAt m) rfl _ _ ⟨rfl, rfl, rfl, rfl⟩, made] at key
  erw [← lengths] at key
  have string : (drawString ((B.C k).firstAt m).randomString).evaluate h = B.pick k y.1 := by
    rw [z.1]; simp only [drawString, evaluate_mapM]; exact (lends.string k _).symm
  rw [string] at key
  let q := (B.real admits).prover x y ⟨k, m⟩ t (Desk.texts l)
  let q' := (((B.C k).workers.prover m (B.mix k (x.1, x.2 k)) (B.join k (y.2.1.1.1, (y.2.2 k).1.1)) t.1 (System.texts l)).dress ((B.C k).laidAll m)).salted t.2
  have e : (B.real admits).files x h y ⟨k, m⟩ t l = _ := congrArg (DeterministicOracleAlgorithm.evaluate h) (proveOn_on (Q := (B.C k).bareAt m) (rounds' := ((B.C k).bareAt m).rounds) (p' := (B.C k).S.index.pieces)
    (a' := ((B.C k).bareAt m).model) (b' := (B.C k).S.indexScheme.dress (B.C k).S.guardLayout) (s' := B.pick k y.1) (seat := q.seat) (tries := q.attempts) (tries' := q'.attempts) (funext₃ fun _ _ c => by cases c <;> rfl))
  exact ⟨(B.real admits).files_on x h y ⟨k, m⟩ t l, (congrArg _ e).mpr key⟩
end Band
end KL
