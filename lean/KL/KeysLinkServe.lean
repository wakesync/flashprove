-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkServe.lean: troupes on one copy of the weights, with links: the premises of hiding, shadows, and service in every run. -/
import KL.KeysServe
import KL.KeysRelink
import KL.KeysLinkRuns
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
/-- Both links are accepted, and hand on these copies with true indices. -/
def Spun.Relinks (S : Spun p) (H : PairPlans) (W : S.Witnesses) (c : S.Committers H) (a b : Iop.LinkProver ℕ) (x : S.Secrets) (r : S.Both H) : Prop := ∀ s, ∀ next : _ → _ → _ → _ → Prop,
  (∀ a b u v, (S.at s).copies H (W.load s x) r = a ++ b → (S.at s).Indexed H (W.load s x) r u v → next a (u, []) b (v, [])) →
  (S.model.scheme.via true).Accepts s (c.model.via (some a)) 1 fun a u => (S.indexScheme.via true).Accepts s ((c.safeguard _ rfl).via (some b)) 1 (next a u)
/-- The release of a link, with the salts of the start and its own. -/
def relaid {A : Type} (u : Iop.Scheme ℕ A) (L : Iop.SchemeLayout ℕ) (q : u.Prover) (a : Iop.LinkProver ℕ) (s : List Bytes) (σ own : Salts) : DeterministicOracleAlgorithm (Release ℕ) :=
  ((u.dress L).salted.via ⟨L.linkLabel, u.rounds L true⟩).release s (((q.dress L).salted σ).via _ (some (a.laidOut (u.dress L).copy.2 L own)))
namespace Troupe
variable {I : Type} (C : Troupe p I)
/-- As Wrote, beside the weights files of the start. -/
def WroteBeside (x : C.Secrets) (h : Hash) (c : Commitment × Commitment) (setup : Bytes × Bytes) (m : C.Mode) (requests : List ClientRequest) (files : ℕ → ProofFiles × Bytes) : Prop :=
  let P := C.firstAt m; let links := (C.strings.at (T := C.kinds (C.S.Both C.H)) m).links (C.laidAll m); let shared := { (files 0).1 with client := [] }; let held := besideSetup setup
  shared.safeguardCommitment = c.2 ∧ ∃ verdicts : ℕ → ℕ,
    Check.at h (P.bitCheckLinked links c (held shared).1 (held shared).2 ((List.range P.slots).map fun i => (files i).2) (none, none) (none, none)) = some ((List.range P.slots).map fun i => (i, verdicts i)) ∧
    ∀ i request, requests[i]? = some request → C.relation x.1 m request.prompt request.output → (i < P.slots ∧ RightReport (C.reports x m requests) i (C.right x m request.prompt request.output)) ∧ C.right x m request.prompt request.output (verdicts i) ∧ number (((files i).1.client.drop 1).take 4) = i ∧
      let own := held { shared with client := (files i).1.client }; Check.at h (P.checkLinked links false c.1 request.prompt request.output own.1 own.2 (none, none) (none, none)) = some ()
variable {C}
theorem Wrote.beside {x h c m l files} (k : C.Wrote x h c m l files) (setup) : C.WroteBeside x h c setup m l files := by
  obtain ⟨⟨a, u, v⟩, verdicts, read, all⟩ := k
  refine ⟨a, verdicts, ?_, fun i r e rel => (all i r e rel).imp_right (.imp_right (.imp_right fun y => ?_))⟩
  · rw [Spun.beside_zero u]; exact ((unlinked _ u v c).1 _).trans read
  · dsimp only; rw [Spun.beside_zero (by exact u)]; exact ((unlinked _ (by exact u) (by exact v) c).2 ..).trans y
variable {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε)
include r
theorem Steady.relinked {c a b' x d m requests} (k : Spun.Relinks C.S C.H C.W c a b' x d) (met : C.Met x m requests) (t) (property : System.Outcome p → Prop)
    (hp : ∀ out, ((C.crew [] x).at m.1).Served (C.plan m.1) ((C.crew [] x).wit m.1) m.2 (C.W.load [] x) t (System.texts requests) out → property out) : let q := C.workers.prover m x d t (System.texts requests)
    ((C.strings.at (T := C.kinds (C.S.Both C.H)) m).after (some a, some b')).AcceptsBatch ⟨c.model.via (some a), Iop.viaIfAny (some b') _ c.safeguard⟩ ⟨q.copy, q.entry, q.attempt⟩ property := by
  have more {A : Type} {u : Iop.Scheme ℕ A} {s q n n'} (a : u.Accepts s q 1 n) (b : ∀ x y, n x y → n' x y) : u.Accepts s q 1 n' :=
    ⟨a.1, a.2.1, fun z t e => ⟨(a.2.2 z t e).1, Iop.Proof.Found.accepts_more (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, b _ _ h.2.2.2.2⟩) _ (a.2.2 z t e).2⟩⟩
  refine fun s _ => more (k s (fun a u b v => ∀ later : Bool, (((C.room m.1).at s).proofBatch m.2 (Iop.isSecond [0, later.toUInt8]) u.1 v.1).Accepts (¬later) (fun _ => property) (C.real m x d t (System.texts requests) s u.1 v.1 later) (a ++ b))
    fun a b u v e ab later => ?_) fun _ _ h => ⟨nofun, by rintro _ ⟨⟩; exact more h fun _ _ h later => ⟨rfl, h later⟩⟩
  rw [← e, show Iop.isSecond [0, later.toUInt8] = later by cases later <;> rfl, ← batch_eq]
  refine r.takes met ab t later fun out y => hp out ?_
  rw [Guarded.Served] at y; erw [r.entry_at s m x] at y; exact y
set_option maxHeartbeats 1000000 in
theorem Steady.wroteAfter {h} (finds : SearchesFind h) {c a b' x d d' m requests} (k : Spun.Hands C.S C.H C.W c x d) (alone : ∀ s, C.S.indexScheme.Accepts s (c.safeguard _ rfl) 1 fun _ _ => True) (k' : Spun.Relinks C.S C.H C.W c a b' x d') (met : C.Met x m requests) (t : C.S.Reel C.H × Salts) {τ own own' : Salts}
    (full : τ.Full 32 ∧ t.2.Full 40 ∧ own.Full 32 ∧ ∀ i, (own' i).length = 32) (light : ∀ second j, (C.S.model.schemeLayout.proof true second).work j ≤ 32 ∧ (C.S.guardLayout.proof true second).work j ≤ 32) :
    let iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m; let P := iop.laidOutWithLinks (C.laidAll m)
    let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := iop) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ; let made := ((C.firstAt m).release c').evaluate h
    C.WroteBeside x h (made.1.commitment, made.2.commitment) (made.1.weightsFile, made.2.weightsFile) m requests
      (P.ownFiles h c' (Iop.laidOutLinks (iop := iop) (some a, some b') (C.laidAll m) (own, own')) (((C.workers.prover m x d' t.1 (System.texts requests)).dress (C.laidAll m)).salted t.2) fun _ => zeros) := by
  intro iop P c' made
  let bare := C.workers.prover m x d' t.1 (System.texts requests); let q := (bare.dress (C.laidAll m)).salted t.2
  let later := Iop.laidOutLinks (iop := iop) (some a, some b') (C.laidAll m) (own, own'); let files := P.ownFiles h c' later q fun _ => zeros
  have key := r.relinked k' met t.1
  have few : (C.room m.1).slots < 2 ^ 32 := r.one.slots m.1
  have more {A : Type} {u : Iop.Scheme ℕ A} {s q n} (a : u.Accepts s q 1 n) : u.Accepts s q 1 fun _ _ => True :=
    ⟨a.1, a.2.1, fun z t e => ⟨(a.2.2 z t e).1, Iop.Proof.Found.accepts_more (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩) _ (a.2.2 z t e).2⟩⟩
  obtain ⟨checks, bitChecks⟩ := Iop.Proof.both_served (iop := iop) (committers := ⟨c.model, c.safeguard⟩) (prover := bare) (a := a) (b := b') (own := own) (own' := own') finds (r.fitsBare m x d' t.1 (System.texts requests) 0 (Nat.zero_le _)) full rfl light few
    (fun s => ⟨more (k s (fun _ _ _ _ => True) fun _ _ _ _ _ _ => trivial), by rintro _ ⟨⟩; exact alone s⟩) fun _ => zeros
  have same : (files 0).1.safeguardCommitment = made.2.commitment := (ownFiles_safeguardCommitment _ 0 _ rfl).trans (release_commitments.2 _ rfl).symm
  have held (i client) := Spun.held_after (P := P) (c := c') (q := q) (names := fun _ => zeros) (h := h) (i := i) (a := a.laidOut (C.S.model.scheme.dress C.S.model.schemeLayout).copy.2 C.S.model.schemeLayout own) (b := b'.laidOut (C.S.indexScheme.dress C.S.guardLayout).copy.2 C.S.guardLayout own') (fun _ _ _ _ => rfl) client ⟨made.1.weightsFile, [], [], [], made.2.commitment, made.2.weightsFile, []⟩ rfl rfl
  have after (i) : (P.proveAfter c' later q fun _ => zeros).evaluate h i = _ := proveAfter_eq _ i
  refine ⟨same, C.verdict m x (System.texts requests), ?_, fun i request entry rel => ?_⟩
  · obtain ⟨outcome, holds, reads⟩ := bitChecks _ (key _ fun _ y slot lt => (y slot lt).2) fun _ _ => writeLeaf_length _ _
    have (l : List ℕ) (f : ℕ → Option ℕ) (v : ℕ → ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    erw [held 0 [], show made.1.commitment = _ from release_commitments.1, ← same, show (files 0).1.safeguardCommitment = _ from (congrArg (·.1.1.safeguardCommitment) (after 0)).symm,
      show (fun i => (files i).2) = _ from funext fun i => (congrArg Prod.snd (after i)).symm]
    exact Eq.trans (by exact reads) (this _ _ _ fun i m => holds i (List.mem_range.1 m))
  have lt : i < (C.room m.1).slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (met []).1
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, entry]
  have u : (bare.entry i).prompt = request.prompt := congrArg Prod.fst text; have v : (bare.entry i).output = request.output := congrArg Prod.snd text
  refine ⟨⟨lt, r.reportIsRight met entry rel⟩, ?_, Proof.files_slot _ _ _ h (lt.trans few), ?_⟩
  · have u := r.1 [] x; have z := u.each m.1
    have := ((C.crew [] x).at m.1).verdict_at (C.plan m.1) ((C.crew [] x).wit m.1) z.passes z.rights (u.branch m.1 x.1) (met []) lt (by rw [text]; exact rel)
    have e := (r.2 m.1 (C.S.full x.2.1 (C.W.index [] x)) (clip_clip _ _)).2 m.2 x.1.1
    erw [bare_full x.2] at e
    rw [text] at this
    exact Eq.mp (congrFun₃ e _ _ _).symm this
  · have := checks i rfl ⟨lt, key _ fun out y => ⟨writeLeaf_length _ _, (y i lt).1 (by simp only [Guarded.entry, text]; exact rel)⟩⟩
    have e := congrArg (fun f : ProofFiles => { f with client := (files i).1.client }) (Proof.files_shared (P.committersAfter c' later) (P.proverAfter later q) (fun _ => zeros) h i)
    rw [u, v] at this
    intro mine
    rw [show mine = _ from (congrArg (besideSetup _) e).symm.trans (held i (files i).1.client), show made.1.commitment = _ from release_commitments.1, show (files i).1.client = _ from (congrArg (·.1.1.client) (after i)).symm]
    exact this
end Troupe
theorem proveOn_after {W G V : Type} {P : LinkedProtocol W G V} {later lengths both s} (q : P.Prover) : Kits.proveOn (P.after later) lengths both s (P.proverAfter later q) = Kits.proveOn P.toProtocol lengths both s q := by
  simp only [Kits.proveOn, Kits.writeOn, Protocol.seals, LinkedProtocol.after, Option.isSome_map]; rfl
namespace Band
variable (B : Band p)
/-- The links of all stacks. -/
structure Links where
  model : B.model.Link
  guard : ∀ k, (B.guard k).Link
variable {B} (R : B.Links)
def Links.keys (admits tries) : (B.keys admits tries).Links := ⟨R.model.renewal, fun k => (R.guard k).renewal⟩
/-- The links of the stacks pass the troupes' checks. -/
structure Links.Lend : Prop where
  light : ∀ k second j, ((B.C k).S.model.schemeLayout.proof true second).work j ≤ 32 ∧ ((B.C k).S.guardLayout.proof true second).work j ≤ 32
  hands : ∀ k x d (f : B.model.Drawn × (B.guard k).Drawn), let S : Spun p := (B.C k).S; ∃ c a b, S.Hands (B.C k).H (B.C k).W c (B.mix k x) (B.join k d) ∧ (∀ s, S.indexScheme.Accepts s (c.safeguard _ rfl) 1 fun _ _ => True) ∧
    S.Relinks (B.C k).H (B.C k).W c a b (B.mix k x) (B.join k (renew d.1 f.1, renew d.2 f.2)) ∧ ∀ s σ,
    (S.stack (B.C k).H c false s σ = B.model.store.release x.1 (d.1, σ) ∧ S.stack (B.C k).H c true s σ = (B.guard k).store.release x.2 (d.2, σ)) ∧ ∀ own,
    relaid S.model.scheme S.model.schemeLayout c.model a s σ own = R.model.renewal.store.release x.1 ((d.1, f.1), mergeSalts σ own) ∧
    relaid S.indexScheme S.guardLayout (c.safeguard _ rfl) b s σ own = (R.guard k).renewal.store.release x.2 ((d.2, f.2), mergeSalts σ own)
def Links.Firm (w start : ℕ) (ε : ℝ≥0∞) : Prop := R.model.stack.Firm w start ε ∧ ∀ k, (R.guard k).stack.Firm w start ε
variable {R} (lends : B.Lends) {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε) (firm' : R.Firm w start ε)
  {x : B.model.Root × ∀ k, (B.guard k).Root} (met : ∀ k m l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l)
theorem _root_.KL.Stack.Firm.refit {D : Stack p} {L : D.Link} {a b ε} (f : L.stack.Firm a b ε) (h x) (y : D.store.Made) (u : D.Drawn × Salts) (full : y.1.2.Full 32 ∧ u.2.Full 32) : let z := (L.renewal.relinked x y u).evaluate h
    D.store.Fit x z.1.1 (z.2.data 1) := by
  have whole : (mergeSalts y.1.2 u.2).Full 32 := by rintro ⟨_ | _, _⟩; exacts [full.1 _, full.2 _]
  have := (System.shows f.yes f.plans f.one f.total (D.root x) (renew y.1.1 u.1) (part := L.renewal.store.part) (q := L.renewal.store.committer x (y.1.1, u.1)) (s := []) h D.name whole ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩).2
  simp only [Star.sideOf, Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure] at this ⊢; exact this
include lends firm firm'
theorem Lends.now {tries h first y} (z : (B.keys admits tries).Begun x h first) (now : (R.keys admits tries).Now x h first y) (k s) :
    (B.C k).Indexed (B.mix k (x.1, x.2 k)) (B.join k (y.2.1.1.1, (y.2.2 k).1.1)) s (y.2.1.2.data 1).1 ((y.2.2 k).2.data 1).1 := by
  refine lends.index k (x.1, x.2 k) _ s _ _ ?_ ?_ <;> obtain rfl | ⟨-, ⟨f, u, e⟩, each⟩ := now
  · exact (z.2.1.2 ▸ firm.1.fit h x.1 _ z.2.1.1 : B.model.store.Fit x.1 _ (y.2.1.2.data 1))
  · exact (congrArg (fun v : B.model.store.Made => B.model.store.Fit x.1 v.1.1 (v.2.data 1)) e).mpr (firm'.1.refit h x.1 _ f ⟨z.2.1.1, u⟩)
  · exact ((z.2.2 k).2 ▸ (firm.2 k).fit h (x.2 k) _ (z.2.2 k).1 : (B.guard k).store.Fit _ _ ((y.2.2 k).2.data 1))
  · obtain ⟨f, u, e⟩ := each k
    exact (congrArg (fun v : (B.guard k).store.Made => (B.guard k).store.Fit (x.2 k) v.1.1 (v.2.data 1)) e).mpr ((firm'.2 k).refit h (x.2 k) _ f ⟨(z.2.2 k).1, u⟩)
include r met
/-- **The honest provers write what their shadows write**, also after links. -/
theorem Lends.simulatedLinked {budget q a n' X leak e} (k : ((R.keys admits fun k => (B.C k).shade).service budget x).world.SimulatedBy (AtBatch := Option (List Bool × List ℕ)) (AtPart := Option (List ℕ)) X leak (Limits.withLinks ⟨(B.shade admits).admits, n', q, a⟩) e) :
    ((R.keys admits fun k => (B.C k).real).service budget x).world.SimulatedBy X leak (Limits.withLinks ⟨(B.shade admits).admits, n', q, a⟩) e := fun run => by
  refine le_of_eq_of_le (congrArg (statisticalDistance · _) (funext fun E => congrArg (MeasureTheory.lintegral _) (funext fun h => congrArg (eventProbability · E) ?_))) (k run)
  have free : (B.shade admits).model.draw.QueryBound 0 ∧ ∀ k, ((B.shade admits).guard k).draw.QueryBound 0 := ⟨fun _ => trivial, fun _ _ => trivial⟩
  refine Keys.alike_within ((R.keys admits fun k => (B.C k).shade).linking x) budget run h ((R.keys admits fun k => (B.C k).real).linking x).batch (fun σ => (B.shade admits).Begun x h σ.1 ∧ (R.keys admits fun k => (B.C k).shade).Now x h σ.1 σ.2.1)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; exact ⟨Keys.begun free u, .inl rfl⟩) (fun ⟨first, y, bitChecks⟩ m l ok z => ⟨?_, fun _ u => ?_⟩)
    (fun ⟨_, _, _⟩ _ _ z _ u => by obtain ⟨_, v, rfl⟩ := mem_map_run u; obtain rfl := Proof.mem_done v; exact z) fun _ _ z _ u => by obtain ⟨_, v, rfl⟩ := mem_map_run u; exact ⟨z.1, Keys.Links.now free v⟩
  swap; · obtain ⟨_, u₁, rfl⟩ := mem_map_run u; obtain ⟨_, -, u₂⟩ := mem_bind u₁; obtain ⟨_, -, rfl⟩ := mem_map_run u₂; exact z
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ?_).trans (Ride.run_bind ..).symm)
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind _) (funext fun t => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_step ..).trans ((congrArg PMF.pure ?_).trans (Ride.run_step ..).symm))).trans (Ride.run_bind ..).symm))).trans (Ride.run_bind ..).symm)
  exact Keys.proveOn_twin ((B.shade admits).prover x y m t (Desk.texts l)) (tries := ((B.real admits).prover x y m t (Desk.texts l)).attempts) h fun _ _ _ =>
    Keys.write_twin (fun c => ⟨by rfl, ((r m.1).near.same m.2 _ _ t.1 l _ _ _ c (met _ _ _ ok) (lends.now firm firm' z.1 z.2 m.1 _)).salted _⟩) h ..
omit firm firm' r met in
theorem Lends.files {h} {y : (B.real admits).Kept} (string : y.1 = (drawString B.pieces).evaluate h) (k) (m : (B.C k).Mode) (t : (B.C k).S.Reel (B.C k).H × Salts) (l) : let P := (B.C k).firstAt m
    (B.real admits).files x h y ⟨k, m⟩ t l = (Kits.proveOn P (P.model.indexLength, ((B.C k).S.indexScheme.dress (B.C k).S.guardLayout).salted.indexLength) (y.2.1.2, (y.2.2 k).2) ((drawString P.randomString).evaluate h)
      ((((B.C k).workers.prover m (B.mix k (x.1, x.2 k)) (B.join k (y.2.1.1.1, (y.2.2 k).1.1)) t.1 (System.texts l)).dress ((B.C k).laidAll m)).salted t.2)).evaluate h := by
  intro P
  have rows := lends.copies k (x.1, x.2 k) (y.2.1.1.1, (y.2.2 k).1.1) []
  have lengths : (B.real admits).lengths k = (P.model.indexLength, ((B.C k).S.indexScheme.dress (B.C k).S.guardLayout).salted.indexLength) := by
    have a : 16 * B.model.A.rows = 16 * (B.C k).S.rows := congrArg (fun l : Oracles ℕ => (l.map fun o : ℕ × TreeShape × Compiler.Leaves => o.2.1.leafLength).getD 0 0) rows
    have b : 16 * (B.guard k).A.rows = 16 * (B.C k).S.guard.rows := congrArg (fun l : Oracles ℕ => (l.map fun o : ℕ × TreeShape × Compiler.Leaves => o.2.1.leafLength).getD 1 0) rows
    exact Prod.ext (show 32 + 32 * B.model.A.rows = 32 + 32 * (B.C k).S.rows by omega) (show 32 + 32 * (B.guard k).A.rows = 32 + 32 * (B.C k).S.guard.rows by omega)
  have string : (drawString P.randomString).evaluate h = B.pick k y.1 := by
    rw [string]; simp only [drawString, evaluate_mapM]; exact (lends.string k _).symm
  rw [← lengths, string]
  let q := (B.real admits).prover x y ⟨k, m⟩ t (Desk.texts l)
  let q' := (((B.C k).workers.prover m (B.mix k (x.1, x.2 k)) (B.join k (y.2.1.1.1, (y.2.2 k).1.1)) t.1 (System.texts l)).dress ((B.C k).laidAll m)).salted t.2
  exact congrArg (DeterministicOracleAlgorithm.evaluate h) (proveOn_on (Q := (B.C k).bareAt m) (rounds' := ((B.C k).bareAt m).rounds) (p' := (B.C k).S.index.pieces)
    (a' := ((B.C k).bareAt m).model) (b' := (B.C k).S.indexScheme.dress (B.C k).S.guardLayout) (s' := B.pick k y.1) (seat := q.seat) (tries := q.attempts) (tries' := q'.attempts) (funext₃ fun _ _ c => by cases c <;> rfl))
set_option maxHeartbeats 1000000 in
theorem Lends.wroteLinked (lend : R.Lend) {h} {first y : (B.real admits).Kept} {k} {m : (B.C k).Mode} {t : (B.C k).S.Reel (B.C k).H × Salts} {l} (finds : SearchesFind h) (z : (B.real admits).Begun x h first) (now : (R.keys admits fun k => (B.C k).real).Now x h first y) (full : t.2.Full 40) (ok : admits k m l) :
    (B.C k).WroteBeside (B.mix k (x.1, x.2 k)) h (first.shown.1, (first.shown.2.2 k).1) (first.shown.2.1.2.1, (first.shown.2.2 k).2.1) m l ((B.real admits).files x h y ⟨k, m⟩ t l) := by
  obtain rfl | ⟨string, ⟨f, u, e⟩, each⟩ := now
  · obtain ⟨c, τ, hands, whole, made⟩ := lends.held r firm z k
    have key := (r k).wrote finds hands (met _ _ _ ok) t ⟨whole, full⟩
    dsimp only at key
    rw [Kits.prove_on (P := (B.C k).firstAt m) rfl _ _ ⟨rfl, rfl, rfl, rfl⟩, (made m).1] at key
    exact ((congrArg _ (lends.files z.1 k m t l)).mpr key).beside _
  obtain ⟨f', u', e'⟩ := each k
  obtain ⟨c, a, b, hands, alone, links, made⟩ := lend.hands k (x.1, x.2 k) (first.2.1.1.1, (first.2.2 k).1.1) (f.1, f'.1)
  let σ := first.2.1.1.2; let σ' := (first.2.2 k).1.2; let C := B.C k
  let τ : Salts := fun i => if i.1 < 4 then σ i else σ' (i.1 - 4, i.2)
  have long {b : Salts} (u : b.Full 32) (j i) : (b j).length = (zeroSalts 32 i).length := (u j).trans (by simp [zeroSalts])
  have key := (r k).wroteAfter finds hands alone links (met _ _ _ ok) t (τ := τ) ⟨fun i => by simp only [τ]; split; exacts [long z.2.1.1 .., long (z.2.2 k).1 ..], full, u, fun i => (u' i).trans (Iop.Proof.length_zero32 _)⟩ (lend.light k)
  let iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m; let P := iop.laidOutWithLinks (C.laidAll m); let later := Iop.laidOutLinks (iop := iop) (some a, some b) (C.laidAll m) (f.2, f'.2)
  let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := iop) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ
  have begun : ((C.firstAt m).release c').evaluate h = (first.2.1.2, (first.2.2 k).2) := by
    rw [z.2.1.2, (z.2.2 k).2]
    exact (release_at (P := C.firstAt m) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      ((release_low (N := ℕ) (σ := τ) (σ' := σ) _ (fun _ lt _ => if_pos lt) _).trans (made _ σ).1.1) ((release_low (N := ℕ) (σ := upper τ) (σ' := σ') _ (fun n _ _ => by simp [upper, τ]) _).trans (made _ σ').1.2))
  have now : ((P.after later).release (P.committersAfter c' later)).evaluate h = (y.2.1.2, (y.2.2 k).2) := by
    have a : mergeSalts τ f.2 = mergeSalts σ f.2 := by funext i; obtain ⟨_ | _, _⟩ := i <;> rfl
    have b : upper τ = σ' := by funext i; simp [upper, τ]
    rw [e, e']; simp only [Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure]
    exact (release_at (P := P.after later) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      (((made _ τ).2 f.2).1.trans (by rw [a]; rfl)) (((made _ (upper τ)).2 f'.2).2.trans (by rw [b]; rfl)))
  have drawn : (y.2.1.1.1, (y.2.2 k).1.1) = (renew first.2.1.1.1 f.1, renew (first.2.2 k).1.1 f'.1) := by
    rw [e, e']; simp only [Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure]; rfl
  have files := lends.files (x := x) (string.trans z.1) k m t l
  dsimp only at key files
  erw [drawn] at files
  erw [begun, LinkedProtocol.ownFiles, Kits.prove_on (P := P.after later) rfl _ _ ⟨rfl, rfl, rfl, rfl⟩, now, proveOn_after] at key
  exact (congrArg _ files).mpr key
end Band
end KL
