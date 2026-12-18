-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRuns.lean: completeness for tables that meet their debts at one pair of secrets. The proofs on links are those of KL/IndexLink and KL/IndexLinkRuns. -/
import KL.GlueServe
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun.Own
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument
open _root_.KL.Guarded (sides planSides scoreFrom_lt)
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W W₀ : S.Witnesses} {L : PairLinks} (first : S.Mode) (trees : ℕ) {takes x}
  (yes : S.passes) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (one : S.Settled) (own : S.MeetsAt H takes W x) (total : S.Totals H W₀)
  (right : S.Rights) (light : ∀ second, S.toils second 32) (light' : ∀ second, S.atLink.toils second 32)
include yes plans one own total
theorem accepts (drawn string) : let c := (S.workers H W S.bareKinds id id).committers x drawn
    @Iop.Scheme.Accepts ℕ _ instDecidableEqNat S.strings.model string c.model 1 (fun _ _ => True) ∧ ∀ scheme mem, @Iop.Scheme.Accepts ℕ _ instDecidableEqNat scheme string (c.safeguard scheme mem) 1 fun _ _ => True := by
  have k := own.mend total
  rw [← (mend_workers H W W₀ takes x).1]
  exact ⟨System.once_accepts (next := fun _ _ => True) (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ k.1 given string x.1 drawn.1 fun _ _ => trivial, by
    rintro _ ⟨⟩; exact Valid.accepts (next := fun _ _ => True) S H _ yes plans one k x drawn.2 string fun _ _ => trivial⟩
include right
theorem complete : (S.customs H W S.bareKinds id id first).honest.Complete x x.1 x.2 takes fun mode entry outcome =>
    ∀ slot < S.slots, (entry slot).verdictMasks.length = 16 * volume S.maskShape ∧ ∃ v ∈ S.read mode outcome slot (entry slot).verdictMasks,
      S.relation x.1 mode (entry slot).prompt (entry slot).output → S.IsRight mode x.1.1 x.2.1 (entry slot).prompt (entry slot).output v := by
  have k := Valid.complete S H _ S.bareKinds id id first yes plans one (own.mend total) right x rfl
  have u := mend_workers H W W₀ takes x
  simp only [Iop.Honest.Complete, Iop.Hiding.honest, u.1, u.2] at k
  exact k
include light
omit one light total in
theorem reportIsRight {mode requests i request} (admits : takes mode requests) (entry : requests[i]? = some request) (rel : S.relation x.1 mode request.prompt request.output) : RightReport (S.reports W x mode requests) i (S.IsRight mode x.1.1 x.2.1 request.prompt request.output) := fun _ => by
  have met := own.2 [] mode requests (.inl admits); have lt : i < S.slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le met.1
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, entry]
  have := (S.at []).verdict_at H _ yes (right.1 []) (own.1.branch plans) met lt (by rw [text]; exact rel)
  rw [text] at this
  refine ⟨_, List.getElem?_map.trans (congrArg _ (List.getElem?_range lt)), ?_⟩
  rw [← Guarded.bare_full x.2 (W.index [] x), (right.2 (S.full _ _) (clip_clip _ _)).2]; exact this
set_option maxHeartbeats 1000000 in
theorem written_first (hash) (finds : SearchesFind hash) (mode) (r : S.Both H × Salts) (tape : S.Reel H × Salts) (full : r.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : takes mode requests) (names setup) :
    let honest := S.dressed H W first trees; let files := (honest.prove mode x r tape (System.texts requests) names).evaluate hash
    (files 0).1.safeguardCommitment = setup.safeguardCommitment → Written honest (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) hash
      ((S.firstAt H mode).commitment hash (honest.committers mode x r)) setup mode requests id files := by
  intro honest files same
  obtain ⟨-, -, batch, seated⟩ := complete first yes plans one own total right mode r.1 tape.1 requests admits
  have fit slot := S.fitsFound H W S.bareKinds id id yes light mode x r.1 tape.1 (System.texts requests) slot
  have few : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have marks (i) : (files i).1.weights.head? = some 0 ∧ (files i).1.safeguardWeights.head? = some 0 := ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩
  obtain ⟨outcome, holds, reads⟩ := (Iop.Proof.laidOutFoundBatch batch (fit 0 (Nat.zero_le _)) full fun _ => id).bitCheck hash finds rfl few.le
    (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) names 0
  choose! v hv using fun slot lt => (holds slot lt).2
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [beside_zero (f := { (files 0).1 with client := [] }) (marks 0).1, Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { (files 0).1 with client := [] } (marks 0).1 (marks 0).2, Option.bind_some, ← same]
    have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    exact Eq.trans (by exact reads) (this _ _ fun i m => (hv i (List.mem_range.1 m)).1)
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    refine ⟨lt, ⟨lt.trans few, reportIsRight yes plans own right admits entry rel⟩, a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel), ?_⟩
    have := (Iop.Proof.laidOutFound ⟨lt, d⟩ (fit i lt.le) full).checkClient hash finds names
    rw [id, beside_zero (marks i).1, Protocol.checkLinked, Check.at_bind, resolve_none _ _ (marks i).1 (marks i).2, Option.bind_some, ← a, ← b]
    exact this
include links light'
set_option maxHeartbeats 1000000 in
theorem servesWithLinks (number) (hash : Hash) (finds : SearchesFind hash) (mode) (r fresh : S.Both H × Salts) (tape : S.Reel H × Salts)
    (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : takes mode requests) (names : ℕ → Bytes) :
    let honest := S.dressed H W first trees; let later := S.later H W L first trees
    let protocol : LinkedProtocol S.model.Weights S.Bare ℕ := ⟨S.firstAt H mode, later.links mode⟩
    let committers := honest.committers mode x r; let prover := later.strategy mode x r fresh tape (System.texts requests)
    let made := (protocol.proveAfter committers ((later.provers mode x r number fresh).map some some) prover names).evaluate hash
    let c := protocol.commitment hash committers
    (∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → (protocol.check false c request.prompt request.output (made i).1).run.evaluate hash = some ()) ∧
    ∃ verdicts : ℕ → ℕ, Check.at hash (protocol.bitCheckLinked protocol.links (c, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range S.slots).map fun slot => (made slot).2) (none, none) (none, none)) = some ((List.range S.slots).map fun i => (i, verdicts i)) ∧
      ∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → S.IsRight mode x.1.1 x.2.1 request.prompt request.output (verdicts i) := by
  intro honest later protocol committers prover made c
  have yes' : S.atLink.passes := Pair.atLink_passes yes own.1.rule
  let iop := S.strings.at (T := S.honestKinds H S.bareKinds id) mode; let workers := (S.customs H W S.bareKinds id id first).honest
  let bare := workers.prover mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests); let l := S.linkers H W L x r.1 fresh.1
  have fit := S.fitsFound H W S.bareKinds id id yes light mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests) 0 (Nat.zero_le _)
  obtain ⟨-, -, batch, seated⟩ := complete (S := S.atLink) (W := W.atLink S) first yes' (of_decide_eq_true links).1 (atLink_settled one) ⟨own.1.atLink, own.2⟩ total.atLink right
    mode (S.renewBoth H r.1 fresh.1) tape.1 requests admits
  have start (g) : (S.toPair.atLink.side g).start false = (S.toPair.side g).start false := (congrArg (·.start false) (S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : S.atLink.model.proofOnce = S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : (S.atLink.at s).safe.proofOnce = (S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  have found {property} (a : Iop.Protocol.AcceptsBatch _ ((S.atLink.customs (S.after H L) (W.atLink S) S.bareKinds id id first).honest.committers mode x (S.renewBoth H r.1 fresh.1))
      ((S.atLink.customs (S.after H L) (W.atLink S) S.bareKinds id id first).honest.prover mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests)) property) :
      (iop.after (some l.1, some l.2)).AcceptsBatch ⟨(workers.committers mode x r.1).model.via (some l.1), Iop.viaIfAny (some l.2) _ (workers.committers mode x r.1).safeguard⟩
        ⟨bare.copy, bare.entry, bare.attempt⟩ property := fun string coins => by
      obtain ⟨u, v, w⟩ := a string coins
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ (S.atLink.model.proofOnce _ _ _) _ _ at this
      rw [e₁] at this
      refine Iop.Proof.Found.accepts_more (Name := ℕ) (fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, nofun, ?_⟩) _ this
      rintro _ ⟨⟩
      obtain ⟨u, v, w⟩ := k.2.2.2.2.2 _ rfl
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ ((S.atLink.at string).safe.proofOnce _ _ _) _ _ at this
      rw [e₂] at this
      exact this
  obtain ⟨checks, bitChecks⟩ := Iop.Proof.both_served (iop := iop) (committers := workers.committers mode x r.1) (a := l.1) (b := l.2) (own := fresh.2) (own' := upper fresh.2) finds fit
    ⟨full.1, full.2.2, full.2.1, fun _ => (full.2.1 _).trans (Iop.Proof.length_zero32 _)⟩ rfl (fun second j => ⟨by
      have := (S.atLink.model.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 false)
      erw [S.side_layout false] at this; exact this, by
      have := (S.atLink.safe.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 true)
      erw [S.side_layout true] at this; exact this⟩) (of_decide_eq_true yes).2.1 (fun string =>
    ⟨(accepts yes plans one own total r.1 string).1, by
      rintro _ ⟨⟩; exact (accepts yes plans one own total r.1 string).2 _ rfl⟩) names
  refine ⟨fun i request entry rel => ?_, ?_⟩
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    have := checks i rfl ⟨lt, found d⟩
    erw [a, b] at this
    exact this
  · obtain ⟨outcome, holds, reads⟩ := bitChecks _ (found batch) fun _ _ => writeLeaf_length _ _
    choose! v hv using fun slot lt => (holds slot lt).2
    refine ⟨v, Eq.trans (by exact reads) ?_, fun i request entry rel => ?_⟩
    · have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
      exact this _ _ fun i m => (hv i (List.mem_range.1 m)).1
    · obtain ⟨a, b, lt, -⟩ := seated i request entry rel
      exact a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel)
set_option maxHeartbeats 1000000 in
theorem written_after (hash) (finds : SearchesFind hash) (mode n) (r fresh : S.Both H × Salts) (tape : S.Reel H × Salts) (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : takes mode requests) (names setup) :
    let honest := S.dressed H W first trees; let later := S.later H W L first trees; let made := ((S.firstAt H mode).release (honest.committers mode x r)).evaluate hash
    setup.weights = made.1.weightsFile → setup.safeguardWeights = made.2.weightsFile → setup.safeguardCommitment = made.2.commitment →
    Written honest later x (fun mode => S.IsRight mode x.1.1 x.2.1) hash ((S.firstAt H mode).commitment hash (honest.committers mode x r)) setup mode requests id
      (((honest.afterLink later n fresh).prove mode x r tape (System.texts requests) names).evaluate hash) := by
  intro honest later made e e' e''
  let protocol : LinkedProtocol S.model.Weights S.Bare ℕ := ⟨S.firstAt H mode, later.links mode⟩
  let linkers := later.provers mode x r n fresh; let prover := later.strategy mode x r fresh tape (System.texts requests)
  let mine := protocol.ownFiles hash (honest.committers mode x r) (some linkers.1, some linkers.2) prover names
  have same : (mine 0).1.safeguardCommitment = setup.safeguardCommitment := (ownFiles_safeguardCommitment _ 0 _ rfl).trans (e''.trans (release_commitments.2 _ rfl)).symm
  have held (i client) := held_after (P := protocol) (c := honest.committers mode x r) (a := linkers.1) (b := linkers.2) (q := prover) (names := names) (i := i) (fun _ _ _ _ => rfl) client setup e e'
  obtain ⟨a, v, b, d⟩ := servesWithLinks first trees yes plans links one own total right light light' n hash finds mode r fresh tape full requests admits names
  have more (i) : ((protocol.proveAfter (honest.committers mode x r) (some linkers.1, some linkers.2) prover names).evaluate hash i) = _ := proveAfter_eq names i
  change Written honest later x _ hash _ _ mode requests id mine
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [held 0 [], ← same, show (mine 0).1.safeguardCommitment = _ from (congrArg (·.1.1.safeguardCommitment) (more 0)).symm, show (fun i => (mine i).2) = _ from funext fun i => (congrArg Prod.snd (more i)).symm]
    exact b
  · have lt : i < S.slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (own.2 [] mode requests (.inl admits)).1
    refine ⟨lt, ⟨lt.trans (of_decide_eq_true yes).2.1, reportIsRight yes plans own right admits entry rel⟩, d i request entry rel, ?_⟩
    have := a i request entry rel
    rw [id, show (mine i).1 = { (mine i).1 with client := (mine i).1.client } from rfl, held i, show (mine i).1.client = _ from (congrArg (·.1.1.client) (more i)).symm]
    exact this
/-- **Completeness with links, in every run** where searches find. -/
theorem servesInRuns (budget turns queries bitChecks) : HoldsInEveryRun (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget)
    (Limits.withLinks ⟨takes, turns, queries, bitChecks⟩) fun hash view => SearchesFind hash → S.Shows H W L first trees x budget hash view := by
  refine linking_serves (honest := S.dressed H W first trees) (later := S.later H W L first trees) (A := fun r => r.2.Full 32) (B := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40)
    (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial)
    (fun h r mode _ _ _ => ⟨on_files rfl rfl rfl, fun _ _ => on_files rfl rfl rfl⟩) fun hash r finds full => ?_
  have at' mode := started (W := W) first trees hash x mode r
  have c mode := (release_commitments (h := hash) (c := (S.dressed H W first trees).committers mode x r)).imp_right (· _ rfl)
  have one' mode tape full' := written_first (L := L) first trees yes plans one own total right light hash finds mode r tape ⟨full, full'⟩
  have two mode n fresh tape full' := written_after first trees yes plans links one own total right light light' hash finds mode n r fresh tape full'
  have files mode q names := (prove_files (h := hash) _ ((S.dressed H W first trees).committers mode x r) q names 0).2.2
  simp only [at'] at c two files
  have start : ((S.dressed H W first trees).release first x r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((S.firstAt H first).release _) = made at c two files start
  intro made'
  rw [show made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) from start]
  refine ⟨_, rfl, ⟨⟨r, fun mode => (c mode).1.trans ?_⟩, fun mode => ⟨(_, ⟨_, fun i => (full (4 + i.1, i.2)).trans (by simp [zeroSalts, littleEndian])⟩), (c mode).2⟩⟩, fun mode tape requests full' admits => ?_⟩
  · exact congrArg (fun s => ((S.firstAt H mode).model.commit S.index.pieces x.1 (S.model.tailOf _ r.1.1 0, s)).evaluate hash) (congrArg Subtype.val (dif_pos full : fill 32 r.2 = _)).symm
  · rw [(c mode).1]
    exact ⟨one' mode tape full' requests admits _ _ (files ..), fun n fresh full'' => two mode n fresh tape ⟨full, full'', full'⟩ requests admits _ _ rfl rfl rfl⟩
end KL.Spun.Own
