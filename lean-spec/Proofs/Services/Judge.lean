-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsCourtLater
import Proofs.Services.Base

/-! A judge: a second model whose answer is a bit. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
namespace OneJudge
variable {judge : Final.Judge} (safeguard : judge.Safeguard) (weights : judge.Weights)
/-- A request is served if it has the judge's form. It has no score of its own, and a slot has two bits. -/
def judged (requests : List ClientRequest) : Graded :=
  ⟨fun _ => none, (judge.Asked ·), fun slot => if slot < judge.schedules.slots then some (judge.verdicts weights safeguard (System.texts requests) slot) else none⟩
def claims : Claims (keyedBatches Unit) Unit := ⟨fun _ _ => (), fun _ _ => True, fun _ requests => some (judged safeguard weights requests)⟩
def claimsWithLinks : Claims (keyedTurns Unit) Unit := ⟨fun _ _ => (), fun _ _ => True, fun asked requests => asked.map fun _ => judged safeguard weights requests⟩
variable (budget : LinkBudget) (hash : Hash)
/-- The request has the judge's form, and the judge's verifier accepts it if the files allow its score and temperature. All its other checks pass in any case, that of the opening too. -/
def Takes (commitment : Commitment) (published : List ProofFiles) (batch : Unit × (keyedBatches Unit).BatchFile) (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop :=
  judge.Asked member ∧ Judge.Takes safeguard weights hash commitment published batch member client given ∧ ∃ first ∈ published.head?, ∃ bits ∈ given.2,
    (((judge.outer.verifier fun _ _ => true).underRule endRule).verify (commitment, first.safeguardCommitment) ⟨member.prompt, member.output, bits⟩ (judge.outer.inner.proofOf first () batch.2.1 { batch.2.2.1 with client }, given.1)).evaluate hash = true
def Linked : Record (keyedTurns Unit) → Prop := ServedLinked judge.outer (fun _ => judge.Asked) (fun _ member => some member.prompt) hash (Judge.Provider.Opens safeguard weights hash) budget
/-- Each request of the judge's form is proved, and passes these checks with its bits. -/
def Served (r : Record (keyedBatches Unit)) : Prop := ServedAlone judge.outer (fun _ => judge.Asked) (fun _ member => some member.prompt) hash (Judge.Provider.Opens safeguard weights hash) r ∧
  Accepted fileOf (fun mode file => some (mode, file)) (fun _ _ => none) (Takes safeguard weights hash r.commitment r.published) (judge.TakesSlot hash r.commitment r.published) r.handed
def ServedWithLinks (r : Record (keyedTurns Unit)) : Prop := Linked safeguard weights budget hash r ∧
  Accepted fileInTurn batchIn (fun _ _ => none) (Takes safeguard weights hash r.commitment r.published) (judge.TakesSlot hash r.commitment r.published) r.handed
/-- For files that hold their index: both commitments open, each request of the judge's form passes the check, and any other gets a receipt alone. -/
def ServedPlain (r : Record Judge.interface) : Prop := let commitments := (r.commitment, (r.published.headD CodeToy.Argument.noFiles).safeguardCommitment)
  Judge.Provider.Opens safeguard weights hash commitments ∧ ∀ turn ∈ r.turns, ∀ member files, (member, files) ∈ turn.2.2 → if judge.Asked member then
    (judge.bitCheck.check commitments member.prompt member.output ((), files, none, none)).evaluate hash = true
  else files.client.length = 100 ∧ files = { CodeToy.Argument.noFiles with client := files.client }
def ServedPlainWithLinks (r : Record Judge.interfaceWithLinks) : Prop := ∃ first ∈ r.published.head?, let commitments := (r.commitment, first.safeguardCommitment)
  Judge.Provider.Opens safeguard weights hash commitments ∧ r.ServedWithin budget ∧
  (∀ turn file own more, r.turns[turn]? = some (some (), some (.inl file), own :: more) → OnFiles ((r.linkBefore turn).getD r.published) file.1) ∧
  ∀ turn ∈ r.withoutLinks.turns, ∀ member slot own, (member, slot, own) ∈ turn.2.2 → if judge.Asked member then ∃ client ∈ own,
    (judge.bitCheck.check commitments member.prompt member.output ((), besideSetup (first.weights, first.safeguardWeights) { turn.2.1.1 with client })).evaluate hash = true else own = none
end OneJudge

/-! ## Proofs -/
namespace Carry
variable {judge : Final.Judge} {s : judge.Safeguard} {w : judge.Weights} {budget : LinkBudget}
theorem judgeTie (P : judge.Provider) {l : List ClientRequest} {i r h c p b client given} (a : l.length ≤ judge.schedules.slots) (e : r ∈ l[i]?) (k : OneJudge.Takes s w h c p b r client given) :
    let c := OneJudge.judged s w l; (if c.served r then c.bits i else none) = given.2 := by
  obtain ⟨asked, ⟨_, -, bits, d, right, -⟩, -⟩ := k
  have lt : i < judge.schedules.slots := (List.getElem?_eq_some_iff.1 e).1.trans_le a
  have c := (Says.Judging.checked judge.accepted).1; let S := judge.kernel; let W := P.tables
  have met := P.meets.2.2 [] (w, s) () l (.inl (P.admits ▸ a))
  have text : (System.texts l).getD i ([], []) = (r.prompt, r.output) := by simp [System.texts, show l[i]? = some r from e]
  have := (S.at []).verdict_at P.planned _ c.passes (c.forces []).2.2 (S.branch_lt _ W (honest_plain (S := S) (Bool.and_eq_true_iff.1 P.accepted).1 rfl rfl rfl).1.1 P.meets w) met lt (by rw [text]; exact (Judge.Proof.relation_iff judge w r).2 asked)
  rw [text] at this
  have is : S.IsRight () w.1 s.1 r.prompt r.output (judge.verdicts w s (System.texts l) i) := by
    rw [← show W.verdict () (w, s) = judge.verdicts w s from congrFun₂ P.verdicts ..]
    erw [← Guarded.bare_full (S := S) s (W.index [] (w, s)), (c.blind (S.full _ _) (clip_clip _ _)).2 ()]; exact this
  exact (if_pos (decide_eq_true asked)).trans ((if_pos lt).trans ((congrArg some (Judge.Proof.oneReading asked (Judge.Proof.right judge w s _ _ ((), _) is) right)).trans (Eq.symm d)))
theorem judgeOpenable {h first} {view : ServiceView (keyedBatches Unit)} (k : Judge.Provider.OnceBatches s w h first view) (m : first ∈ view.published.head?) :
    Openable fileOf (fun mode file => some (mode, file)) (OneJudge.Takes s w h view.commitment view.published) (judge.TakesSlot h view.commitment view.published) view := by
  rintro turn ⟨⟩ file l e _ ⟨⟩ all p
  refine ⟨?_, (Judge.Proof.openable k m turn () file l e _ rfl all p).2⟩
  obtain ⟨evidence, reports, parts, -, members⟩ := k turn file l e
  cases parts _ p
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, check, -, reading, -, right, own, opens, _, named, is⟩ := g
  cases Judge.Proof.oneReading ‹_› right is
  obtain ⟨o, v, y⟩ := Outer.takes check own opens fun _ => judge.allows
  obtain ⟨_, v', y'⟩ := Outer.takes check own opens fun _ _ => true
  cases Option.mem_unique v' v
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, ‹_›, ⟨first, m, reading.2, named, right, y⟩, first, m, reading.2, named, y' rfl⟩
theorem judgeLinked {h view} (k : Judge.Provider.OnceServed budget s w h view) : Openable fileInTurn batchIn (OneJudge.Takes s w h view.commitment view.published) (judge.TakesSlot h view.commitment view.published) view :=
  let ⟨_, m, _, within, _, k⟩ := k; Openable.withLinks within (judgeOpenable k m)
theorem judgeProved {h first} {view : ServiceView (keyedBatches Unit)} (k : Judge.Provider.OnceBatches s w h first view) : ∀ turn ∈ view.batches, Proved judge.outer (fun _ => judge.Asked) (fun _ r => some r.prompt) h view.commitment first turn := by
  intro turn m member slot own a
  obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨_, _, -, -, all⟩ := k t _ _ e
  have := all member slot own a
  split at this; swap; · rwa [if_neg ‹_›]
  obtain ⟨client, b, check, -, _, -, -, u, -⟩ := this
  exact (if_pos ‹_›).mpr ⟨client, b, _, rfl, (checked check).1, (checked check).2, u⟩
theorem judgeRuns {h u hd} (k : Judge.Provider.OnceServed budget s w h u) : OneJudge.Linked s w budget h (recorded u hd) := let ⟨x, a, b, c, d, e⟩ := k; ⟨x, a, b, c, fun t _ => d t, judgeProved e⟩
variable (P : judge.Provider)
theorem carriesJudge : Carries (OneJudge.claims s w) P.limits.admits () openingAt seatOf (Judge.Provider.OnceServedAlone s w) (OneJudge.Served s w) := .of fun h u _ _ _ _ hd ⟨x, a, b, c, d⟩ shows items =>
  ⟨⟨x, a, b, fun y m => ⟨c y m, judgeProved d y m⟩⟩, accepted ((judgeOpenable d a).accepted Openable.seatsAlone shows) items fun _ _ _ a _ _ _ _ _ e _ _ t => ⟨_, rfl, rfl, judgeTie P a e t⟩⟩
theorem carriesJudgeLinked [Lifetime] : Carries (OneJudge.claimsWithLinks s w) P.limitsWithLinks.admits () openingAt seatInTurn (Judge.Provider.OnceServed budget s w) (OneJudge.ServedWithLinks s w budget) := .of fun h u _ _ _ _ hd k shows items =>
  ⟨judgeRuns k, accepted ((judgeLinked k).accepted Openable.seatsInTurn shows) items (by rintro (_ | m) l (_ | f | f) a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, judgeTie P a e t⟩)⟩
omit P
theorem judgeLeak {M : Type} (m : M) (members) : let c := OneJudge.judged s w (members.map (·.1)); let b : VerifiableInference.Batch M := ⟨m, members⟩
    ∃ y, Judge.Provider.leakWithBits s w ⟨(), members⟩ = .pure ((b.corrupted.map c.served, Provider.numbers b), y) ∧ ∀ slot, y[slot]? = c.bits slot :=
  ⟨_, congrArg (fun l => PMF.pure ((l, _), _)) (corrupted_map (I := keyedBatches Unit) () members fun r => decide (judge.Asked r)).symm, range_at _⟩
theorem tellsJudge : Tells (OneJudge.claims s w) (aloneReads fun _ _ => Prod.snd) (fun told => servedSlots (some told)) bitsAt (Judge.Provider.leakWithBits s w) :=
  tellsAlone (I := keyedBatches Unit) (told := id) fun m members => ⟨_, rfl, rfl, judgeLeak m members⟩
theorem tellsJudgeLinked : Tells (OneJudge.claimsWithLinks s w) (inTurnsReads (fun m _ => m.isSome) fun _ _ => Prod.snd) servedSlots bitsInTurn (leakWithLinks (Judge.Provider.leakWithBits s w)) :=
  tellsInTurns (I := keyedTurns Unit) (told := id) (fun _ _ _ => rfl) fun
    | none, _ => ⟨rfl, _, rfl, fun _ => rfl⟩
    | some m, members => let ⟨_, e, u⟩ := judgeLeak (some m) members; ⟨rfl, _, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), fun slot => congrArg some (u slot)⟩
theorem noCalls {I : Interface} {s : Service I} {limits φ} (k : HoldsInEveryRun s limits φ) : HoldsInEveryRun s { limits with parts := 0 } φ :=
  fun run => k ⟨run.1, run.2, run.3, run.4, fun c p => Final.Proof.noParts (run.5 c p), run.6⟩
end Carry

namespace OneJudge
open Carry
variable {judge : Final.Judge} (N : Type) (formed : judge.FormedOnce) (standIn : judge.Provider)
include formed
/-- **Completeness and zero knowledge for a judge**, on one copy. -/
theorem servesAlone : ∃ simulator, ∀ safeguard weights (routine : Judge.Routine judge standIn.plans safeguard weights),
    Serves (N := N) (routine.onceAlone.underRule endRule).handsBits standIn.limits (claims safeguard weights) (Served safeguard weights) simulator (judge.keyedErrorOnce + 1 / 2 ^ 151) :=
  ⟨_, fun _ _ r => serves (count := standIn.batchLimit) (Judge.servesAloneWithBits formed standIn r) tellsJudge (carriesJudge standIn) (FilesAll.files unnamed)⟩
variable [Lifetime]
/-- **With links**, and a routine that is fixed or drawn. -/
theorem servesWithLinks {budget} (renews : standIn.Renews budget) : ∃ simulator, ∀ safeguard weights,
    let Serves (service : Service (keyedTurns Unit)) error := Serves (N := N) service.handsBitsInTurns standIn.limitsWithLinks (claimsWithLinks safeguard weights) (ServedWithLinks safeguard weights budget) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ routine : Judge.Routine judge standIn.plans safeguard weights, Serves (routine.onceService budget) judge.keyedError) ∧
    ∀ count (routines : Fin (count + 1) → Judge.Routine judge standIn.plans safeguard weights) keys,
      Serves ((fromKeys keys (drawnService fun i => (routines i).onceRenewing budget)).underRule endRule) (judge.keyedError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨_, fun s w => have k := Judge.servesWithBits formed standIn (safeguard := s) (weights := w) renews
    ⟨fun r => serves (count := Lifetime.turns) (k.1 r) tellsJudgeLinked (carriesJudgeLinked standIn) (FilesAll.files unnamed), fun n r keys => serves (k.2 n r keys) tellsJudgeLinked (carriesJudgeLinked standIn) (FilesAll.files unnamed)⟩⟩
/-- **Two judges on the same plans look alike** at equal instances. -/
theorem lookAlike {safeguard safeguard' weights weights'} (routine : Judge.Routine judge standIn.plans safeguard weights) (other : Judge.Routine judge standIn.plans safeguard' weights') :
    (let error := judge.keyedErrorOnce + 1 / 2 ^ 151;
      Alike (routine.onceAlone.underRule endRule).handsBits (other.onceAlone.underRule endRule).handsBits standIn.limits (claims safeguard weights) (claims safeguard' weights') N (error + error)) ∧
    ∀ budget, standIn.Renews budget → let error := judge.keyedError + Lifetime.turns / 2 ^ 166
      Alike (routine.onceService budget).handsBitsInTurns (other.onceService budget).handsBitsInTurns standIn.limitsWithLinks (claimsWithLinks safeguard weights) (claimsWithLinks safeguard' weights') N (error + error) :=
  ⟨let ⟨_, k⟩ := servesAlone N formed standIn; (k _ _ routine).2.alike (k _ _ other).2, fun _ renews => let ⟨_, k⟩ := servesWithLinks N formed standIn renews; ((k _ _).1 routine).2.alike ((k _ _).1 other).2⟩
omit formed
/-- **Completeness for files that hold their index**, with no later call; the request for a text with room has the form that is proved. -/
theorem completeness (provider : judge.Provider) (safeguard : judge.Safeguard) (weights : judge.Weights) :
    let Completes {I : Interface} (service : Service I) (limits : Limits I.Mode) (Served : Hash → Record I → Prop) := ∀ D R V (values : Values I D R V),
      Always (prover service { limits with parts := 0 } values N) fun hash view => Answered (fun _ _ => True) view ∧ Served hash ⟨view.key.1, view.key.2, View.turns view, []⟩
    (Completes (provider.service safeguard weights) provider.limits (ServedPlain safeguard weights) ∧ ∀ budget, provider.Renews budget →
      Completes (provider.serviceWithLinks budget safeguard weights) provider.limitsWithLinks (ServedPlainWithLinks safeguard weights budget)) ∧
    ∀ start text client, 2 ≤ text.length → judge.HasRoom start text → judge.Asked ⟨client, (judge.asking start text).1, (judge.asking start text).2⟩ := by
  intro Completes
  have step {I : Interface} {s : Service I} {limits φ ψ} (k : HoldsInEveryRun s limits φ) (imp : ∀ h u, φ h u → ψ h (recorded u [])) : Completes s limits ψ := fun _ _ _ _ =>
    always (noCalls k) .any fun h v u a ⟨b, c, _, e⟩ => ⟨fun x m => by have := e x m; obtain ⟨_ | _, _ | _⟩ := x <;> first | exact this | exact ⟨this.1, trivial⟩, by rw [b, c]; exact imp h u a⟩
  obtain ⟨⟨a, b⟩, c⟩ := Judge.completeness provider safeguard weights
  refine ⟨⟨step a fun h u k => ⟨k.1, fun turn m member files n => ?_⟩, fun budget renews => step (b budget renews) fun h u ⟨x, p, q, r, t, k⟩ => ⟨x, p, q, r, t, fun turn m member slot own n => ?_⟩⟩, c⟩ <;>
    obtain ⟨i, e⟩ := List.getElem?_of_mem m
  · have := (k.2 i _ _ e).2 member files n
    split at this; exacts [(if_pos ‹_›).mpr this.1, (if_neg ‹_›).mpr this]
  · obtain ⟨_, _, -, -, all⟩ := k i _ _ e; have := all member slot own n
    split at this; exacts [(if_pos ‹_›).mpr (this.imp fun _ => .imp_right And.left), (if_neg ‹_›).mpr this]
end OneJudge
end TwoParty
