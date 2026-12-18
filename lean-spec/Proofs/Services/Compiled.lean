-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsCompiled
import Proofs.Services.Base

/-! Completeness and zero knowledge from the general compiler and from the oracle proof. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
namespace Compiled
variable {setup : Setup} (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
/-- Here a prompt begins with its score. A request is served if it is in the relation. -/
def batch (places : setup.Places) (requests : List ClientRequest) : Graded := ⟨fun _ => none, fun member => setup.kernel.relation weights places member.prompt member.output,
  fun slot => if slot < setup.kernel.slots then some (provider.tables.verdict places (weights, safeguard) (System.texts requests) slot) else none⟩
def claims : Claims (keyedBatches setup.Places) Unit := ⟨fun _ _ => (), fun _ _ => True, fun places requests => some (batch provider safeguard weights places requests)⟩
def claimsWithLinks : Claims (keyedTurns setup.Places) Unit := ⟨fun _ _ => (), fun _ _ => True, fun asked requests => asked.map (batch provider safeguard weights · requests)⟩
omit provider in
abbrev Takes (hash : Hash) (commitment : Commitment) (published : List ProofFiles) (batch : setup.Places × (keyedBatches Unit).BatchFile) (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop :=
  setup.kernel.relation weights batch.1 member.prompt member.output ∧ setup.compiledOnce.TakesBare (fun _ => setup.allows) (setup.kernel.IsRight · weights.1 safeguard.1) hash commitment published batch member client given
omit provider in
/-- The compiled verifier of requests accepts what is handed out, if the files allow score and temperature and searches for work find. -/
def Taken {M F K} (file : K → Option (ℕ × Bytes)) (pick : M → F → Option (setup.Places × (keyedBatches Unit).BatchFile)) (hash : Hash) (r : Record (proving M (List ProofFiles) F K)) : Prop :=
  SearchesFind hash → Accepted file pick (fun _ _ => none) (Takes safeguard weights hash r.commitment r.published) (setup.compiledOnce.TakesSlotBare (fun _ => setup.schedules.slots) hash r.commitment r.published) r.handed
omit provider safeguard in
/-- An own request has a proof just if it is in the relation. -/
def AllProved (r : Record (keyedBatches setup.Places)) : Prop := ∀ turn ∈ r.turns, ∀ own ∈ turn.2.2, own.2.2.isSome ↔ setup.kernel.relation weights turn.1 own.1.prompt own.1.output
end Compiled
/-- A request reveals a bit and a number, and nothing else is revealed. -/
def flagged (I : Interface) (value : I.Mode → List ClientRequest → ℕ → ClientRequest → Bool × ℕ) : Values I Unit (Bool × ℕ) Unit := ⟨fun _ _ => (), value, fun _ _ _ => ()⟩
/-- Both commitments open, each batch lies on the first files, each own request in the relation passes the check at its slot, and any other gets no proof. -/
def PassesAlone {Mode W S V R : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (relation : Mode → List Token → List Token → Prop) (slots : Mode → ℕ) (hash : Hash) (Opens : Commitment → Commitment → Prop)
    (key : Commitment × List ProofFiles) (turns : List (Turn (sealedProofs Mode Tag R))) : Prop := ∃ first ∈ key.2.head?, Opens key.1 first.safeguardCommitment ∧ ∀ shown ∈ turns, let shared := shown.2.1.2.1
  OnFiles key.2 shared ∧ shared.client = [] ∧ shared.safeguardCommitment = first.safeguardCommitment ∧ ∀ request slot own, (request, slot, own) ∈ shown.2.2 → if relation shown.1 request.prompt request.output then
    slot < slots shown.1 ∧ ∃ client ∈ own, number ((client.drop 1).take 4) = slot ∧ Check.at hash (X.check false key.1 request.prompt request.output (X.proofOf first shown.1 shown.2.1.1 { shared with client })) = some ()
  else own = none

namespace Carry
theorem answered {I : Interface} {N D R V limits} {values : Values I D R V} {P} {v : View I N D R V} {u} (k : Same limits values P v u) : Answered (fun _ _ => True) v := fun x m => by
  have := k.2.2.2 x m; obtain ⟨_ | _, _ | _⟩ := x <;> first | exact this | exact ⟨this.1, trivial⟩
variable {setup : Setup} {provider : Provider setup} {s : setup.Safeguard} {w : setup.Weights}
theorem compiledTie {m l i r h c p f client given} (a : provider.tables.admits m l) (e : r ∈ l[i]?) (k : Compiled.Takes s w h c p (m, f) r client given) :
    let c := Compiled.batch provider s w m l; (if c.served r then c.bits i else none) = given.2 := by
  obtain ⟨rel, _, -, b, named, right, -⟩ := k
  have ok := (provider.admits ..).1 a
  have lt : i < setup.schedules.slots := (List.getElem?_eq_some_iff.1 e).1.trans_le (Keyed.AsRun.Proof.short ok)
  have := (Final.Proof.shownRight provider w s _ _ ok i lt).2
  rw [Keyed.AsRun.Proof.textAt e, ← provider.verdicts] at this
  have := Once.Proof.oneRight w s m _ _ rel _ _ ((Final.Proof.right_iff ..).2 (this ((Final.Proof.relation_iff ..).1 rel))) right
  exact (if_pos (decide_eq_true rel)).trans ((if_pos lt).trans ((congrArg some this).trans (Eq.symm named)))
theorem allProved {h first hd} {u : ServiceView (keyedBatches setup.Places)} (k : setup.compiledOnce.AllPass (setup.kernel.relation w) (setup.kernel.IsRight · w.1 s.1) (fun _ => setup.schedules.slots) h first u) : Compiled.AllProved w (recorded u hd) := by
  rintro turn m ⟨r, slot, own⟩ a
  obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨_, ⟨-, -, -, _, -, each⟩, -⟩ := k t _ e
  have := each r slot own a
  split at this; exacts [iff_of_true (Option.isSome_of_mem this.2.2.choose_spec.1) ‹_›, iff_of_false (this ▸ nofun) ‹_›]
theorem compiledOpenable {h first} {u : ServiceView (keyedBatches setup.Places)} (k : setup.compiledOnce.AllPass (setup.kernel.relation w) (setup.kernel.IsRight · w.1 s.1) (fun _ => setup.schedules.slots) h first u) (head : first ∈ u.published.head?) :
    Openable fileOf (fun m f => some (m, f)) (Compiled.Takes s w h u.commitment u.published) (setup.compiledOnce.TakesSlotBare (fun _ => setup.schedules.slots) h u.commitment u.published) u := by
  rintro t m f l e _ ⟨⟩ all p
  refine (k.openable _ head (Once.Proof.oneRight w s) t m f l e _ rfl all p).imp_left fun y r ⟨slot, own⟩ a o b => (y r _ a o b).imp fun _ => .imp_right (⟨by_contra fun no => ?_, ·⟩)
  obtain ⟨_, ⟨-, -, -, _, -, each⟩, -⟩ := k t _ e
  cases (if_neg no).mp (each r slot own a); cases b
theorem tellsAt (m members) : let b : VerifiableInference.Batch _ := ⟨m, members⟩; let c := Compiled.batch provider s w m (members.map (·.1))
    ∃ y, setup.kernel.tells provider.tables (w, s) b = .pure ((b.corrupted.map c.served, Provider.numbers b), y) ∧ ∀ slot, y[slot]? = c.bits slot :=
  ⟨_, congrArg (fun l => PMF.pure ((l, _), _)) (corrupted_map (I := keyedBatches setup.Places) m members (Compiled.batch provider s w m (members.map (·.1))).served).symm, range_at _⟩
end Carry
open Carry
namespace Compiled
variable {setup : Setup} (N : Type) (formed : setup.FormedOnce)
include formed
/-- **Completeness and zero knowledge below classes and the end rule, from the general theorems**, with links. -/
theorem servesAsCompiled [Lifetime] (standIn : Provider setup) (budget) : ∃ simulator, ∀ provider : Provider setup, standIn.plans = provider.plans → provider.Renews budget →
    ∀ safeguard weights (routine : Routine setup provider.plans safeguard weights) (queries slots : ℕ), ∃ more ≤ queries + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 49,
      Serves (N := N) (Service.handsBitsInTurns ((provider.bareRenewingBehind setup.stamping budget routine).recast (Setup.addingBehindLinked setup.stamping fun _ => id))) (Limits.withLinks ⟨provider.tables.admits, Lifetime.turns, queries, slots⟩)
        (claimsWithLinks provider safeguard weights) (fun hash (r : Record (keyedTurns setup.Places)) => (SearchesFind hash → r.ServedWithin budget ∧ AllProved weights r.withoutLinks) ∧ Taken safeguard weights fileInTurn batchIn hash r) simulator (linkBound budget.links Lifetime.turns more (tier setup.schedules.pair) + openingPrice queries Lifetime.turns (2 ^ 24)) := by
  refine ⟨bitsSimulator (I := keyedTurns setup.Places) (inTurnsReads (fun m _ => m.isSome) fun _ _ => Prod.snd) servedSlots (standIn.opensBelowWithLinks formed.1 setup.stamping (fun _ => id) budget).simulator Lifetime.turns N, fun provider same renews s w routine q n => ?_⟩
  obtain ⟨-, more, le, b⟩ := once_servesAsCompiledWithBits formed provider standIn same routine renews q n
  refine ⟨more, le, completes (Bits.holds le_rfl (once_servesAsCompiled formed provider standIn same routine renews q Lifetime.turns).1 n) (FilesAll.files unnamed).withBits ?_,
    hidesBy b (tellsInTurns (I := keyedTurns setup.Places) (told := id) (fun _ _ _ => rfl) ?_)⟩
  · rintro h v hd ⟨u, k, shows⟩ items
    rw [stripped_eq shows]; refine ⟨fun finds => ?_, fun finds => ?_⟩ <;> obtain ⟨first, m, -, within, -, k⟩ := k finds; · exact ⟨within, allProved k⟩
    refine accepted ((Openable.withLinks within (compiledOpenable k m)).accepted Openable.seatsInTurn shows) items ?_
    rintro (_ | m) l (_ | f | f) a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, compiledTie a e t⟩
  rintro (_ | m) l; · exact ⟨rfl, _, rfl, fun _ => rfl⟩
  obtain ⟨y, e, k⟩ := tellsAt (provider := provider) (s := s) (w := w) m l
  exact ⟨rfl, some y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), fun slot => congrArg some (k slot)⟩
/-- **The same on one copy**, from completeness and hiding of the oracle proof, for the provider's own tables. -/
theorem servesFromTheOracleProof (provider : Provider setup) (batches : ℕ) : ∃ simulator, ∀ safeguard weights (queries slots : ℕ),
    let provers made := provider.taggedUnder (setup.stamped setup.own made) provider.tables setup.kernel.forest
    ∃ more ≤ queries + batches * (5 * 2 ^ 47 + 4) + 2 ^ 49,
      Serves (N := N) (Service.handsBits ((Service.after setup.stamping.run fun made => (provers made).service (weights, safeguard)).recast (Setup.addingBehind setup.stamping fun _ => id))) ⟨provider.tables.admits, batches, queries, slots⟩
        (claims provider safeguard weights) (fun hash r => (SearchesFind hash → AllProved weights r) ∧ Taken safeguard weights fileOf (fun places file => some (places, file)) hash r) simulator
        (setup.kernel.leakError provider.planned (up provider.plans.tails.count) batches more + openingPrice queries batches (2 ^ 24)) := by
  refine ⟨bitsSimulator (aloneReads fun _ _ => Prod.snd) (servedSlots <| some ·) (provider.opensBelow formed.1 setup.stamping fun _ => id).simulator batches N, fun s w q n => ?_⟩
  obtain ⟨-, more, le, b⟩ := once_servesFromTheOracleProofWithBits formed provider s w batches q n
  refine ⟨more, le, completes (Bits.holds le_rfl (once_servesFromTheOracleProof formed provider s w batches q batches).1 n) (FilesAll.files unnamed).withBits ?_,
    hidesBy b (tellsAlone (I := keyedBatches setup.Places) (told := id) fun m l => ⟨_, rfl, rfl, tellsAt m l⟩)⟩
  rintro h v hd ⟨u, k, shows⟩ items
  rw [stripped_eq shows]; refine ⟨fun finds => ?_, fun finds => ?_⟩ <;> obtain ⟨first, m, -, -, k⟩ := k finds; · exact allProved k
  refine accepted ((compiledOpenable k m).accepted Openable.seatsAlone shows) items ?_
  rintro m l f a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, compiledTie a e t⟩
end Compiled

namespace OfOracleProof
open KL.IndexedIop Counted
variable {Mode W G V R Z : Type} {X : IndexedIop Mode W G V} {L : X.Layout} {U : ServiceTypes} {proof : U.Package → ProofFiles} {N : Indexing Mode Tag} {Tape : Mode × Tag → Type} (Name : Type)
/-- **Completeness on one copy, from completeness of the direct oracle proof**, at each hash function where the searches for work find their numbers, whatever the instances reveal. -/
theorem completeness {provers : Iop.Provers (T := L.kinds U proof) X.direct Z Tape} {laws : Iop.Hiding provers R} {draws : laws.honest.Draws} {trees leaves : ℕ}
    (inlines : X.Inlines) (one : L.OneIndex) (plain : L.Plain) (makes : L.Makes N) {x weights safeguard} {a : Mode → List ClientRequest → Prop} {relation} {right : Mode → List Token → List Token → V → Prop} {property} :
    let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := laws.honest.laidOut layouts draws trees leaves; let S := L.sealing U proof
    ∀ later : LinkStrategies (T := { L.kinds U proof with Randomness := U.Randomness × Salts }) (L.modes U proof).at Z fun m => Tape m × Salts, (∀ m, later.links m = ((L.modes U proof).linked m).links) → (∀ m, laws.relation x m = relation m.1) →
    laws.honest.Complete x weights safeguard (a ·.1) property → (∀ m entry outcome, property m entry outcome → ∀ slot < X.slots m.1, ∃ v ∈ X.verdict m outcome slot (entry slot).verdictMasks,
      relation m.1 (entry slot).prompt (entry slot).output → right m.1 (entry slot).prompt (entry slot).output v) →
    (∀ m r tape texts, let prover := provers.prover m x r tape texts; prover.copy = 1 ∧ ∀ slot ≤ X.slots m.1, prover.FitsFound (layouts m) slot ∧ (prover.entry slot).verdictMasks.length = X.verdictMasks m.1) →
    (∀ mode, 0 < X.slots mode ∧ X.slots mode < 2 ^ 32) → (X.model.dress L.model).copies = 1 → (draws.sample.QueryBound 0 ∧ ∀ m, (draws.tape m).QueryBound 0) → (∃ mode tag, a mode [] ∧ Nonempty (Tape (mode, tag))) →
    (∀ (m : Mode × Tag) (tape : Tape m × Salts) requests i request, a m.1 requests → requests[i]? = some request → relation m.1 request.prompt request.output → RightReport (laid.reports x m requests (laid.slot (mode := m) tape)) (laid.slot (mode := m) tape i) (right m.1 request.prompt request.output)) →
    ∀ t q value, Always (prover ((laid.service x).recast (S.recast N (.refl _) R)) ⟨a, t, q, 0⟩ (flagged _ value) Name) fun h view => Answered (fun _ _ => True) view ∧
      (SearchesFind h → PassesAlone S relation X.slots h (L.Opens weights safeguard h) view.key (View.turns view)) := by
  intro _ _ _ later a b c d e f g i j k t q value
  refine always (Layout.completeness_ofIop inlines one plain makes later a b c d e f g i j k t q 0) .any fun h v u y z => ⟨answered z, fun finds => ?_⟩
  obtain ⟨first, m, opens, on, all⟩ := y finds
  rw [z.1, z.2.1]; refine ⟨first, m, opens, fun s n => ?_⟩
  obtain ⟨t, p⟩ := List.getElem?_of_mem n; obtain ⟨_, ⟨-, empty, guard, _, -, each⟩, -⟩ := all t s p
  refine ⟨on s n, empty, guard, fun r slot own o => ?_⟩
  have := each r slot own o
  split at this; exacts [(if_pos ‹_›).mpr ⟨this.1.1, this.2.2⟩, (if_neg ‹_›).mpr this]
/-- **Zero knowledge on one copy, from hiding of the direct oracle proof**, where a batch fixes what its own requests are told: whether they are in the relation, and their slots. -/
theorem zeroKnowledge {once links online : ℕ} (plain : L.Plain) (counts : L.Counts U proof once links online) {provers : Iop.Honest (T := L.kinds U proof) (X.direct.at (T := L.kinds U proof)) Z Tape R} {draws : provers.Draws}
    {trees leaves sizes start} {bounds : HidingBounds} {told} {a : Mode → List ClientRequest → Prop} (few : FewAlg N.run start Any) :
    let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := provers.laidOut layouts draws trees leaves; let adds := (L.sealing U proof).recast N (.refl _) R
    provers.Hides told (a ·.1) bounds.opens bounds.serves bounds.spare bounds.abort → provers.LeavesUnguessable layouts (a ·.1) bounds.guess → provers.Apart layouts →
    (provers.dress layouts draws).Small (a ·.1) sizes → (provers.dress layouts draws).Within trees leaves → ∀ t, ∃ simulator, ∀ x, provers.Valid x → (∀ m tag tag' l, told x ⟨(m, tag), l⟩ = told x ⟨(m, tag'), l⟩) →
    ∀ value, let values := flagged (sealedProofs Mode Tag R) value; (∀ m tag l, a m (l.map (·.1)) → (told x ⟨(m, tag), l⟩).map (·.1) = .pure ((values.own m l).map (·.2)).unzip) → ∀ q,
      Hides (prover ((laid.service x).recast adds) ⟨a, t, q, 0⟩ values Name) simulator q
        (hidingError bounds sizes ((L.modes U proof).at provers.first).model.copies t (q + t * (L.randomString.length + 4 + links + once + online) + start)) := by
  intro _ laid adds b c d e f t
  refine ⟨simulator ((adds.simulator laid.simulator).toldThrough (fun _ => id) fun _ => default) ⟨fun _ _ => List.unzip, fun _ _ _ _ => ()⟩ t Name, fun x valid blind value fixed q => ?_⟩
  refine hides (Bits.Proof.noAsks (Layout.zeroKnowledge_ofIop plain counts (told := fun y => told x ⟨(y.mode, provers.first.2), y.members⟩) few b c d e f x valid (fun _ _ _ => blind ..) t q 0)) (fun m l y => ⟨(), ?_, fun _ _ _ => rfl⟩) rfl
  have := congrArg (PMF.map (·, ())) (fixed m provers.first.2 l y); rwa [PMF.map_comp, PMF.pure_map] at this
end OfOracleProof
end TwoParty
