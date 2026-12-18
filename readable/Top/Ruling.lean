-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What one key decides, whichever keys stand beside it. -/
import Top.Keys
import KL.ConformSound
import Proofs.Extra.Slots
import Proofs.Extra.Stored
import Proofs.Pair.Members
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements
open Conform hiding Held
abbrev bald {α} (S : Encoding α) : Encoding Unit := { S with EncodingRandomness := Unit, encode _ _ _ _ := [], honestOutOfDomainAnswer _ _ _ _ := [] }
def Proofs.bald {α} {S : Encoding α} (x : Proofs S) : Proofs (bald S) := { x with }
def lone (Φ : Statements.Parameters) (weights := bald Φ.weights.encoding) (safeguard := bald Φ.safeguard.encoding) (randomString := Φ.randomString)
    (indices := Φ.publicIndex.toList) (number := 0) : HolographicProtocol :=
  { Φ with
    Weights := Unit, Safeguard := Unit, weights, safeguard, randomString, WellFormed _ _ := True, maxBatchSize _ := Φ.slots, Admitted _ _ := True, Allows _ := Φ.Allows
    indices, indexOf _ := number, BatchResult := Statements.Held, onlineBatch := Φ.verifier, maskLength _ := 16 * (Φ.maskShape.map (· + 1)).prod
    acceptsSlot := Φ.acceptsSlot, readBits := Φ.readBits, nextToken _ _ := none, ValidOutput _ _ _ := False, bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0 }
def checks (Φ : Statements.Parameters) (w g : Encoding Unit) (s : List Bytes) (l : List PublicIndex) (n : ℕ) : type_of% (lone Φ).checkAll × type_of% (lone Φ).checkWithoutMessages :=
  ((lone Φ w g s l n).checkAll, (lone Φ w g s l n).checkWithoutMessages)
theorem checks_index {Φ w g s} {l l' : List PublicIndex} {n n' : ℕ} (e : l[n]? = l'[n']?) : checks Φ w g s l n = checks Φ w g s l' n' := by
  have index p : (lone Φ w g s l n).index p = (lone Φ w g s l' n').index p := e
  have batch : (lone Φ w g s l n).checkBatch = (lone Φ w g s l' n').checkBatch := by
    funext p; simp only [HolographicProtocol.checkBatch, HolographicProtocol.checkBatchString, funext_iff, index]; exact fun _ _ _ => rfl
  unfold checks HolographicProtocol.checkAll HolographicProtocol.checkWithoutMessages; simp only [batch]; rfl
def decided (P : HolographicProtocol) (p : Option P.BatchLayout) (key x y : IndexKey) (C : Commitment) (π : ProofStrings) (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) :=
  let run client (check : P.Proof → Check Unit) := p.any fun p => (decides (check (p, key, { π with slotString := client, weights.key := x, safeguard.key := y }))).evaluate blake2bHash
  (requests.map fun (r, client, opening) => run client (P.checkAll C π.safeguardCommitment r · opening), bySlot.map fun b => run [] (P.checkWithoutMessages C π.safeguardCommitment b))
/-- **The decisions of one key**, under these index and commit keys. -/
def ruling (Φ : Statements.Parameters) (shared : Bool) (key x y : IndexKey) (bytes : Option Bytes) :=
  decided (lone Φ) (if bytes.isSome = shared then chosen fun p => shared → (Φ.describe p).2 = bytes.getD [] else none) key x y

theorem decided_congr {P P' : HolographicProtocol} {p p'} (a : ∀ C C' r k π o, P.checkAll C C' r (p, k, π) o = P'.checkAll C C' r (p', k, π) o)
    (b : ∀ C C' r k π, P.checkWithoutMessages C C' r (p, k, π) = P'.checkWithoutMessages C C' r (p', k, π)) (k x y) : decided P (some p) k x y = decided P' (some p') k x y := by
  funext; simp only [decided, Option.any_some, a, b]
theorem decided_none {P P'} : decided P none = decided P' none := rfl
theorem ruling_swap {Φ} (s : Swap Φ) (w : ∃ x : Proofs Φ.weights.encoding, s.put.weights.encoding = x.put) (g : ∃ x : Proofs Φ.safeguard.encoding, s.put.safeguard.encoding = x.put)
    (index : s.put.publicIndex = Φ.publicIndex) (same : ∀ p b t x y z, Same (fun u v => s.put.acceptsSlot p b v = Φ.acceptsSlot p b u ∧ s.put.readBits p b v = Φ.readBits p b u)
      ([(1, 1), (8, 8)] ++ named ((lone Φ).index p).isSome) (Φ.verifier p b t x y z) (s.put.verifier p b t x y z)) : ruling s.put = ruling Φ := by
  obtain ⟨w, hw⟩ := w; obtain ⟨g, hg⟩ := g
  let Ψ := s.put; let t : Twin (lone Φ) := ⟨w.bald, g.bald, _, Ψ.verifier, Ψ.acceptsSlot, Ψ.readBits, same⟩
  have e : checks Ψ (bald Ψ.weights.encoding) (bald Ψ.safeguard.encoding) Ψ.randomString Ψ.publicIndex.toList 0 = (t.put.checkAll, t.put.checkWithoutMessages) := by
    rw [index, show bald Ψ.weights.encoding = _ from congrArg bald hw, show bald Ψ.safeguard.encoding = _ from congrArg bald hg]; rfl
  have all := (congrArg Prod.fst e).trans t.all; have slots := (congrArg Prod.snd e).trans t.slots
  funext shared key x y bytes
  refine (?_ : ∀ o, decided (lone Ψ) o key x y = decided (lone Φ) o key x y) _
  rintro (_ | p); · exact congrArg (· key x y) decided_none
  exact decided_congr (fun C C' r k π o => congrArg (fun f => f C C' r (p, k, π) o) all) (fun C C' r k π => congrArg (fun f => f C C' r (p, k, π)) slots) ..
theorem ruling_ok [Circuits] {F : KL.Final.PublicFiles} {N : ConstrainedModel} {K : Key} {files c} {done : ℕ → Job → Bool} (sound : ∀ n J, done n J → J.Done)
    (ok : whole files F.schedules K done) (kind : F.shared = !F.schedules.lists.isEmpty)
    (ends : N.model.tokens = F.schedules.terms.vocabulary ∧ N.model.firstToken = F.schedules.terms.start) :
    ruling (K.parameters (free files c F.schedules N)) K.shared = ruling (parametersOf F N) F.shared := by
  simp only [whole, tell_eq, Bool.and_eq_true] at ok
  have b := batch_ok (N := N) (sound 0) files c ok.1.1.2 kind ok.1.2
  have o g k := (once_ok (X := free files c F.schedules N) ok.1.1.2 (fun _ => sound _) g k
    fun l => List.all_eq_true.1 (List.all_eq_true.1 ok.2 g (by cases g <;> simp)) l (by cases l <;> simp)).1
  rw [parameters_eq files c ok.1.1.2 kind ends, (shape_eq ok.1.1.2).2.trans kind.symm, ruling_swap _ (o false _) (o true _) b.1 fun p t s x y z => (b.2 p s x y z).1 t]

theorem ruling_variant (V : ParsedVerifierDescription) (i : Fin (V.last + 1)) (files k x y bytes) :
    decided V.iop ((Proofs.Core.bare files V).batchLayout i bytes) k x y = ruling (V.parameters i) (V.sharedSlots i) k x y bytes := by
  let Φ := V.parameters
  have e (p : (Φ i).BatchLayout) : checks (Φ i) (bald (Φ 0).weights.encoding) (bald (Φ 0).safeguard.encoding) (Φ 0).randomString V.iop.indices i = ((lone (Φ i)).checkAll, (lone (Φ i)).checkWithoutMessages) := by
    rw [← V.weights_shared i, ← V.safeguard_shared i, ← V.randomString_shared i]
    exact checks_index ((V.index_eq ⟨i, p⟩).trans ((V.sameIndexed ⟨i, p⟩).publicIndex_eq.symm.trans rfl))
  simp only [ruling, Proofs.Core.bare, ParsedVerifierDescription.readBatchLayout, Nat.le_of_lt_succ i.2, true_and]
  rw [Fin.ofNat_val_eq_self]; split; swap; · rfl
  refine (?_ : ∀ o : Option (Φ i).BatchLayout, decided V.iop (o.map (⟨i, ·⟩)) k x y = decided (lone (Φ i)) o k x y) _
  rintro (_ | p); · rfl
  exact decided_congr (fun C C' r k π o => congrArg (fun f => f.1 C C' r (p, k, π) o) (e p)) (fun C C' r k π => congrArg (fun f => f.2 C C' r (p, k, π)) (e p)) ..
/-- **A description's decisions**, under the keys that it names. -/
theorem ruling_own (V : ParsedVerifierDescription) (i : Fin (V.last + 1)) (files) : ∃ k x y,
    (Proofs.Core.bare files V).answerWithSlots i = ruling (V.parameters i) (V.sharedSlots i) k x y := by
  let I := Proofs.Core.bare files V; let q : V.iop.BatchLayout := ⟨i, (V.placeEquiv i).symm (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some⟩
  refine ⟨I.key q, I.commitKey q false, I.commitKey q true, funext fun bytes => .trans ?_ (ruling_variant V i files ..)⟩
  have one (f : _ → _ → _ → _ → Bool) : (I.batchLayout i bytes).any (fun p => f p (I.key p) (I.commitKey p false) (I.commitKey p true)) =
      (I.batchLayout i bytes).any fun p => f p (I.key q) (I.commitKey q false) (I.commitKey q true) := by
    rcases m : I.batchLayout i bytes with _ | ⟨j, p⟩; · rfl
    obtain rfl : j = i := Fin.ext ((Proofs.Front.placements V).1 i _ _ m); rfl
  funext C π requests bySlot
  exact Prod.ext (List.map_congr_left fun z _ => one fun p k x y => (decides (V.iop.checkAll C _ _ (p, k, { π with slotString := z.2.1, weights.key := x, safeguard.key := y }) _)).evaluate _)
    (List.map_congr_left fun _ _ => one fun p k x y => (decides (V.iop.checkWithoutMessages C _ _ (p, k, { π with slotString := [], weights.key := x, safeguard.key := y }))).evaluate _)
theorem papers_of {raw : RawVerifierDescription} {S : KL.Final.Setup} (h : raw.ReadAs S) : KL.Main.papers raw.texts = .ok (S.schedules, true) := by
  first | exact (KL.Final.parse_iff.1 h.1.parsed).1 | exact h.1.read.1
/-- **The program decides as the text's key**, under the description's labels. -/
theorem program_rules [Circuits] (pp : SeparatedParameters flashProveChecker flashProveTranslator) {i T} (read : KL.Main.papers (pp.description.raw i).texts = .ok (T, true)) {K files}
    (ok : whole files T K fun _ => (Conform.prove ·)) : ∃ k x y, let d := ruling (K.parameters (free files .empty T ⟨⟨0, none, 0⟩, ⊤, ⊤⟩)) K.shared k x y
    pp.published.translated.answerWithSlots i = d ∧ ∀ build log, runVerifierWithSlots pp.description build log i = d := by
  obtain ⟨V, c⟩ := Proofs.Pair.chosen_of pp.toPublicParameters
  have run build log := (Proved.executableChecksSlots pp).1 build log ⟨i, by rw [show pp.shapes = _ from Proofs.Front.par_eq c.is]; exact i.2.trans_eq (congrArg (· + 1) c.is.1.symm)⟩
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, sep⟩ := pp
  obtain rfl : V.last = last := c.is.1
  cases read.symm.trans (papers_of (c.is.read i))
  obtain ⟨k, x, y, e⟩ := ruling_own V i ⟨version, V.last, raw, data⟩
  have := (congrArg (·.answerWithSlots i) c.stored).trans (e.trans (congrArg (· k x y) (ruling_ok (c := .empty) (fun _ _ => prove_ok) ok (c.is.read i).1.kind
    ⟨V.full_outputsAgree.tokens i, V.full_outputsAgree.firstToken i⟩).symm))
  exact ⟨k, x, y, this, fun b l => .trans (by funext; exact run ..) this⟩
end Readable.Top
