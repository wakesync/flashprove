-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WorkIop.lean: completeness where searches find of a family with a layout in which every attempt has proofs of work of at most 32 bits.
The texts of FaceProof/IopAcceptsWhole and FaceProof/IopAcceptsWhereFound over KL/WorkFiles. -/
import KL.WorkFiles
import FaceProof.IopAcceptsWhereFound
set_option autoImplicit false
noncomputable section
namespace FlashProve.Iop
open VerifiableInference Compiler

/-- Every proof of work has at most 32 bits, in either attempt, one-time or on a batch. -/
structure Protocol.Prover.FitsFound {Weights Safeguard Verdict : Type} {iop : Protocol Weights Safeguard Verdict} (layout : ProtocolLayout iop.Name) (prover : iop.Prover) (slot : ℕ) : Prop where
  pieces : layout.randomString.length = iop.stringLength
  names : layout.model.sealName ≠ iop.model.word.1 ∧ ∀ scheme ∈ iop.safeguard, layout.safeguard.sealName ≠ scheme.word.1
  numbers : prover.copy < 2 ^ 32 ∧ slot < 2 ^ 32 ∧ (prover.entry slot).replyMask.length = 20
  offline : ∀ second, (∀ j, (layout.model.proof false second).work j ≤ 32) ∧ ∀ j, (layout.safeguard.proof false second).work j ≤ 32
  online : ∀ string data data' second j, (layout.online (prover.attempt string data data' second).1).work j ≤ 32

def Provers.FitFound {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
    (provers : Provers family Secrets Tape) (layout : FamilyLayout T.Mode family.Name T.Proof) : Prop :=
  ∀ mode secrets drawn tape texts, ∀ slot ≤ (family.at mode).slots, (provers.prover mode secrets drawn tape texts).FitsFound (layout.at family mode) slot

namespace Proof
variable {Name Secret Weights Safeguard Verdict : Type} [DecidableEq Name]

theorem scheme_found {scheme : Scheme Name Secret} {layout : SchemeLayout Name} {prover : scheme.Prover} {string copy next next'} {salts : Salts}
    (names : layout.sealName ≠ scheme.word.1) (small : copy < 2 ^ 32) (search : ∀ second j, (layout.proof false second).work j ≤ 32)
    (long : ∀ index, (salts index).length = 32)
    (more : ∀ name (size : Size) rule symbols (own : ℕ → Bytes) data, (∀ place, (own place).length = 32) → next [(name, size, symbols)] data →
      next' [(name, size.tree rule, (size.tree rule).salted (fun place => ([], symbols place)) own)] data)
    (h : scheme.Accepts string prover copy next) :
    (scheme.dress layout).salted.Found string ((prover.dress layout).salted salts) copy next' := by
  obtain ⟨low, high, h⟩ := h
  refine ⟨low, high, small, names, fun root point r p => ⟨long _, (h point false p).1, fun _ => ⟨_, rfl⟩, fun second => ⟨rfl, ?_⟩⟩⟩
  obtain ⟨len, h⟩ := h point second p
  have er : (scheme.dress layout).rounds string [0, second.toUInt8] = .query [layout.sealName] [0] false fun found =>
      (scheme.offline string second ((found.flatten.flatten.drop 32).take 32) (found.flatten.flatten.drop 64)).dress
        (layout.proof false second) 0 0 0 := by cases second <;> rfl
  unfold Rounds.Accepts
  refine .inr ⟨_, [((scheme.dress layout).salted.sealShape, (scheme.dress layout).salted.sealLeaf string prover.secret (prover.randomness, salts) root point)],
    er, ?_, ?_, ?_⟩
  · have : (layout.sealName == scheme.word.1) = false := by simpa using names
    exact congrArg (· :: []) (by
      show List.lookup layout.sealName ((scheme.word.1, _) :: (layout.sealName, _) :: []) = _
      rw [List.lookup_cons, this, List.lookup_cons_self]; rfl)
  · intro oracle m place inside
    rw [List.mem_singleton] at m inside
    subst m inside
    exact ⟨Nat.one_pos, by simp [Committed.sealLeaf, Committed.sealShape, Scheme.dress, r, p, len]; omega,
      .inr (long _)⟩
  · have e : ([[root ++ point ++ scheme.answer string prover.secret prover.randomness point]] : List (List Bytes)).flatten.flatten =
        root ++ point ++ scheme.answer string prover.secret prover.randomness point := by simp
    show Rounds.Accepts _ _ ((scheme.offline string second ((List.drop 32 (List.flatten (List.flatten [[root ++ point ++ scheme.answer string prover.secret prover.randomness point]]))).take 32)
      (List.drop 64 (List.flatten (List.flatten [[root ++ point ++ scheme.answer string prover.secret prover.randomness point]])))).dress _ 0 0 0) _ _
    rw [e, (seal_point r p).1, (seal_point r p).2]
    refine Found.accepts_dress (agree := fun (x : Bytes × (ℕ → Bytes)) result => let part := (scheme.dress layout).salted
      ([0, second.toUInt8] : Bytes).all (·.toNat ≤ 1) ∧ result = x.1 ∧ x.1.length = part.indexLength ∧ (x.2 copy).length = part.valuesLength ∧
      part.linked x.1 copy (x.2 copy) ∧ next' [(part.copy.1, part.copy.2, ((prover.dress layout).salted salts).copy string copy)] (x.1, x.2 copy)) (search _) _ 0 0 0 (fun _ => long _) ((carried_nil _).cons _ _ _ fun _ => long _) (Found.accepts_more ?_ _ h)
    rintro ⟨index, values⟩ result ⟨a, b, c, d, e⟩
    exact ⟨options_small _, a, b, c, d, more _ _ _ _ _ _ (fun _ => long _) e⟩

theorem ifAny_found {layout : SchemeLayout Name} {string copy next next'} {salts : Salts}
    (small : copy < 2 ^ 32) (search : ∀ second j, (layout.proof false second).work j ≤ 32) (long : ∀ index, (salts index).length = 32)
    (more : ∀ name (size : Size) rule symbols (own : ℕ → Bytes) data, (∀ place, (own place).length = 32) → next [(name, size, symbols)] data →
      next' [(name, size.tree rule, (size.tree rule).salted (fun place => ([], symbols place)) own)] data) :
    ∀ (old : Option (Scheme Name Secret)) provers, (∀ scheme ∈ old, layout.sealName ≠ scheme.word.1) →
      (∀ scheme mem, Scheme.Accepts scheme string (provers scheme mem) copy next) →
      ∀ part mem, Committed.Found part string (saltedIfAny salts _ (dressedIfAny layout old provers) part mem) copy next'
  | some _, _, names, h, _, rfl => scheme_found (names _ rfl) small search long more (h _ rfl)

section
variable {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name}
theorem laidOutFoundBatch {committers prover slot property property'} {salts salts' : Salts} (accepts : iop.AcceptsBatch committers prover property)
    (fits : prover.FitsFound layout slot) (full : salts.Full 32 ∧ salts'.Full 40) (more : ∀ outcome, property outcome → property' outcome) :
    (iop.laidOut layout).BatchFound ((committers.dress layout).salted salts) ((prover.dress layout).salted salts') property' := by
  have length_zero32 (index) : (salts index).length = 32 := (full.1 index).trans (length_zero32 index)
  refine ⟨by simp [Compiler.Protocol.Prover.salted, Protocol.Prover.dress, littleEndian], fun string coins => ?_⟩
  have batch {words oracles model safeguard} (carried : Carried words oracles)
      (h : ∀ second, (prover.attempt string model safeguard second).1.length = 2 ∧
        (iop.online string (prover.attempt string model safeguard second).1 model safeguard).Accepts (¬second) (fun _ => property)
          (prover.attempt string model safeguard second).2 words) :
      (((prover.dress layout).salted salts').attempts string model safeguard).AcceptedWhereFound
        ((iop.laidOut layout).rounds string · model safeguard) oracles fun _ _ => property' := fun second =>
    ⟨(h second).1, Found.accepts_dress (agree := fun _ => property') (fits.online _ _ _ _) _ 0 0 0
      (fun _ => (full.2 _).trans (by cases second <;> simp [zeroSalts, littleEndian])) carried (Found.accepts_more (fun _ => more) _ (h second).2)⟩
  refine scheme_found fits.names.1 fits.numbers.1 (fun a => (fits.offline a).1) length_zero32 ?_ (accepts string (fits.pieces ▸ coins))
  rintro name size rule symbols own data long ⟨plain, guarded⟩
  refine ⟨fun none => batch ((carried_nil _).cons _ _ _ long) (plain (by simpa using none)), ?_⟩
  exact ifAny_found fits.numbers.1 (fun a => (fits.offline a).2) (fun _ => length_zero32 _)
    (fun _ _ _ _ _ _ long' h => batch (((carried_nil []).cons _ _ _ long').cons _ _ _ long) h) _ _ fits.names.2 guarded

theorem laidOutFound {committers prover slot} {salts salts' : Salts} (accepts : iop.Accepts committers prover slot) (fits : prover.FitsFound layout slot)
    (full : salts.Full 32 ∧ salts'.Full 40) :
    (iop.laidOut layout).SlotFound ((committers.dress layout).salted salts) ((prover.dress layout).salted salts') slot :=
  have long (i j) : (salts' (0, i, j)).length = 40 := (full.2 _).trans (by simp [zeroSalts, littleEndian])
  ⟨accepts.1, fits.numbers.2.1, long slot 0, long slot 1, fits.numbers.2.2, laidOutFoundBatch accepts.2 fits full fun _ => id⟩
end

variable {T : ServiceTypes} {Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T) (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider)

theorem found_laidOut {weights property} (complete : provers.Complete claims provider weights property) (fit : provers.FitFound layout) {property'}
    (more : ∀ mode secrets drawn tape texts outcome, property mode (provers.prover mode secrets drawn tape texts).entry outcome →
      property' mode ((provers.laidOut family layout draws).strategy mode secrets drawn tape texts).seat outcome) :
    (provers.laidOut family layout draws).CompleteFound claims provider weights property' := by
  intro mode sent admitted drawn tape
  obtain ⟨batch, each⟩ := complete mode sent admitted drawn tape
  refine ⟨laidOutFoundBatch batch (fit _ _ _ _ _ 0 (Nat.zero_le _)) ⟨(draws.salts drawn).2, (draws.batchSalts mode tape).2⟩ (more _ _ _ _ _), fun i request entry => ?_⟩
  obtain ⟨low, seated⟩ := each i request entry
  exact ⟨low, fun yes => ⟨(seated yes).1, (seated yes).2.1, laidOutFound (seated yes).2.2 (fit _ _ _ _ _ _ low.le) ⟨(draws.salts drawn).2, (draws.batchSalts mode tape).2⟩⟩⟩

/-- **Completeness for clients**, in every run, at every hash function at which searches find. -/
theorem completeFound {weights property} (complete : provers.Complete claims provider weights property) (fit : provers.FitFound layout) (files : other.Fit claims) :
    let service := compile family layout provers draws nextToken claims other
    HoldsInEveryRun (service.service provider weights) claims.limits fun hash view => SearchesFind hash →
      service.ServesClients provider weights hash (view.onRequests (claims.claimed (claims.claimChoice provider) weights)) :=
  Compiler.Proof.family_completeFound nextToken
    (found_laidOut provers draws claims provider complete fit (property' := fun _ _ _ => True) fun _ _ _ _ _ _ _ => trivial) files

end Proof
end FlashProve.Iop
