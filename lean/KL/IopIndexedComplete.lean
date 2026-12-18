-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedComplete.lean: statement 4 on one copy, from completeness of the direct oracle proof. After KL/IndexLinkRuns. -/
import KL.IopIndexedServes
import KL.IndexLinkRuns
noncomputable section
namespace KL.IndexedIop.Layout
open FlashProve FlashProve.Compiler VerifiableInference Paths
variable {Mode W G V R Z : Type} {X : IndexedIop Mode W G V} {L : X.Layout} {U : ServiceTypes} {proof : U.Package → ProofFiles} {N : Indexing Mode Tag} {Tape : Mode × Tag → Type}
  {provers : Iop.Provers (T := L.kinds U proof) X.direct Z Tape} {laws : Iop.Hiding provers R} {draws : laws.honest.Draws} {trees leaves : ℕ}
/-- Both commitments open to these secrets. -/
def Opens (L : X.Layout) (weights : W) (safeguard : G) (h : Hash) (c c' : Commitment) : Prop :=
  (∃ r, c = ((X.model.dress L.model).salted.commit L.randomString weights r).evaluate h) ∧ ∃ r, c' = ((X.safeguard.dress L.safeguard).salted.commit L.randomString safeguard r).evaluate h
/-- The direct family's service serves all on one copy, from completeness of the oracle proof. -/
theorem served_ofIop {x weights safeguard} {a : Mode → List ClientRequest → Prop} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → V → Prop} {property} :
    let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := laws.honest.laidOut layouts draws trees leaves
    ∀ later : LinkStrategies (T := { L.kinds U proof with Randomness := U.Randomness × Salts }) (L.modes U proof).at Z fun m => Tape m × Salts, (∀ m, later.links m = ((L.modes U proof).linked m).links) → (∀ m, laws.relation x m = relation m.1) →
    laws.honest.Complete x weights safeguard (a ·.1) property → (∀ m entry outcome, property m entry outcome → ∀ slot < X.slots m.1, ∃ v ∈ X.verdict m outcome slot (entry slot).verdictMasks,
      relation m.1 (entry slot).prompt (entry slot).output → right m.1 (entry slot).prompt (entry slot).output v) →
    (∀ m r tape texts, let prover := provers.prover m x r tape texts; prover.copy = 1 ∧ ∀ slot ≤ X.slots m.1, prover.FitsFound (layouts m) slot ∧ (prover.entry slot).verdictMasks.length = X.verdictMasks m.1) →
    (∀ mode, 0 < X.slots mode ∧ X.slots mode < 2 ^ 32) → (X.model.dress L.model).copies = 1 → (draws.sample.QueryBound 0 ∧ ∀ m, (draws.tape m).QueryBound 0) → (∃ mode tag, a mode [] ∧ Nonempty (Tape (mode, tag))) →
    (∀ (m : Mode × Tag) (tape : Tape m × Salts) requests i request, a m.1 requests → requests[i]? = some request → relation m.1 request.prompt request.output → RightReport (laid.reports x m requests (laid.slot (mode := m) tape)) (laid.slot (mode := m) tape i) (right m.1 request.prompt request.output)) →
    ∀ t q n, HoldsInEveryRun (laid.service x) ⟨(a ·.1), t, q, n⟩ fun h u => SearchesFind h → ∃ first ∈ u.published.head?, L.Opens weights safeguard h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
      OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes laid later x (right ·.1) h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck := by
  intro layouts laid later links related complete gives fits few single quiet ⟨mode₀, tag₀, idle, ⟨tape₀⟩⟩ told t q n
  refine Sealing.alone_serves (honest := laid) (A := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40) (fun _ _ => salts_full quiet.1) (fun _ m _ => salts_full (quiet.2 m)) fun h r finds full => ?_
  let P m := (L.modes U proof).at m
  have at' m : ((P m).release (laid.committers m x r)).evaluate h = ((P laws.first).release (laid.committers laws.first x r)).evaluate h := rfl
  have d m := (release_commitments (h := h) (c := laid.committers m x r)).imp_right (· _ rfl)
  have files m p names := (prove_files (h := h) _ (laid.committers m x r) p names 0).2.2
  have on m tape texts names : OnFiles ((laid.release laws.first x r).evaluate h).2 ((laid.prove m x r tape texts names).evaluate h 0).1 := Spun.on_files single (fits ..).1 rfl
  have start : (laid.release laws.first x r).evaluate h = _ := evaluate_bind ..
  obtain ⟨holds, holds', -⟩ := complete (mode₀, tag₀) r.1 tape₀ [] idle
  intro made
  have head : ∃ setup ∈ made.2.head?, made.1 = (((P laws.first).release (laid.committers laws.first x r)).evaluate h).1.commitment ∧ setup.safeguardCommitment = (((P laws.first).release (laid.committers laws.first x r)).evaluate h).2.commitment := by
    rw [show made = _ from start, show (P laws.first).model.copies = 1 from single]; exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨setup, m₀, c₁, c₂⟩ := head
  refine ⟨setup, m₀, ⟨⟨_, c₁.trans ((d _).1.trans (by rw [← holds]; rfl))⟩, _, c₂.trans ((d _).2.trans (by rw [← holds' _ rfl]; rfl))⟩, fun m tape requests full' admits => ⟨?_, on ..⟩⟩
  let written := (laid.prove m x r tape (requests.map fun y => (y.prompt, y.output)) fun _ => littleEndian 32 0).evaluate h
  obtain ⟨-, -, batch, seated⟩ := complete m r.1 tape.1 requests admits
  have fit := (fits m r.1 tape.1 (requests.map fun y => (y.prompt, y.output))).2
  have same : (written 0).1.safeguardCommitment = setup.safeguardCommitment := (files m ..).trans c₂.symm
  have marks (i) : (written i).1.weights.head? = some 0 ∧ (written i).1.safeguardWeights.head? = some 0 := ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩
  obtain ⟨outcome, right', reads⟩ := (Iop.Proof.laidOutFoundBatch batch (fit 0 (Nat.zero_le _)).1 ⟨full, full'⟩ (gives m _)).bitCheck h finds rfl (few _).2.le
    (fun s lt => ⟨(full' _).trans (by simp [zeroSalts, littleEndian]), (fit s lt.le).2⟩) (fun _ => littleEndian 32 0) 0
  choose v hv using right'
  have named : made.1 = (P m).commitment h (laid.committers m x r) := c₁.trans (d m).1
  let v' i := if lt : i < X.slots m.1 then v i lt else v 0 (few _).1
  refine ⟨same, v', ?_, fun i request entry rel => ?_⟩
  · rw [Spun.beside_zero (f := { (written 0).1 with client := [] }) (marks 0).1, Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { (written 0).1 with client := [] } (marks 0).1 (marks 0).2, Option.bind_some, ← same, named]
    have (l : List ℕ) (f : ℕ → Option V) (k : ∀ i ∈ l, f i = some (v' i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v' i)) := by induction l <;> simp_all
    exact Eq.trans (by exact reads) (this _ _ fun i k => by have lt := List.mem_range.1 k; exact (hv i lt).1.trans (congrArg some (dif_pos lt).symm))
  · obtain ⟨p, o, lt, k⟩ := seated i request entry rel
    refine ⟨lt, ⟨lt.trans (few _).2, told m tape requests i request admits entry (related m ▸ rel)⟩, ?_, ?_⟩
    · have := (hv _ lt).2 (p.symm ▸ o.symm ▸ related m ▸ rel); rw [p, o] at this; exact (congrArg (right m.1 _ _) (dif_pos lt)).mpr this
    have := (Iop.Proof.laidOutFound ⟨lt, k⟩ (fit _ lt.le).1 ⟨full, full'⟩).checkClient h finds fun _ => littleEndian 32 0
    rw [Spun.beside_zero (marks _).1, Protocol.checkLinked, Check.at_bind, resolve_none _ _ (marks _).1 (marks _).2, Option.bind_some, named, ← p, ← o]
    exact this
/-- **Statement 4 on one copy, from completeness of the direct oracle proof** in the library's definition, at each hash function where the searches for work find their numbers. -/
theorem completeness_ofIop (inlines : X.Inlines) (one : L.OneIndex) (plain : L.Plain) (makes : L.Makes N) {x weights safeguard} {a : Mode → List ClientRequest → Prop} {relation right property} :
    let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := laws.honest.laidOut layouts draws trees leaves; let S := L.sealing U proof
    ∀ later : LinkStrategies (T := { L.kinds U proof with Randomness := U.Randomness × Salts }) (L.modes U proof).at Z fun m => Tape m × Salts, (∀ m, later.links m = ((L.modes U proof).linked m).links) → (∀ m, laws.relation x m = relation m.1) →
    laws.honest.Complete x weights safeguard (a ·.1) property → (∀ m entry outcome, property m entry outcome → ∀ slot < X.slots m.1, ∃ v ∈ X.verdict m outcome slot (entry slot).verdictMasks,
      relation m.1 (entry slot).prompt (entry slot).output → right m.1 (entry slot).prompt (entry slot).output v) →
    (∀ m r tape texts, let prover := provers.prover m x r tape texts; prover.copy = 1 ∧ ∀ slot ≤ X.slots m.1, prover.FitsFound (layouts m) slot ∧ (prover.entry slot).verdictMasks.length = X.verdictMasks m.1) →
    (∀ mode, 0 < X.slots mode ∧ X.slots mode < 2 ^ 32) → (X.model.dress L.model).copies = 1 → (draws.sample.QueryBound 0 ∧ ∀ m, (draws.tape m).QueryBound 0) → (∃ mode tag, a mode [] ∧ Nonempty (Tape (mode, tag))) →
    (∀ (m : Mode × Tag) (tape : Tape m × Salts) requests i request, a m.1 requests → requests[i]? = some request → relation m.1 request.prompt request.output → RightReport (laid.reports x m requests (laid.slot (mode := m) tape)) (laid.slot (mode := m) tape i) (right m.1 request.prompt request.output)) →
    ∀ t q n, HoldsInEveryRun ((laid.service x).recast (S.recast N (.refl _) R)) ⟨a, t, q, n⟩ fun h view => SearchesFind h → S.ServesAlone relation right X.slots h (L.Opens weights safeguard h) view := by
  intro layouts laid S later links related complete gives fits few single quiet some told t q n
  exact (completeness (T := { L.kinds U proof with Randomness := U.Randomness × Salts }) (X := X) (L := L) (U := U) (proof := proof) (relation := relation) (right := right) (slots := X.slots) (Good := SearchesFind) (Opens := L.Opens weights safeguard) (named := .refl _) (direct := laid) (later := later) (x := x) (right' := (right ·.1)) (a' := (a ·.1)) inlines one plain makes (fun m => by rw [links]; rfl) (fun m => ⟨related m, rfl, rfl⟩) fun _ _ _ => id).2 _
    (served_ofIop later links related complete gives fits few single quiet some told t q n)
end KL.IndexedIop.Layout
