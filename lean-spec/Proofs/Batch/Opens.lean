-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Defs
import Proofs.Batch.Kernel

/-! The implementation's one-time proofs and links are accepted, with a sample that is true of the copy. -/

noncomputable section
namespace Proofs.Batch
open KL FlashProve HashCore.F128
open KL.Guarded (sides planSides)

variable (S : Spun p128) (H : PairPlans) (W : S.Witnesses)

structure Begins : Prop where
  passes : S.passes
  plans : H.passes S.toPair
  settled : ∀ s, (S.at s).Settled
  model : S.model.Total (S.plansOf H false) W.model
  safe : ∀ s, (S.at s).safe.Total (S.plansOf H true) (W.safe s)
  toils : ∀ second, S.toils second 32

variable (x : S.Secrets)

def modelProver (drawn : S.Both H) : S.model.scheme.Prover :=
  ⟨x.1, S.model.tailOf _ drawn.1 0, fun _ _ => column S.model.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => S.model.attemptOnce _ W.model false x.1 drawn.1⟩

/-- The committers are accepted, and their copies are those of the tapes `drawn`. -/
structure Opens (linking : Bool) (a : S.model.scheme.Prover) (b : S.indexScheme.Prover) (drawn : S.Both H) : Prop where
  work : ∀ second j, (S.model.schemeLayout.proof linking second).work j ≤ 32 ∧ (S.guardLayout.proof linking second).work j ≤ 32
  model : ∀ s (next : Iop.Words ℕ → _ → Prop), (∀ index, S.model.CpIndex x.1 (S.model.tailOf _ drawn.1 1) index →
      next [(given, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1))] (index, [])) →
    Writer.Accepts S.model.scheme linking s a next
  guard : ∀ s (next : Iop.Words ℕ → _ → Prop), (∀ index, (S.at s).safe.CpIndex (W.load s x).2 (S.safe.tailOf _ drawn.2 1) index →
      next [(guardWord, ⟨(S.safe.codeAt true).n, 16 * S.safe.rows⟩, column S.safe.rows (S.safe.wordOf (S.safe.tailOf _ drawn.2 1) (W.load s x).2.1))] (index, [])) →
    Writer.Accepts S.indexScheme linking s b next

theorem getD_le {α : Type} {l : List (ℕ × α)} {n} (h : ∀ q ∈ l, q.1 ≤ n) (j) : (l.map (·.1)).getD j 0 ≤ n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : l[j]? with
  | none => exact Nat.zero_le _
  | some q => exact h q (List.mem_of_getElem? e)

variable {S H W}

theorem Begins.opens (r : Begins S H W) (x drawn) : Opens S H W x false (modelProver S H W x drawn) (S.guardProver H W x drawn.2) drawn where
  work second j := have k := (of_decide_eq_true (r.toils second)).1
    ⟨getD_le (of_decide_eq_true (k false)) j, getD_le (of_decide_eq_true (k true)) j⟩
  model s _ h := System.once_accepts (sides r.passes).1 (planSides r.plans).1 ⟨(r.settled []).1.1, nofun⟩ r.model given s x.1 drawn.1 h
  guard s _ h := by
    obtain ⟨a, b, c⟩ := System.once_accepts (S := (S.at s).safe) (sides r.passes).2 (planSides r.plans).2 (r.settled s).2 (r.safe s) guardWord s _ drawn.2 h
    refine ⟨a, b, fun point second e => ⟨(c point second e).1, ?_⟩⟩
    have := (c point second e).2
    change Iop.Verifier.Accepts _ _ ((S.at s).safe.proofOnce _ _ _) ((S.at s).safe.attemptOnce _ _ _ _ _ _ _) _ at this ⊢
    exact this

theorem Begins.atLink (r : Begins S H W) {L : PairLinks} (links : L.passes S.toPair H) (toils : ∀ second, S.atLink.toils second 32) :
    Begins S.atLink (S.after H L) (W.atLink S) := by
  have owed (R : Programs) (P : KL.Plans) (K d) (lt : d < R.once.rules.length) : (P.atLink R K).owed R.atLink false d = P.owed R false d := by
    change Props.add ((R.once.rules.map fun _ => {}).getD _ {}) (((List.range _).map _).getD _ {}) = _
    simp [lt, Props.add]
  refine ⟨Pair.atLink_passes r.passes ?_, (of_decide_eq_true links).1,
    fun s => ⟨⟨(r.settled s).1.1, (r.settled s).1.2⟩, (r.settled s).2.1, nofun⟩, fun w => ?_, fun s w => ?_, toils⟩
  · rintro (_ | _)
    · exact Nat.zero_lt_of_lt ((r.model W.model.blank).1.trans_eq (List.length_map _))
    · exact Nat.zero_lt_of_lt ((r.safe [] (W.safe []).blank).1.trans_eq (List.length_map _))
  · have lt := (r.model w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.toPrograms H.toPlans L.model _ lt).symm ▸ (r.model w).2.1, nofun⟩
  · have lt := (r.safe s w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.guard H.guard L.guard _ lt).symm ▸ (r.safe s w).2.1, nofun⟩

theorem tailOf_renew (R : System p128) (P : KL.Plans) (a b : R.Drawn P) (line) :
    R.tailOf P (renew a b) line = R.tailOf P (if line = 0 then a else b) line := by
  by_cases z : line = 0 <;> simp [System.tailOf, tapeLeaf, renew, z]

theorem Begins.opens_link {L : PairLinks} (r : Begins S.atLink (S.after H L) (W.atLink S)) (x : S.Secrets) (drawn fresh : S.Both H) :
    Opens S H W x true (Writer.linked (modelProver S H W x drawn) (S.linkers H W L x drawn fresh).1)
      (Writer.linked (S.guardProver H W x drawn.2) (S.linkers H W L x drawn fresh).2) (S.renewBoth H drawn fresh) := by
  have k := r.opens x (S.renewBoth H drawn fresh)
  have a0 := tailOf_renew S.model (S.plansOf H false) drawn.1 fresh.1 0
  have a1 := tailOf_renew S.model (S.plansOf H false) drawn.1 fresh.1 1
  have b0 := tailOf_renew S.safe (S.plansOf H true) drawn.2 fresh.2 0
  have b1 := tailOf_renew S.safe (S.plansOf H true) drawn.2 fresh.2 1
  rw [if_pos rfl] at a0 b0
  rw [if_neg one_ne_zero] at a1 b1
  simp only [Writer.linked, modelProver, Spun.guardProver, Spun.linkers, ← a0, ← a1, ← b0, ← b1]
  have start (g) : (S.toPair.atLink.side g).start false = (S.toPair.side g).start false :=
    (congrArg (·.start false) (S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : S.atLink.model.proofOnce = S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : (S.atLink.at s).safe.proofOnce = (S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  refine ⟨fun second j => ?_, fun s next h => ?_, fun s next h => ?_⟩
  · have w := (of_decide_eq_true (r.toils second)).1
    exact ⟨getD_le (fun q m => of_decide_eq_true (w false) q ((congrArg (q ∈ ·) (S.side_layout false second)).mpr m)) j,
      getD_le (fun q m => of_decide_eq_true (w true) q ((congrArg (q ∈ ·) (S.side_layout true second)).mpr m)) j⟩
  · obtain ⟨a, b, c⟩ := k.model s next h
    refine ⟨a, b, fun point second e => ⟨(c point second e).1, ?_⟩⟩
    have := (c point second e).2
    change Iop.Verifier.Accepts _ _ (S.model.proofOnce (S.model.link second) _ _) (S.atLink.model.attemptOnce _ _ _ _ _ _ _) _
    rw [← e₁]
    change Iop.Verifier.Accepts _ _ (S.atLink.model.proofOnce _ _ _) (S.atLink.model.attemptOnce _ _ _ _ _ _ _) _ at this
    exact this
  · obtain ⟨a, b, c⟩ := k.guard s next h
    refine ⟨a, b, fun point second e => ⟨(c point second e).1, ?_⟩⟩
    have := (c point second e).2
    change Iop.Verifier.Accepts _ _ ((S.at s).safe.proofOnce (S.safe.link second) _ _) ((S.atLink.at s).safe.attemptOnce _ _ _ _ _ _ _) _
    rw [← e₂]
    change Iop.Verifier.Accepts _ _ ((S.atLink.at s).safe.proofOnce _ _ _) ((S.atLink.at s).safe.attemptOnce _ _ _ _ _ _ _) _ at this
    exact this

end Proofs.Batch
