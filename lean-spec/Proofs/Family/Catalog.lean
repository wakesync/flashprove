-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Twins
import Proofs.Family.BuiltTwins

/-! Closed tests on the published names. -/
noncomputable section
namespace Statements.Published
open KL Readable Sets
set_option maxRecDepth 100000
def number (n : Published) (g : Bool) : ℕ := bif g then n.claim.commitments.safeguard else n.claim.commitments.weights
variable (n n' : Published)
theorem listed : n ∈ all := by cases n <;> simp [all]
instance {p : Published → Prop} [DecidablePred p] : Decidable (∀ n, p n) := decidable_of_iff (∀ n ∈ all, p n) ⟨fun h n => h n n.listed, fun h n _ => h n⟩
theorem number_eq : n.number = n.family.number := by cases n <;> rfl
theorem numbers : let a := n.family; let b := n'.family; (a.seat = b.seat → a.safeguard = b.safeguard) ∧ (a.safeguard = b.safeguard → a.weights = b.weights ∧ a.program = b.program) ∧
    ((∀ g, a.sizes g = b.sizes g) ∨ a.mark ≠ b.mark) ∧ (∀ g, a.number g = b.number g → let p := b.places g; max p.2.1 p.2.2 * ((boundOf a.most a.places).links + 1) ≤ (a.places g).1) ∧
    ((a.places false).1 < a.proofs * min (3 * a.most) (2 ^ 8) ∧ 2 ^ 12 ≤ a.proofs ∧ a.proofs ≤ 2 ^ 15) := by revert n n'; decide +kernel
theorem twin_eq' : PublishedSameWeights.claim n = ⟨n, n.family.weights, n.family.proofs⟩ := by cases n <;> rfl
theorem refers (e : (PublishedSameWeights.claim n).reference = (PublishedSameWeights.claim n').reference) : n.family.weights = n'.family.weights ∧ n.number false = n'.number false := by
  rw [twin_eq', twin_eq'] at e; rw [number_eq, number_eq]; exact ⟨e, e⟩
theorem kin (e : n.family.weights = n'.family.weights) : n = n' ∨ n.family.Kin n'.family := by
  cases n <;> cases n' <;> first | exact .inl rfl | (cases e; done) | exact .inr (Fastest.kin ..) | exact .inr (by apply OpenFamily.Sails.kin <;> with_reducible first | exact Bf16.sails | exact Bf16Packed.sails | exact Bf16Classifier.sails | exact Bf168K.sails | exact Bf168KPacked.sails | exact Bf164KClassifier.sails | exact Bf1616K128KTotals.sails | exact Bf1616K128K.sails | exact Bf16Alone.sails | exact Bf168KAlone.sails) | exact .inr ((HiddenBf16.kin ..).1)
theorem repeats (e : n.family.seat = n'.family.seat) : n.family.Repeats n'.family := by
  cases n <;> cases n' <;> first | (cases e; done) | exact fun _ _ _ _ _ e => Fin.ext e ▸ rfl | exact Bf1616K128KTotals.repeats | exact fun _ _ _ _ _ e => (Bf1616K128KTotals.repeats _ _ _ _ _ e.symm).symm
theorem kin' {g} (e : n.family.number g = n'.family.number g) : n = n' ∨ n.family.Kin n'.family := n.kin n' (by cases g; exacts [e, ((n.numbers n').2.1 e).1])
theorem guards (e : n.family.program = n'.family.program) : (n.family.room 0).inputs.Same (n'.family.room 0).inputs true := by
  let first p := (all.find? (·.family.program = p)).getD fastest
  have k (m : Published) : m.family.guardKey = (first m.family.program).family.guardKey := by
    clear e; refine Prod.ext (by revert m; decide +kernel) (Prod.ext (by revert m; decide +kernel) ?_); dsimp only [Entrant.guardKey]; cases m <;> kern
  exact Entrant.same_guard _ _ ((k n).trans (e ▸ (k n').symm))
theorem catalog : Readable.Catalog (fun n : Published => n.family.toRoster) (·.family.card) number together := by
  refine ⟨(·.family.marked), fun n n' => Bool.rec (fun e => (n.kin n' e).imp_right (·.same)) fun e => .inr ⟨n.guards n' e, rfl, rfl⟩, by decide +kernel, fun n n' g e => ?_, by decide +kernel⟩
  · rw [number_eq, number_eq] at e; obtain rfl | k := n.kin' n' e
    exacts [⟨rfl, ⟨rfl, fun _ _ _ _ => rfl⟩, rfl⟩, ⟨congrArg (·.sizes g) k.common.1, (k.named g e).1, (k.named g e).2.2⟩]
theorem rootedLike (e : n.family.weights = n'.family.weights) : n.family.root = n'.family.root ∧ (n.family.room 0).RootedLike (n'.family.room 0) := by
  obtain rfl | k := n.kin n' e; exacts [⟨rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ => rfl⟩, k.common.imp_left (congrArg Pooled.root)]
theorem claimed : let F := n.family; let b := boundOf F.most F.places
    n.claim = ⟨F.spec.inner, F.spec.contents, F.parameters.lengths, b, n.claim.commitments⟩ ∧ b.batches ≤ 2 ^ 15 := by cases n <;> exact ⟨by kern, by decide +kernel⟩
variable (files : AuxiliaryFiles) [x : n.Expands] [x' : n'.Expands]
theorem rules (g) (e : n.family.number g = n'.family.number g) : (n.built files).rule g = (n'.built files).rule g := by
  obtain rfl | k := n.kin' n' e; exacts [rfl, (k.named g e).2.1 ..]
/-- Protocols that run together may share the commitments that their claims number alike. -/
theorem near (e : n.number true = n'.number true) : let b := n.built files; let b' := n'.built files
    Proofs.Extra.Deploy.Near (b.closed.V.rooms.setup 0) (b'.closed.V.rooms.setup 0) b.used b'.used := by
  have l := (catalog.some _ (part := []) nofun).label (fun n : Live => n.1.built files) (n := ⟨n, x⟩) (n' := ⟨n', x'⟩) e; rw [number_eq, number_eq] at e
  exact (n.built files).near _ ((n.kin' n' e).elim (· ▸ rfl) (·.guarded e)) (n.guards n' ((n.numbers n').2.1 e).2) (n.rules n' files true e) l
theorem tails (g) (e : n.number g = n'.number g) : let s := (n.built files).stack g; let s' := (n'.built files).stack g
    max s'.once s'.link * ((n.built files).closed.bound.links + 1) + 2 ≤ s.form.1.1.reach s.form.1.2.2.1 :=
  (n.built files).tails _ g ((n.numbers n').2.2.2.1 g (by rwa [number_eq, number_eq] at e))
end Statements.Published
