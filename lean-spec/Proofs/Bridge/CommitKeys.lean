-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Labels
import Proofs.Family.PublishedGamesSlots
import Proofs.Bridge.Protocols
import Proofs.Bridge.Stated.CommitKeys
import Proofs.Extra.LabelChecks
import Proofs.Family.Expand
import Proofs.Family.Published
/-! Protocols on one commitment run the same one-time programs under the same labels. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped Classical
open Statements Readable Proofs Proofs.Extra.Labels
open KL.Bridge (movesOf)
theorem Readable.Suite.quiet_kinds {s : Suite} (q : s.Quiet) (g k) : KL.Bridge.drawnKinds k (movesOf (s.first.half g)) = [] := by
  have := q.1
  simp only [KL.Klv.Papers.onceDrawn, KL.Bridge.drawnKinds, List.flatMap_eq_nil_iff, List.forall_mem_map, List.mem_eraseDups, reduceCtorEq] at this
  refine List.map_eq_nil_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun x m => this x ?_)
  obtain ⟨l, u, w⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 m)
  exact List.mem_flatMap.2 ⟨l, .tail _ (by cases g; exacts [List.mem_append_left _ u, List.mem_append_right _ u]), w⟩
theorem Readable.Roster.Built.views {S S' : Roster} {files g} (b : S.Built files) (b' : S'.Built files) (q : b.suite.Quiet) (s : b.suite.first.Shares b'.suite.first g)
    (l : b.suite.first.labels.label g = b'.suite.first.labels.label g ∧ commitmentForm b.suite.first.files.schedules g = commitmentForm b'.suite.first.files.schedules g)
    (e : (S.room 0).number g = (S'.room 0).number g ∧ (S.room 0).file g = (S'.room 0).file g) : view (b.closed.V.format g).encoding = view (b'.closed.V.format g).encoding := by
  have o := Room.once_eq (files := files) e.1 e.2 s.1.1
  let two (N : Labels) := (N.proofLabel g, N.indexLabel g)
  have h := s.half (Prod.ext l.1 ((congrArg two (b.laid.2 0).2).trans (o.trans (congrArg two (b'.laid.2 0).2).symm)))
  have u {S : Roster} (b : S.Built files) : KL.CommitKey.Unfed b.suite.first.files.schedules := by
    have := KL.Final.Proof.unfed (b.suite.parsed.rooms.setup 0); rwa [show (b.suite.parsed.rooms.setup 0).schedules = _ from congrArg (·.schedules) (b.suite.whole 0)] at this
  have half (T) : halfOf T g = KL.Bridge.Tie.halfAt T g := by cases g <;> rfl
  have spare {T T'} (e : commitmentForm T g = commitmentForm T' g) : (bif g then T.index.spare else 0) = bif g then T'.index.spare else 0 := by
    cases g; exacts [rfl, congrArg (·.2.elim 0 (·.2.2)) e]
  have f := format_eq (u b) (u b') g ((half _).trans (h.trans (half _).symm)) (by rw [half]; exact (Suite.quiet_kinds q g _).trans (Suite.quiet_kinds q g _).symm) (spare l.2)
  have k (c : Closed) : view (c.V.format g).encoding = view (formatOf (c.V.contents 0).schedules g ⊤).encoding := by cases g <;> rfl
  rw [k, k]; exact congrArg (fun F : _ → CommitmentFormat => view (F ⊤).encoding) f
namespace Statements.Published
theorem numbered : ∀ n n' : Published, ∀ g, n.number g = n'.number g → (n.family.room 0).number g = (n'.family.room 0).number g ∧ (n.family.room 0).file g = (n'.family.room 0).file g := by decide +kernel
variable (n n' : Published) (files : AuxiliaryFiles) [x : n.Expands] [x' : n'.Expands]
theorem views (g) (e : n.number g = n'.number g) : view ((n.built files).closed.V.format g).encoding = view ((n'.built files).closed.V.format g).encoding := by
  have e' := e; rw [number_eq, number_eq] at e'
  obtain rfl | k := n.kin' n' e'; · rfl
  have same : (n.family.room 0).inputs.Same (n'.family.room 0).inputs g := by cases g; exacts [k.same.1, n.guards n' ((n.numbers n').2.1 e').2]
  have some : ((n.built files).rule g).isSome ∧ ((n'.built files).rule g).isSome := by
    cases g; exacts [⟨by rw [Roster.Built.rule, if_pos k.same.2.1]; rfl, by rw [Roster.Built.rule, if_pos k.same.2.2]; rfl⟩, ⟨rfl, rfl⟩]
  have l := ((catalog.some _ (part := []) nofun).named (fun n : Live => n.1.built files) (n := ⟨n, x⟩) (n' := ⟨n', x'⟩) (g := g) (congrArg (·.sizes g) k.common.1)).2 (k.named g e').1
  exact (n.built files).views (n'.built files) (n.family.formed x.keys files.circuits).1.1
    (((n.built files).laid.1.shares (n'.built files).laid.1 same some).2 (n.rules n' files g e')) ⟨l.1, l.2.1⟩ (numbered n n' g e)
end Statements.Published
theorem Statements.Bridge.commitKeys {P : HolographicProtocol} (h) : let k := P.slim.generateKeys.evaluate h
    k.modelKey = (P.weights.indexer.evaluate (ruledHash h)).key ∧ k.constraintsKey = (P.safeguard.indexer.evaluate (ruledHash h)).key := by
  simp only [Surface.HolographicIOP.generateKeys, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; exact ⟨rfl, rfl⟩
theorem Proofs.Closed.agree {c c' : Closed} (h) : let P := c.separated.iop; let P' := c'.separated.iop; let k := P.slim.generateKeys.evaluate h; let k' := P'.slim.generateKeys.evaluate h
    (view (c.V.format false).encoding = view (c'.V.format false).encoding → k.modelKey = k'.modelKey ∧ ∀ l key cm π, (P.weights.verify false l P.drawString key cm π).evaluate h = (P'.weights.verify false l P'.drawString key cm π).evaluate h) ∧
    (view (c.V.format true).encoding = view (c'.V.format true).encoding → k.constraintsKey = k'.constraintsKey ∧ ∀ l key cm π, (P.safeguard.verify true l P.drawString key cm π).evaluate h = (P'.safeguard.verify true l P'.drawString key cm π).evaluate h) := by
  have a := c'.makesKeys.2.2
  have e (c : Closed) : c.separated.iop = c.V.iop := (congrArg (·.iop) c.separated_eq).trans (Core.Honest.own_iop c.V)
  intro P P' k k'; simp only [k, k', Bridge.commitKeys, P, P']; rw [e] at a; rw [e, e]
  refine ⟨fun v => ?_, fun v => ?_⟩ <;> obtain ⟨x, -, y⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using of_view v
  · exact ⟨congrArg (fun v : DeterministicAlgorithm CommittedIndex => (v.evaluate (ruledHash h)).key) x, fun l key cm π => (congrArg (fun v => DeterministicAlgorithm.evaluate h (v false l c.V.iop.drawString key cm π)) y).trans (a ..).1⟩
  · exact ⟨congrArg (fun v : DeterministicAlgorithm CommittedIndex => (v.evaluate (ruledHash h)).key) x, fun l key cm π => (congrArg (fun v => DeterministicAlgorithm.evaluate h (v true l c.V.iop.drawString key cm π)) y).trans (a ..).2⟩
theorem Bridge.sharedCommitmentsHaveOneCommitKey : delta% Surface.New.sharedCommitmentsHaveOneCommitKey := by
  intro files n n' h
  have k {P P' Q Q' : HolographicProtocol} (e : P = Q) (e' : P' = Q') {φ : HolographicProtocol → HolographicProtocol → Prop} (k : φ Q Q') : φ P P' := e ▸ e' ▸ k
  have a := Closed.agree (c := (n.old.built files).closed) (c' := (n'.old.built files).closed) h
  rw [← n.old.iop_eq files, ← n'.old.iop_eq files] at a
  have two {P P' : HolographicProtocol} {A A'} {S : Encoding A} {S' : Encoding A'} (r : Surface.Role) (k : ∀ l key cm π, (S.verify r.flag l P.drawString key cm π).evaluate h = (S'.verify r.flag l P'.drawString key cm π).evaluate h) (key first cm π) :
      ((P.slim.commitmentScheme (S.as r) id).verify key cm π).evaluate h = ((P'.slim.commitmentScheme (S'.as r) id).verify key cm π).evaluate h ∧
      ((P.slim.commitmentScheme (S.as r) id).links key first cm π).evaluate h = ((P'.slim.commitmentScheme (S'.as r) id).links key first cm π).evaluate h := by
    obtain ⟨_, _⟩ := first; obtain ⟨_, _⟩ := cm
    simp only [Surface.HolographicIOP.commitmentScheme, Bridge.verify_as, DeterministicAlgorithm.evaluate_bind, k, and_self]
  exact ⟨fun e => (a.1 (n.old.views n'.old files false (Surface.ProtocolName.weights_iff.1 e))).imp_right (two .weights), fun e => (a.2 (n.old.views n'.old files true (Surface.ProtocolName.safeguard_iff.1 e))).imp_right (two .safeguard)⟩
theorem Bridge.commitmentFixesCommitKeyLabel : delta% Surface.New.commitmentFixesCommitKeyLabel := Statements.Bridge.label_new Bridged.commitmentFixesCommitKeyLabel
