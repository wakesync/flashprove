-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Emit.Same
import Emit.TwinRoom
import Emit.Guarantee
import Proofs.Bridge.ProgramCalls
import Proofs.Bridge.Names
import Proofs.Bridge.Stated.Labels
import Proofs.Family.Expand
/-! The verifiers are what the hashed texts say, under the labels. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped Classical
namespace Statements.Bridge
open Readable Proofs Proofs.Calls KL.Klv
def labelsOf (k : KL.Klv.Kept) : List Bytes := let f (h : Half) := [h.frame, h.bound, h.indexFrame]; [k.papers.describe, k.papers.indexFrame] ++ f k.papers.model ++ f k.papers.guard
open Surface (textOf)
attribute [local irreducible] readKept writeKept KL.Hash.blake
theorem kept_text {K : Key} {N} (h : K.hashed N) : (textOf K N).kept (labelsOf (K.kept N {})) = some (K.kept N {}) ∧ readKept (textOf K N).batch.toByteArray = some (K.unlabelled N.files N.states) := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  have u := withoutLabels_side false (b false).2; have v := withoutLabels_side true (b true).2
  have x := of_decide_eq_true (b false).1; have y := of_decide_eq_true (b true).1; replace a := of_decide_eq_true a
  simp only [Surface.VerifierText.kept, textOf, forth]
  erw [a, x, y]; refine ⟨?_, rfl⟩
  rw [← withoutLabels_kept]; dsimp only at u v
  generalize K.kept N {} = k at *; generalize Key.unlabelled N.files (K.side false).alone [] = w at *; generalize Key.unlabelled N.files (K.side true).alone [] = s at *
  have m := congrArg (fun k : KL.Klv.Kept => (k.papers.model, k.model, k.link)) u; have g := congrArg (fun k : KL.Klv.Kept => (k.papers.model, k.model, k.link)) v
  have half {h h' : Half} (e : ({ h with frame := [], bound := [], indexFrame := [] } : Half) = { h' with frame := [], bound := [], indexFrame := [] }) : ({ h' with frame := h.frame, bound := h.bound, indexFrame := h.indexFrame } : Half) = h :=
    (congrArg (fun x : Half => ({ x with frame := h.frame, bound := h.bound, indexFrame := h.indexFrame } : Half)) e).symm
  obtain ⟨m, m'⟩ := Prod.mk.inj m; obtain ⟨g, g'⟩ := Prod.mk.inj g; obtain ⟨m₁, m₂⟩ := Prod.mk.inj m'; obtain ⟨g₁, g₂⟩ := Prod.mk.inj g'
  have a := half (h := k.papers.model) (h' := w.papers.model) m; have b := half (h := k.papers.guard) (h' := s.papers.guard) g
  let put (x y : Half) (p q r t) : KL.Klv.Kept := { k with papers := { k.papers with model := x, guard := y }, model := p, link := q, guard := r, guardLink := t }
  show some (put _ _ w.model w.link s.guard s.guardLink) = some (put k.papers.model k.papers.guard k.model k.link k.guard k.guardLink)
  exact congrArg some (by congr 1; exacts [m₁.symm, m₂.symm, g₁.symm, g₂.symm])
theorem digest_eq (K : Key) (files s) : K.digest files s = writtenHash (writeKept (K.unlabelled files s)).toList := by rw [Proofs.Surface.writtenHash_eq, KL.Bridge.hexDigest, forth]; rfl
theorem class_eq' (a : String) : String.ofList ((KL.Says.digest a.toUTF8.toList).map UInt8.toChar) = fileDigest a := by
  have byte (x : UInt8) : [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar] = ([x / 16, x % 16].map fun d => if d < 10 then 48 + d else 87 + d).map UInt8.toChar := by
    have : ∀ n : Fin 256, let x := UInt8.ofFin n; [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar] = ([x / 16, x % 16].map fun d => if d < 10 then 48 + d else 87 + d).map UInt8.toChar := by decide +kernel
    exact this x.toFin
  simp only [← Proofs.Surface.fingerprint_eq, fileDigest, fingerprint, writtenHash, concreteHash, byte, List.map_flatMap]
theorem roster {S : Roster} {given whole claim build other x} (b : S.Built (filesOn given)) (p : ((b.expanded whole).protocol claim).iop.slim.BatchLayout)
    (e : (S.room p.1).written given build other = .ok x) : let P := ((b.expanded whole).protocol claim).iop.slim
    let T := textOf (b.key p.1) ((S.room p.1).labels (filesOn given) (b.key p.1)); ((P.weights.proofLabel.drop 64).take 64 = writtenHash T.weights ∧ (P.safeguard.proofLabel.drop 64).take 64 = writtenHash T.safeguard) ∧
      (∃ I ∈ P.index p, (I.label.drop 64).take 64 = writtenHash T.batch) ∧
      (∃ k ∈ T.kept (P.labels p), verifierOf S.room (filesOn given) false p.1 = Closed.runKeyed k false) ∧
      Surface.textInterpreter.classDigest T = fileDigest (S.room p.1).text := by
  obtain ⟨K, k, ⟨-, h, u, v⟩, -⟩ := Room.emitted_named (a := x.1) (t := x.2) e
  cases (b.expands p.1).symm.trans k
  intro P T
  let N i := (S.room i).labels (filesOn given) (b.key i)
  have m := (b.alike p.1).2.programs
  have index : (P.index p).map (·.label) = some (N p.1).batchIndexLabel := by
    have k {n} (f : Fin n → Option PublicIndex) (g : Fin n → PublicIndex) (e : ∀ i, f i = some (g i)) (i : Fin n) : (List.ofFn f).reduceOption[i.1]? = f i := by
      rw [funext e, show (List.ofFn fun i => some (g i)) = (List.ofFn g).map some from (List.map_ofFn ..).symm, List.reduceOption, List.filterMap_map]; simp
    exact congrArg _ (k _ _ (fun _ => rfl) p.1)
  have f g : (((b.key p.1).side g).commit.index.elim [] fun _ => (N p.1).indexLabel g) = ((b.key 0).side g).commit.index.elim [] fun _ => (N 0).indexLabel g := by
    have {K : Key} {N : Labels} : (if (K.side g).commit.index.isSome then N.indexLabel g else []) = (K.side g).commit.index.elim [] fun _ => N.indexLabel g := by cases (K.side g).commit.index <;> rfl
    rw [← this, ← this]; cases g; exacts [congrArg (·.indexFrame) m.1, congrArg (·.indexFrame) m.2.1]
  have a : (N p.1).proofLabel false = (N 0).proofLabel false := congrArg (·.bound) m.1
  have a' : (N p.1).proofLabel true = (N 0).proofLabel true := congrArg (·.bound) m.2.1
  have l : P.labels p = labelsOf ((b.key p.1).kept (N p.1) {}) := by
    have c : (N p.1).label false = (N 0).label false := congrArg (·.frame) m.1
    have c' : (N p.1).label true = (N 0).label true := congrArg (·.frame) m.2.1
    have one {K : Key} {N : Labels} g : (if (K.side g).commit.index.isSome then N.indexLabel g else []) = (K.side g).commit.index.elim [] fun _ => N.indexLabel g := by cases (K.side g).commit.index <;> rfl
    have two {C : Committed} {x : Bytes} (u : Bytes → PublicIndex) (v : ∀ y, (u y).label = y) : ((if C.commit.index.isSome then some x else none).map u).elim [] (·.label) = C.commit.index.elim [] fun _ => x := by cases C.commit.index; exacts [rfl, v _]
    refine .trans (b := [(N p.1).batchLabel, (N p.1).batchIndexLabel, (N 0).label false, (N 0).proofLabel false, ((b.key 0).side false).commit.index.elim [] fun _ => (N 0).indexLabel false,
      (N 0).label true, (N 0).proofLabel true, ((b.key 0).side true).commit.index.elim [] fun _ => (N 0).indexLabel true]) ?_ (by rw [← f, ← f, ← a, ← a', ← c, ← c', ← one, ← one]; rfl)
    unfold Surface.HolographicIOP.labels; dsimp only
    rw [show (P.index p).elim [] (·.label) = ((P.index p).map (·.label)).getD [] by cases P.index p <;> rfl, index]
    exact congrArg₂ (fun a b => [_, _, _, _, a, _, _, b]) (two (C := (b.key 0).weights) _ fun _ => rfl) (two (C := (b.key 0).safeguard) _ fun _ => rfl)
  have z := kept_text h
  refine ⟨⟨?_, ?_⟩, ?_, ⟨_, l ▸ z.1, ?_⟩, ?_⟩
  · exact (congrArg (fun x : Bytes => (x.drop 64).take 64) a.symm).trans ((v false).trans (digest_eq ..))
  · exact (congrArg (fun x : Bytes => (x.drop 64).take 64) a'.symm).trans ((v true).trans (digest_eq ..))
  · obtain ⟨I, y, w⟩ := Option.map_eq_some_iff.1 index; exact ⟨I, y, w ▸ u.trans (digest_eq ..)⟩
  · funext layout key C π rs xs; unfold verifierOf; dsimp only
    erw [show Fin.ofNat (S.last + 1) p.1.1 = p.1 from Fin.ext (Nat.mod_eq_of_lt p.1.2), b.expands, decide_eq_true (Nat.le_of_lt_succ p.1.2)]
  · unfold Surface.textInterpreter; dsimp only [T]; rw [z.2]; exact class_eq' _
theorem twinned {r : Room} {given claim build other a t} (x : ExpandedTwin r (filesOn given)) (e : r.written given build other = .ok (a, some t)) : let P := (x.protocol claim).iop.slim
    ∀ p, let T := textOf x.key x.labels; ((P.weights.proofLabel.drop 64).take 64 = writtenHash T.weights ∧ (P.safeguard.proofLabel.drop 64).take 64 = writtenHash T.safeguard) ∧
      ((P.batchLabel p).drop 0).take 64 = writtenHash T.batch ∧ ∃ k ∈ T.kept (P.labels p), twinVerifierOf r (filesOn given) false = ClosedTwin.runTwinKeyed k false := by
  obtain ⟨K, k, -, y⟩ := Room.emitted_named e
  obtain ⟨R, m, J, j, -, h, u, v⟩ := y t rfl
  have w := Room.twinning_ok m k j
  obtain ⟨key, N, ex, _, _⟩ := x; cases ex.symm.trans w
  intro P p T
  have l : P.labels p = labelsOf (J.kept (r.twinLabels (filesOn given) R K J) {}) := by
    have two {C : Committed} {x : Bytes} (u : Bytes → PublicIndex) (v : ∀ y, (u y).label = y) : ((if C.commit.index.isSome then some x else none).map u).elim [] (·.label) = if C.commit.index.isSome then x else [] := by cases C.commit.index; exacts [rfl, v _]
    unfold Surface.HolographicIOP.labels labelsOf; dsimp only
    exact congrArg₂ (fun a b => [_, [], _, _, a, _, _, b]) (two _ fun _ => rfl) (two _ fun _ => rfl)
  refine ⟨⟨(v false).trans (digest_eq ..), (v true).trans (digest_eq ..)⟩, u.trans (digest_eq ..), _, l ▸ (kept_text h).1, ?_⟩
  funext C M q π o; unfold twinVerifierOf; rw [w]; rfl
end Statements.Bridge
open Statements Statements.Bridge Readable Proofs in
attribute [local irreducible] KL.Klv.readKept KL.Klv.writeKept KL.Hash.blake Closed.runKeyed ClosedTwin.runTwinKeyed Room.written Room.key concreteHash in
theorem Bridge.labelsContainVerifierDigests : delta% Statements.Surface.New.labelsContainVerifierDigests := by
  intro files n build digit digits Holds Names
  let m := n.old
  refine ⟨?_, ?_⟩
  · have e : (Surface.publishedProtocols files n).iop = (((m.built files).expanded (m ∉ Published.restricted)).protocol m.claim).iop.slim :=
      congrArg (fun P : ExplicitProtocol _ => P.iop.slim) ((dif_pos (inferInstance : m.Expands)).trans (m.protocol_eq files _))
    have v : explicitSlotVerifier files m = verifierOf m.family.room files.circuits := by unfold explicitSlotVerifier; rw [m.rooms_eq]
    intro protocol; rw [show protocol.iop = _ from e]; intro P p i
    have r : (List.ofFn m.rooms.2)[i]? = some (m.family.room p.1) := by rw [m.rooms_eq]; exact List.getElem?_ofFn.trans (dif_pos p.1.2)
    have s : (Surface.verifierProgram files n build).classText i = (m.family.room p.1).text := congrArg (·.elim "" (·.text)) r
    have s' : (Surface.verifierProgram files n build).text i = Surface.textOf ((m.built files).key p.1) ((m.family.room p.1).labels files.circuits ((m.built files).key p.1)) := by
      unfold Surface.verifierProgram; dsimp only; erw [r, Option.bind_some, (m.built files).expands p.1]; rfl
    refine ⟨?_, fun made => ?_⟩
    · let c := (m.built files).closed
      obtain ⟨code, rest, a, -, text⟩ := Extra.SpecDigest.parts (KL.Dsl.ok_of (c.ties p.1).whole.1)
      exact ⟨code, (congrArg printText m.definition_eq).trans (congrArg Except.toOption a), rest, s.trans text⟩
    have : ∃ x, (m.family.room p.1).written files FV.Note.mark FV.Note.twinMark = .ok x := by
      obtain ⟨_, _, _, u, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, u, -⟩ := made
      · unfold firstFile at u; erw [r] at u; obtain ⟨x, z, -⟩ := Option.map_eq_some_iff.1 u; exact ⟨x, ok_of z⟩
      · unfold bytecode at u; erw [r] at u; rw [Option.bind_some] at u; obtain ⟨x, z, -⟩ := Option.bind_eq_some_iff.1 u; exact ⟨x, ok_of z⟩
    obtain ⟨x, w⟩ := this
    obtain ⟨a, b, ⟨k, c, d⟩, z⟩ := roster (m.built files) p w
    erw [s, s']
    refine ⟨a, b, ?_, z⟩
    funext layout key C C' π rs xs
    unfold Surface.explicitVerifier Surface.textInterpreter; dsimp only; erw [v, d, Option.mem_def.1 c]
  · intro P p made
    have : ∃ a t, (m.rooms.2 0).written files FV.Note.mark FV.Note.twinMark = .ok (a, some t) := by
      obtain ⟨_, _, ⟨a, _⟩, u, t, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, u, -⟩ := made
      · exact ⟨a, t, ok_of u⟩
      · obtain ⟨⟨a, t⟩, z, y⟩ := Option.bind_eq_some_iff.1 u
        cases t; · cases y
        exact ⟨a, _, ok_of z⟩
    obtain ⟨a, t, w⟩ := this
    have e : P = ((m.expandedTwin files).protocol m.claim).iop.slim := congrArg (fun P : ExplicitSameWeights => P.iop.slim) (dif_pos (inferInstance : m.Expands))
    clear made; clear_value P; subst e
    obtain ⟨a, b, k, c, d⟩ := twinned (m.expandedTwin files) w p
    have s : (Surface.verifierProgram files n build).sameWeightsText = Surface.textOf (m.expandedTwin files).key (m.expandedTwin files).labels := by
      unfold Surface.verifierProgram; dsimp only; erw [(m.expandedTwin files).expands]; rfl
    erw [s]
    refine ⟨a, b, ?_⟩
    funext C M r π part
    unfold Surface.sameWeightsVerifier Surface.textInterpreter; dsimp only; erw [Option.mem_def.1 c]; exact congrFun (congrFun (congrFun (congrFun (congrFun d _) _) _) _) _
