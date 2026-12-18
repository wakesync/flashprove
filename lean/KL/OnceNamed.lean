-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceNamed.lean: the name of a batch under keys for batch and one-time files. After KL/PathsNamed. -/
import KL.PathsNamed
import KL.OnceMember
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference ByName
open scoped ENNReal
namespace Paths
variable {Mode Tag W S V : Type}
namespace Outer
variable {modes : Modes (Mode × Tag) W S V} (X : Outer modes) (cs : Commitment × Commitment) (proof : X.Proof)
/-- The whole check of a batch: seals, one-time proofs under their keys, links and the rounds under the key. -/
def ended : Check ((Bytes × (modes.at proof.1).Outcome) × Transcript) := X.front cs proof >>= fun q => (X.inner.key proof.1 (X.own proof.1.1 proof.2.1)).ended cs q.1 q.2
/-- **The name under a key**: the same, unless bytes were sent after the last hash. -/
def name : DeterministicOracleAlgorithm (Option Bytes) := do pure ((← (X.ended cs proof).run).bind fun last => if last.2.pending = [] then some last.2.state else none)
def naming : Naming (X.bitCheck false) := ⟨fun proof : X.Proof => proof.2.2.1.safeguardCommitment, X.name⟩
end Outer
theorem resolved_ended {h : Hash} (P : Protocol W S V) {part} (e : P.safeguard = some part) (links K cs files later) (key : Key P) : let s := (drawString P.randomString).evaluate h
    Check.at h (resolve P links K cs files later >>= fun r => key.ended cs r.1 r.2) = (Check.at h (Once.whole P.model links.model K.1 s cs.1 files.weights later.1 files.names)).bind fun a =>
      (Check.at h (Once.whole part links.safeguard K.2 s cs.2 files.safeguardWeights later.2 files.safeguardNames)).bind fun b =>
        (Check.at h (rest P (fun s o d d' t roots => ending (key.rounds s o d d') t (roots ++ [(key.name, key.shape, key.root)])) s a b files.batch)).map fun x => ((x.2.1, x.2.2.1), x.2.2.2) := by
  have fin {α β : Type} (f : α → β) (x : Option (α × Bytes)) : (finished x).map f = finished (x.map (Prod.map f id)) := by cases x <;> simp [finished]
  simp only [resolve, Key.ended, endedWith, rest, opened, e, Once.whole, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_assoc, Option.map_bind, Function.comp_def, Reading.at_whole, fin, Reading.at_bind,
    Reading.at_liftM, evaluate_bind, Reading.at_pure, Option.map_some, Prod.map, id]
  refine Option.bind_congr fun _ _ => ?_
  rw [Option.bind_comm]
end Paths
namespace Guarded
variable {p : ℕ} [Big p] (T : ServiceTypes) (proof : T.Package → ProofFiles) {I : Type} {S : I → Guarded p} {m : ∀ i, (S i).Mode} {wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))} {front : ℕ} {frame : I → Bytes} {frames : I → Bool → Bytes}
  {fronts} (F : ∀ i, (S i).Formed) (K : OnceKin S frame frames fronts)
theorem underAll_tests (long : ∀ i, front ≤ ((S i).describe (m i)).length) (i j : (I × Seals) × Tag × Bytes) (e : (underAll S m wide front frame frames i).configuration = (underAll S m wide front frame frames j).configuration) :
    (S i.1.1).describe (m i.1.1) = (S j.1.1).describe (m j.1.1) := by
  replace e : ((S i.1.1).describe (m i.1.1)).take front ++ i.2.1.1 ++ ((S i.1.1).describe (m i.1.1)).drop front = ((S j.1.1).describe (m j.1.1)).take front ++ j.2.1.1 ++ ((S j.1.1).describe (m j.1.1)).drop front := e
  obtain ⟨a, b⟩ := List.append_inj e (by simp [long, i.2.1.2, j.2.1.2])
  obtain ⟨a, -⟩ := List.append_inj a (by simp [long])
  exact (List.take_append_drop front _).symm.trans ((congrArg₂ _ a b).trans (List.take_append_drop ..))
include F K
open AnyFiles Function Classical in
theorem underAll_ended (h i tag sealed cs files links) : let u := (S i).unpacked sealed
    Check.at h ((underAll S m wide front frame frames ((i, u.1), tag, u.2)).ended cs files links) = Check.at h (((S i).outer (frames i) front (frame i) T proof).ended cs ((m i, tag), sealed, files, links)) := by
  intro u
  obtain ⟨P, a, a', -⟩ := model_at (m := m) (wide := wide) (front := front) (frame := frame) (frames := frames) h i u.1 tag u.2 (G := K.formed i)
  obtain ⟨Q, b, b', -⟩ := guard_at (m := m) (wide := wide) (front := front) (frame := frame) (frames := frames) h i u.1 tag u.2 (G := K.formed i)
  let s := (drawString (S i).index.pieces).evaluate h
  have takes (own) : (((taggedBy S (i, u.1)).tagged front).at s).Takes (m i, tag) tag.1 own ↔ tag.1.drop 32 = (own.drop 32).take 32 ∧ own.length = 64 + 32 * (S i).indexSizes.2.2 ∧
      readLeaf [1, (S i).indexSizes.2.2 - 1] (own.drop 64) = (S i).indexAt s (m i) ((own.drop 32).take 32) indexAns := by
    rw [((F i).indexAt ..).2, Takes, trueAnswers, ((F i).onceTagged _).rows_pointed]; rfl
  let M := underAll S m wide front frame frames ((i, u.1), tag, u.2); let Y := (S i).outer (frames i) front (frame i) T proof; let Z := ((S i).taggedModes front T proof).at (m i, tag)
  have x := Paths.resolved_ended (h := h) M.protocol.toProtocol rfl M.protocol.links (heldBy M.model M.link (M.onceKey false), heldBy M.guard M.link' (M.onceKey true)) cs files links ⟨indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, u.2.take 32, M.rounds⟩
  have y := Paths.resolved_ended (h := h) Z rfl (((S i).taggedModes front T proof).linked (m i, tag)).links (Y.once (m i) sealed) cs files links (Y.inner.key (m i, tag) (Y.own (m i) sealed))
  refine ((Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => x))).trans (.symm ?_)
  rw [Paths.Outer.ended, Paths.Outer.front, bind_assoc, Check.at_bind]; simp only [bind_assoc]
  refine (congrArg (Option.bind _) (funext fun _ => (Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => y)))).trans ?_
  clear x y
  show (Check.at h ((S i).unseals (frame i) (m i, tag) (sealed.take (S i).ownLength))).bind (fun _ => (Check.at h ((S i).takePacked (frames i) (S i).ownLength sealed)).bind _) = (Check.at h M.front).bind _
  rw [takePacked, Check.at_bind, Check.at_guard, AnyFiles.Member.front, Check.at_bind, show M.takes none = Key.check ⟨indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, frame i, tag.1.take 32, u.2, up (1 / 2 ^ 140)⟩ from rfl]
  by_cases long : sealed.length = (S i).ownLength + (S i).stampLength false + (S i).stampLength true; swap
  · rw [if_neg long, show u.2 = [] from if_neg long]; simp [Key.check, Check.at_bind, Check.at_guard]
  have own : u.2 = sealed.take (S i).ownLength := if_pos long
  rw [if_pos long, Option.bind_some, Check.at_bind, ← own]
  erw [a, b]
  simp only [a', b', unseals, Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => shuffle (a' ..) (b' ..) fun x y => ?_
  split <;> rename_i z
  · have e o d d' : M.rounds s o d d' = (Y.inner.key (m i, tag) u.2).rounds s o d d' := if_pos ((takes _).2 z)
    rw [show Y.own (m i) sealed = u.2 from own.symm]
    rw [Paths.rest_eq, Paths.rest_eq]
    exact congrArg (fun r : Bytes → Bytes × Bytes → Bytes × Bytes → Rounds ℕ (System.Outcome p) => Option.map (fun x => ((x.2.1, x.2.2.1), x.2.2.2)) (Check.at h (Paths.restWith M.configuration [] "batch"
      (fun o d d' t (roots : List (ℕ × TreeShape × Bytes)) => ending (r o d d') t (roots ++ [(indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, u.2.take 32)])) x y files.batch))) (funext₃ e)
  · have e o d d' : M.rounds s o d d' = .reject := if_neg fun k => z ((takes _).1 k)
    exact (congrArg _ (Paths.rest_reject fun o _ _ => congrArg (ending · _ _) (e ..))).trans rfl
/-- **Check, name and reading of the member are those under all keys.** -/
theorem underAll_name (h i tag sealed files links) : let X := (S i).outer (frames i) front (frame i) T proof; let u := (S i).unpacked sealed; let M := underAll S m wide front frame frames ((i, u.1), tag, u.2); let π : X.Proof := ((m i, tag), sealed, files, links)
    (∀ c p o, Check.at h (M.client c p o (files, links)) = Check.at h (X.check false c p o π)) ∧ ∀ cs, (M.name cs (files, links)).evaluate h = (X.name cs π).evaluate h ∧
      ∀ y slot, (M.unveil cs (files, links) y).evaluate h slot = (Check.at h (X.read cs π y)).bind (·.lookup slot) :=
  ⟨(underAll_checks T proof F K h i tag sealed files links).1, fun cs => ⟨(evaluate_bind ..).trans (.trans (congrArg named (underAll_ended T proof F K ..)) (.symm (by rw [Paths.Outer.name, evaluate_bind]; rfl))),
    fun y slot => (congrFun (evaluate_bind ..) slot).trans (congrArg (Option.bind · _) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (underAll_batch T proof F K ..)).trans (Check.at_bind ..).symm)))⟩⟩
end Guarded
end KL
