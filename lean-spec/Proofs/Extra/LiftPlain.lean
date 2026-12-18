-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedSetNode
import Proofs.Core.SharedTree

/-! The compiler's simulator without links as a program that sets its seals, and provers with a state whose proofs hold all openings. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Plain
section
open FlashProve FlashProve.Compiler FlashProve.Compiler.Star VerifiableInference Prob Posting Extending Function Counted Node
open Ride hiding run_map
local notation "Table" => VerifiableInference.Table
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report : Type} (A : Node Report) {most : ℕ}

abbrev face := proofsOnly A.T.Mode (List ProofFiles) Report
def strip (f : A.face.BatchFile) : (face A).BatchFile := (f.bind (·.getLeft?)).getD (CodeToy.Argument.noFiles, [], default)
abbrev upTo (t : ℕ) : List Served := List.replicate (t + 1) .batch

/-- Node.program, which makes no link and counts nothing. -/
def program : Program (face A) (List Bool × List ℕ) (List Report) where
  State := Table × A.core.Kept × List (Draft (Σ m, (A.protocol m).Outcome) × Option (List Bytes))
  laid := (·.1)
  start := A.core.start.bind fun y => .done (y.1, y.2.1, fun _ => none, y.2.2, [])
  batch σ m l a := (A.turn ([], σ.2) (some m) l (some a)).bind fun y => .done (strip A y.1.1, fun i => (y.1.2.1 i).getD default, programAll σ.1 y.2, y.1.2.2.2)
  part σ t _ b := (A.bitCheck (upTo t, σ.2) t (some b)).bind fun y => .done (y.1.1, programAll σ.1 y.2, y.1.2.2)

abbrev linking (T : Table) : ServiceSimulator (face A) (List Bool × List ℕ) (List Report) := (A.honest.linkingSimulator A.later T).toServiceSimulator

theorem unlinked (T leak limits) (run : Run (face A) limits) : run.ideal (linking A T) leak = run.ideal (A.honest.simulator T) leak := by
  refine Given.experiment_map ((A.honest.simulator T).world leak _) ((linking A T).world leak _) (fun σ => ((σ.1.1, (none, σ.1.2.1), σ.1.2.2), σ.2)) ?_ rfl (fun σ y => ?_) (fun σ b => ?_) (fun σ i _ => ?_) ..
  · simp only [ServiceSimulator.world, linking, Honest.simulator, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Honest.linkingDrafter, Drafter.linking, bind, pure, PMF.map_bind, PMF.pure_map, PMF.map_comp]
    erw [answeredBy_map', PMF.bind_map]; rfl
  · exact (PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans (PMF.map_comp ..)))
  · simp only [ServiceSimulator.world, linking, Honest.simulator, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    rfl
  · obtain ⟨⟨T, r, d⟩, l⟩ := σ
    simp only [ServiceSimulator.world]
    cases l[i]?; · exact Eq.symm (PMF.pure_map ..)
    simp only [linking, Honest.simulator, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator]
    rcases d[i]? with _ | ⟨draft, _ | files⟩ <;> simp only [bind, pure, PMF.map_bind, PMF.pure_map] <;> rfl

theorem at_upTo (t) : batchAt (upTo t) t = some t := by simp [batchAt]

variable {A} (room : 0 < A.budget.batches)
include room in
theorem batch_eq (U T σ m l a) : (linking A U).batch (T, σ) m l a = ((A.turn ([], σ) (some m) l (some a)).answeredBy VerifiableInference.Table.answer T).map fun z =>
    (strip A z.1.1.1, fun i => (z.1.1.2.1 i).getD default, programAll z.2 z.1.2, z.1.1.2.2.2) := by
  refine .trans ?_ ((congrArg (PMF.map fun y => (strip A y.1, fun i => (y.2.1 i).getD default, y.2.2.2)) (turn_eq A ([], σ) T (some m) l (some a))).trans (PMF.map_comp ..))
  simp only [Node.simulator, LinkingSimulator.within]
  rw [if_pos (by exact room)]
  simp only [bind, pure, PMF.map_bind, PMF.pure_map]
  exact (PMF.bind_pure _).symm
theorem part_eq (U T σ t b) : (linking A U).part (T, σ) t () b = ((A.bitCheck (upTo t, σ) t (some b)).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1.1, programAll z.2 z.1.2, z.1.1.2.2) := by
  refine .trans ?_ ((congrArg (PMF.map fun y => (y.1, y.2.2)) (bitCheck_eq A (upTo t, σ) T t (some b))).trans (PMF.map_comp ..))
  simp only [Node.simulator, LinkingSimulator.within, at_upTo, PMF.map_comp]
  exact (PMF.map_id _).symm

variable (good : A.Salted most)
include room good
set_option maxHeartbeats 800000 in
open Star.At in
theorem near [Star.At.Given] {admits b q p} (told : VerifiableInference.Batch A.T.Mode → (List Bool × List ℕ) × List Report) (run : Run (face A) ⟨admits, b, q, p⟩) (E) :
    eventProbability (run.ideal (linking A table) fun b => .pure (told b)) E ≤
    eventProbability (run.ideal ((program A).simulatorFrom table) fun b => .pure (told b)) E + (4 * most * b * (q + size) : ℕ) * (1 / 2 ^ 256) := by
  generalize e : ((q + size : ℕ) * (((2 * most : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) : ℝ≥0∞) = δ
  have pay {Z : List BitString} {k n n' m : ℕ} (few : Z.length + k ≤ q + size) (le : n' + m ≤ n) : n' * δ + Z.length * ((m * (2 * most) : ℕ) * (1 / 2 ^ 256)) ≤ n * δ := by
    refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)
    rw [Nat.cast_add, add_mul, Nat.cast_mul m, mul_assoc, mul_left_comm, ← e]
    gcongr; omega
  have swap {α β : Type} {a a' : PMF α} {b b' : PMF β} {R c} (u : a = a') (v : b = b') (k : Lift a' b' R c) : Lift a b R c := u ▸ v ▸ k
  refine Along.experiment (W := (linking A table).world (fun b => PMF.pure (told b)) run.batchCount) (W' := ((program A).simulatorFrom table).world (fun b => PMF.pure (told b)) run.batchCount)
    (R := fun k n c σ σ' => σ = ((onTop σ'.1.1.1 σ'.1.2, σ'.1.1.2), σ'.2) ∧ (∀ y, σ'.1.1.1 y ≠ none → Seal y) ∧
    ∃ Z : List BitString, Z.length + n ≤ q + size ∧ (∀ y, Seal y → σ'.1.2 y ≠ none → y ∈ Z) ∧ ((shut (A := A) ([], σ'.1.1.2) + 2 * k : ℕ) : ℝ≥0∞) * δ ≤ c) run ⟨fun _ => rfl, ?_, ?_, ?_⟩ ?_ E
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y ⟨rfl, only, Z, few, known, le⟩
    refine swap (a' := (PMF.uniformOfFintype Digest).map fun w => ((onTop L T y).getD w, ((onTop L T).program (y, w), σ), l)) ((PMF.map_comp ..).trans (PMF.map_comp ..))
      (b' := ((ask (L y) y (L, σ)).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1, (z.1.2, z.2), l)) (by exact PMF.map_comp ..) ?_
    cases u : L y with
    | some d =>
      refine swap rfl ((PMF.pure_map ..).trans (PMF.map_const (PMF.uniformOfFintype Digest) _).symm) ?_
      have v : onTop L T y = some d := by simp [onTop, u]
      refine .maps fun w _ => ⟨congrArg (Option.getD · _) v, congrArg (fun T => ((T, _), _)) (funext fun z => ?_), only, Z, by omega, known, le⟩
      show (onTop L T z).or _ = onTop L T z
      split; exacts [by simp_all, Option.or_none]
    | none =>
      refine swap rfl ((PMF.map_bind ..).trans (PMF.bind_map ..)) (.both fun w _ => swap rfl (PMF.pure_map ..) ?_)
      refine .pure ⟨congrArg (Option.getD · _) (show onTop L T y = T y by simp [onTop, u]), congrArg (fun T => ((T, _), _)) (over_program u w), only, y :: Z, by simp; omega, fun z s v => ?_, le⟩
      by_cases c : z = y; · exact c ▸ .head _
      exact .tail _ (known z s fun n => v ((congrArg (Option.or · _) n).trans (if_neg c)))
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y - ⟨rfl, only, Z, few, known, le⟩
    refine swap ((world_batch ..).trans ((congrArg (PMF.map _) (batch_eq room _ _ σ _ _ _)).trans (PMF.map_comp ..)))
      ((world_batch ..).trans ((congrArg (PMF.map _) ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))).trans (PMF.map_comp ..))) ?_
    let f (z : A.face.BatchFile × (ℕ → A.face.Package) × A.Own) : Shown (face A) := (y.mode, strip A z.1, y.corrupted.zipIdx.map fun member => (member.1, (z.2.1 member.2).getD default))
    refine .mono (Lays.lift (good.turn ([], σ) (some y.mode) y.corrupted (some (told y).1)) only known (c := (shut (A := A) ([], σ) + 1 + 2 * k : ℕ) * δ) (F := fun z T => (f z, (T, z.2.2.2), l ++ [(told y).2])) (G := fun z L T => (f z, ((L, z.2.2.2), T), l ++ [(told y).2]))
      fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr; exact u⟩) (le_trans ?_ le)
    exact Nat.one_mul (2 * most) ▸ pay few (by dsimp only; omega)
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ t ⟨⟩ ⟨rfl, only, Z, few, known, le⟩
    simp only [ServiceSimulator.world]
    cases l[t]? with
    | none => exact .pure ⟨rfl, rfl, only, Z, few, known, le⟩
    | some later =>
      obtain ⟨m, lays⟩ := (good.bitCheck (upTo t, σ) t (some later)).1
      obtain ⟨z, mem⟩ := ((A.bitCheck (upTo t, σ) t (some later)).run default).support_nonempty
      have : m ≤ shut (A := A) ([], σ) := le_add_self.trans (lays.few _ z mem).1
      refine swap ((congrArg (PMF.map _) (part_eq _ _ σ _ _)).trans (PMF.map_comp ..))
        ((congrArg (PMF.map _) ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)) ?_
      exact .mono (Lays.lift lays only known (c := (shut (A := A) ([], σ) - m + 2 * k : ℕ) * δ) (F := fun x T => (x.1, (T, x.2.2), l)) (G := fun x L T => (x.1, ((L, x.2.2), T), l))
        fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr; exact Nat.le_sub_of_add_le u⟩) (le_trans (pay few (by dsimp only; omega)) le)
  refine swap (a' := (A.core.start.answeredBy VerifiableInference.Table.answer table).map fun z => (z.1.1, z.1.2.1, (z.2, z.1.2.2, []), [])) (by exact PMF.map_comp ..)
    ((PMF.map_comp ..).trans ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))) ?_
  refine .maps fun z m => ⟨rfl, rfl, rfl, fun _ c => absurd rfl c, _, by rw [List.length_map, Nat.add_comm], fun y s c => held.1 ((over_answered (L := fun _ => none) (fun _ c => absurd rfl c) _ _ (asks_map _ (asks_unasked _))).2 z m y s ▸ c), ?_⟩
  have : run.batchCount ≤ b := run.few
  rw [← e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  exact_mod_cast (show (0 + 2 * run.batchCount) * (q + size) * (2 * most) ≤ _ by nlinarith [Nat.mul_le_mul_right ((q + size) * most) this])

/-- **Hidden by the simulator without links, so close to the program.** -/
theorem close {l : QueryLog} {s leak ε} {limits : Limits _} (sure : ∀ b, ∃ x, leak b = .pure x) (k : Given.Hidden l (A.honest.simulator (l.lookup ·)) s leak limits ε) :
    Given.Close l ((program A).simulatorFrom (l.lookup ·)) s leak limits (ε + (4 * most * limits.batches * (limits.queries + l.length) : ℕ) * (1 / 2 ^ 256)) := fun run => by
  choose told e using sure; obtain rfl : leak = _ := funext e
  let _ : Star.At.Given := ⟨l⟩
  refine (Extending.triangle _ _ _).trans (add_le_add (k run).1 (iSup_le fun E => (max_comm ..).trans_le ((le_iSup _ E).trans (Derived.distance_le fun E => ?_))))
  exact (congrArg (eventProbability · E) (unlinked A _ _ _ run)).symm.trans_le (near room good told run E)
end

open VerifiableInference FlashProve FlashProve.Compiler Posting Proofs.Core.At
open Statements (InstanceVerifier InstanceView StatefulProver StatefulSimulator)
open Proofs.Wrapper (Lift bind_is pure_is srcAtHash)
variable {I : Interface} {Keys K X W Pf A B : Type} (L : Plan I K X W Pf A I.Part B) (ask : I.Ask) (G : Star.Program I A B)

abbrev whole (p : I.Part) (_ : ℕ) : Option I.Part := some p

variable (Keys) in
/-- It makes each batch and its openings at once. -/
def simulator : StatefulSimulator Keys K X Pf where
  State := L.M × ℕ × G.State
  start _ := .ofSrc (G.start.bind fun x => .done ((L.begin x.1 x.2.1).1, (L.begin x.1 x.2.1).2, 0, x.2.2))
  programmed σ := G.laid σ.2.2
  simulateProof σ x := .ofSrc <| (G.batch σ.2.2 (L.mode x) (L.corrupted x) (L.told x)).bind fun y =>
    let s : Shown I := (L.mode x, y.1, (L.corrupted x).zipIdx.map fun member => (member.1, y.2.1 member.2))
    (G.part y.2.2 σ.2.1 ask (L.bits x 0)).bind fun p => (Star.ask (G.laid p.2 (L.input s)) (L.input s) p.2).bind fun d =>
      .done (L.answer σ.1 x s d.1 (only (L.slots x) fun slot => p.1.bind (whole · slot)), σ.1, σ.2.1 + 1, d.2)

/-- All that the simulator is told is public. -/
def Told (leak : Batch I.Mode → PMF (A × B)) (x : X) (u : W) : Prop :=
  (L.batch x u).mode = L.mode x ∧ (L.batch x u).corrupted = L.corrupted x ∧ leak (L.batch x u) = PMF.pure (L.told x, L.bits x 0)

theorem whole_ideal {E : InstanceView K X Pf → Option (X × W)} {m leak count h} (shown : ∀ v, ∀ x ∈ E v, Told L leak x.1 x.2) : ∀ (V : InstanceVerifier X Pf) n v σ (kept : List B),
    kept.length = v.proofs.length → (L.whole ask whole E m V n v).out ((G.at h).world leak count) n (σ, kept) =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun σ q => PMF.pure (((simulator Keys L ask G).programmed σ q).getD (h q), σ)) (fun σ x _ => ((simulator Keys L ask G).simulateProof σ x).run h) E n v (m, kept.length, σ)
  | .stop, _, _, _, _, _ | .requestProof _, 0, _, _, _, _ => by simp only [InstanceVerifier.steps]; rfl
  | .query x next, _, _, _, _, l => by
    simp only [InstanceVerifier.steps]
    exact (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans (Eq.symm ((PMF.pure_bind ..).trans (whole_ideal shown (next _) _ _ _ _ (by exact l)).symm)))
  | .sample _ next, _, _, _, _, l => by
    simp only [InstanceVerifier.steps]; exact congrArg (PMF.bind _) (funext fun d => whole_ideal shown (next _) _ _ _ _ (by exact l))
  | .requestProof next, n + 1, v, σ, kept, l => by
    rw [Plan.whole, InstanceVerifier.steps]
    rcases e : E v with _ | ⟨x, u⟩; · rfl
    obtain ⟨a, b, c⟩ := shown v _ e
    dsimp only at a b c
    have rest y π := whole_ideal (m := m) (count := count) (h := h) shown (next x π) n (more v x π) y (kept ++ [L.bits x 0]) (by simp [l])
    simp only [List.length_append, List.length_singleton, Option.elim_some, Tree.out, ServiceSimulator.world, bind_is, pure_is, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def, a, b, c, ← l, List.getElem?_concat_length] at rest ⊢
    refine Eq.symm ((congrArg (PMF.bind · _) ((Plan.run_ofSrc ..).trans (Ride.run_bind ..))).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => ?_))))
    refine (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun p => ?_)))
    refine (congrArg (PMF.bind · _) ((Ride.run_map ..).trans ((congrArg _ (Star.run_ask ..)).trans (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_)
    exact Eq.symm ((PMF.pure_bind ..).trans (rest ..))

variable {Z : StatefulProver Keys K X Pf} (L : Plan I K X Z.Witness Pf A I.Part B) {G}

theorem hides {n k} (session : Z.Session n k) (keys : Keys) {T} {s : Service I} {leak} {limits : Limits I.Mode} {ε} (zk : Near T s.world G.at leak limits ε)
    (turns : k ≤ limits.batches) (parts : k ≤ limits.parts) (queries : n + k ≤ limits.queries)
    (fits : ∀ earlier y u, Z.Admits session.secrets earlier y u → limits.admits (L.batch y u).mode ((L.batch y u).members.map (·.1)) ∧ Told L leak y u)
    (plays : ∀ f, L.Plays ask whole s session.secrets keys k (HashCore.ZK.ovr T f)) :
    Under T (session.real keys).run (ideal (simulator Keys L ask G) session keys).run ε := by
  obtain ⟨x, j, few, verifier, bound, E, fair⟩ := session
  let v₀ (c p) : InstanceView K X Pf := { key := (L.begin c p).1 }
  have a := zk.viaTree (fun c p => L.whole ask whole E (L.begin c p).2 (verifier (L.begin c p).1) j (v₀ c p)) (few.trans turns) fun c p =>
    (L.whole_ok ask whole _ (fun v y e => (fits _ _ _ (fair v y.1 y.2 e)).1) _ j (v₀ c p) _ (bound _)).imp_right (·.mono (by omega) (few.trans parts))
  intro U
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (PMF.toOuterMeasure · U) ?_)) ((a U).trans_eq (congrArg (mean T · + ε) (funext fun h => congrArg (PMF.toOuterMeasure · U) ?_)))
  · obtain ⟨R, start, step⟩ := plays f
    generalize HashCore.ZK.ovr _ f = h at start step ⊢
    refine (Statements.RandomizedAlgorithm.run_bind ..).trans (Eq.symm ((Ride.run_bind ..).trans (start _ _ _ ?_)))
    rintro a ⟨_, τ⟩ ⟨rfl, r⟩
    refine (L.whole_real ask whole _ (R _) (fun v y u σ τ lt e r => ?_) _ _ _ _ _ ⟨(Nat.zero_add _).trans_le few, r⟩).trans (Eq.symm (run_steps ..))
    simpa only [List.length_map] using step _ _ y u σ τ (by simpa using lt) (fair v y u e) r
  refine Eq.trans ?_ (run_ideal ..).symm
  refine (PMF.bind_map ..).trans (Eq.symm ((congrArg (PMF.bind · _) ((Plan.run_ofSrc ..).trans (Ride.run_map ..))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => Eq.symm ?_)))))
  exact whole_ideal L ask G (fun v y e => (fits _ _ _ (fair v y.1 y.2 e)).2) _ _ _ _ [] rfl

end Proofs.Extra.Plain
