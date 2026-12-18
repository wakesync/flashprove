-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchTries.lean: batches whose provider first tries another key, as in KL/KeyedInOrder. A proof shows one bit, which follows key, secrets and the requests of the batch, and no mark. General steps. -/
import KL.ArchBatchKeyed
import KL.KeyedInOrderByKey
import KL.KeyedGRelay
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof
open scoped ENNReal Classical
variable {Key Model Safeguards Request Group : Type} {A : Argument 256 Key Model Safeguards Request}
/-- **A try for a batch.** It isn't told the marks. On a batch that may be asked it ends as the prover does, or is dropped; which of the two is the shown bit. -/
structure Batching.Try (R : Relation Key Model Safeguards (BatchOf Request) Bool) (B : Batching A) where
  run : Key → Model → Safeguards → A.ProverKey → A.State → List Request → OracleAlgorithm 256 (Option ((B.Shared × (ℕ → B.Own)) × A.State))
  ends : ∀ f key model safeguards proverKey state batch, R.holds key model safeguards batch → R.takes key batch → (run key model safeguards proverKey state batch.requests).run f =
    if R.shown key model safeguards batch then ((B.prove proverKey state batch.requests).run f).map some else .pure none
namespace Batching.Try
variable {R : Relation Key Model Safeguards (BatchOf Request) Bool} {B : Batching A} (T : B.Try R) (tried : Key → Key)
/-- The prover runs to its end, and the bit keeps the proof or drops it. -/
def byBit (kept : Key → Model → Safeguards → List Request → Bool) (same : ∀ key model safeguards batch, R.shown key model safeguards batch = kept key model safeguards batch.requests) : B.Try R where
  run key model safeguards proverKey state requests := (B.prove proverKey state requests).bind fun made => .pure (if kept key model safeguards requests then some made else none)
  ends _ _ _ _ _ _ _ _ _ := by simp only [run_bind, same, OracleAlgorithm.run]; split; exacts [rfl, PMF.bind_const ..]
def whole : Preprocessing.Try R B.argument where
  run key model safeguards proverKey state batch := (T.run key model safeguards proverKey state batch.requests).bind fun out => .pure (out.map fun made => ((made.1.1, batch.marked.map (made.1.2 ·.2)), made.2))
  ends f key model safeguards proverKey state batch a b := by
    rw [run_bind, T.ends f key model safeguards proverKey state batch a b]; split
    · simp only [Batching.argument, run_bind, OracleAlgorithm.run, PMF.bind_map, PMF.map_bind, PMF.pure_map]; rfl
    · exact PMF.pure_bind ..
def prove (key : Key × (Bool → A.ProverKey)) (st : (Model × Safeguards) × A.State) (requests : List Request) : OracleAlgorithm 256 (((Bool × B.Shared) × (ℕ → B.Own)) × (Model × Safeguards) × A.State) :=
  (T.run key.1 st.1.1 st.1.2 (key.2 true) st.2 requests).bind fun
    | some made => .pure (((true, made.1.1), made.1.2), st.1, made.2)
    | none => (B.prove (key.2 false) st.2 requests).bind fun made => .pure (((false, made.1.1), made.1.2), st.1, made.2)
/-- **The argument**: keys as in Try.argument, and step 7 under the key that the bit names. Step 6 is a batch of one. -/
def argument : Argument 256 Key Model Safeguards Request :=
  { T.whole.argument tried with
    Proof := Bool × A.Proof
    prove := fun key st request => (T.prove key st [request]).bind fun out => .pure ((out.1.1.1, B.proof out.1.1.2 (out.1.2 0)), out.2)
    verify := fun key cm cm' request proof => A.verify (key proof.1) cm cm' request proof.2 }
def batching : Batching (T.argument tried) := ⟨Bool × B.Shared, B.Own, T.prove, fun shared own => (shared.1, B.proof shared.2 own), B.place⟩
variable (L : LinkingByKey A Group)
def linking : LinkingByKey (T.argument tried) Group :=
  { T.whole.byKey tried (B.linkingByKey L) with verifyOn := fun key cm cm' link request proof => L.verifyOn (key proof.1) cm cm' link request proof.2 }
variable {L} in
def simulator (S : (B.linkingByKey L).Simulator Unit) : ((T.batching tried).linkingByKey (T.linking tried L)).Simulator Bool := let S' := T.whole.simulatorByKey tried S
  { State := S'.State, start := S'.start, answer := S'.answer, renew := S'.renew
    prove := fun st x bit => (S.prove st (ranAt tried x.1 bit, x.2) ()).map fun out => (((bit, out.1.1), out.1.2), out.2) }
end Batching.Try
namespace BatchedByKey
variable (X : BatchedByKey 256 Key Model Safeguards Request Unit Group) {R : Relation Key Model Safeguards (BatchOf Request) Bool} (T : X.batching.Try R) (tried : Key → Key)
def inOrder : BatchedByKey 256 Key Model Safeguards Request Bool Group := ⟨T.argument tried, T.linking tried X.linking, T.batching tried, ⟨X.extractor.model, X.extractor.safeguards⟩, T.simulator tried X.simulator⟩

/-! ## Proofs -/

variable (group : Key → Group)
def relays : Relays ((X.named.inOrder T.whole tried).linking.argument group) ((X.inOrder T tried).named.linking.argument group) :=
  ⟨id, id, fun _ _ => Sum.map id (Prod.map id fun π => ((π.1, π.2.1), π.2.2)), fun _ => id⟩
variable {X T tried group}
theorem verify_eq (vk cm cm' x π p key) : ((X.inOrder T tried).named.linking.argument group).verify vk cm cm' x ((X.relays T tried group).proof p key π) = ((X.named.inOrder T.whole tried).linking.argument group).verify vk cm cm' x π := by
  obtain _ | ⟨_ | _, _⟩ := π <;> cases x <;> rfl
theorem runs {f names} (named : ((X.named.inOrder T.whole tried).linking.argument group).index.run f = .pure (some names)) : (X.relays T tried group).Runs f names := by
  refine ⟨named, named, fun _ _ => (PMF.map_id _).symm, fun p s key x => ?_⟩
  cases x
  · simp only [relays, inOrder, NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.argument, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; rfl
  · simp only [relays, inOrder, NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.argument, Batching.argument, Batching.Try.batching, Batching.Try.prove, Try.argument, Batching.Try.whole, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, id]
    erw [run_bind, PMF.bind_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o <;> simp only [Option.map_some, Option.map_none, run_bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    · erw [run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]; rfl
    · rfl
def simulates : (X.relays T tried group).Simulates ((X.named.inOrder T.whole tried).simulator.linked group) ((X.inOrder T tried).named.simulator.linked group) where
  state _ := id
  start := Eq.symm ((congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)).trans (PMF.map_id _))
  answer _ _ _ := (PMF.map_id _).symm
  prove _ _ x shown := by
    obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [relays, inOrder, NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.Simulator.linked, Batching.Try.simulator, Try.simulatorByKey, PMF.map_comp] <;> rfl
/-- **The four properties** are those of Try over the argument of batches. -/
theorem inOrder_named (steady : ∀ f, ∃ names, X.argument.index.run f = .pure (some names)) {N links turns α β ε ζ} (k : (X.named.inOrder T.whole tried).Secure R group N links turns α β ε ζ) :
    (X.inOrder T tried).named.Secure R group N links turns α β ε ζ := by
  obtain ⟨-, complete, ⟨a, b, c, d⟩, sound, hidden⟩ := k
  have named f : ∃ names, ((X.named.inOrder T.whole tried).linking.argument group).index.run f = .pure (some names) := let ⟨_, e⟩ := steady f
    ⟨_, by simp only [NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.argument, Try.argument, Batching.argument, run_bind, e, PMF.pure_bind, OracleAlgorithm.run]; rfl⟩
  have index : ((X.inOrder T tried).named.linking.argument group).index = ((X.named.inOrder T.whole tried).linking.argument group).index.bind fun o => .pure (o.map (X.relays T tried group).keys) := by
    have unit {γ : Type} (c : OracleAlgorithm 256 (Option γ)) : c = c.bind fun o => .pure (o.map id) := by
      simp only [Option.map_id_fun, id]; induction c <;> simp only [OracleAlgorithm.bind] <;> congr 1 <;> funext _ <;> apply_assumption
    exact unit _
  refine .of_linked ⟨Relays.completeness complete fun f => let ⟨n, e⟩ := named f; ⟨n, runs e, fun _ _ => rfl, fun p x y => ⟨⟨x, y⟩, fun key r π yes => (congrArg (Passes f) (verify_eq ..)).mpr yes⟩⟩,
    ⟨Relays.cheats index id id a (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id, Relays.cheats index id id b (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id,
      Relays.cheats index id id c (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id, Relays.cheats index id id d (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id⟩, ?_,
    Relays.zeroKnowledge (fun f => (named f).imp fun _ => runs) simulates hidden⟩
  refine Relays.cheats index id id (cheats_map (A := (X.named.inOrder T.whole tried).linking.argument group) (fun x : Key × _ × _ × ((X.inOrder T tried).named.linking.argument group).Proof =>
    (x.1, x.2.1, x.2.2.1, Sum.map id (Prod.map id fun π => (π.1.1, π.1.2, π.2)) x.2.2.2)) (fun _ _ _ _ => rfl) (fun _ _ _ => id) sound) (fun k c c' x => ?_) fun _ _ _ _ _ => id
  obtain ⟨_, _, _ | _, _ | ⟨_ | _, _⟩⟩ := x <;> rfl
theorem inOrder_blind (k : X.simulator.toSimulator.ReadsOnly BatchOf.marked) : (X.inOrder T tried).simulator.toSimulator.ReadsOnly BatchOf.marked := fun st _ _ _ _ e =>
  congrArg (PMF.map _) (k st _ _ _ () e)
theorem inOrder_givesKeys (k : X.argument.GivesKeys) : (X.inOrder T tried).argument.GivesKeys := NamedByKey.inOrder_givesKeys (X := X.named) T.whole tried k
end BatchedByKey
end CommitAndProve.Preprocessing
