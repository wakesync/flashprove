-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublishedBitsProver.lean: a prover that keeps nothing but secrets and randomness and also hands out the opening of the request's bits, read as the service with bits. After KL/FinalOncePublished. -/
import KL.FinalOncePublished
import KL.SixBits
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve Bits
variable {Mode Tag G Q Ix Z W S : Type} {T : ServiceTypes} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G ℕ} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) {W' S' : Z → Type} {modes' : ∀ x, Modes (Mode × Tag) (W' x) (S' x) ℕ}
  (X : ∀ x, Sealing (modes' x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : T.Mode ≃ Mode × Tag) (first : DeterministicOracleAlgorithm Z)
/-- As anew, with the opening of the first slot. -/
def anewOpened (honest : ∀ x, Compiler.Honest (protocol x) Q Tape ℕ) (x : Q) (r : T.Randomness) (mode : Mode) (text : List Token × List Token) : RandomizedOracleAlgorithm (Y.Proof × Bytes) := do
  let made ← first.asExperimentStep
  let (commitment, files) ← ((honest made).release (honest made).first x r).asExperimentStep
  let one := files.headD CodeToy.Argument.noFiles
  let index := (N made).at (← (N made).run.asExperimentStep) mode
  let own ← ((z made).paste (commitment, one.safeguardCommitment) (one.weights, one.safeguardWeights)).asExperimentStep
  let tape ← (honest made).seededTape (named.symm (mode, index.tag))
  let proved ← ((honest made).prove (named.symm (mode, index.tag)) x r tape [text] fun _ => littleEndian 32 0).asExperimentStep
  let pasted ← ((X made).paste index (commitment, one.safeguardCommitment) mode { (proved 0).1 with client := [] } (none, none)).asExperimentStep
  pure (((mode, index.tag), (z made).pack mode index.sealed, { newly own { (proved 0).1 with batch := pasted.batch, client := [] } with client := (proved 0).1.client }, none, none), (proved 0).2)
/-- One request a batch. The first word of an instance's prompt holds its bits. -/
def counter (blank : Tag) (mode : Mode) : Counter ((sealedProofs Mode Tag ℕ).withBits (Bytes × Option ℕ)) 1 (List Token × List Token) Unit Commitment (Y.Proof × ℕ × Bytes) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => mode, fun _ => mode, fun x => ⟨0, x.1.tail, x.2⟩, fun x _ => [(⟨0, x.1.tail, x.2⟩, true)], fun _ _ => 0, (·.1),
    fun y x file own => let π := Y.inner.handed blank y.2 mode (some file) (own.bind (·.1.2)) (own.bind (·.2)); (π.1, x.1.headD 0, π.2)⟩
variable (honest : ∀ x, Ix → Compiler.Honest (protocol x) Q Tape ℕ) (secrets : Ix → Q) (rule : HashRule)
abbrev served (i : Ix) : Service (sealedProofs Mode Tag ℕ) := ((Service.after first.asExperimentStep fun x => (honest x i).service (secrets i)).recast (Sealing.behind named ℕ X N z fun _ => id)).underRule rule
abbrev Held (i : Ix) : Type := ((served X N z named first honest secrets rule i).withBits () openingAt seatOf).State
def keyAt (h : Hash) (i : Ix) (r : T.Randomness) : (Commitment × List ProofFiles) × Held X N z named first honest secrets rule i × (Fin 1 → List (Held X N z named first honest secrets rule i)) :=
  let made := first.evaluate h; let start := ((honest made i).release (honest made i).first (secrets i) r).evaluate h
  let k := ((Sealing.behind named ℕ X N z fun _ => id).start start.1 (start.2, made)).evaluate h
  ((start.1, (Sealing.behind named ℕ X N z fun _ => id).shows (start.2, made) k), ((k, [], ⟨made, r, []⟩), []), fun _ => [((k, [], ⟨made, r, []⟩), [])])
variable {Y X N z named first honest secrets rule} {blank : Tag} {mode : Mode} {V}
theorem start_opened (i j : Ix) (h) : (((Y.counter blank mode).argument ((served X N z named first honest secrets rule i).withBits () openingAt seatOf) V).C j).run h =
    ((honest (first.evaluate (rule.on h)) i).sample.run (rule.on h)).map fun r => let key := keyAt X N z named first honest secrets rule (rule.on h) i r; (key.1.1, key) := by
  simp only [Counter.argument, counter, Service.chain, Service.withBits, keyAt, Service.underRule, Service.recast, Service.after, Compiler.Honest.service, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule, bind, pure, Star.run_each,
    ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind, RandomizedOracleAlgorithm.each, PMF.pure_map]
  exact congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => by obtain rfl := Subsingleton.elim k 0; rfl)))))
theorem counter_proves {t : Service _} (a σ x) : ((Y.counter blank mode).argument (Ix := Ix) t V).P (a, σ, fun _ => [σ]) x () = ((t.batch σ mode [⟨0, x.1.tail, x.2⟩]).bind fun y =>
    .done (let π := Y.inner.handed blank a.2 mode (some y.1) (y.2.1 0).1.2 (y.2.1 0).2; (π.1, x.1.headD 0, π.2))).toCommitAndProve := rfl
theorem newly_zero {own} {files : ProofFiles} (zero : files.weights.head? = some 0) : (newly own files).weights.head? = some 0 := by unfold newly; split; exacts [And.right ‹_›, zero]
theorem anew_opened (i r) (x : List Token × List Token) (h) (plain : ∀ y tag, let m := named.symm (mode, tag); ((honest y i).relation (secrets i) m x.1.tail x.2 ∧ 0 < (protocol y m).slots) ∧ ∀ tape, (honest y i).slot tape 0 = 0 ∧
      (((honest y i).prove m (secrets i) r tape [(x.1.tail, x.2)] fun _ => littleEndian 32 0).evaluate (rule.on h) 0).1.weights.head? = some 0) :
    (((Y.anewOpened X N z named first (honest · i) (secrets i) r mode (x.1.tail, x.2)).underRule rule).run h).map (fun π => (π.1, x.1.headD 0, π.2)) =
      (((Y.counter blank mode).argument (Ix := Ix) ((served X N z named first honest secrets rule i).withBits () openingAt seatOf) V).P (keyAt X N z named first honest secrets rule (rule.on h) i r) x ()).run h := by
  have e c p y : ((Sealing.behind named ℕ X N z fun _ => id).start c (p, y)).evaluate (rule.on h) = ⟨y, (((X y).stamped (N y) named ℕ (z y)).start c p).evaluate (rule.on h)⟩ := evaluate_bind ..
  rw [keyAt, counter_proves]
  simp only [anewOpened, Service.withBits, e, started, Service.underRule, Service.recast, Service.after, Compiler.Honest.service, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule, bind, pure,
    ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, List.getD_cons_zero, List.map_cons, List.map_nil]
  refine congrArg (PMF.bind _) (funext fun tape => congrArg PMF.pure ?_)
  obtain ⟨⟨rel, some⟩, k⟩ := plain (first.evaluate (rule.on h)) ((N _).at ((N (first.evaluate (rule.on h))).run.evaluate (rule.on h)) mode).tag; obtain ⟨slot, zero⟩ := k tape
  simp only [Sealing.handed, Sealing.proofOf, seatOf, openingAt, Recast.behind, Sealing.stamped, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure, Equiv.apply_symm_apply, Function.comp, id, Option.bind_some, Option.elim]
  erw [slot, if_pos ⟨_, rfl, rel⟩, Spun.beside_zero (by exact newly_zero (by exact zero)), Spun.beside_zero (by exact zero)]
  simp only [List.nil_append, List.length_nil, List.getElem?_cons_zero, Option.bind_some, Option.map_some, List.getElem?_map, List.getElem?_range some]
  rfl
open Credit in
theorem anewOpened_asks {honest : ∀ x, Compiler.Honest (protocol x) Q Tape ℕ} {x r mode text a b c d e f} (make : Paid first 0 Any ∧ FewAlg first e Any) (start : ∀ y, Paid ((honest y).release (honest y).first x r) 0 Any ∧ FewAlg ((honest y).release (honest y).first x r) a Any)
    (index : ∀ y, Paid (N y).run 0 Any ∧ FewAlg (N y).run b Any) (once : ∀ y cs files, FewAlg (((z y).paste cs files).underRule endRule) f Any)
    (quiet : ∀ y m, ((honest y).seededTape m).QueryBound 0) (each : ∀ y m tape texts names, Paid ((honest y).prove m x r tape texts names) 0 Any ∧ FewAlg ((honest y).prove m x r tape texts names) c Any)
    (last : ∀ y made cs files, FewAlg (((X y).paste made cs mode files (none, none)).underRule endRule) d Any) : ((Y.anewOpened X N z named first honest x r mode text).underRule endRule).QueryBound (3 * e + (3 * a + (3 * b + (f + (3 * c + d))))) :=
  make.1.then make.2 fun y => (start y).1.then (start y).2 fun _ => (index y).1.then (index y).2 fun _ => by
    erw [underRule_bind, ← step_ruled]
    refine ManyProofsKit.qb_bind (once ..).queryBound fun _ => Credit.after (quiet ..) fun _ => (each ..).1.then (each ..).2 fun _ => ?_
    erw [underRule_bind, ← step_ruled]; exact ManyProofsKit.qb_bind (n := 0) (last ..).queryBound fun _ => by exact trivial
end KL.Paths.Outer
