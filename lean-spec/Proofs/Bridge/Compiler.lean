-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.SlimIop
import Proofs.Earlier.Page.PublishedProvers
import Proofs.Earlier.Page.PublishedDecisions
import Proofs.Bridge.Argument
import Proofs.Bridge.Encodings
import Proofs.Bridge.Middle.Batches
/-! The compiler of the page on a slimmed IOP is the compiler that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {P : HolographicProtocol}

/-- With the function that joins two tapes in the earlier forms, for lemmas that name it. -/
@[reducible] def HonestProvers.slim (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) : P.slim.Provers := H.joining join
@[reducible] def oldKeys (k : P.slim.Keys) : P.Keys := ((k.modelKey, k.constraintsKey), fun p => ((p, k.proverKey p), p, k.verifierKey p))
@[reducible] def newKeys (k : P.Keys) : P.slim.Keys := ⟨k.commitKeys.weights, k.commitKeys.safeguard, k.index, k.indexKey⟩
@[reducible] def oldProof (π : P.slim.Proof₁) : P.Proof := (π.layout, π.key, π.strings)
@[reducible] def newProof (π : P.Proof) : P.slim.Proof₁ := ⟨π.layout, π.key, π.strings⟩
namespace Bridge
theorem new_old (k : P.slim.Keys) : newKeys (oldKeys k) = k := rfl
theorem slim_onto (Q : Surface.HolographicIOP) : ∃ P : HolographicProtocol, Q = P.slim := by
  refine ⟨{ Q with
    weights := Q.weights.old, safeguard := Q.safeguard.old, describe p := (Q.batchLabel p, Q.layoutBytes p)
    nextToken _ _ := none, WellFormed x y := Q.WellFormed x.tail y, ValidOutput _ _ _ := True, Admitted p l := Q.Admitted p (l.map fun r => (r.prompt, r.output))
    bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0, acceptsSlot := Q.acceptsSlot }, ?_⟩
  cases Q; dsimp only [HolographicProtocol.slim]; congr 1; funext p l; simp only [List.map_map, Function.comp_def, List.map_id']
theorem slim_provers_onto (H : P.slim.Provers) (p : P.BatchLayout) : ∃ (H₀ : HonestProvers P) (j : _), H = H₀.slim j :=
  ⟨{ H with modelCommitter w ρ ρ' := (H.modelCommitter w ρ ρ').old, safeguardCommitter x ρ ρ' := (H.safeguardCommitter x ρ ρ').old, onlineRunsPerCopy := 0, alone _ := p, scoresToTry _ := [] }, H.joinTapes, rfl⟩
theorem drawString_eq : P.slim.drawString = P.drawString := rfl
theorem commit_eq : P.slim.commit P.slim.weights = P.commit := rfl
theorem commitSafeguard_eq : P.slim.commit P.slim.safeguard = P.commitSafeguard := rfl
theorem override_bind {α β} (o) (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) : (a >>= f).underOverride o = a.underOverride o >>= fun x => (f x).underOverride o := by
  induction a with
  | done => rfl
  | query i next ih =>
    show (o i).bind _ = ((o i) >>= _) >>= _
    rw [bind_assoc]; exact bind_congr ih
theorem verify_as {Secret} (S : Encoding Secret) (r : Surface.Role) (l key cm π) :
    (decides do (S.as r).checkProof l (← P.slim.drawString) key cm π) = S.verify r.flag l P.drawString key cm π := by
  obtain ⟨C, head⟩ := cm; simp only [checkProof_as]; rfl
theorem accepts_as {Secret} (S : Encoding Secret) (r : Surface.Role) : P.slim.acceptsCommitString (S.as r) = S.passes r.flag P.drawString := by
  funext C (key, s); simp only [Surface.HolographicIOP.acceptsCommitString, Surface.HolographicIOP.commitmentScheme, verify_as, checkKey_as]; rfl
theorem checkKey_eq (p key s) : P.slim.checkKey p key s = (P.index p).elim (pure ()) (·.check s key) := by
  unfold Surface.HolographicIOP.checkKey; rw [show P.slim.index p = P.index p from rfl]; cases P.index p <;> rfl
theorem keyPasses_eq : P.slim.keyPasses = P.keyPasses := by
  funext p key; simp only [Surface.HolographicIOP.keyPasses, checkKey_eq]; rfl
theorem checkBatchString_eq (p key s a b c a' b' c') : P.slim.checkBatchString p key s (a, b, c) (a', b', c') = P.checkBatchString p key s a b c a' b' c' := rfl
theorem checkBatch_eq (C C' π) : P.slim.checkBatch₁ C C' π = P.checkBatch π.layout π.key (C, C') π.strings := by
  unfold HolographicProtocol.checkBatch
  simp only [Surface.HolographicIOP.checkBatch₁, checkKey_eq, checkStrings_as (r := .weights), checkStrings_as (r := .safeguard), bind_assoc]; rfl
theorem checkClientString_eq : P.slim.checkSlotString = P.checkSlotString := rfl
theorem readOpening_eq : P.slim.readOpening = P.readOpening := rfl
theorem checkSlot_eq (p a b c r s o) : P.slim.checkSlot p a b c r (s, o) = P.checkSlot p a b c r s o := rfl
theorem checkAll_eq (C C' r π o) : P.slim.checkAll₁ C C' r π o = P.checkAll C C' r (oldProof π) o := by
  simp only [Surface.HolographicIOP.checkAll₁, checkBatch_eq]; rfl
theorem verifyRequest_eq (p key cm cm' r a b c d e) : P.slim.verifyRequest p key cm cm' r (a, b, c) (d, e) = P.verifyRequest p key cm cm' r ⟨a, b, c, d, e⟩ := rfl
theorem decision_eq : P.slim.decision₁ = P.decision := by
  funext l key C s (r, c, o); cases l; · rfl
  simp only [Surface.HolographicIOP.decision₁, checkAll_eq]; rfl
theorem indexer_eq : P.slim.indexer = P.indexer := rfl
theorem generateKeys_eq : P.generateKeys = (some ∘ oldKeys) <$> P.slim.generateKeys := by
  have k {α β} (o) (a : DeterministicAlgorithm α) (f : α → β) : (f <$> a).underOverride o = f <$> a.underOverride o := by
    induction a with
    | done => rfl
    | query i next ih =>
      show (o i).bind _ = f <$> ((o i) >>= _)
      rw [map_bind]; exact bind_congr ih
  have e (f : _ → Option P.Keys) : P.makeKeys >>= (fun x => pure (f x)) = f <$> P.makeKeys := rfl
  unfold HolographicProtocol.generateKeys Surface.HolographicIOP.generateKeys
  refine (e _).trans ?_
  unfold HolographicProtocol.makeKeys
  rw [← k, ← k]; simp only [map_bind, map_pure]; rfl
theorem commitOutputs_eq (H : HonestProvers P) (j) : (H.slim j).commitOutputs = H.commitOutputs := by
  funext x ρ ρ' a b; cases ρ' <;> rfl
theorem proveBatch_eq : P.slim.proveBatch = P.proveBatch := rfl
@[reducible] def calls {Secret V} (S : Encoding Secret) (r : Surface.Role) (v : Secret → V) : ((S.scheme r.flag P.drawString).onTensors v).Calls :=
  ((P.slim.commitmentScheme (S.as r) v).opens, (P.slim.commitmentScheme (S.as r) v).verify, (P.slim.commitmentScheme (S.as r) v).links)
theorem calls_eq {Secret V} (S : Encoding Secret) (r : Surface.Role) (v : Secret → V) : calls (P := P) S r v = (((S.scheme r.flag P.drawString).onTensors v).opens, S.verify r.flag false P.drawString,
    fun key first renewed proof => do pure (first.1 = renewed.1 && (← S.verify r.flag true P.drawString key renewed proof))) := by
  unfold calls Surface.HolographicIOP.commitmentScheme
  dsimp only [CommitmentScheme.onTensors, Encoding.scheme]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · funext _ (C, _) x (w, ρ)
    simp only [Surface.HolographicIOP.commit, commit_as, decides, override_bind, OptionT.run_bind, bind_assoc, OptionT.run_monadLift, Option.elimM, drawString_eq, monadLift_self, map_eq_pure_bind, pure_bind, Option.elim]
    refine bind_congr fun _ => bind_congr fun D => ?_
    by_cases e : D = C <;> cases decide (v w = x) <;> simp only [e, guard, if_true, if_false, decide_true, decide_false] <;> rfl
  · funext key cm π; exact verify_as ..
  · funext key (C, _) (D, _) π; simp only [verify_as]
variable {R : IndexedRelation} (s : R.Spec) (m : P.Weights → R.Model) (c : P.Safeguard → R.Constraints) (q : R.Request → ProofRequest)
/-- The keys of a compiled argument. -/
@[reducible] def keying : (P.compileBatches s m c q).Keying :=
  ⟨_, _, Prod.mk, Prod.mk, Prod.snd, Prod.snd, P.slim.generateKeys, (P.slim.compile (R := R.at s) m c q).Supports, calls _ .weights m, calls _ .safeguard c⟩
/-- The same, with another reading of which batches keys support. -/
@[reducible] def keyingWith (Serves : P.BatchLayout → List (Option R.Request) → Prop) : BatchArgument.Keying { P.compileBatches s m c q with Serves } :=
  ⟨_, _, Prod.mk, Prod.mk, Prod.snd, Prod.snd, P.slim.generateKeys, Serves, calls _ .weights m, calls _ .safeguard c⟩
theorem fitsWith (Serves) : (keyingWith s m c q Serves).Fits :=
  ⟨fun _ => rfl, fun (n, k) => ⟨n, k, rfl⟩, generateKeys_eq, fun _ _ => .rfl, calls_eq .., calls_eq ..⟩
theorem supports_iff (p b) : (P.slim.compile (R := R.at s) m c q).Supports p b ↔ (P.compileBatches s m c q).Serves p b := by
  refine and_congr_right' (iff_of_eq (congrArg (P.Admitted p) ?_))
  rw [List.map_map]; exact List.map_congr_left fun x _ => by cases x <;> rfl
theorem fits : (keying s m c q).Fits := ⟨fun _ => rfl, fun (n, k) => ⟨n, k, rfl⟩, generateKeys_eq, supports_iff s m c q, calls_eq .., calls_eq ..⟩
theorem compile_eq : P.slim.compile (R := R.at s) m c q = (keying s m c q).argument := rfl
theorem compileWith_eq (Serves) : { P.slim.compile (R := R.at s) m c q with Supports := Serves } = (keyingWith s m c q Serves).argument := rfl
end Bridge
end Statements
