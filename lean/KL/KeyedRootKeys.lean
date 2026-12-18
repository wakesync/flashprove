-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootKeys.lean: the prover of KL/KeyedRootRun with all draws hashed from keys that kits, root and twins share. After KL/KeyedGRunKitsKeys. Definitions. -/
import KL.KeyedProver
import KL.KeyedRootRun
import KL.KeyedGRunKeys
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open RandomizedOracleAlgorithm (each)
namespace Kits.Root
variable {K : Kits} {R : K.Root} {Key : Type}
/-- The steps under the indexer of batches, as sealedBy and sealedByKit add them. -/
def sealedProver {P : R.Provider} {X : K.Seals} {key : Key → X.Place × ℕ} (T : Prover (byKit P (X.names key))) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag)) (rule : HashRule) : Prover (sealedByKit P X key index rule) where
  ModelState := (K.Kit → Sealed) × T.ModelState
  State := Seals.Heads K × T.State
  commitModel _ rows := (T.commitModel () rows).bind fun out => .pure (out.1, out.2.1, out.1.2, out.2.2)
  commitSafeguards _ st safeguards := (T.commitSafeguards () st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1.2), out.2.2)
  modelCoins st := T.modelCoins st.2
  safeguardsCoins st := T.safeguardsCoins st.2
  prove pk st request := (T.prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, pk.1.2) st.2 request).bind fun out => (Indexed.reading rule (X.pasted pk.1.1 pk.2 st.1 out.1)).bind fun proof => .pure (proof, st.1, out.2)
  renew _ kit earlier st := (T.renew ((), ()) kit earlier st.2).bind fun out => .pure (out.1, out.2.1, Seals.onLinkAt st.1 kit out.1, out.2.2)
/-- The steps under all keys and pins. -/
def pinnedProver {Y : K.Outers} (compare : Twinned Y) {P : R.Providers Y.Made} {key : Key → Y.seals.Place × ℕ} (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)) (T : Prover (byKit (P.behind Y.make) (Y.seals.names key))) :
    Prover ((pins compare P key index).byKey (onceByKit compare P key index) id) := (pins compare P key index).prover ((ahead compare P key index).prover (sealedProver T index endRule) checkLinkAt) id
/-- Draws by the schedule, which isn't told the hash function's answers before the first turn. -/
def untold {A α : Type} (D : Derivation (A ⊕ Empty)) (a : RandomizedOracleAlgorithm α) : RandomizedOracleAlgorithm (α × List BitString × D.Notes) :=
  ((AsRun.Proof.blind Empty id D).derive a [] []).bind fun y => .done (y.1, y.2.1, AsRun.Proof.seen id y.2.2)
variable {X : Type} {count : ℕ} (D : R.Several X count)
/-- The draws of the first commitment: the provider, the kits' coins, root and twins. -/
def Several.begin (x : X) (rows : R.Rows) : RandomizedOracleAlgorithm ((Σ i, (D.kits i x).Randomness) × R.Coins × R.Files) :=
  (Kits.Provider.drawn (D.kits · x)).sample.bind fun r => (D.files r.1 x rows r.2).bind fun made => .done (r, made)
/-- **All draws of commitments, root, twins, batches and links are hashed from one key schedule.** After the first commitment the steps are those of Steps.fromKeys; the slot is a fresh draw. -/
def Several.fromKeys (first : DeterministicOracleAlgorithm X) (keys : KeyPlan K.Turn) (seating : Seating K.Place) (company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest)
    (P : R.Provider) (key : Key → K.Place × ℕ) : Prover (byKit P key) := let T := Steps.fromKeys first D.kits keys seating company
  { ModelState := R.Coins × T.ModelState
    State := T.State
    commitModel _ rows := let model := D.weights rows; ruled <| first.asExperimentStep.bind fun x => (untold keys.derivation (D.begin x rows)).bind fun y => let r := y.1.1
      (each fun kit => ((D.kits r.1 x).releaseModel model r.2 kit).asExperimentStep).bind fun made => (each fun kit => (D.names r.1 x model r.2 kit).asExperimentStep).bind fun names =>
        let made kit := cut (headLength (K.modes kit).model) (made kit); let root := R.laid y.1.2.2 names
        .done ((root.1, (made · |>.1)), (root.2, (made · |>.2)), y.1.2.1, model, ⟨x, r, y.2⟩)
    commitSafeguards _ st safeguards := (T.commitSafeguards st.2 safeguards).bind fun out => .pure ((noRoot, out.1), (noTwins, out.2.1), out.2.2)
    modelCoins := Prod.fst
    safeguardsCoins := T.safeguardsCoins
    prove := T.prove
    renew _ := T.renew }
end Kits.Root
namespace Tree
open KL.Klv KL.Final
variable {T : Tree} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating) (keys : KeyPlan (Beside.tagged T.beside).Turn)
variable [Lifetime] {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (standIn : T.ring.circle.Secrets)
def Run.prover : Prover (run.pinned key standIn).linking := Kits.Root.pinnedProver (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce (P := run.providers) (Beside.index T.beside (Beside.roomOf key))
  (run.several.fromKeys (Beside.outers T.beside).make keys (seating.on (Beside.untagged T.beside)) (fun w s m => run.kits.dealer.batch w s (Beside.untagged T.beside m)) _ _)
/-- Run.pinned, with its draws from keys. -/
def Run.fromKeys : NamedByKey 256 Key T.Model (Beside.Safeguards T.beside) Request Unit (Fin (T.last + 1)) := (run.pinned key standIn).provedBy (run.prover keys key standIn)
end Tree
end KL.Keyed
