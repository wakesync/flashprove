-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkCore.lean: the argument whose honest side renews its copies by links, and its privacy from the zero knowledge of the service with links.
The committer draws the randomness of all links ahead, so that the prover keeps no state. After KL/SharedBatch and KL/SharedBatchCore. -/
import KL.LinkBridge
import KL.SharedBatchCore

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open VerifiableInference

namespace FlashProve.Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

/-- So many runs of one program. -/
def drawMany {α : Type} (draw : RandomizedOracleAlgorithm α) : ℕ → RandomizedOracleAlgorithm (List α)
  | 0 => pure []
  | n + 1 => do let a ← draw; let rest ← drawMany draw n; pure (a :: rest)
/-- Copy 0 has no link. Copy k + 1 has link number k + 1, with its randomness, if so many were drawn; if not, it has none and stands for copy 0. -/
def linkAt {α : Type} (ahead : List α) : ℕ → Option (ℕ × α)
  | 0 => none
  | k + 1 => ahead[k]?.map (k + 1, ·)

/-- **The committer**: it commits as the service does, and draws the randomness of so many links (fresh copies and tapes). -/
def Honest.commitAhead (links : ℕ) (secrets : Secrets) : RandomizedOracleAlgorithm (Commitment × Secrets × T.Randomness × List later.Fresh) := do
  let randomness ← honest.sample
  let (commitment, _) ← (honest.release honest.first secrets randomness).asExperimentStep
  let ahead ← drawMany later.draw links
  pure (commitment, secrets, randomness, ahead)

/-- **The prover**, on the copy with this number: a fresh tape, the whole batch, the name 0 in every slot, and the files of request i with the copy's links. It keeps no state. -/
def Honest.proveOnCopy (mode : T.Mode) (key : Secrets × T.Randomness × List later.Fresh) (copy : ℕ) (texts : Company) (i : ℕ) : RandomizedOracleAlgorithm (ProofFiles × LinkFiles) := do
  let tape ← honest.seededTape mode
  match linkAt key.2.2 copy with
  | none =>
    let files ← (honest.prove mode key.1 key.2.1 tape texts fun _ => littleEndian 32 0).asExperimentStep
    pure ((files (honest.slot tape i)).1, none, none)
  | some (number, fresh) =>
    let files ← (LinkedProtocol.proveAfter ⟨protocol mode, later.links mode⟩ (honest.committers mode key.1 key.2.1) ((later.provers mode key.1 key.2.1 number fresh).map some some)
      (later.strategy mode key.1 key.2.1 fresh tape texts) fun _ => littleEndian 32 0).asExperimentStep
    pure (files (honest.slot tape i)).1

/-- A client's files beside those of the setup. -/
def withSetup (setup : List ProofFiles) (shared : ProofFiles) (own : Option Bytes) : ProofFiles × LinkFiles :=
  let empty : ProofFiles := ⟨[], [], [], [], fun _ => false, [], []⟩
  besideSetup ((setup.headD empty).weights, (setup.headD empty).safeguardWeights) (own.elim empty fun client => { shared with client })

variable {X W Ix : Type} (mode : T.Mode) (place : X → PlacedRequest) (copy : X → ℕ)
/-- **The simulator**: the compiler's with links. It makes a link when an instance names a later copy. For each instance it is given the client's request, "passes", the client's number and the copy's. -/
def Honest.simulatorOnCopies : CommitAndProve.Simulator 256 Unit Commitment X (ProofFiles × LinkFiles) :=
  let sim := honest.linkingSimulator later fun _ => none
  { St := List ProofFiles × ℕ × sim.State
    init _ proofs := (sim.start proofs).map fun started => (started.1, started.2.1, 0, started.2.2)
    answer s input := (sim.query s.2.2 input).map fun out => (out.1, s.1, s.2.1, out.2)
    prove s x := (if s.2.1 < copy x then (sim.link s.2.2 (s.2.1 + 1)).map (·.2) else PMF.pure s.2.2).bind fun state =>
      (sim.batch state mode [⟨0, (place x).prompt, (place x).output⟩] ([true], [(place x).slot])).map fun made => (withSetup s.1 made.1.1 (made.2.1 0).2, s.1, copy x, made.2.2) }

/-- **The argument**, with a given verifier. C and P read the hash function through the rule. -/
def Honest.argumentOnCopies (rule : HashRule) (links : ℕ) (secrets : Ix → Secrets) (company : X → W → Company)
    (V : Commitment → X → ProofFiles × LinkFiles → CommitAndProve.OracleAlgorithm 256 Bool) :
    CommitAndProve.Argument 256 Ix X W Commitment (Secrets × T.Randomness × List later.Fresh) (ProofFiles × LinkFiles) where
  C i := ((honest.commitAhead later links (secrets i)).underRule rule).toCommitAndProve
  P key x w := ((honest.proveOnCopy later mode key (copy x) ((place x).batch (company x w)) (place x).slot).underRule rule).toCommitAndProve
  V := V

namespace OnCopies
theorem run_drawMany {α : Type} (draw : RandomizedOracleAlgorithm α) (h) : ∀ n, (drawMany draw n).run h = WithLinks.draws (draw.run h) n
  | 0 => rfl
  | n + 1 => by simp only [drawMany, WithLinks.draws, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done, run_drawMany draw h n]; rfl
theorem mem_draws {α : Type} {μ : PMF α} : ∀ {n l}, l ∈ (WithLinks.draws μ n).support → ∀ a ∈ l, a ∈ μ.support
  | 0, l, m, a, k => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; cases k
  | n + 1, l, m, a, k => by
    obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨l, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rcases List.mem_cons.1 k with rfl | k
    exacts [u, mem_draws v a k]
theorem mem_commit {links x h key} (m : key ∈ ((honest.commitAhead later links x).run h).support) :
    ∃ r ∈ (honest.sample.run h).support, ∃ ahead, (∀ a ∈ ahead, a ∈ (later.draw.run h).support) ∧ key = (((honest.release honest.first x r).evaluate h).1, x, r, ahead) := by
  simp only [Honest.commitAhead, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, run_drawMany, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨r, a, ahead, b, e⟩ := m
  exact ⟨r, a, ahead, mem_draws b, e⟩
theorem mem_prove {mode x r ahead copy texts i h π} (m : π ∈ ((honest.proveOnCopy later mode (x, r, ahead) copy texts i).run h).support) : ∃ tape ∈ ((honest.seededTape mode).run h).support,
    π = (((honest.prove mode x r tape texts fun _ => littleEndian 32 0).evaluate h (honest.slot tape i)).1, none, none) ∨ ∃ n, ∃ fresh ∈ ahead,
    π = ((LinkedProtocol.proveAfter ⟨protocol mode, later.links mode⟩ (honest.committers mode x r) ((later.provers mode x r n fresh).map some some) (later.strategy mode x r fresh tape texts) fun _ => littleEndian 32 0).evaluate h (honest.slot tape i)).1 := by
  obtain ⟨tape, a, m⟩ := Proof.mem_bind m
  refine ⟨tape, a, ?_⟩
  dsimp only at m
  split at m
  · exact .inl (Proof.mem_done (Proof.mem_step m))
  · rename_i n fresh e
    refine .inr ⟨n, fresh, ?_, Proof.mem_done (Proof.mem_step m)⟩
    cases copy with
    | zero => cases e
    | succ k => obtain ⟨_, m, e⟩ := Option.map_eq_some_iff.1 e; cases e; exact List.mem_of_getElem? m
theorem length_draws {α : Type} {μ : PMF α} : ∀ {n l}, l ∈ (WithLinks.draws μ n).support → l.length = n
  | 0, l, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
  | n + 1, l, m => by
    obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨l, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact congrArg (· + 1) (length_draws v)
theorem world_ruled {I : Interface} (service : Service I) (rule : HashRule) (s b h) : ((service.underRule rule).world.batch s b).run h = (service.world.batch s b).run (rule.on h) := by
  simp only [Service.world, Service.underRule, bind, pure, ManyProofsKit.run_bind, run_underRule]; rfl

abbrev Face (T : ServiceTypes) (Report : Type) : Interface := (proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)
def seen (back : ℕ → PlacedRequest → X) (setup : List ProofFiles) (j : ℕ) (shown : Shown (Face T Report)) : X × ProofFiles × LinkFiles :=
  let own := shown.2.2.headD (⟨0, [], []⟩, none); let package := own.2.getD (0, none)
  (back j ⟨own.1.prompt, own.1.output, package.1⟩, withSetup setup (((shown.2.1.bind Sum.getLeft?).map (·.1)).getD ⟨[], [], [], [], fun _ => false, [], []⟩) package.2)
def since (turns : List Served) : ℕ := (turns.reverse.takeWhile (· ≠ .link)).count .batch
theorem since_link (turns) : since (turns ++ [.link]) = 0 := by simp [since]
theorem since_batch (turns) : since (turns ++ [.batch]) = since turns + 1 := by simp [since]
end OnCopies
end FlashProve.Compiler
