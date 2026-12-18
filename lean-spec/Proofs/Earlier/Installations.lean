-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Anchors
import Proofs.Earlier.Judges
import Proofs.Earlier.MasterService
import Proofs.Earlier.PublicSites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Serving judge models.** A _serving judge_ consists of a judge model (`Judge`), a batch layout, a proof bound that its prover description allows (`AllowsLinks`), and one or more choices of its prover setup (`JudgeProverSetup`). The choices differ only in their tables. -/
structure ServingJudge (last : ℕ) where
  judge : Judge
  batchLayout : judge.iop.BatchLayout
  bound : ChosenProofBound
  proverSetup : Fin (last + 1) → JudgeProverSetup judge
  renews : AllowsLinks judge.contents.schedules
    (proverSetup 0).description
    bound.links bound.batches
  same : ∀ c, (proverSetup c).description = (proverSetup 0).description

/-! **Installations: co-committed services, ties and judge models.** An _installation_ with $n$ commitments consists of the following.

It has co-committed services (`CoServices`), a labelling for each co-committed service (`DomainSeparators`), and ties of the co-committed services to masters (`Ties`).
It has a number of serving judge models, with as many choices of tables as the co-committed services have. Each has a labelling too.
The commitments of the co-committed services have distinct numbers below $n$. Each judge model has such a number for each of its two secrets, so it may share a commitment with a co-committed service or with another judge model. -/
structure Installation (n : ℕ) where
  coServices : CoServices
  labelling : Fin coServices.count → DomainSeparators
  ties : Ties (fun i => (coServices.member i).verifierDescription)
    fun i => (coServices.member i).proverDescription.contents 0
  judges : ℕ
  judge : Fin judges → ServingJudge coServices.last
  number : Fin coServices.commitments ↪ Fin n
  judgeNumber : Fin judges → (ofSafeguard : Bool) → Fin n
  judgeLabelling : Fin judges → DomainSeparators

/-! **Servers.** A _server_ of an installation (`Installation`) is one of its co-committed services or judge models. -/
abbrev Installation.Server {n} (V : Installation n) : Type :=
  Fin V.coServices.count ⊕ Fin V.judges

/-! **What a server has.** A server has a protocol, a length variant of a verifier description with a prover description, a proof bound, the number of the commitment to each secret, and the byte strings with which it begins to describe a batch layout. -/
structure ServerData (n : ℕ) where
  iop : HolographicProtocol
  schedules : KL.Klv.Papers
  proverDescription : KL.Klv.Scrolls
  bound : ChosenProofBound
  commitmentOf : (ofSafeguard : Bool) → Fin n
  descriptions : Set Bytes

/-! **The servers of an installation.** A co-committed service has the protocol of its verifier description with its labelling (`ParsedVerifierDescription.iopWith`), its length variant $0$, and the labelling's string for each of its length variants. A judge model has its protocol (`Judge.iop`) under its labelling, its one length variant, and the labelling's string for it. -/
abbrev Installation.server {n} (V : Installation n) :
    V.Server → ServerData n
  | .inl i =>
    let S := V.coServices.member i
    ⟨S.verifierDescription.iopWith (V.labelling i),
      (S.verifierDescription.contents 0).schedules,
      S.proverDescription.contents 0,
      S.bound, V.number ∘ V.coServices.commitmentOf i,
      (V.labelling i).batchLabel '' Set.Iic S.verifierDescription.last⟩
  | .inr j =>
    let J := V.judge j
    ⟨J.judge.iop.under (V.judgeLabelling j), J.judge.contents.schedules,
      (J.proverSetup 0).description,
      J.bound, V.judgeNumber j, {(V.judgeLabelling j).batchLabel 0}⟩

/-! **What is public of an installation.** A _public part_ of an installation consists of a public part of co-committed services (`PublicCoServices`), which of their length variants are partial (`PartialProverDescription`), labellings, ties, judge models, and what each server has (`ServerData`). -/
structure PublicInstallation (n : ℕ) where
  coServices : PublicCoServices
  isPartial : ∀ i, Fin ((coServices.verifierDescription i).last + 1) → Bool
  labelling : Fin coServices.count → DomainSeparators
  ties : Ties coServices.verifierDescription fun i =>
    coServices.proverDescription i 0
  judges : ℕ
  judge : Fin judges → Judge
  judgeLabelling : Fin judges → DomainSeparators
  server : Fin coServices.count ⊕ Fin judges → ServerData n

/-! **The public part of an installation.** An installation (`Installation`) has a public part, which leaves out all tables. -/
abbrev Installation.publicPart {n} (V : Installation n) :
    PublicInstallation n :=
  ⟨V.coServices.publicPart,
    fun i => (V.coServices.member i).proverDescription.isPartial,
    V.labelling, V.ties, V.judges, fun j => (V.judge j).judge,
    V.judgeLabelling, V.server⟩

/-! **The labelling of a verifier description.** The _labelling of a verifier description_ (`DomainSeparators`) has the strings that the verifier description itself lists. -/
def ParsedVerifierDescription.labelling
    (verifierDescription : ParsedVerifierDescription) :
    DomainSeparators :=
  let P := verifierDescription.iop
  let T variant :=
    (verifierDescription.contents (.ofNat _ variant)).schedules
  ⟨P.weights.label, P.safeguard.label, P.weights.proofLabel,
    P.safeguard.proofLabel,
    (T · |>.describe), (T · |>.indexFrame), (T · |>.states), none⟩

/-! **The forms of a server.** The _form_ of a server's commitment says which secret it is for, and has its form in the server's length variant of a verifier description (`commitmentForm`) and its commit-key label in the server's protocol (`Encoding`). -/
def ServerData.form {n} (S : ServerData n) (ofSafeguard : Bool) :=
  (ofSafeguard, commitmentForm S.schedules ofSafeguard,
    bif ofSafeguard then S.iop.safeguard.label else S.iop.weights.label)

/-! **Consistent installations.** An installation (`Installation`) is _consistent_ if the following conditions hold.

Its ties are consistent (`Ties.Consistent`), and each has the labelling of its co-committed service.
Each of the $n$ commitments belongs to a server, and has the same form at all servers that share it. -/
def Installation.Consistent {n} (V : Installation n) : Prop :=
  V.ties.Consistent ∧
  (∀ e, (V.ties.labels e).1 = V.labelling (V.ties.setupOf e)) ∧
  (∀ k, ∃ i g, (V.server i).commitmentOf g = k) ∧
  ∀ i g j g',
    (V.server i).commitmentOf g = (V.server j).commitmentOf g' →
      (V.server i).form g = (V.server j).form g'

/-! **The committed matrices of a server.** With secrets for the co-committed services and the judge models of an installation, and a choice of tables, each server has committed matrices (`Tables.matrix`, `JudgeProverSetup.matrix`). -/
def Installation.matrix {n} (V : Installation n)
    (coServices : V.coServices.Secrets)
    (judge : ∀ j, (V.judge j).judge.iop.Secrets)
    (c : Fin (V.coServices.last + 1)) :=
  Sum.elim (fun i => (V.coServices.tables c i).matrix (coServices.own i))
    fun j => ((V.judge j).proverSetup c).matrix (judge j)

/-! **The secrets of an installation.** The _secrets_ of an installation (`Installation`) are secrets of its co-committed services (`CoServices.Secrets`), master matrices for their weights (`Ties.Matrices`), and weights and a safeguard for each judge model, for which its prover setups have witnesses (`JudgeProverSetup.HaveWitnesses`). Servers that share a commitment have the same committed matrix for it, under each choice of tables. -/
structure Installation.Secrets {n} (V : Installation n) where
  coServices : V.coServices.Secrets
  masters : V.ties.Matrices fun i => (coServices.own i).1
  judge : ∀ j, (V.judge j).judge.iop.Secrets
  tied : ∀ c i j g,
    (V.server i).commitmentOf g = (V.server j).commitmentOf g →
      V.matrix coServices judge c i g = V.matrix coServices judge c j g
  witnesses : ∀ c j, ((V.judge j).proverSetup c).HaveWitnesses (judge j)

/-! **The secrets of a server.** So each server has weights and a safeguard. -/
abbrev Installation.Secrets.own {n} {V : Installation n}
    (secrets : V.Secrets) : ∀ i, (V.server i).iop.Secrets
  | .inl i => secrets.coServices.own i
  | .inr j => secrets.judge j

/-! **The honest provers of a server.** With a choice of tables, it also has honest provers (`CoServices.provers`, `HonestProvers.labelled`, `JudgeProverSetup.provers`). -/
abbrev Installation.provers {n} (V : Installation n)
    (secrets : V.Secrets) (c : Fin (V.coServices.last + 1)) :
    ∀ i, HonestProvers (V.server i).iop
  | .inl i => (V.coServices.provers secrets.coServices c i).labelled (V.labelling i)
  | .inr j => (((V.judge j).proverSetup c).provers
      (V.judge j).batchLayout).under (V.judgeLabelling j)

/-! **No further commitments.** The games below leave room for further commitments with one proof each. Their number is $0$. -/
structure Searches where
  count : ℕ
  none : count = 0

def Searches.Secrets (S : Searches) : Type :=
  Fin S.count → Unit

def Searches.prove (S : Searches) (_ : S.Secrets) :=
  inOrder (α := fun _ => Commitment × IndexKey × Bytes × Bytes)
    fun j : Fin S.count => (j.cast S.none).elim0

/-! **The interface of a public part.** The _interface_ of a public part (`PublicInstallation`) beside a list of searches (`Searches`) is the joint interface of its servers (`jointInterface`). It also publishes what the ties do (`Ties.Published`), and the commitment and proof strings of each search. -/
abbrev PublicInstallation.interface {n} (K : PublicInstallation n)
    (S : Searches) : Interface :=
  (jointInterface fun i => (K.server i).iop).also
    (K.ties.Published ×
      (Fin S.count → Commitment × IndexKey × Bytes × Bytes))

/-! **The interface of an installation.** An installation has the interface of its public part. -/
abbrev Installation.interface {n} (V : Installation n) :=
  V.publicPart.interface

/-! **The commit programs of a server.** Each server has a commit program for each secret (`oneTimeProgramOf`). -/
def Installation.offline {n} (V : Installation n) :
    V.Server → (ofSafeguard : Bool) → ProverProgram
  | .inl i, g => (V.coServices.member i).offline g
  | .inr j, g =>
    let J := V.judge j
    oneTimeProgramOf ⟨J.judge.contents, none, false⟩
      (J.proverSetup 0).description g false J.judge.conditions

/-! **The number of cells.** The _number of cells_ of the installation is that of the longest line of these programs. -/
def Installation.cells {n} (V : Installation n) : ℕ :=
  Finset.univ.sup fun (i, g) => (V.offline i g).cells

/-! **The service of an installation.** Let secrets of an installation (`Installation.Secrets`) and a choice of tables be given. Let one algorithm give the randomness of each commitment (`drawShared`), and another the commitments and proof strings of the searches. The _service_ from these algorithms runs the honest services with renewals of all servers together (`Service.together`).
It starts the co-committed services and then the judge models. Each takes over the randomness of its two commitments (`withShared`).
Then it proves the ties (`Ties.prove`), with a given way to run the releases or the usual one, runs the algorithm for the searches, and publishes the results (`Service.publishing`). -/
def Installation.service {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (c : Fin (V.coServices.last + 1))
    (draw : RandomizedAlgorithm (Fin n → RandomTape × Salts))
    (searches : RandomizedAlgorithm
      (Fin S.count → Commitment × IndexKey × Bytes × Bytes))
    (run : Fin V.ties.masters →
      RandomizedAlgorithm (CommitOutput × RandomTape) →
      RandomizedAlgorithm (CommitOutput × RandomTape) := fun _ A => A) :
    Service (V.interface S) :=
  let H := V.provers secrets c
  let Z i := (H i).renewingService (V.server i).bound (secrets.own i)
  let servers := Service.together Z do
    let shared ← draw
    let takeOver i format := withShared (V.offline i) format
      (shared ∘ (V.server i).commitmentOf)
    let coServices ← inOrder fun i => (H (.inl i)).startWith (secrets.own _)
      (takeOver (.inl i) (V.coServices.member i).verifierDescription.format)
    let judges ← inOrder fun j => (H (.inr j)).startWith (secrets.own _)
      (takeOver (.inr j) (V.judge j).judge.format)
    pure (Sum.rec coServices judges)
  servers.publishing fun state => do
    let ties ← V.ties.prove secrets.masters (run := run) fun i =>
      ((state.1 (.inl i)).2.releases.1, (state.1 (.inl i)).2.ρ false)
    pure (ties, ← searches)

/-! **The limits of an installation.** The _limits_ of an installation with its secrets are the joint limits (`jointLimits`) for the batches that the co-committed services' limits admit (`CoServices.limits`) and the admitted batches of the judge models, and a given number of turns. -/
def Installation.limits {n} (V : Installation n)
    (secrets : V.Secrets) :=
  jointLimits (P := fun i => (V.server i).iop) fun
    | .inl i, p => (V.coServices.limits secrets.coServices 0).admits ⟨i, some p⟩
    | .inr j, p => (V.judge j).judge.iop.Admitted p

/-! **The leak of an installation.** The _leak_ of a turn consists of the scores, positions and bits at its server (`HonestProvers.renewingLeak`). -/
def Installation.leak {n} (V : Installation n) (secrets : V.Secrets)
    (turn : Batch (jointInterface fun i => (V.server i).iop).Mode) :=
  (V.provers secrets 0 turn.mode.1).renewingLeak (secrets.own _)
    ⟨turn.mode.2, turn.members⟩

/-! **The requests that an installation takes.** A turn _takes_ the requests that the protocol of its server takes (`jointTakes`). -/
abbrev Installation.Takes {n} (V : Installation n) :=
  jointTakes fun i => (V.server i).iop

/-! **The published value of a commitment.** The _published value_ of a commitment is the one that a server with this commitment has published for it. -/
def Installation.value {n} (V : Installation n)
    (published : V.Server → Commitment × ProofStrings) :
    Fin n → Commitment :=
  Function.extend (fun (i, g) => (V.server i).commitmentOf g)
    (fun (i, g) => commitmentIn (published i) g) default

/-! **Serving at an installation.** Under a hash function, an installation (`Installation`) beside searches _serves_ in a view with bits, with given secrets, if the following conditions hold.

Each server serves every turn (`HonestProvers.ServesEveryTurn`) in its part of the view (`ServiceView.part`), and the servers that share a commitment publish the same value for it.
The equality proofs pass (`Ties.Pass`), and each master commitment is one to its master matrix at some randomness (`SameWeightsVerifierDescription.commit`). -/
def Installation.Serves {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (_ : S.Secrets) (hash : Hash)
    (view : ServiceView (V.interface S).withBits) : Prop :=
  let (servers, ties, _) := view.published
  (∀ i, (V.provers secrets 0 i).ServesEveryTurn (V.server i).bound
      (secrets.own i) hash
      (ServiceView.part (P := fun i => (V.server i).iop)
        { view with published := servers } i) ∧
    ∀ g, commitmentIn (servers i) g =
      V.value servers ((V.server i).commitmentOf g)) ∧
  (V.ties.Pass hash (fun i => (servers (.inl i)).1) ties ∧
    ∀ j, ∃ r, ties.1 j = ((V.ties.tie (V.ties.maker j)).sameWeights.commit
      (secrets.masters.master j) r
      (V.ties.labels (V.ties.maker j)).2.1).evaluate hash) ∧
  True

/-! **Servers that fit.** A set of servers of an installation (`Installation.server`) _fits_ if it has at most $16$ elements, their words suffice (`WordsSuffice`), and the following conditions hold.
The ties fit (`Ties.Fit`) beside the byte strings of these servers.
Take any co-committed service, in the set or not, and let its proof bound allow $m$ batches on a copy. Let a batch of its length variant $0$ open $s_0$ symbols (`batchOpens`), and a copy suffice for $N$ batches (`batchesPerCopy`). There are $s \ge s_0$ and $r \le 64$ with $s (m + r) \le s_0 N$, such that the ties of the co-committed service open at most $r s$ symbols (`Ties.opens`). If the co-committed service has a tie, then $r \ge 1$. -/
def Installation.Fit {n} (V : Installation n)
    (servers : Finset V.Server) : Prop :=
  let data (i : servers) := V.server i
  servers.card ≤ 16 ∧
  WordsSuffice (fun i => (data i).schedules)
    (fun i => (data i).proverDescription)
    (fun i => (data i).bound) (fun i => (data i).commitmentOf) ∧
  V.ties.Fit (⋃ i, (data i).descriptions) ∧
  ∀ i, let S := V.server (.inl i)
    ∃ s ≥ batchOpens S.schedules, ∃ r ≤ 64,
      s * (S.bound.batches + r) ≤
        batchOpens S.schedules *
          batchesPerCopy S.schedules S.proverDescription ∧
      V.ties.opens i ≤ r * s ∧
      ∀ e, V.ties.setupOf e = i → 1 ≤ r

/-! **Installations with quiet secrets.** A public part _has quiet secrets_ if some installation with this public part has secrets (`Installation.Secrets`) that are quiet at its co-committed services (`CoServices.Secrets.Quiet`). -/
def PublicInstallation.HasQuietSecrets {n} (K : PublicInstallation n) :
    Prop :=
  ∃ (V : Installation n) (secrets : V.Secrets),
    V.publicPart = K ∧ secrets.coServices.Quiet

/-! **Commit indices that agree.** Take the indices of the commit IOPs (`Encoding`) of all servers and all searches. They _agree_ if any two of them with the same label are equal. -/
def PublicInstallation.IndicesAgree {n} (K : PublicInstallation n)
    (S : Searches) : Prop :=
  let index : (Fin K.coServices.count ⊕ Fin K.judges) × Bool ⊕ Fin S.count →
      Option PublicIndex
    | .inl (i, false) => (K.server i).iop.weights.index
    | .inl (i, true) => (K.server i).iop.safeguard.index
    | .inr j => (j.cast S.none).elim0
  ∀ a b, ∀ I ∈ index a, ∀ J ∈ index b, I.label = J.label → I = J

/-! **Installations that can hide.** An installation _can hide_ beside a list of searches if its co-committed services fit as a set of servers (`Installation.Fit`), its public part has quiet secrets, its commit indices agree (`PublicInstallation.IndicesAgree`), there are at most $16$ judge models and $16$ searches, and no judge model shares a commitment. -/
def Installation.CanHide {n} (V : Installation n) (S : Searches) :
    Prop :=
  V.Fit {i | i.isLeft} ∧ V.publicPart.HasQuietSecrets ∧
    V.publicPart.IndicesAgree S ∧ V.judges ≤ 16 ∧ S.count ≤ 16 ∧
    ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j

/-! **The error of an installation.** Let the co-committed services have $N$ copies (`CoServices.copies`), beside $J$ judge models. Within $t$ turns, the _error_ is $(N + 1) t / 2^{154} + J t^2 / 2^{172}$, or $(N + 1) t / 2^{156}$ without judge models and searches. -/
def Installation.error {n} (V : Installation n) (S : Searches) (t : ℕ) :
    ℝ≥0∞ :=
  (V.coServices.copies + 1) * t /
      2 ^ (if V.judges + S.count = 0 then 156 else 154) +
    V.judges * t ^ 2 / 2 ^ 172

end Statements
