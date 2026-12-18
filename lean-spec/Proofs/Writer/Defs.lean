-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.RecipeEq
import Proofs.Prover.Defs

/-! What the page's provers must share with the implementation's interactive provers for the two to write
the same files. The theorems are in `Proofs.Writer.Main`, and helpers in `Proofs.Writer.Kernel`. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Coins)
open FlashProve (Iop.Prover Iop.Scheme Iop.Words Iop.Online Iop.Family Iop.FamilyLayout)
variable {β Secret Secret' : Type}

/-- Each toss treats any number of coins as it treats some list of the right length. -/
def Robust : Iop.Prover ℕ β → Prop
  | .done _ _ => True
  | .message _ next | .oracle _ _ _ next | .answer _ _ next => Robust next
  | .toss count next => (∀ n coins, Coins n coins → ∃ coins', Coins count coins' ∧ next coins = next coins') ∧
    ∀ coins, Robust (next coins)

/-- Counting from `i`, the number of each oracle sent is `ok`. -/
def Sends (ok : ℕ → Prop) : Iop.Prover ℕ β → ℕ → Prop
  | .done _ _, _ => True
  | .message _ next, i | .answer _ _ next, i => Sends ok next i
  | .oracle _ _ _ next, i => ok i ∧ Sends ok next (i + 1)
  | .toss _ next, i => ∀ coins, Sends ok (next coins) i

/-- The implementation's table of salts for `trees` trees agrees with the page's at tree `i`. -/
def Room (trees i : ℕ) : Prop := i < trees ∨ trees = 2 ^ 26

/-- A strategy of the page is a prover of the implementation. See `plays_kernel`. -/
structure Plays (trees : ℕ) (s : Strategy) (src : Iop.Prover ℕ β) : Prop where
  same : s = Check.strategyOf src
  robust : Robust src
  sends : Sends (Room trees) src 0

/-- The implementation's `Scheme.Accepts`, for the setup proof or the link proof. -/
abbrev Accepts (scheme : Iop.Scheme ℕ Secret') (linking : Bool) (string : List Bytes) (prover : scheme.Prover)
    (next : Iop.Words ℕ → Bytes × Bytes → Prop) : Prop :=
  FlashProve.Iop.Scheme.Accepts { scheme with offline := bif linking then scheme.link else scheme.offline } string
    ⟨prover.secret, prover.randomness, prover.copy, prover.attempt⟩ 1 next

/-- A committer of the page is one of the implementation. -/
structure Commits (trees : ℕ) (S : Encoding Secret) (secret : Secret) (c : Committer S)
    {scheme : Iop.Scheme ℕ Secret'} (prover : scheme.Prover) (string : List Bytes) : Prop where
  word : ∀ place < S.word.symbols,
    scheme.encode string prover.secret prover.randomness place = S.encode string secret c.randomness place
  answer : ∀ point : Bytes, point.length = 32 →
    scheme.answer string prover.secret prover.randomness point = S.honestOutOfDomainAnswer string secret c.randomness point
  copy : ∀ place < S.copy.symbols, prover.copy string 1 place = c.copy string place
  plays : ∀ second (point : Bytes), point.length = 32 →
    Plays trees (c.prover second string point []) (prover.attempt string second point)

/-- The committer at one point of the index. -/
abbrev _root_.Statements.Committer.at {S : Encoding Secret} (c : Committer S) (point : Bytes) : Committer S :=
  { c with prover second string x _ := c.prover second string x point }

theorem Commits.plain {trees} {S : Encoding Secret} {secret} {c : Committer S} {scheme : Iop.Scheme ℕ Secret'} {prover : scheme.Prover} {string}
    (k : Commits trees S secret (c.at []) prover string) : Commits trees S secret c prover string := ⟨k.1, k.2, k.3, k.4⟩

/-- The committer of a link: the first one's secret and word, with a new copy and proof. -/
abbrev linked {scheme : Iop.Scheme ℕ Secret'} (first : scheme.Prover) (link : FlashProve.Iop.LinkProver ℕ) : scheme.Prover :=
  ⟨first.secret, first.randomness, link.copy, link.attempt⟩

/-- A family of the implementation with a safeguard and numbers as names, and its layout. For a kernel `S` it is
`⟨_, S.strings.stringLength, S.model.scheme, S.indexScheme, S.strings.batch, S.spun⟩`. -/
structure Source (T : ServiceTypes) where
  G : Type
  stringLength : ℕ
  model : Iop.Scheme ℕ T.Weights
  guard : Iop.Scheme ℕ G
  batch : T.Mode → Iop.Online ℕ ℕ
  layout : Iop.FamilyLayout T.Mode ℕ T.Proof

variable {T : ServiceTypes} (Z : Source T)

abbrev Source.family : Iop.Family T.Mode T.Weights Z.G ℕ :=
  { Name := ℕ, stringLength := Z.stringLength, model := Z.model, safeguard := some Z.guard, batch := Z.batch }
abbrev Source.iop (m : T.Mode) := FlashProve.Iop.Family.at (T := T) Z.family m
abbrev Source.laid (m : T.Mode) := FlashProve.Iop.FamilyLayout.at (T := T) Z.family Z.layout m

/-- The protocols match, and no toss asks for more work than the work rule guarantees. -/
structure Source.Fits (P : HolographicProtocol) (μ : P.BatchLayout → T.Mode) (trees : ℕ) : Prop where
  nonempty : Nonempty P.BatchLayout
  same : ∀ p, P.Matches p ((Z.iop (μ p)).laidOutWithLinks (Z.laid (μ p)))
  string : Z.layout.randomString.length = Z.stringLength
  work : ∀ p options j, ((Z.layout.batch (μ p)).online options).work j ≤ 32
  two : 2 ≤ trees
  most : trees ≤ 2 ^ 26
  slots : ∀ p, P.maxBatchSize p ≤ trees ∨ trees = 2 ^ 26

/-- An online prover of the page is one of the implementation, which the implementation's verifier accepts. -/
structure Source.Proves (trees : ℕ) (linking : Bool) (a : Z.model.Prover) (b : Z.guard.Prover) (m : T.Mode)
    (texts : Texts) (online : OnlineProver) (prover : (Z.iop m).Prover) : Prop where
  copy : prover.copy = 1
  entry : ∀ slot < (Z.batch m).slots, prover.entry slot = ⟨(online.masks [] slot).1, List.replicate 20 0,
    (online.masks [] slot).2, (texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2⟩
  options : ∀ string data data' second, (prover.attempt string data data' second).1 = [0, second.toUInt8]
  plays : ∀ string, Coins Z.stringLength string → ∀ second (sample sample' : Bytes),
    sample.length = Z.model.indexLength → sample'.length = Z.guard.indexLength →
    Plays trees (online.prover second string sample sample' []) (prover.attempt string (sample, []) (sample', []) second).2
  /-- The implementation's `AcceptsBatch`. -/
  accepts : ∀ string, Coins Z.stringLength string → Accepts Z.model linking string a fun words data =>
    Accepts Z.guard linking string b fun more data' => ∀ second : Bool,
      ((Z.batch m).online string (prover.attempt string data data' second).1 data data').Accepts (¬second)
        (fun _ _ => True) (prover.attempt string data data' second).2 (words ++ more)

variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets) (μ : P.BatchLayout → T.Mode)
  (Good : P.BatchLayout → Texts → Prop) (trees : ℕ) {Tape : T.Mode → Type} (tape : ∀ m, RandomizedOracleAlgorithm (Tape m))

/-- At these tapes, the page's provers are the implementation's committers `a` and `b` and its online provers. -/
structure Source.Follows (ρ : H.Tape) (ρ' : Option H.LinkTape) (a : Z.model.Prover) (b : Z.guard.Prover)
    (online : ∀ m, Tape m → Texts → (Z.iop m).Prover) : Prop where
  work : ∀ second j, (Z.layout.model.proof ρ'.isSome second).work j ≤ 32 ∧
    (Z.layout.safeguard.proof ρ'.isSome second).work j ≤ 32
  model : ∀ string, Coins Z.stringLength string → Commits trees P.weights secrets.1 (H.committers secrets ρ ρ').1 a string
  guard : ∀ string, Coins Z.stringLength string → Commits trees P.safeguard secrets.2 (H.committers secrets ρ ρ').2 b string
  accepts : ∀ string, Coins Z.stringLength string →
    (∃ next, Accepts Z.model ρ'.isSome string a next) ∧ ∃ next, Accepts Z.guard ρ'.isSome string b next
  batch : ∀ hash p texts, Good p texts → Coupled
    (fun τ t => Z.Proves trees ρ'.isSome a b (μ p) texts (H.onlineProver p secrets ρ ρ' τ texts) (online (μ p) t texts))
    ((H.sampleBatchTape p).run hash) ((tape (μ p)).run (ruledHash hash))

variable {Secrets Report Fresh : Type} (provers : FlashProve.Iop.Provers (T := T) Z.family Secrets Tape) (x : Secrets)

/-- `Follows` before any renewal. -/
abbrev Source.FollowsFirst (ρ : H.Tape) (r : T.Randomness) : Prop :=
  Z.Follows H secrets μ Good trees tape ρ none (provers.committers x r).model ((provers.committers x r).safeguard _ rfl)
    fun m => provers.prover m x r

/-- `Follows` after a renewal with these link provers, where the online provers use `renewed`. -/
abbrev Source.FollowsLink (ρ : H.Tape) (ρ' : H.LinkTape) (r : T.Randomness)
    (links : FlashProve.Iop.LinkProver ℕ × FlashProve.Iop.LinkProver ℕ) (renewed : T.Randomness) : Prop :=
  Z.Follows H secrets μ Good trees tape ρ (some ρ') (linked (provers.committers x r).model links.1)
    (linked ((provers.committers x r).safeguard _ rfl) links.2) fun m => provers.prover m x renewed

variable {provers} (laws : FlashProve.Iop.Hiding provers Report) (draws : laws.honest.Draws)

/-- `Spun.dressed` and `Troupe.dressed` have this form. -/
abbrev Source.dressed := laws.honest.laidOut Z.laid draws trees (2 ^ 35)

/-- `Spun.later` and `Troupe.later` have this form. -/
def Source.later (draw : RandomizedOracleAlgorithm Fresh)
    (linkers : Secrets → T.Randomness → Fresh → FlashProve.Iop.LinkProver ℕ × FlashProve.Iop.LinkProver ℕ)
    (renew : T.Randomness → Fresh → T.Randomness) :
    FlashProve.Compiler.LinkStrategies (T := { T with Randomness := T.Randomness × Salts })
      (fun m => ((Z.iop m).dress (Z.laid m)).salted) Secrets fun m => Tape m × Salts where
  links m := (Z.iop m).links (Z.laid m)
  Fresh := Fresh × Salts
  draw := FlashProve.Compiler.withSalts draw trees (2 ^ 35) 32
  provers _ x r _ fresh :=
    ((linkers x r.1 fresh.1).1.laidOut (Z.model.dress Z.layout.model).copy.2 Z.layout.model fresh.2,
      (linkers x r.1 fresh.1).2.laidOut (Z.guard.dress Z.layout.safeguard).copy.2 Z.layout.safeguard (KL.upper fresh.2))
  strategy m x r fresh := (Z.dressed trees laws draws).strategy m x (renew r.1 fresh.1, r.2)

end Proofs.Writer
