-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Installations
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Rules that pick an installation.** Beside a list of searches (`Searches`), a _rule_ _names_ $k$ commitments, each of which is one of $n$ numbered commitments or that of a search. For any values of these $k$, it has a consistent installation with $n$ commitments (`Installation.Consistent`). All have the same number of choices of tables, and the same number of symbols in the word of each commitment (`CommitmentFormat`). One list of values is the _usual_ one. -/
structure InstallationRule (S : Searches) where
  (n k last : ℕ)
  named : Fin k → Fin n ⊕ Fin S.count
  pick : (values : Fin k → Commitment) → Installation n
  consistent : ∀ x, (pick x).Consistent
  choices : ∀ x, last + 1 = (pick x).coServices.last + 1
  symbols : Fin n → ℕ
  sized : ∀ x i g, let T := ((pick x).server i).schedules
    (halfOf T g).code.n =
      symbols (((pick x).server i).commitmentOf g)
  usual : Fin k → Commitment

/-! **The secrets of a rule.** Its _secrets_ are secrets for each of its installations (`Installation.Secrets`) and for the searches beside it (`Searches.Secrets`). A search whose commitment is named has the same collection and witnesses beside all of them. Under each choice of tables, any other named commitment has the same form (`ServerData.form`) and the same committed matrix in all of them. -/
structure InstallationRule.Secrets {S} (R : InstallationRule S) where
  each : ∀ x, (R.pick x).Secrets
  collections : (Fin R.k → Commitment) → S.Secrets
  sameCollection : ∀ x y j, .inr j ∈ Set.range R.named →
    collections x j = collections y j
  same : ∀ (c : Fin (R.last + 1)) x i g y j g',
    let holds x i g := (((R.pick x).server i).form g,
      (R.pick x).matrix (each x).coServices (each x).judge
        (c.cast (R.choices x)) i g)
    let k := ((R.pick x).server i).commitmentOf g
    .inl k ∈ Set.range R.named →
      ((R.pick y).server j).commitmentOf g' = k →
      holds x i g = holds y j g'

/-! **What is public of a rule.** A _public part_ has named commitments, a usual list, and a public part of an installation (`PublicInstallation`) for any values. -/
structure PublicRule (S : Searches) where
  (n k : ℕ)
  named : Fin k → Fin n ⊕ Fin S.count
  usual : Fin k → Commitment
  pick : (values : Fin k → Commitment) → PublicInstallation n

/-! **The public part of a rule.** A rule has a public part. -/
abbrev InstallationRule.publicPart {S} (R : InstallationRule S) :
    PublicRule S :=
  ⟨R.n, R.k, R.named, R.usual, fun x => (R.pick x).publicPart⟩

/-! **Picked interfaces.** The _picked interface_ of a family of interfaces is a given one of them, except that each turn, and what is published, also says which member it is for. -/
abbrev pickedInterface {ι : Type} (I : ι → Interface) (usual : ι) :
    Interface :=
  { I usual with
    Mode := Σ x, (I x).Mode, Published := Σ x, (I x).Published }

/-! **The interface of a rule.** A rule (`InstallationRule`) has the picked interface of its installations (`Installation.interface`). -/
abbrev InstallationRule.interface {S} (R : InstallationRule S) :=
  pickedInterface (fun x => (R.pick x).interface S) R.usual

/-! **The values that pick.** What an installation publishes _picks_ the list of the published values of the named commitments (`Installation.value`), or the usual list if two of them are equal. So a rule that names a commitment twice always picks the usual list. -/
def InstallationRule.values {S} (R : InstallationRule S)
    (published : R.interface.Published) : Fin R.k → Commitment :=
  let ⟨x, servers, _, searches⟩ := published
  let values := Sum.elim ((R.pick x).value servers)
    (fun j => (searches j).1) ∘ R.named
  if values.Injective then values else R.usual

/-! **The service of a rule.** The _service_ of a rule with its secrets (`InstallationRule.Secrets`) draws a choice of tables, with a key schedule or none (`Service.drawn`). It keeps the installation that it has picked, the state of that installation's service (`Installation.service`), and which installation each turn was for.
At the start it draws the randomness of each commitment (`drawShared`), with the greatest number of cells of any installation (`Installation.cells`), and proves the searches with the secrets beside the usual installation (`Searches.prove`).
To find the named commitments, it starts the usual installation from these results, and shows nothing of this. It proves the searches anew, with the secrets beside the installation that is picked, but keeps the first result for each named search. From these results and the same randomness, it starts this installation.
It passes on the turns for this installation and the asks about them, and refuses the others. -/
def InstallationRule.service {S} (R : InstallationRule S)
    (secrets : R.Secrets)
    (keys : Option (KeySchedule R.interface.Mode)) :
    Service R.interface := Service.drawn keys fun c =>
  let Z x shared searches := (R.pick x).service S (secrets.each x)
    (c.cast (R.choices x)) (pure shared) (pure searches)
  { State := Σ x shared searches,
      (Z x shared searches).State × List (Fin R.k → Commitment)
    start := do
      let shared ← inOrder fun _ =>
        drawShared (Finset.univ.sup fun x => (R.pick x).cells)
      let first ← S.prove (secrets.collections R.usual)
      let (_, trial, _) ← (Z R.usual shared first).start
      let x := R.values ⟨R.usual, trial⟩
      let anew ← S.prove (secrets.collections x)
      let searches j :=
        if .inr j ∈ Set.range R.named then first j else anew j
      let (C, published, state) ← (Z x shared searches).start
      pure (C, ⟨x, published⟩, ⟨x, shared, searches, state, []⟩)
    batch := fun ⟨x, a, b, state, turns⟩ ⟨y, mode⟩ requests =>
      if h : y = x then do
        let (proofString, package, state) ←
          (Z x a b).batch state (h ▸ mode) requests
        pure (proofString, package, ⟨x, a, b, state, turns ++ [y]⟩)
      else pure (none, fun _ => none, ⟨x, a, b, state, turns ++ [y]⟩)
    ask := fun ⟨x, a, b, state, turns⟩ turn what =>
      if turns[turn]? = some x then do
        let (answer, state) ←
          (Z x a b).ask state ((turns.take turn).count x) what
        pure (answer, ⟨x, a, b, state, turns⟩)
      else pure (none, ⟨x, a, b, state, turns⟩) }

/-! **Serving under a rule.** Under a hash function, a rule (`InstallationRule`) _serves_ in a view with bits, with given secrets, if what is published picks the installation that has published it (`InstallationRule.values`), and this installation serves (`Installation.Serves`) in the view that has only its turns, numbered in their order, and their asks. -/
def InstallationRule.Serves {S} (R : InstallationRule S)
    (secrets : R.Secrets) (hash : Hash)
    (view : ServiceView R.interface.withBits) : Prop :=
  let x := view.published.1
  let turns := view.batches.map (·.1.1)
  R.values view.published = x ∧
  (R.pick x).Serves S (secrets.each x) (secrets.collections x) hash
    { commitment := view.commitment
      published := view.published.2
      batches := view.batches.filterMap fun (⟨y, mode⟩, shown) =>
        if h : y = x then some (h ▸ mode, shown) else none
      asks := view.asks.filterMap fun (turn, asked) =>
        if turns[turn]? = some x
        then some ((turns.take turn).count x, asked) else none }

end Statements
