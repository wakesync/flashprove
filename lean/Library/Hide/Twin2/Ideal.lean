-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Ideal.lean: the concrete render, MakerViews at the maker with explicit salts, and world I under J but for overload, at any side.
-/
import Hide.Twin2.StartView

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (keys : List HeldKey) (oracles : ℕ) (S : Finset At) (S' : T.Mode → Finset Bd) (v : BitString → Option Digest) (string : List Bytes) (table : Table)

/-- **The render.** -/
@[reducible] def renderAt : Render honest (Σ mode, (protocol mode).Outcome) where
  Ahead := At → Digest
  AheadOf _ := Bd → Digest
  Kept := Shelf
  law := Addr.labLaw S
  lawAt mode := Addr.labLaw (S' mode)
  coins := coinsAt honest
  tosses _ ω := tossesAt ω Bd.proof
  start := startJ honest keys v string table
  draft := draftJ oracles v

variable {honest keys string} {admits sizes} (form : honest.Form admits sizes) {secrets : Secrets} (starts : honest.Starts secrets string)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include form starts may in
theorem runs_of {coins randomness} (drawn : randomness ∈ (lawOf honest.sample).support) (kept : honest.KeptOffline honest.first secrets string coins randomness) {b} (okb : ok b) :
    honest.Runs ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ admits :=
  let ⟨names, _, keptIff, _⟩ := at_first string secrets form.toSmall b.mode coins randomness
  ⟨may b okb, names ▸ starts.2, drawn, keptIff.2 kept⟩

/-- **MakerViews at explicit salts.** -/
def makerViews : MakerViews (renderAt honest keys sizes.oracles S S' v string table) string secrets (seenBy honest string secrets members side.told) (fun mode => (protocol mode).slots)
    (makerS honest S S' v (startOk honest) secrets string side keys) table ok where
  pub := pubS honest keys v string S S' secrets side
  origin := originS honest keys v string S S' secrets side
  good := GoodS honest keys v string S S' secrets side
  started := start_shelved honest keys v string table S S' secrets side form.toSmall starts covers
  start := start_views honest keys v string table S S' secrets side form.toSmall starts covers
  draft _ good b okb t := draft_views form good.1 S' v side members b (texts b) (runs_of form starts members ok may good.2.1 good.2.2 okb) t

theorem drafter_salts (draft) : honest.drafter.salts (trim 0 draft) = honest.drafter.salts draft := rfl

include form starts covers texts may in
/-- **World I lies under J but for overload.** -/
theorem makerI_slack {leak bounds} (hides : honest.Hides leak admits bounds) (nodup : keys.Nodup) (told)
    (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seenBy honest string secrets members side.told coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (slots programmed) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary) {n most : ℕ} (few : n ≤ most) (event) :
    (∑' a, Set.indicator event (fun a => ((draftedI honest.drafter programmed (honest.makerI (startLetters honest S S' v (startOk honest) secrets string) secrets string side) table
        (fun mode => (protocol mode).slots) slots).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability ((((renderAt honest keys sizes.oracles S S' v string table).frame honest.drafter (fun mode => (protocol mode).slots) slots).freeRun hides string told
        scheduler adversary n).map (·.1)) event + overload (protocol honest.first).model.copies bounds.serves most := by
  rw [experiment_salted honest S S' v (startOk honest) secrets string side keys form nodup fun _ _ h => h]
  exact (makerViews S S' v table form starts covers side members texts ok may).slack _ _ slots hides told programmed drafter_salts starts under fits adversary few event

end FlashProve.Compiler.Twin2
