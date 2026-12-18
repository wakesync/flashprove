-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/BatchL.lean: a batch's step of the marked world in any life: its abort and the guess at what it hides, from the lemmas on one batch at the honest side of that life.
About definitions, not programs.
-/
import Hide.Twin2.RowsAtL
import Hide.Twin2.CountsAtL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

section one
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) {secrets : Secrets} {string}
  (starts : honest.Starts secrets string) (side : Side protocol Report) {coins randomness} {value : Value protocol Tape} {shelf : Shelf}
  (h : Shelved honest value shelf secrets string coins randomness) (b : Batch T.Mode) {members : List (ClientRequest × Bool)}
  (texts : side.texts b = members.map fun member => (member.1.prompt, member.1.output)) (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits)

include hides form starts h texts runs in
/-- One batch's abort in the marked world of any maker whose draft is this side's. -/
theorem one_abort (heads : HeadsOf value.kept) (follows : let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
      ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    {verdictOf} {drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf} {M : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report}
    {rowsOf good most t s} (rows : RowsOf drafter (HasUse [6, 23, 24, 26]) M rowsOf) (knows : Knows M rowsOf good most t s) (functional : Functional (rowsOf s.2.1)) (table slotsOf slots)
    (draft : M.draft s.2.1 b = draftLaw honest (fun _ => draftAddrs sizes) unasked side value b) :
    (markedI drafter (HasUse [6, 23, 24, 26]) M table slotsOf slots).batch s b none ≤
      (hides.abort string + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
        t * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
  obtain ⟨l, len, all⟩ := knows.few
  refine (marked_batch_le rows knows functional b).trans ?_
  rw [draft, add_assoc _ (draftApart _ _ _ _ _)]
  refine add_le_add (draft_cut_at hides form starts unasked_quiet side h b texts runs follows)
    ((draft_misfit hides form h _ unasked side b texts runs (fun x m => by simp [unasked, m]) s.1.table s.2.2 l (fun x h => all x (layer_ne.2 h)) fun copy => runL_only _ _ (heads.only copy) _).trans ?_)
  gcongr

end one

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ)

def Value.home (value : Value (T := livesTypes later) protocol Tape) : Value (T := T) protocol Tape := ⟨value.kept, value.provers, value.log⟩
def Side.home (side : Side (T := livesTypes later) protocol Report) : Side (T := T) protocol Report := ⟨side.texts, side.told, side.follows⟩

theorem draftLaw_home (S v) (side : Side (T := livesTypes later) protocol Report) (value : Value (T := livesTypes later) protocol Tape) (b : Batch T.Mode) :
    draftLaw (honest.lives later links) S v side value b = draftLaw honest S v (side.home later) (value.home later) b := rfl

/-- What is kept serves batches: as the setup left it, or as a link did. -/
def ShelvedIn (secrets : Secrets) (string : List Bytes) (k : KeptS later) : Prop := k.1.2.1 ∈ (lawOf honest.sample).support ∧
  ((∃ shelf coins, Shelved honest (k.2.2.home later) shelf secrets string coins k.1.2.1 ∧ honest.KeptOffline honest.first secrets string coins k.1.2.1) ∨
    ∃ n ∈ Set.Icc 1 links, ∃ fresh, (k.1.2.1, fresh) ∈ (lawOf (honest.atLink later n).sample).support ∧ ∃ shelf coins,
      Shelved (honest.atLink later n) (k.2.2.after later) shelf secrets string coins (k.1.2.1, fresh) ∧ (honest.atLink later n).KeptOffline honest.first secrets string coins (k.1.2.1, fresh))

theorem GoodSL.shelvedIn {secrets string k} (h : GoodSL honest later links secrets string k) : ShelvedIn honest later links secrets string k :=
  ⟨h.1, h.2.2.imp (fun ⟨_, s⟩ => ⟨_, _, ⟨s.kept, s.drawn, s.provers, s.data, s.trees, s.log⟩, h.2.1⟩) fun ⟨one, le, x, fresh, kept, s⟩ => ⟨_, ⟨one, le⟩, x.1, atLink_drawn h.1 fresh, _, _, s, kept⟩⟩

/-- The late salted maker at the letters of both sides. -/
abbrev makerLateAt (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (S : Finset At) (side : Side (T := livesTypes later) protocol Report) (keys : List HeldKey) :=
  makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys

variable {honest later links} {leak admits bounds opens} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) (hidesLinks : honest.HidesLinks later hides links opens)
  (formLinks : honest.FormLinks later links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string) (side : Side (T := livesTypes later) protocol Report)
  (members : Batch T.Mode → List (ClientRequest × Bool)) (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = []) (S : Finset At) (keys : List HeldKey) (table : Table) (slots : ℕ)

include hides form hidesLinks formLinks starts texts may in
/-- **A batch's abort in any life.** -/
theorem batch_abortL
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        (side.home later).follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (followsAfter : ∀ n ∈ Set.Icc 1 links, ∀ b coins randomness, let before : Before (linkTypes later) Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      (honest.atLink later n).Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, ((honest.atLink later n).play before tape tosses).result.2 = true →
        (side.after later).follows b ((honest.atLink later n).prover before tape, honest.slot tape) ((honest.atLink later n).play before tape tosses).result.1)
    {rowsOf good most t s} (rows : RowsOf (drafterL honest later links) (HasUse [6, 23, 24, 26])
      (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) rowsOf)
    (knows : Knows (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) rowsOf good most t s) (heads : HeadsOf s.2.1.2.2.kept) (life : ShelvedIn honest later links secrets string s.2.1)
    (functional : Functional (rowsOf s.2.1)) {b} (okb : ok b) :
    (markedI (drafterL honest later links) (HasUse [6, 23, 24, 26]) (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) table
      (fun mode => (protocol mode).slots) slots).batch s b none ≤
      (hides.abort string + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
        t * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
  obtain ⟨drawn, ⟨shelf, coins, h, kept⟩ | ⟨n, inside, fresh, drawn', shelf, coins, h, kept⟩⟩ := life
  · have runs := runs_of form starts members ok may drawn kept okb
    exact one_abort hides form starts _ h b (texts b) runs heads (follows b _ _ runs) rows knows functional table _ slots (draftLaw_home honest later links _ _ side _ b)
  · have runs := runs_of (honest := honest.atLink later n) (formLinks.after n inside) starts members ok may drawn' kept okb
    refine (one_abort (hidesLinks.after n inside) (formLinks.after n inside) starts _ h b (texts b) runs heads (followsAfter n inside b _ _ runs) rows knows functional table _ slots
      (draftLaw_after honest later links n _ _ side _ b)).trans ?_
    gcongr
    exact hidesLinks.abort n inside string

include hides form hidesLinks formLinks starts texts may in
/-- **The guess at a batch's hidden inputs in any life.** -/
theorem batch_guessL (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (tellsAfter : ∀ n b coins randomness tape, side.told b (honest.slot tape) = told' b ((honest.atLink later n).told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (s : (markedI (drafterL honest later links) (HasUse [6, 23, 24, 26]) (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) table
      (fun mode => (protocol mode).slots) slots).State) (life : ShelvedIn honest later links secrets string s.2.1) {b} (okb : ok b)
    (guess : VerifiableInference.Shown (proofsOnly T.Mode (List ProofFiles) Report) × (markedI (drafterL honest later links) (HasUse [6, 23, 24, 26])
      (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) table (fun mode => (protocol mode).slots) slots).State → BitString) :
    (∑' x, if guess x.1 ∈ x.2.2 then (markedI (drafterL honest later links) (HasUse [6, 23, 24, 26])
      (makerSL honest later links unasked secrets string S (fun _ => draftAddrs sizes) side keys) table (fun mode => (protocol mode).slots) slots).batch s b (some x) else 0) ≤
      draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
  have hit : sizes.oracles / 2 ^ 256 + (2 * sizes.slots + sizes.batch : ℕ) / 2 ^ 512 + 3 * sizes.oracles * (2 * sizes.slots + sizes.batch : ℕ) * bounds.guess ≤
      draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
    unfold draftNew
    push_cast
    gcongr
    exact le_add_right (le_add_right le_add_self)
  refine le_trans ?_ hit
  obtain ⟨drawn, ⟨shelf, coins, h, kept⟩ | ⟨n, inside, fresh, drawn', shelf, coins, h, kept⟩⟩ := life
  · have runs := runs_of form starts members ok may drawn kept okb
    exact batch_guess form h _ _ (side.home later) b (texts b) hides runs (told' b) (tells b _ _) (seated_few form h _ _ (side.home later) b (texts b) runs)
      (drafterL honest later links) _ (makerLateAt honest later links sizes secrets string S side keys) table slots s (draftLaw_home honest later links _ _ side _ b) guess
  · have runs := runs_of (honest := honest.atLink later n) (formLinks.after n inside) starts members ok may drawn' kept okb
    exact batch_guess (formLinks.after n inside) h _ _ (side.after later) b (texts b) (hidesLinks.after n inside) runs (told' b) (tellsAfter n b _ _)
      (seated_few (formLinks.after n inside) h _ _ (side.after later) b (texts b) runs) (drafterL honest later links :) _ (makerLateAt honest later links sizes secrets string S side keys :) table slots s
      (draftLaw_after honest later links n _ _ side _ b) guess

end FlashProve.Compiler.Twin2
