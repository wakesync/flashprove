-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CountsAtL.lean: the sizes of files with links, at the salted makers. About definitions, not programs.
-/
import Hide.Twin2.SaltLengthL
import Hide.Twin2.LinkShown
import Hide.Twin2.LinkFit
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-- **A draft's sizes**, at any honest side. -/
theorem draft_size {honest : Honest protocol Secrets Tape Report} {admits sizes} (form : honest.Form admits sizes) {string secrets coins randomness} {value : Value protocol Tape} {shelf : Shelf}
    (h : Shelved honest value shelf secrets string coins randomness) (heads : HeadsOf value.kept) (S v) (side : Side protocol Report) (b : Batch T.Mode) {members}
    (texts : side.texts b = members.map fun member : ClientRequest × Bool => (member.1.prompt, member.1.output))
    (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits) {t r} (ho : fileB t (draftLaw honest S v side value b) (some r) ≠ 0) :
    r.2.2.length ≤ 4 ∧ (r.1.now ++ r.1.shut).length ≤ 2 * sizes.slots + sizes.batch := by
  obtain ⟨program, a, run⟩ := fileB_some ho
  obtain ⟨P, hP, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨told, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨d, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff ..).1 a
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  obtain ⟨w, hw, rfl⟩ := runL_then.1 run
  exact ⟨runL_length _ _ _ w (bound_skip v _ _ (heads.bound _)) hw, (split_length _ _).trans_le (seated_few form h S v side b texts runs P hP d ω w.1 c.1)⟩

/-- The log of a release at labels is no longer than its questions. -/
theorem held_length {honest : Honest protocol Secrets Tape Report} {admits sizes} (form : honest.Form admits sizes) {secrets string} (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {ρ} (hρ : ρ ∈ (lawOf honest.sample).support) (ω : At → Digest) (h' : Hash) :
    (Addr.labRun ω (bothHeld (protocol honest.first) (heldOf honest secrets string ω ρ).1 ((preOf (protocol honest.first)).evaluate h'))).2.length ≤ sizes.start := by
  obtain ⟨h, hstring⟩ := drawn
  refine le_of_eq_of_le (congrArg List.length (both_trim (protocol honest.first) (honest.committers honest.first secrets ρ) string _ ω).1.symm) (log_length_le ω _ ?_)
  have bound := (form.offline secrets string (fun _ => ⟨default, default, default⟩) starts ρ hρ).1
  rw [hstring]
  exact both_fewer _ _ h _ _ _ bound

theorem own_length {A : Type} (log : List (Addr.Entry A)) (own : A → Prop) (cls : A → Class) :
    (logEntries (log.filter fun e => own e.1 ∧ cls e.1 = .now) ++ logEntries (log.filter fun e => own e.1 ∧ ¬ cls e.1 = .now)).length ≤ log.length := by
  rw [← split_length log cls]
  simp only [List.length_append, logEntries, List.length_map]
  exact Nat.add_le_add (List.Sublist.length_le (List.monotone_filter_right _ fun e => by simp)) (List.Sublist.length_le (List.monotone_filter_right _ fun e => by simp))

variable {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {links : ℕ} {admits sizes}
  (formLinks : honest.FormLinks later links admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (v : BitString → Option Digest) (keys : List HeldKey)

theorem atLink_drawn {n : ℕ} {ρ fresh} (hρ : ρ ∈ (lawOf honest.sample).support) (hf : fresh ∈ (lawOf later.draw).support) :
    (ρ, fresh) ∈ (lawOf (honest.atLink later n).sample).support := by
  simp only [Honest.atLink, lawOf, Twin2.run_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨ρ, hρ, (PMF.mem_support_bind_iff ..).2 ⟨fresh, hf, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

include formLinks starts drawn in
/-- **A link's sizes and heads.** -/
theorem link_size {k : KeptS later} {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) (hρ : k.1.2.1 ∈ (lawOf honest.sample).support) {x : LinkDrawS later} (hf : x.1 ∈ (lawOf later.draw).support)
    {program t r} (e : linkAtS honest later v secrets string keys k n x = some program) (run : runL program t r ≠ 0) :
    r.2.2.length ≤ sizes.start - (protocol honest.first).randomString.length ∧ (r.1.now ++ r.1.shut).length ≤ sizes.start ∧ HeadsOf r.1.result.2.2.2.kept := by
  obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
  unfold fileLV at e'
  split_ifs at e'
  obtain rfl := Option.some.inj e'
  obtain ⟨u, hu, rfl⟩ := runL_then.1 run
  obtain ⟨w, hw, rfl⟩ := runL_then.1 hu
  have form := formLinks.after n ⟨one, le⟩
  have starts' : (honest.atLink later n).Starts secrets string := starts
  have hashes := runL_evaluate _ _ w hw (fun x => (w.2.1 x).getD default) fun x d e => by simp [e]
  rw [evaluate_withValues] at hashes
  refine ⟨runL_length _ _ _ w (bound_skip v _ _ (names_le form starts').2) hw, (own_length _ _ _).trans ?_, fun c => ?_⟩
  · refine le_of_eq_of_le (both_salted (later.after honest.first) _ _ keys _ _) ?_
    have := held_length form starts' drawn (atLink_drawn hρ hf) (joinL linkOwn k.1.1 x.2.1) (hashWithValues v fun x => (w.2.1 x).getD default)
    rw [hashes]
    simp only [heldOf, coinsAt] at this
    rw [show anchorShapes (later.after (honest.atLink later n).first) = anchorShapes (protocol honest.first) from anchorShapes_via ..] at this
    exact this
  · have ranged {p : Alg Bytes} (h : Headed p) : Headed (if 1 ≤ c ∧ c ≤ (protocol honest.first).model.copies then p else pure []) := by
      split_ifs; exacts [h, .inl ⟨_, rfl⟩]
    refine ⟨ranged ?_, ranged ?_⟩
    · simp only [bothHeld, labRun_bind, labRun_pure]
      exact headed_held _ 0 _ _ _ c
    · simp only [bothHeld, labRun_bind, labRun_pure]
      cases (protocol honest.first).safeguard with
      | none => exact .inl ⟨_, rfl⟩
      | some part => exact headed_held _ 1 _ _ _ c

include starts drawn in
/-- **The start's sizes and heads**, at any salts and any cut. -/
theorem setup_size (form : honest.Form admits sizes) {ok ω ρ σ} (hρ : ρ ∈ (lawOf honest.sample).support) {program t r}
    (e : fileV (honest.lives later links) v ok string ω (saltBoth honest keys σ (setupHolds honest secrets string (coinsAt honest ω) ρ)) = some program) (run : runL program t r ≠ 0) :
    r.2.2.length + (r.1.now ++ r.1.shut).length ≤ sizes.start - (protocol honest.first).randomString.length + sizes.start ∧ HeadsOf r.1.result.2.2.kept := by
  unfold fileV at e
  split_ifs at e
  obtain rfl := Option.some.inj e
  obtain ⟨w, hw, rfl⟩ := runL_then.1 run
  have hashes := runL_evaluate _ _ w hw (fun x => (w.2.1 x).getD default) fun x d e => by simp [e]
  rw [evaluate_withValues] at hashes
  refine ⟨Nat.add_le_add (runL_length _ _ _ w (bound_skip v _ _ (names_le form starts).2) hw) ((split_length _ _).trans_le ?_), heads_filed _ string ω _ _⟩
  refine le_of_eq_of_le (both_salted (protocol honest.first) _ _ keys _ _) ?_
  rw [hashes]
  exact held_length form starts drawn hρ ω _

/-! ## The salted makers -/

variable (honest later links secrets string) (S : Finset At) in
/-- **What holds of all that the late maker keeps**: shelved in its life, drawn, with heads. -/
def GoodL (k : KeptS later) : Prop := GoodSL honest later links secrets string k ∧ startDraws honest S keys k.1 ≠ 0 ∧ HeadsOf k.2.2.kept

variable (honest later links secrets string) (S : Finset At) in
/-- The same ahead: the links' randomness is drawn. -/
def GoodAhead (k : KeptS later × (ℕ → LinkDrawS later)) : Prop :=
  GoodL honest later links secrets string keys S k.1 ∧ ∀ n, 1 ≤ n → n ≤ links → (k.2 n).1 ∈ (lawOf later.draw).support

variable (form : honest.Form admits sizes) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (S : Finset At) (S' : T.Mode → Finset Bd)
  (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = []) (table : Table)

include formLinks starts form texts may in
theorem draftL_size {k : KeptS later} (good : GoodL honest later links secrets string keys S k) {b} (okb : ok b) {t r}
    (ho : fileB t (draftLaw (T := livesTypes later) (honest.lives later links) S' v side k.2.2 b) (some r) ≠ 0) :
    r.2.2.length ≤ 4 ∧ (r.1.now ++ r.1.shut).length ≤ 2 * sizes.slots + sizes.batch := by
  obtain ⟨⟨hρ, kept, ⟨-, shelf⟩ | ⟨one, le, x, hf, kept', shelf⟩⟩, -, heads⟩ := good
  · have form' := form_lives honest later form formLinks
    refine draft_size form' shelf heads S' v side b (texts b) (runs_of (honest := honest.lives later links) form' starts members ok may
      (coins := coinsAt honest k.1.1) (randomness := (none, k.1.2.1)) ?_ kept okb) ho
    rw [lawOf_lives]; exact (PMF.mem_support_map_iff ..).2 ⟨_, hρ, rfl⟩
  · have form' := formLinks.after _ ⟨one, le⟩
    rw [draftLaw_after honest later links k.2.1] at ho
    exact draft_size form' shelf heads S' v (side.after later) b (texts b)
      (runs_of (honest := honest.atLink later k.2.1) form' starts members ok may (atLink_drawn hρ hf) kept' okb) ho

include formLinks starts drawn covers in
/-- A link at a draw, or the empty file where it is dropped. -/
theorem linkAt_size {k : KeptS later} (good : GoodL honest later links secrets string keys S k) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) {x : LinkDrawS later}
    (hf : x.1 ∈ (lawOf later.draw).support) {program t r}
    (e : linkAtS honest later v secrets string keys k n x = some program ∨ linkAtS' honest later v secrets string keys k n x = some program) (run : runL program t r ≠ 0) :
    r.2.2.length ≤ sizes.start - (protocol honest.first).randomString.length ∧ (r.1.now ++ r.1.shut).length ≤ sizes.start ∧
      GoodL honest later links secrets string keys S r.1.result.2 := by
  have main (e : linkAtS honest later v secrets string keys k n x = some program) : r.2.2.length ≤ sizes.start - (protocol honest.first).randomString.length ∧
      (r.1.now ++ r.1.shut).length ≤ sizes.start ∧ GoodL honest later links secrets string keys S r.1.result.2 := by
    obtain ⟨a, b, heads⟩ := link_size formLinks starts drawn v keys one le good.1.1 hf e run
    obtain ⟨g, rfl, facts⟩ := link_good honest later v secrets string keys formLinks starts covers good.1.1 one le hf e
    obtain ⟨w, -, rfl⟩ := runL_then.1 run
    obtain ⟨tag, life, linked⟩ := facts w.1
    refine ⟨a, b, ⟨?_, ?_, .inr ⟨?_, ?_, x, linked⟩⟩, ?_, heads⟩ <;> simp only [tag, life]
    exacts [good.1.1, good.1.2.1, one, le, good.2.1]
  refine e.elim main fun e => ?_
  unfold linkAtS' at e
  split_ifs at e
  · exact main e
  · obtain rfl := Option.some.inj e
    obtain rfl := pure_mass run
    exact ⟨Nat.zero_le _, Nat.zero_le _, good⟩

include starts drawn form covers in
theorem setup_good {cut ω ρ σ} (implies : ∀ h, cut ω h → startOk honest ω h) (hω : ω ∈ (Addr.labLaw S).support) (hρ : ρ ∈ (lawOf honest.sample).support) (hσ : σ ∈ (saltsLaw keys).support) {program t r}
    (e : fileV (honest.lives later links) v cut string ω (saltBoth honest keys σ (setupHolds honest secrets string (coinsAt honest ω) ρ)) = some program) (run : runL program t r ≠ 0) :
    r.2.2.length + (r.1.now ++ r.1.shut).length ≤ sizes.start - (protocol honest.first).randomString.length + sizes.start ∧
      GoodL honest later links secrets string keys S ((ω, ρ, σ), 0, r.1.result.2.2) := by
  obtain ⟨a, heads⟩ := setup_size starts drawn v keys form hρ e run
  unfold fileV at e
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  obtain ⟨w, -, rfl⟩ := runL_then.1 run
  obtain ⟨kept, -, -, shelf⟩ := setup_render honest later secrets string keys starts covers form.toSmall hρ ω σ w.1 (implies _ c)
  exact ⟨a, ⟨hρ, kept, .inl ⟨rfl, shelf⟩⟩, (PMF.mem_support_bind_iff ..).2 ⟨ω, hω, (PMF.mem_support_bind_iff ..).2 ⟨ρ, hρ, (PMF.mem_support_map_iff ..).2 ⟨σ, hσ, rfl⟩⟩⟩, heads⟩

include form in
theorem salts_few (draft x) (m : lawOf (((honest.lives later links).drafter).salts draft) x ≠ 0) : x.2.length ≤ sizes.slots := by
  simp only [Honest.drafter, lawOf, Twin2.run_bind] at m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  simpa using (form.slots draft.outcome.1).2

include formLinks starts drawn form covers texts may in
/-- **The sizes of the late maker's files.** -/
theorem fileSizes_late : FileSizes ((honest.lives later links).drafter) (makerSL (T := T) honest later links v secrets string S S' side keys) table
    (fun mode => (protocol mode).slots) (protocol honest.first).slots (GoodL honest later links secrets string keys S) ok
    (sizes.start - (protocol honest.first).randomString.length + sizes.start) 4 (2 * sizes.slots + sizes.batch) sizes.slots where
  start r ho := by
    obtain ⟨program, a, b⟩ := fileB_some ho
    obtain ⟨ω, hω, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨ρ, hρ, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨σ, hσ, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨o, ho', e⟩ := (PMF.mem_support_map_iff ..).1 a
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ho'
    obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, hw, rfl⟩ := runL_then.1 b
    exact setup_good starts drawn v keys form covers S (fun _ h => h) hω hρ hσ e' hw
  draft k b good okb t r ho := draftL_size formLinks starts v keys form S S' side members texts ok may good okb ho
  slotsOf mode := (form.slots mode).2
  slots := (form.slots _).2
  bitChecked _ := (form.slots _).2
  salts := salts_few form

include formLinks starts drawn covers in
/-- **LinkSizes.size, late.** -/
theorem size_late (k : KeptS later) (n : ℕ) (t : Table) (r) (good : GoodL honest later links secrets string keys S k) (one : 1 ≤ n) (le : n ≤ links)
    (ho : fileB t ((linkDrawsS later S keys).map (linkAtS' honest later v secrets string keys k n)) (some r) ≠ 0) :
    r.2.2.length ≤ sizes.start - (protocol honest.first).randomString.length ∧ (r.1.now ++ r.1.shut).length ≤ sizes.start ∧
      GoodL honest later links secrets string keys S r.1.result.2 := by
  obtain ⟨program, a, b⟩ := fileB_some ho
  obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 a
  exact linkAt_size formLinks starts drawn v keys covers S good one le (both_ne hx).1 (.inr e) b

include formLinks starts drawn form covers texts may in
/-- **The sizes of the files of the maker ahead.** -/
theorem fileSizes_ahead : FileSizes ((honest.lives later links).drafter) (makerAS (T := T) honest later links v secrets string S S' side keys) table
    (fun mode => (protocol mode).slots) (protocol honest.first).slots (GoodAhead honest later links secrets string keys S) ok
    (sizes.start - (protocol honest.first).randomString.length + sizes.start) 4 (2 * sizes.slots + sizes.batch) sizes.slots where
  start r ho := by
    obtain ⟨program, a, b⟩ := fileB_some ho
    obtain ⟨ω, hω, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨x, hx, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨σ₀, hσ, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨σ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨o, a₁, e⟩ := (PMF.mem_support_map_iff ..).1 a
    obtain ⟨p, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨o', a', e'⟩ := (PMF.mem_support_map_iff ..).1 a₁
    obtain rfl := (PMF.mem_support_pure_iff ..).1 a'
    obtain ⟨p', e'', rfl⟩ := Option.map_eq_some_iff.1 e'
    obtain ⟨w, hw, rfl⟩ := runL_then.1 b
    obtain ⟨u, hu, rfl⟩ := runL_then.1 hw
    obtain ⟨ρ, hρ, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨g, hg, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    have := setup_good (links := links) starts drawn v keys form covers S (fun _ h => h.1) (both_ne hω).1 hρ hσ e'' hu
    exact ⟨this.1, this.2, fun n one le => Twin2.draws_mem _ (List.mem_range'_1.2 ⟨one, by omega⟩) g hg⟩
  draft k b good okb t r ho := draftL_size formLinks starts v keys form S S' side members texts ok may good.1 okb ho
  slotsOf mode := (form.slots mode).2
  slots := (form.slots _).2
  bitChecked _ := (form.slots _).2
  salts := salts_few form

include formLinks starts drawn covers in
/-- **LinkSizes.size, ahead**, at linkAtS or linkAtS'. -/
theorem size_ahead {linkAt} (which : linkAt = linkAtS honest later v secrets string keys ∨ linkAt = linkAtS' honest later v secrets string keys)
    (k : KeptS later × (ℕ → LinkDrawS later)) (n : ℕ) (t : Table) (r) (good : GoodAhead honest later links secrets string keys S k) (one : 1 ≤ n) (le : n ≤ links)
    (ho : fileB t (linkAhead linkAt k n) (some r) ≠ 0) :
    r.2.2.length ≤ sizes.start - (protocol honest.first).randomString.length ∧ (r.1.now ++ r.1.shut).length ≤ sizes.start ∧
      GoodAhead honest later links secrets string keys S r.1.result.2 := by
  obtain ⟨program, a, b⟩ := fileB_some ho
  obtain ⟨o, a, e⟩ := (PMF.mem_support_map_iff ..).1 a
  obtain rfl := (PMF.mem_support_pure_iff ..).1 a
  obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨w, hw, rfl⟩ := runL_then.1 b
  have := linkAt_size formLinks starts drawn v keys covers S good.1 one le (good.2 n one le) (which.imp (· ▸ e') (· ▸ e')) hw
  exact ⟨this.1, this.2.1, this.2.2, good.2⟩

end FlashProve.Compiler.Twin2
