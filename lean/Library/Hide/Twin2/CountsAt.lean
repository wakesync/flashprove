-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CountsAt.lean: the sizes of the files of world I's maker with fresh salts (fileSizes_at), from Honest.Small; the heads that it keeps ask two questions
each (GoodH); the prescribed values are few (sparse_values). About definitions, not programs.
-/
import Hide.Twin2.Counts
import Hide.Twin2.GuessI
import Hide.Twin2.Ideal
import Hide.Twin2.StartTied
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {α β : Type}

/-! ## 1. Programs -/

theorem bound_mono {p : Alg α} {n m : ℕ} (h : p.asExperimentStep.QueryBound n) (le : n ≤ m) : p.asExperimentStep.QueryBound m := by
  induction le with
  | refl => exact h
  | step _ ih => exact bound_succ ih

theorem bound_skip (v : BitString → Option Digest) : ∀ (p : Alg α) (n : ℕ), p.asExperimentStep.QueryBound n → (p.withValues v).asExperimentStep.QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query x next, n + 1, h => by
    unfold DeterministicOracleAlgorithm.withValues
    split
    · exact bound_succ (bound_skip v _ n (h _))
    · exact fun d => bound_skip v _ n (h d)

theorem bound_bind {f : α → Alg β} {m : ℕ} (rest : ∀ a, (f a).asExperimentStep.QueryBound m) :
    ∀ (p : Alg α) (n : ℕ), p.asExperimentStep.QueryBound n → (p >>= f).asExperimentStep.QueryBound (n + m)
  | .done a, _, _ => bound_mono (rest a) (Nat.le_add_left _ _)
  | .query _ _, 0, h => h.elim
  | .query _ next, n + 1, h => by
    rw [Nat.add_right_comm]
    exact fun d => bound_bind rest (next d) n (h d)

/-- A string of so many pieces costs so many questions. -/
theorem string_bound (p : Alg β) : ∀ (names : List Bytes) (n : ℕ), (drawString names >>= fun _ => p).asExperimentStep.QueryBound n →
    names.length ≤ n ∧ p.asExperimentStep.QueryBound (n - names.length) := by
  haveI := lawful
  intro names
  induction names with
  | nil => exact fun n h => ⟨Nat.zero_le _, h⟩
  | cons a rest ih =>
    intro n h
    simp only [drawString, List.mapM_cons, bind_assoc, pure_bind] at h
    cases n with
    | zero => exact h.elim
    | succ n =>
      obtain ⟨a, b⟩ := ih n (h default)
      exact ⟨Nat.succ_le_succ a, by rwa [List.length_cons, Nat.succ_sub_succ]⟩

/-- A run on a table gives what some hash function gives. -/
theorem runL_evaluate : ∀ (p : Alg α) (t : Table) (z : α × Table × List BitString), runL p t z ≠ 0 → ∀ h : Hash, (∀ x d, z.2.1 x = some d → h x = d) → z.1 = p.evaluate h
  | .done a, t, z, m, _, _ => by obtain rfl := pure_mass m; rfl
  | .query x next, t, z, m, h, agree => by
    obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ (runL (.query x next) t).support from m)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have at_ : r.2 x = some r.1 := by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      show (t x).or _ = _
      cases t x <;> simp
    have e : h x = r.1 := agree _ _ ((runL_asked _ _ w hw).1 _ _ at_)
    show w.1 = (next (h x)).evaluate h
    rw [e]; exact runL_evaluate _ _ w hw h agree

theorem runL_then {p : Alg α} {f : α → β} {t r} : runL (p >>= fun a => pure (f a)) t r ≠ 0 ↔ ∃ w, runL p t w ≠ 0 ∧ (f w.1, w.2) = r := by
  rw [runL_map]; exact PMF.mem_support_map_iff ..

theorem hashes_fewer {Name Secret γ δ : Type} [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover)
    {k : Release Name → Alg γ} {k' : Bytes → Alg δ} (rest : ∀ x y, Fewer (k' x) (k y)) : Fewer (part.fileHashes >>= k') (part.release string prover >>= k) := by
  haveI := lawful
  simp only [Committed.release, Committed.commitment, bind_assoc, pure_bind]
  refine Fewer.drop default _ (Fewer.drop default _ (Fewer.drop default _ (Fewer.drop default _ (Fewer.drop default _ (Fewer.drop default _ ?_)))))
  refine Fewer.bind (fun _ => ?_) _
  refine Fewer.drop default _ ?_
  refine Fewer.drop default _ ?_
  refine Fewer.drop default _ ?_
  exact rest _ _

theorem pre_fewer {Weights Safeguard Verdict γ : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers)
    (k : Release protocol.Name × Release protocol.Name → Alg γ) : Fewer (drawString protocol.randomString >>= fun _ => preOf protocol) (protocol.release committers >>= k) := by
  haveI := lawful
  obtain ⟨model, safeguard⟩ := committers
  simp only [preOf, Protocol.release, bind_assoc, pure_bind]
  refine Fewer.bind (fun string => hashes_fewer _ _ _ fun x y => ?_) _
  have : ∀ (o : Option (Committed protocol.Name Safeguard)) (f : ∀ part, o = some part → part.Prover),
      Fewer (o.elim (pure []) (·.fileHashes) >>= fun s => (pure (x, s) : Alg (Bytes × Bytes)))
        ((o.pelim (pure {}) fun part mem => part.release string (f part mem)) >>= fun z => k (y, z)) := fun o f => by
    cases o with
    | none => exact Fewer.pure _ _
    | some part => exact hashes_fewer _ _ _ fun _ _ => Fewer.pure _ _
  exact this _ _

/-! ## 2. Heads -/

/-- Nothing is asked, or the two heads. -/
def Headed (p : Alg Bytes) : Prop := (∃ a, p = pure a) ∨ ∃ a x y, p = heads a x y

def HeadsOf (kept : Kept) : Prop := ∀ c, Headed (kept.model.statement c) ∧ Headed (kept.safeguard.statement c)

theorem Headed.bound {p : Alg Bytes} (h : Headed p) : p.asExperimentStep.QueryBound 2 := by
  rcases h with ⟨a, rfl⟩ | ⟨a, x, y, rfl⟩
  · trivial
  · exact fun _ _ => trivial

theorem HeadsOf.bound {kept : Kept} (h : HeadsOf kept) (c : ℕ) : (statementsOf kept c).asExperimentStep.QueryBound 4 :=
  bound_bind (m := 2) (fun a => bound_bind (m := 0) (f := fun s => pure (a, s)) (fun _ => trivial) _ 2 (h c).2.bound) _ 2 (h c).1.bound

theorem headed_held {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes) (o : Option (Held Name)) (c : ℕ) :
    Headed ((Addr.labRun ω (o.elim (pure {}) (heldA secret part hashes))).1.statement c) := by
  cases o with
  | none => exact .inl ⟨_, rfl⟩
  | some held =>
    simp only [Option.elim, heldA, labRun_bind, labRun_pure]
    exact .inr ⟨_, _, _, rfl⟩

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

theorem heads_filed (string : List Bytes) (ω : At → Digest) (x : Holds' honest) (hashes : Bytes × Bytes) : HeadsOf (startFiledV honest string ω x hashes).result.2.2.kept := by
  intro c
  have ranged {p : Alg Bytes} (h : Headed p) : Headed (if 1 ≤ c ∧ c ≤ (protocol honest.first).model.copies then p else pure []) := by
    split_ifs; exacts [h, .inl ⟨_, rfl⟩]
  refine ⟨ranged ?_, ranged ?_⟩
  · simp only [bothHeld, labRun_bind, labRun_pure]
    exact headed_held ω 0 _ _ _ c
  · simp only [bothHeld, labRun_bind, labRun_pure]
    cases (protocol honest.first).safeguard with
    | none => exact .inl ⟨_, rfl⟩
    | some part => exact headed_held ω 1 _ _ _ c

theorem split_length {A : Type} (log : List (Addr.Entry A)) (cls : A → Class) :
    (logEntries (log.filter fun e => cls e.1 = .now) ++ logEntries (log.filter fun e => ¬ cls e.1 = .now)).length = log.length := by
  rw [List.length_append, logEntries, logEntries, List.length_map, List.length_map]
  simpa only [decide_not] using (List.length_eq_length_filter_add (fun e : Addr.Entry A => decide (cls e.1 = .now))).symm

/-! ## 3. The maker -/

variable (keys : List HeldKey) (v : BitString → Option Digest) (string : List Bytes) (S : Finset At) (S' : T.Mode → Finset Bd) (secrets : Secrets) (side : Side protocol Report)

/-- GoodS, and the heads. -/
def GoodH (k : (makerS honest S S' v (startOk honest) secrets string side keys).Kept) : Prop := GoodS honest keys v string S S' secrets side k ∧ HeadsOf k.2.kept

variable {honest keys string secrets} {admits sizes} (form : honest.Form admits sizes) (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h)

include form starts in
theorem names_le : (protocol honest.first).randomString.length ≤ sizes.start ∧
    (preOf (protocol honest.first)).asExperimentStep.QueryBound (sizes.start - (protocol honest.first).randomString.length) := by
  obtain ⟨r, hr⟩ := (lawOf honest.sample).support_nonempty
  exact string_bound _ _ _ (pre_fewer _ _ _ _ (form.offline secrets string (fun _ => ⟨default, default, default⟩) starts r hr).1)

include form starts drawn in
/-- The start without fresh salts: its questions and its entries. -/
theorem startV_size {program t r} (a : (makerV honest S S' v (startOk honest) secrets string side).start (some program) ≠ 0) (b : runL program t r ≠ 0) :
    r.2.2.length + (r.1.now ++ r.1.shut).length ≤ sizes.start - (protocol honest.first).randomString.length + sizes.start := by
  obtain ⟨ρ, hρ, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff ..).1 a
  unfold fileV at e
  split_ifs at e
  obtain rfl := Option.some.inj e
  obtain ⟨w, hw, rfl⟩ := runL_then.1 b
  have hashes := runL_evaluate _ _ w hw (fun x => (w.2.1 x).getD default) fun x d e => by simp [e]
  rw [evaluate_withValues] at hashes
  obtain ⟨h, hstring⟩ := drawn
  refine Nat.add_le_add (runL_length _ _ _ w (bound_skip v _ _ (names_le form starts).2) hw) ?_
  refine (split_length _ _).trans_le ?_
  refine le_of_eq_of_le (congrArg List.length (both_trim (protocol honest.first) (honest.committers honest.first secrets ρ) string w.1 ω).1.symm) (log_length_le ω _ ?_)
  rw [hashes]
  have bound := (form.offline secrets string (fun _ => ⟨default, default, default⟩) starts ρ hρ).1
  rw [hstring]
  exact both_fewer _ _ h _ _ _ bound

variable (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (nodup : keys.Nodup) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = []) (table : Table)

include form starts drawn covers nodup texts may in
/-- **The sizes of the files.** -/
theorem fileSizes_at : FileSizes honest.drafter (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots)
    (protocol honest.first).slots (GoodH honest keys v string S S' secrets side) ok (sizes.start - (protocol honest.first).randomString.length + sizes.start) 4
    (2 * sizes.slots + sizes.batch) sizes.slots where
  start r ho := by
    obtain ⟨program, a, b⟩ := fileB_some ho
    refine ⟨?_, start_shelved honest keys v string table S S' secrets side form.toSmall starts covers (r.1.result, add r.2.1 (r.1.now ++ r.1.again)) ?_, ?_⟩
    · have a' : (makerV honest S S' v (startOk honest) secrets string side).start (some (program.bind fun f => .done ⟨(f.result.1, f.result.2.1, f.result.2.2.2), f.now, f.shut, f.again⟩)) ≠ 0 := by
        rw [← start_salted honest S S' v (startOk honest) secrets string side keys form nodup]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, a, rfl⟩
      exact startV_size v S S' side form starts drawn a' (t := table)
        (r := (⟨(r.1.result.1, r.1.result.2.1, r.1.result.2.2.2), r.1.now, r.1.shut, r.1.again⟩, r.2)) (runL_then.2 ⟨r, b, rfl⟩)
    · rw [← fileB_public]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, ho, rfl⟩
    · obtain ⟨ω, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      obtain ⟨ρ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      obtain ⟨σ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
      obtain ⟨o, ho', e⟩ := (PMF.mem_support_map_iff ..).1 a
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho'
      obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
      unfold fileV at e'
      split_ifs at e'
      obtain rfl := Option.some.inj e'
      obtain ⟨w, hw, rfl⟩ := runL_then.1 b
      obtain ⟨u, -, rfl⟩ := runL_then.1 hw
      exact heads_filed honest string ω _ _
  draft k b good okb t r ho := by
    obtain ⟨program, a, run⟩ := fileB_some ho
    obtain ⟨P, hP, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨told, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨d, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
    obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff ..).1 a
    split_ifs at e with c
    obtain rfl := Option.some.inj e
    obtain ⟨w, hw, rfl⟩ := runL_then.1 run
    refine ⟨runL_length _ _ _ w (bound_skip v _ _ (good.2.bound _)) hw, (split_length _ _).trans_le ?_⟩
    exact seated_few form good.1.1 S' v side b (texts b) (runs_of form starts members ok may good.1.2.1 good.1.2.2 okb) P hP d ω w.1 c.1
  slotsOf mode := (form.slots mode).2
  slots := (form.slots _).2
  bitChecked _ := (form.slots _).2
  salts draft x m := by
    have : ∀ y, lawOf (honest.drafter.salts draft) y ≠ 0 → y.2.length = (protocol draft.outcome.1).slots := fun y m => by
      simp only [Honest.drafter, lawOf, Twin2.run_bind] at m
      obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      simp
    exact (this x m).trans_le (form.slots _).2

/-- **The prescribed values are few.** -/
theorem sparse_values (names string : List Bytes) (table : List (BitString × Digest)) :
    Sparse (names.length + table.length) fun input => (stringValues names string input).orElse fun _ => table.lookup input := by
  refine ⟨stringInputs names ++ table.map (·.1), by simp [stringInputs], fun x hx => List.mem_append.2 ?_⟩
  cases e : stringValues names string x with
  | none =>
    simp only [e] at hx
    exact .inr (tableOf_ne.1 hx)
  | some d =>
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 e
    exact .inl (List.of_mem_zip (mem_of_lookup' _ _ _ hy)).1

end FlashProve.Compiler.Twin2
