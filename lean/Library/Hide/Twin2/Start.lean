-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Start.lean: the start as a file on fresh labels. startLaw draws the randomness and the labels, cuts off unless "ok", asks the hashes of the public files
of the table, and gives the release at the labels with its log split into public and hidden entries. start_under: on one table that holds the string it
lies under the start of the maker of both sides (Hide/Twin2/Sim). started: afterwards the table holds the answers of "keep", and what is kept is its value.
"ok" and the classes are letters here; "ok" must make the log clean but for the table.
-/
import Hide.Twin2.Release
import Hide.Twin2.Bridge
import Hide.Twin2.Sim

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {α β : Type}

/-! ## 1. Entries in another order -/

theorem lookup_of_mem : ∀ {l : Entries} {x : BitString} {d : Digest}, (l.map (·.1)).Nodup → (x, d) ∈ l → l.lookup x = some d
  | (y, e) :: rest, x, d, nodup, mem => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.1 mem with q | mem
    · cases q; simp
    · have ne : x ≠ y := fun q => nodup.1 (q ▸ List.mem_map_of_mem (f := (·.1)) mem)
      rw [List.lookup_cons, beq_false_of_ne ne]
      exact lookup_of_mem nodup.2 mem

theorem lookup_perm {a b : Entries} (p : a.Perm b) (nodup : (a.map (·.1)).Nodup) (x : BitString) : a.lookup x = b.lookup x := by
  have nodup' : (b.map (·.1)).Nodup := (p.map _).nodup_iff.1 nodup
  cases h : a.lookup x with
  | some d => exact (lookup_of_mem nodup' (p.subset (mem_of_lookup a x d h))).symm
  | none =>
    cases h' : b.lookup x with
    | none => rfl
    | some d => rw [lookup_of_mem nodup (p.symm.subset (mem_of_lookup b x d h'))] at h; cases h

theorem add_perm {a b : Entries} (p : a.Perm b) (nodup : (a.map (·.1)).Nodup) (t : Table) : add t a = add t b := by
  funext x
  rw [add_apply, add_apply, lookup_perm p nodup]

theorem Fits.perm {a b : Entries} (p : a.Perm b) {t : Table} (fits : Fits a t) : Fits b t :=
  ⟨(p.map _).nodup_iff.1 fits.1, fun e mem => fits.2 e (p.symm.subset mem)⟩

theorem under_bind_same {γ : Type} (p : PMF γ) {f : γ → PMF (Option α)} {g : γ → PMF α} (h : ∀ c, Under (f c) (g c)) : Under (p.bind f) (p.bind g) := fun a => by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun c => by gcongr; exact h c a

theorem under_bind_support {γ : Type} (p : PMF γ) {f : γ → PMF (Option α)} {g : γ → PMF α} (h : ∀ c ∈ p.support, Under (f c) (g c)) :
    Under (p.bind f) (p.bind g) := fun a => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases zero : p c = 0
  · simp [zero]
  · gcongr; exact h c ((PMF.mem_support_iff _ _).2 zero) a

/-! ## 2. The start on fresh labels -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What world I keeps of the start: the randomness, what a batch takes over, the labels, and the start's log, by which a batch names the entries that it
shows again. -/
structure KeptI (T : ServiceTypes) where
  randomness : T.Randomness
  kept : Kept
  labels : At → Digest
  log : List (Addr.Entry At)

/-- The release at given labels: both results and the log. -/
def startRun (secrets : Secrets) (string : List Bytes) (randomness : T.Randomness) (hashes : Bytes × Bytes) (ω : At → Digest) :=
  Addr.labRun ω (bothA (protocol honest.first) (honest.committers honest.first secrets randomness) string hashes)

/-- What is kept of both results. -/
def keptOf {Name : Type} (both : Release Name × Release Name) (string : List Bytes) (hashes : Bytes × Bytes) : Kept := ⟨bare both.1, bare both.2, string, hashes.1⟩

/-- **The start as a file**: the entries whose class is "now" are public, all others hidden. -/
def startFiled (cls : At → Class) (secrets : Secrets) (string : List Bytes) (randomness : T.Randomness) (ω : At → Digest) (hashes : Bytes × Bytes) :
    Filed (Commitment × List ProofFiles × KeptI T) :=
  let out := startRun honest secrets string randomness hashes ω
  let kept := keptOf out.1 string hashes
  { result := ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, ⟨randomness, kept, ω, out.2⟩)
    now := logEntries (out.2.filter fun e => cls e.1 = .now)
    shut := logEntries (out.2.filter fun e => ¬ cls e.1 = .now) }

/-- **The law of the start in world I.** -/
def startLaw (S : Finset At) (v : BitString → Option Digest) (ok : T.Randomness → (At → Digest) → Prop) (cls : T.Randomness → (At → Digest) → At → Class)
    (secrets : Secrets) (string : List Bytes) : FileLaw (Commitment × List ProofFiles × KeptI T) :=
  (lawOf honest.sample).bind fun randomness => (Addr.labLaw S).map fun ω =>
    if ok randomness ω then some ((preOf (protocol honest.first)).withValues v >>= fun hashes => pure (startFiled honest (cls randomness ω) secrets string randomness ω hashes))
    else none

/-- The log of the start is clean but for the table, at randomness that can be drawn and hashes that a hash function gives. -/
def CleanStart (S : Finset At) (v : BitString → Option Digest) (ok : T.Randomness → (At → Digest) → Prop) (secrets : Secrets) (string : List Bytes) : Prop :=
  ∀ randomness ∈ (lawOf honest.sample).support, ∀ ω hashes, (∃ h, hashes = (preOf (protocol honest.first)).evaluate h) → ok randomness ω →
    let log := (startRun honest secrets string randomness hashes ω).2
    (log.map (·.1)).Nodup ∧ (∀ e ∈ log, e.1 ∈ S) ∧ ∀ e ∈ log, v e.2.1 = none

theorem split_perm (cls : At → Class) (log : List (Addr.Entry At)) :
    (logEntries (log.filter fun e => cls e.1 = .now) ++ logEntries (log.filter fun e => ¬ cls e.1 = .now)).Perm (logEntries log) := by
  rw [logEntries, logEntries, logEntries, ← List.map_append]
  refine List.Perm.map _ ?_
  have := List.filter_append_perm (fun e : Addr.Entry At => decide (cls e.1 = .now)) log
  simpa only [decide_not] using this

theorem startProgram_eq (secrets : Secrets) (randomness : T.Randomness) : startProgram honest secrets randomness =
    (protocol honest.first).release (honest.committers honest.first secrets randomness) >>= fun both =>
      pure ((published (protocol honest.first).model.copies (keptOf both [] ([], []))).1, (published (protocol honest.first).model.copies (keptOf both [] ([], []))).2, randomness) := by
  haveI := lawful
  simp only [startProgram, Strategies.release, bind_assoc, pure_bind]
  rfl

/-- **On one table that holds the string, the start on fresh labels lies under the start of the maker.** -/
theorem start_under (S : Finset At) (v : BitString → Option Digest) (ok : T.Randomness → (At → Digest) → Prop) (cls : T.Randomness → (At → Digest) → At → Class)
    (secrets : Secrets) {t : Table} (known : Asked t ((drawString (protocol honest.first).randomString).withValues v))
    (clean : CleanStart honest S v ok secrets (((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t))) :
    Under ((fileU t (startLaw honest S v ok cls secrets (((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t)))).map
        (Option.map fun r => ((r.1.1, r.1.2.1, r.1.2.2.randomness), r.2)))
      ((lawOf honest.sample).bind fun randomness => onTable ((startProgram honest secrets randomness).withValues v) t) := by
  generalize hstring : ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t) = string at clean
  rw [fileU, startLaw, obind, PMF.bind_bind, PMF.map_bind]
  refine under_bind_support _ fun randomness drawn => ?_
  have right : onTable ((startProgram honest secrets randomness).withValues v) t = (onTable ((preOf (protocol honest.first)).withValues v) t).bind fun z =>
      (onTable (((bothA (protocol honest.first) (honest.committers honest.first secrets randomness) string z.1).forget).withValues v) z.2).map fun r =>
        (((published (protocol honest.first).model.copies (keptOf r.1 [] ([], []))).1, (published (protocol honest.first).model.copies (keptOf r.1 [] ([], []))).2,
          randomness), r.2) := by
    rw [startProgram_eq, skip_bind, onTable_bind, release_on _ _ v known, onTable_bind, PMF.bind_bind, hstring]
    rfl
  rw [right, PMF.bind_map, PMF.map_bind]
  have each : ∀ ω, PMF.map (Option.map fun r : (Commitment × List ProofFiles × KeptI T) × Table => ((r.1.1, r.1.2.1, r.1.2.2.randomness), r.2))
      (((fun o : Option (Alg (Filed (Commitment × List ProofFiles × KeptI T))) => o.elim (PMF.pure none) fun program =>
        (program.asExperimentStep.answeredBy Table.answer t).map fun r => if r.1.Goes r.2 then some (r.1.result, add r.2 (r.1.now ++ r.1.shut)) else none) ∘
        fun ω => if ok randomness ω then some ((preOf (protocol honest.first)).withValues v >>= fun hashes =>
          pure (startFiled honest (cls randomness ω) secrets string randomness ω hashes)) else none) ω) =
      (onTable ((preOf (protocol honest.first)).withValues v) t).bind fun z => PMF.pure
        (if ok randomness ω ∧ (startFiled honest (cls randomness ω) secrets string randomness ω z.1).Goes z.2 then
          some (((startFiled honest (cls randomness ω) secrets string randomness ω z.1).result.1,
              (startFiled honest (cls randomness ω) secrets string randomness ω z.1).result.2.1, randomness),
            add z.2 ((startFiled honest (cls randomness ω) secrets string randomness ω z.1).now ++
              (startFiled honest (cls randomness ω) secrets string randomness ω z.1).shut)) else none) := by
    intro ω
    by_cases o : ok randomness ω
    · simp only [Function.comp, if_pos o, Option.elim, true_and]
      rw [show (DeterministicOracleAlgorithm.asExperimentStep _).answeredBy Table.answer t = onTable _ t from rfl, onTable_bind]
      simp only [onTable_pure, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun z => ?_)
      by_cases g : (startFiled honest (cls randomness ω) secrets string randomness ω z.1).Goes z.2
      · rw [if_pos g, if_pos ⟨o, g⟩]; rfl
      · rw [if_neg g, if_neg fun h => g h.2]; rfl
    · simp only [Function.comp, if_neg o, Option.elim, o, false_and, if_false, PMF.pure_map, Option.map_none, PMF.bind_const]
  simp only [each]
  rw [PMF.bind_comm]
  refine under_bind_support _ fun z hz => ?_
  have given : ∃ h, z.1 = (preOf (protocol honest.first)).evaluate h := ⟨_, (asked_after _ t z hz).2.2.trans (evaluate_withValues v _ _)⟩
  intro b
  refine le_trans ?_ (((labelled_under S (bothA (protocol honest.first) (honest.committers honest.first secrets randomness) string z.1) v z.2).map fun r =>
        (((published (protocol honest.first).model.copies (keptOf r.1 [] ([], []))).1, (published (protocol honest.first).model.copies (keptOf r.1 [] ([], []))).2,
          randomness), r.2)) b)
  rw [PMF.map_comp]
  refine map_some_le _ (fun ω b e => ?_) b
  by_cases c : ok randomness ω ∧ (startFiled honest (cls randomness ω) secrets string randomness ω z.1).Goes z.2
  · rw [if_pos c] at e
    obtain ⟨addresses, inside, free⟩ := clean randomness drawn ω z.1 given c.1
    have perm := split_perm (cls randomness ω) (startRun honest secrets string randomness z.1 ω).2
    have cl : Clean S v z.2 (startRun honest secrets string randomness z.1 ω).2 := ⟨addresses, inside, c.2.1.perm perm, free⟩
    simp only [Function.comp]
    rw [if_pos (show Clean S v z.2 (Addr.labRun ω (bothA (protocol honest.first) (honest.committers honest.first secrets randomness) string z.1)).2 from cl),
      Option.map_some, ← e]
    refine congrArg some (Prod.ext rfl ?_)
    exact (add_perm perm c.2.1.1 z.2).symm
  · rw [if_neg c] at e
    cases e

/-! ## 3. After the start -/

/-- **What the table must hold of what is kept**: the answers of "keep", and what is kept is its value there; and the entries of the start's log. It lasts
while the table grows. -/
structure Holding (v : BitString → Option Digest) (secrets : Secrets) (k : KeptI T) (u : Table) : Prop where
  asked : Asked u ((keepAt honest honest.first secrets k.randomness).withValues v)
  value : k.kept = ((keepAt honest honest.first secrets k.randomness).withValues v).evaluate (asHash u)
  log : Holds u (logEntries k.log)

theorem Holding.lasts {v : BitString → Option Digest} {secrets : Secrets} {k : KeptI T} {t u : Table} (le : Within t u) (holds : Holding honest v secrets k t) :
    Holding honest v secrets k u :=
  ⟨(holds.asked.mono le).1, holds.value.trans (holds.asked.mono le).2.symm, fun e mem => le _ _ (holds.log e mem)⟩

theorem add_holds {entries : Entries} {t : Table} (fits : Fits entries t) : ∀ e ∈ entries, add t entries e.1 = some e.2 := fun e mem => by
  rw [add_apply, fits.2 e mem, Option.none_or]
  exact lookup_of_mem fits.1 mem

/-- **After the start the table holds what is kept.** -/
theorem started (S : Finset At) (v : BitString → Option Digest) (ok : T.Randomness → (At → Digest) → Prop) (cls : T.Randomness → (At → Digest) → At → Class)
    (secrets : Secrets) {t : Table} (known : Asked t ((drawString (protocol honest.first).randomString).withValues v))
    (clean : CleanStart honest S v ok secrets (((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t)))
    (r : (Commitment × List ProofFiles × KeptI T) × Table)
    (mass : fileU t (startLaw honest S v ok cls secrets (((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t))) (some r) ≠ 0) :
    Holding honest v secrets r.1.2.2 r.2 := by
  generalize hstring : ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t) = string at clean mass
  obtain ⟨program, drawn, mass⟩ := obind_support mass
  obtain ⟨randomness, sampled, drawn⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 drawn)
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 drawn
  by_cases o : ok randomness ω
  swap
  · rw [if_neg o] at e; cases e
  rw [if_pos o] at e
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 mass)
  rw [show (DeterministicOracleAlgorithm.asExperimentStep _).answeredBy Table.answer t = onTable _ t from rfl, onTable_bind] at hy
  obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  have q : y = (startFiled honest (cls randomness ω) secrets string randomness ω z.1, z.2) := (PMF.mem_support_pure_iff _ _).1 hy
  subst q
  by_cases g : (startFiled honest (cls randomness ω) secrets string randomness ω z.1).Goes z.2
  swap
  · rw [if_neg g] at e; cases e
  rw [if_pos g] at e
  obtain rfl := Option.some.inj e
  obtain ⟨le, asked, value⟩ := asked_after _ t z hz
  have le' : Within z.2 (add z.2 ((startFiled honest (cls randomness ω) secrets string randomness ω z.1).now ++
      (startFiled honest (cls randomness ω) secrets string randomness ω z.1).shut)) := within_add _ _
  have perm := split_perm (cls randomness ω) (startRun honest secrets string randomness z.1 ω).2
  obtain ⟨-, -, free⟩ := clean randomness sampled ω z.1 ⟨_, value.trans (evaluate_withValues v _ _)⟩ o
  have holdsLog : ∀ e ∈ (startRun honest secrets string randomness z.1 ω).2, v e.2.1 = none ∧
      (add z.2 ((startFiled honest (cls randomness ω) secrets string randomness ω z.1).now ++
        (startFiled honest (cls randomness ω) secrets string randomness ω z.1).shut)) e.2.1 = some e.2.2 :=
    fun e mem => ⟨free e mem, add_holds g.1 e.2 (perm.symm.subset (List.mem_map_of_mem mem))⟩
  show Holding honest v secrets ⟨randomness, keptOf (startRun honest secrets string randomness z.1 ω).1 string z.1, ω, (startRun honest secrets string randomness z.1 ω).2⟩ _
  generalize add z.2 ((startFiled honest (cls randomness ω) secrets string randomness ω z.1).now ++
      (startFiled honest (cls randomness ω) secrets string randomness ω z.1).shut) = u at le' holdsLog
  obtain ⟨known', sameString⟩ := known.mono (le.trans le')
  obtain ⟨asked', sameHashes⟩ := asked.mono le'
  have both := asked_of_log v ω u (bothA (protocol honest.first) (honest.committers honest.first secrets randomness) string z.1) holdsLog
  have skip := release_skip (protocol honest.first) (honest.committers honest.first secrets randomness) v known' asked'
  rw [sameString, hstring, sameHashes, ← value, both.1.withValues, both.2] at skip
  obtain ⟨released, result⟩ := asked_of_pure skip
  have parts := asked'
  simp only [preOf, skip_bind, asked_bind] at parts
  have hashes : z.1.1 = ((protocol honest.first).model.fileHashes.withValues v).evaluate (asHash u) := by
    rw [value, ← sameHashes]
    simp only [preOf, skip_bind, skip_pure, evaluate_bind, evaluate_pure]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keepAt, keep, skip_bind, asked_bind]
    exact ⟨released, known', parts.1, trivial⟩
  · simp only [keepAt, keep, skip_bind, skip_pure, evaluate_bind, evaluate_pure, result, sameString, hstring, ← hashes]
    rfl
  · intro e mem
    obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
    exact (holdsLog e' mem').2

end FlashProve.Compiler.Twin2
