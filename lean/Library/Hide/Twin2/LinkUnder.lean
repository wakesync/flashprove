-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkUnder.lean: on a table that holds the log of the current release, a link on fresh labels lies under the release after the link, run on the table; and what
the table and the kept value satisfy afterwards.
-/
import Hide.Twin2.LinkFile
import Hide.Twin2.LivesAt

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (v : BitString → Option Digest) (L : LinkLetters later) (secrets : Secrets) (string : List Bytes)

/-- The hashes of the public files that a table holds. -/
def hashesOn (t : Table) : Bytes × Bytes := ((preOf (protocol honest.first)).withValues v).evaluate (asHash t)

/-- **What a link needs**: the table knows the string and the public files' hashes, and the kept log holds the base, each address once, at the kept labels. -/
structure Based (k : KeptI (livesTypes later)) (t : Table) : Prop where
  known : Asked t ((drawString (protocol honest.first).randomString).withValues v)
  value : ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t) = string
  pre : Asked t ((preOf (protocol honest.first)).withValues v)
  base : ∀ e ∈ baseLog (protocol honest.first) (honest.committers honest.first secrets k.randomness.2) string (hashesOn honest v t) k.labels, e ∈ k.log
  once : (k.log.map (·.1)).Nodup
  labels : ∀ e ∈ k.log, e.2.2 = k.labels e.1

/-- The log of a link is clean but for the table, and its first attempts are kept. -/
def CleanLink (S : Finset At) (n : ℕ) (r : T.Randomness) : Prop :=
  ∀ fresh ∈ (lawOf later.draw).support, ∀ ω hashes, (∃ h, hashes = (preOf (protocol honest.first)).evaluate h) → L.ok n fresh r ω →
    let log := (startRun (honest.afterLink later n fresh) secrets string r hashes ω).2
    ((log.map (·.1)).Nodup ∧ (∀ e ∈ log, e.1 ∈ S) ∧ ∀ e ∈ log, v e.2.1 = none) ∧
      Found (later.after honest.first) ((honest.afterLink later n fresh).committers honest.first secrets r) string ω

variable {honest later v L secrets string}

theorem Based.lasts {k t u} (le : Within t u) (h : Based honest later v secrets string k t) : Based honest later v secrets string k u :=
  ⟨(h.known.mono le).1, (h.known.mono le).2.trans h.value, (h.pre.mono le).1, by rw [hashesOn, (h.pre.mono le).2]; exact h.base, h.once, h.labels⟩

theorem hashesOn_given (t : Table) : ∃ h, hashesOn honest v t = (preOf (protocol honest.first)).evaluate h := ⟨_, evaluate_withValues v _ _⟩

/-- **The old entries of a link are entries of the kept log.** -/
theorem link_old {k t n x} (based : Based honest later v secrets string k t)
    (found : Found (later.after honest.first) ((honest.afterLink later n x.1).committers honest.first secrets k.randomness.2) string (linkLabels later k x)) :
    (∀ e ∈ (linkRun honest later secrets string k n x (hashesOn honest v t)).2, ¬ linkOwn e.1 → e ∈ k.log) ∧
      ∀ e ∈ baseLog (protocol honest.first) (honest.committers honest.first secrets k.randomness.2) string (hashesOn honest v t) (linkLabels later k x),
        e ∈ (linkRun honest later secrets string k n x (hashesOn honest v t)).2 := by
  refine ⟨fun e m old => based.base e ?_, fun e m => ((both_old _ found e).2 ?_).1⟩
  · have := (both_old _ found e).1 ⟨m, old⟩
    rwa [baseLog_after, baseLog_congr _ (ω := k.labels) (ω' := linkLabels later k x) fun a no => if_neg no] at this
  · rwa [baseLog_after]

/-- The release after a link skips the string and the hashes. -/
theorem link_skip {k t} (based : Based honest later v secrets string k t) (committers : (later.after honest.first).Committers) :
    (((later.after honest.first).release committers).withValues v).withValues t =
      (((bothA (later.after honest.first) committers string (hashesOn honest v t)).forget).withValues v).withValues t := by
  have skip := release_skip (later.after honest.first) committers v based.known (by rw [preOf_after]; exact based.pre)
  rw [preOf_after] at skip
  exact skip.trans (by rw [← based.value]; rfl)

theorem own_perm (cls : At → Class) (log : List (Entry At)) :
    (logEntries (log.filter fun e => linkOwn e.1 ∧ cls e.1 = .now) ++ logEntries (log.filter fun e => linkOwn e.1 ∧ ¬ cls e.1 = .now)).Perm (logEntries (log.filter fun e => linkOwn e.1)) := by
  have := split_perm cls (log.filter fun e => linkOwn e.1)
  simpa only [List.filter_filter, ← Bool.decide_and, and_comm] using this

/-- On a table that knows the hashes, a link is a file at its draws. -/
theorem fileU_link (S : Finset At) {k t} (n : ℕ) (pre : Asked t ((preOf (protocol honest.first)).withValues v)) :
    fileU t (linkLaw honest later v L secrets string S k n) = (linkDraws later S).map fun x =>
      let file := linkFiled honest later L secrets string k n x (hashesOn honest v t)
      if L.ok n x.1 k.randomness.2 (linkLabels later k x) ∧ file.Goes t then some (file.result, add t (file.now ++ file.shut)) else none := by
  rw [fileU, linkLaw, obind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  simp only [Function.comp, linkAt, preOf_after]
  by_cases o : L.ok n x.1 k.randomness.2 (linkLabels later k x)
  · rw [if_pos o, Option.elim_some, pre.skip]
    simp only [o, true_and]
    exact PMF.pure_map _ _
  · rw [if_neg o, Option.elim_none, if_neg fun h => o h.1]

/-- **A link on fresh labels lies under the release after the link.** -/
theorem link_under (S : Finset At) {k t} (n : ℕ) (based : Based honest later v secrets string k t) (held : Holds t (logEntries k.log))
    (clean : CleanLink honest later v L secrets string S n k.randomness.2) :
    Under ((fileU t (linkLaw honest later v L secrets string S k n)).map (Option.map fun r => ((r.1.1, r.1.2.randomness), r.2)))
      ((lawOf later.draw).bind fun fresh => (onTable ((startProgram (honest.afterLink later n fresh) secrets k.randomness.2).withValues v) t).map fun y =>
        ((y.1.2.1, (some fresh, k.randomness.2)), y.2)) := by
  rw [fileU_link S n based.pre, linkDraws, both, PMF.map_bind, PMF.map_bind]
  refine under_bind_support _ fun fresh drawn => ?_
  have right : onTable ((startProgram (honest.afterLink later n fresh) secrets k.randomness.2).withValues v) t =
      (onTable (((bothA (later.after honest.first) ((honest.afterLink later n fresh).committers honest.first secrets k.randomness.2) string (hashesOn honest v t)).forget).withValues v) t).map
        fun r => (((published (later.after honest.first).model.copies (keptOf r.1 [] ([], []))).1, (published (later.after honest.first).model.copies (keptOf r.1 [] ([], []))).2,
          k.randomness.2), r.2) := by
    have same : onTable (((later.after honest.first).release ((honest.afterLink later n fresh).committers honest.first secrets k.randomness.2)).withValues v) t =
        onTable (((bothA (later.after honest.first) ((honest.afterLink later n fresh).committers honest.first secrets k.randomness.2) string (hashesOn honest v t)).forget).withValues v) t := by
      rw [onTable, onTable, ← run_skipping _ (Within.refl t), link_skip based, run_skipping _ (Within.refl t)]
    rw [startProgram_eq, skip_bind, onTable_bind]
    exact congrArg (PMF.bind · _) same
  rw [right, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  let base := baseLog (protocol honest.first) (honest.committers honest.first secrets k.randomness.2) string (hashesOn honest v t) k.labels
  let J : At → Option BitString := fun a => if h : ∃ e ∈ k.log, e.1 = a ∧ ¬ linkOwn a then some h.choose.2.1 else none
  have known : ∀ a x, J a = some x → ¬ linkOwn a ∧ t x = some (k.labels a) := fun a x e => by
    simp only [J] at e
    split_ifs at e with h
    obtain rfl := Option.some.inj e
    obtain ⟨m, q, old⟩ := h.choose_spec
    exact ⟨old, (held _ (List.mem_map_of_mem m)).trans (by rw [based.labels _ m, q])⟩
  intro b
  refine le_trans ?_ (((joined_under linkOwn S (bothA (later.after honest.first) ((honest.afterLink later n fresh).committers honest.first secrets k.randomness.2) string
    (hashesOn honest v t)) v t k.labels J known).map _) b)
  rw [PMF.map_comp]
  refine map_some_le _ (fun ω b e => ?_) b
  simp only [Function.comp] at e ⊢
  by_cases c : L.ok n fresh k.randomness.2 (linkLabels later k (fresh, ω)) ∧ (linkFiled honest later L secrets string k n (fresh, ω) (hashesOn honest v t)).Goes t
  swap
  · rw [if_neg c] at e; cases e
  rw [if_pos c] at e
  obtain ⟨⟨addresses, inside, free⟩, found⟩ := clean fresh drawn _ _ (hashesOn_given t) c.1
  have perm := own_perm (L.cls n fresh k.randomness.2 (linkLabels later k (fresh, ω))) (linkRun honest later secrets string k n (fresh, ω) (hashesOn honest v t)).2
  have cl : CleanJoined linkOwn S v t J (linkRun honest later secrets string k n (fresh, ω) (hashesOn honest v t)).2 := by
    refine ⟨fun x m old => ⟨?_, free x m⟩, addresses.sublist (List.filter_sublist.map _), fun x m => inside x (List.mem_of_mem_filter m), c.2.1.perm perm,
      fun x m => free x (List.mem_of_mem_filter m)⟩
    have here := (link_old (x := (fresh, ω)) based found).1 x m old
    have h : ∃ e ∈ k.log, e.1 = x.1 ∧ ¬ linkOwn x.1 := ⟨x, here, rfl, old⟩
    simp only [J, dif_pos h]
    rw [List.inj_on_of_nodup_map based.once h.choose_spec.1 here h.choose_spec.2.1]
  erw [if_pos cl]
  rw [← e]
  exact congrArg some (Prod.ext rfl (add_perm perm c.2.1.1 t).symm)

/-- What is kept, without the life. -/
def KeptI.plain (k : KeptI (livesTypes later)) : KeptI T := ⟨k.randomness.2, k.kept, k.labels, k.log⟩

/-- What a link's file gives, at a table that holds no more than the hashes: it shows entries of the kept log again, its log holds old entries and its own, and it is based. -/
theorem link_rows {S : Finset At} {k t n x} (based : Based honest later v secrets string k t) (clean : CleanLink honest later v L secrets string S n k.randomness.2)
    (drawn : x.1 ∈ (lawOf later.draw).support) (ok : L.ok n x.1 k.randomness.2 (linkLabels later k x)) :
    let file := linkFiled honest later L secrets string k n x (hashesOn honest v t)
    (∀ e ∈ file.again, e ∈ logEntries k.log) ∧ (∀ e ∈ logEntries file.result.2.log, e ∈ logEntries k.log ∨ e ∈ file.now ++ file.shut) ∧
      Based honest later v secrets string file.result.2 t := by
  obtain ⟨⟨addresses, -, -⟩, found⟩ := clean x.1 drawn _ _ (hashesOn_given t) ok
  obtain ⟨old, base⟩ := link_old based found
  refine ⟨fun e m => ?_, fun e m => ?_, based.known, based.value, based.pre, base, addresses, labRun_label _ _⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨my, row⟩ := List.mem_filter.1 my
    have row := (of_decide_eq_true row).1
    refine List.mem_map_of_mem (old y my ?_)
    obtain ⟨a, b⟩ := y
    cases a <;> first | exact id | exact row.elim
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    by_cases o : linkOwn y.1
    · exact .inr ((own_perm _ _).symm.subset (List.mem_map_of_mem (List.mem_filter.2 ⟨my, decide_eq_true o⟩)))
    · exact .inl (List.mem_map_of_mem (old y my o))

/-- **After a link** the kept value is that of the release after the link, which the table holds, and it is based. -/
theorem linked (S : Finset At) {k t} (n : ℕ) (based : Based honest later v secrets string k t) (held : Holds t (logEntries k.log))
    (clean : CleanLink honest later v L secrets string S n k.randomness.2) (r) (mass : fileU t (linkLaw honest later v L secrets string S k n) (some r) ≠ 0) :
    ∃ x : LinkDraw later, x.1 ∈ (lawOf later.draw).support ∧ L.ok n x.1 k.randomness.2 (linkLabels later k x) ∧
      r.1 = (linkFiled honest later L secrets string k n x (hashesOn honest v t)).result ∧ Within t r.2 ∧
      Holding (honest.afterLink later n x.1) v secrets r.1.2.plain r.2 ∧ Based honest later v secrets string r.1.2 r.2 := by
  haveI := lawful
  rw [fileU_link S n based.pre] at mass
  obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 mass)
  have drawn : x.1 ∈ (lawOf later.draw).support := (both_pos hx).1
  simp only at e
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  obtain ⟨-, rows, after⟩ := link_rows based clean drawn c.1
  obtain ⟨⟨-, -, free⟩, -⟩ := clean x.1 drawn _ _ (hashesOn_given t) c.1
  have le : Within t (add t ((linkFiled honest later L secrets string k n x (hashesOn honest v t)).now ++ (linkFiled honest later L secrets string k n x (hashesOn honest v t)).shut)) :=
    within_add _ _
  have log : Holds (add t ((linkFiled honest later L secrets string k n x (hashesOn honest v t)).now ++ (linkFiled honest later L secrets string k n x (hashesOn honest v t)).shut))
      (logEntries (linkRun honest later secrets string k n x (hashesOn honest v t)).2) := fun e m =>
    (rows e m).elim (fun m => le _ _ (held e m)) (add_holds c.2.1 e)
  refine ⟨x, drawn, c.1, rfl, le, ?_, after.lasts le⟩
  show Holding (honest.afterLink later n x.1) v secrets ⟨k.randomness.2, keptOf (linkRun honest later secrets string k n x (hashesOn honest v t)).1 string (hashesOn honest v t),
    linkLabels later k x, (linkRun honest later secrets string k n x (hashesOn honest v t)).2⟩ _
  generalize add t _ = u at le log
  have now := based.lasts le
  have hashes : hashesOn honest v u = hashesOn honest v t := (based.pre.mono le).2
  have both := asked_of_log v (linkLabels later k x) u (bothA (later.after honest.first) ((honest.afterLink later n x.1).committers honest.first secrets k.randomness.2) string
    (hashesOn honest v t)) fun e m => ⟨free e m, log e.2 (List.mem_map_of_mem m)⟩
  have skip := link_skip now ((honest.afterLink later n x.1).committers honest.first secrets k.randomness.2)
  rw [hashes, both.1.withValues, both.2] at skip
  obtain ⟨released, result⟩ := asked_of_pure skip
  have parts := now.pre
  simp only [preOf, skip_bind, asked_bind] at parts
  have first : (hashesOn honest v t).1 = ((protocol honest.first).model.fileHashes.withValues v).evaluate (asHash u) := by
    rw [← hashes]
    simp only [hashesOn, preOf, skip_bind, skip_pure, evaluate_bind, evaluate_pure]
  refine ⟨?_, ?_, log⟩
  · simp only [keepAt, keep, skip_bind, asked_bind]
    exact ⟨released, now.known, parts.1, trivial⟩
  · simp only [keepAt, keep, skip_bind, skip_pure, evaluate_bind, evaluate_pure]
    erw [result, now.value, ← first]
    rfl

/-- **The same under the link that keeps the release.** -/
theorem link_under_kept (S : Finset At) {k t} (n : ℕ) (based : Based honest later v secrets string k t) (held : Holds t (logEntries k.log))
    (clean : CleanLink honest later v L secrets string S n k.randomness.2) :
    Under ((fileU t (linkLaw honest later v L secrets string S k n)).map (Option.map fun r => ((r.1.1, r.1.2.kept, r.1.2.randomness), r.2)))
      ((lawOf later.draw).bind fun fresh => (onTable ((keepAt (honest.afterLink later n fresh) honest.first secrets k.randomness.2).withValues v) t).map fun y =>
        (((published (protocol honest.first).model.copies y.1).2, y.1, (some fresh, k.randomness.2)), y.2)) := by
  haveI := lawful
  have key := Under.via (link_under S n based held clean)
    (f := fun r => PMF.pure (some ((r.1.1, r.1.2.kept, r.1.2.randomness), r.2)))
    (g := fun y => y.1.2.1.elim (PMF.pure ((y.1.1, k.kept, y.1.2), y.2)) fun fresh => (onTable ((keepAt (honest.afterLink later n fresh) honest.first secrets k.randomness.2).withValues v) y.2).map fun z =>
      (((published (protocol honest.first).model.copies z.1).2, z.1, (some fresh, k.randomness.2)), z.2)) fun r mass => by
      obtain ⟨x, -, -, e, -, holding, -⟩ := linked S n based held clean r mass
      obtain ⟨⟨files, k'⟩, u⟩ := r
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      show Under _ ((onTable ((keepAt (honest.afterLink later n x.1) honest.first secrets k.randomness.2).withValues v) u).map _)
      rw [show onTable ((keepAt (honest.afterLink later n x.1) honest.first secrets k.randomness.2).withValues v) u = _ from holding.asked.run, PMF.pure_map]
      erw [← holding.value]
      exact Under.pure _
  have left : ∀ {A B : Type} (p : PMF (Option A)) (k : A → B), (obind p fun r => PMF.pure (some (k r))) = p.map (Option.map k) := fun p k => by
    unfold obind
    refine congrArg (PMF.bind p) (funext fun o => ?_)
    cases o <;> rfl
  rw [left, PMF.bind_bind] at key
  refine fun b => (key b).trans_eq (congrArg (fun p : PMF _ => p b) (congrArg (PMF.bind _) (funext fun fresh => ?_)))
  rw [PMF.bind_map, startProgram_eq, skip_bind, onTable_bind, PMF.bind_bind]
  simp only [skip_pure, onTable_pure, PMF.pure_bind, Function.comp, Option.elim_some]
  rw [← PMF.map_bind, ← onTable_bind _ fun _ => (keepAt (honest.afterLink later n fresh) honest.first secrets k.randomness.2).withValues v]
  refine congrArg _ ?_
  simp only [keepAt, keep, skip_bind]
  exact Absorbs.here _ _ t

/-- **After the start** what is kept is based, at any cut that makes the first attempts found and kept. -/
theorem based_start {links : ℕ} (S : Finset At) (ok cls) {t : Table} (known : Asked t ((drawString (protocol honest.first).randomString).withValues v))
    (value : ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t) = string)
    (clean : CleanStart (honest.lives later links) S v ok secrets string)
    (found : ∀ r ω, ok r ω → Found (protocol honest.first) (honest.committers honest.first secrets r.2) string ω)
    {program z} (drawn : startLaw (honest.lives later links) S v ok cls secrets string (some program) ≠ 0) (run : z ∈ (onTable program t).support) :
    Based honest later v secrets string z.1.result.2.2 z.2 := by
  obtain ⟨r, sampled, drawn⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 drawn)
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 drawn
  split_ifs at e with o
  obtain rfl := Option.some.inj e
  rw [onTable_bind] at run
  obtain ⟨y, hy, run⟩ := (PMF.mem_support_bind_iff _ _ _).1 run
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 run
  obtain ⟨le, asked, same⟩ := asked_after _ t y hy
  refine ⟨(known.mono le).1, (known.mono le).2.trans value, asked, fun e m => ?_, (clean r sampled ω y.1 ⟨_, same.trans (evaluate_withValues v _ _)⟩ o).1, labRun_label _ _⟩
  have h : hashesOn honest v y.2 = y.1 := same.symm
  simp only [h] at m
  exact ((both_old _ (found r ω o) e).2 m).1

/-- **A link's log is clean**, at the letters of links. -/
theorem cleanLink {admits sizes links n} (formLinks : honest.FormLinks later links admits sizes) (one : 1 ≤ n) (le : n ≤ links) (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (quiet : ∀ x, Quiet4 x → v x = none) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) :
    CleanLink honest later v (linkLetters honest later secrets string) secrets string (box (startBound sizes (protocol honest.first).model.copies)) n r := by
  intro fresh hf ω hashes given ok
  have mem : (r, fresh) ∈ (lawOf (honest.atLink later n).sample).support := by
    rw [lawOf_atLink]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨fresh, hf, rfl⟩⟩
  exact ⟨cleanStart (honest.atLink later n) (formLinks.after n ⟨one, le⟩).toSmall starts drawn quiet (ok := startOk (honest.afterLink later n fresh)) (fun _ _ h => h) (r, fresh) mem ω hashes
    (by rw [show preOf (later.after (honest.atLink later n).first) = _ from preOf_after later honest.first]; exact given) ok, found_of_played ok⟩

end FlashProve.Compiler.Twin2
