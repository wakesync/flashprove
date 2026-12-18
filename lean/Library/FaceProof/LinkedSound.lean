-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LinkedSound.lean: the compiled system and bit check of a protocol with links are sound, at the queries of their own check.
-/
import FaceProof.LinkGame
import Face.LinkedProtocol

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game FlashProve.Proof

section
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {h : Hash} {string : List Bytes} {c : Commitment}

theorem silent_first_kept {file d r qs} (run : Check.Does h (part.first string c file (some d)) r qs) : Silent qs := by
  unfold Committed.first at run
  rw [Reading.does_whole] at run
  iterate 4
    rw [Reading.read_bind] at run
    obtain ⟨_, _, -, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.guard_bind, Reading.lift_bind] at run
  obtain ⟨-, _, run, rfl⟩ := run
  simp only [] at run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, r1, r2, rfl⟩ := run
  obtain ⟨-, -, rfl⟩ := Reading.does_pure.1 r2
  rw [if_neg (by simp), Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  obtain ⟨-, -, rfl⟩ := Reading.does_set.1 (Reading.guard_bind.1 r1).2
  simp [silent_keep, silent_fileHashes, Committed.commitment, use_tagged]

/-- The same inputs but for silent ones. -/
def Covers (q p : List Bytes) : Prop :=
  p ⊆ q ∧ ∀ w : Bytes → ℝ≥0∞, (∀ l, Silent l → (l.map w).sum = 0) → (q.map w).sum = (p.map w).sum

theorem resolve_via {link : LinkProof Name} {setup names f : Bytes} {file : Option Bytes} {kept found q0 q1}
    (r0 : Check.Does h (part.resolve link string c setup none file none) (f, kept) q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) :
    ∃ p q, Check.Does h (part.before string c setup file.isSome) () p ∧
      Check.Does h ((part.via link file.isSome).check string c f names none) found q ∧ Covers (q0 ++ q1) (p ++ q) := by
  unfold Committed.resolve at r0
  rw [Check.does_bind] at r0
  obtain ⟨_, _, _, g, r0, rfl⟩ := r0
  obtain ⟨-, rfl⟩ := Check.does_guard.1 g
  cases file with
  | none =>
    obtain ⟨e, rfl⟩ := Check.does_pure.1 r0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨[], q1, Check.does_pure.2 ⟨rfl, rfl⟩, r1, fun _ m => m, fun _ _ => rfl⟩
  | some file =>
    simp only [Check.does_bind, Check.does_guard, Check.does_liftM, Check.does_pure, Prod.mk.injEq] at r0
    obtain ⟨_, _, _, ⟨-, rfl⟩, ⟨_, a, _, ra, ⟨r, b, _, rb, ⟨_, _, _, ⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := r0
    rw [check_split, Check.does_bind] at r1
    obtain ⟨r', k, s, rk, rs, rfl⟩ := r1
    obtain rfl : r = r' := (first_head rb.1).1.trans (first_head rk.1).1.symm
    refine ⟨a ++ [], b ++ s, Check.does_bind.2 ⟨_, _, _, ra, Check.does_pure.2 ⟨rfl, rfl⟩, rfl⟩,
      check_split (part := part.via link true) .. ▸ Check.does_bind.2 ⟨_, _, _, rb, rs, rfl⟩, fun _ m => ?_, fun w z => ?_⟩
    · simp only [List.mem_append, List.not_mem_nil, or_false, false_or] at m ⊢
      tauto
    · simp only [List.map_append, List.sum_append, z _ (silent_first_kept rk), z _ (silent_keep f), List.map_nil, List.sum_nil]
      ring

end

variable {Weights Safeguard Verdict : Type}

/-- The files resolved, then the batch. -/
def Protocol.linkedBatch (protocol : Protocol Weights Safeguard Verdict) (links : protocol.Links) (cc : Commitment × Commitment) (files : ProofFiles)
    (linkFiles : LinkFiles) : Check (Bytes × protocol.Outcome) :=
  protocol.resolve links cc files linkFiles (none, none) (none, none) >>= fun r => protocol.checkBatch cc r.1 r.2

variable {protocol : Protocol Weights Safeguard Verdict} {links : protocol.Links} {h : Hash} {H : Log}

theorem checkLinked_split (textOnly c prompt output files linkFiles) : protocol.checkLinked links textOnly c prompt output files linkFiles (none, none) (none, none) =
    protocol.linkedBatch links (c, files.safeguardCommitment) files linkFiles >>= protocol.clientRest textOnly prompt output files := by
  simp only [Protocol.checkLinked, Protocol.linkedBatch, Protocol.resolve, bind_assoc, pure_bind, checkClient_split]
  rfl

theorem linkedBatch_shared (cc files linkFiles) : protocol.linkedBatch links cc { files with client := [] } linkFiles = protocol.linkedBatch links cc files linkFiles := by
  simp only [Protocol.linkedBatch, Protocol.resolve, bind_assoc, pure_bind]
  rfl

theorem read_bitCheckLinked {cc files linkFiles evidence slot v}
    (e : (Check.at h (protocol.bitCheckLinked links cc files linkFiles evidence (none, none) (none, none))).bind (·.lookup slot) = some v) :
    ∃ batch, Check.at h (protocol.linkedBatch links cc files linkFiles) = some batch ∧
      Check.at h (protocol.slotRead batch (fileFor evidence slot)) = some (slot, v) := by
  rw [Protocol.bitCheckLinked, Check.at_bind, Option.bind_assoc, Option.bind_eq_some_iff] at e
  obtain ⟨r, e1, e⟩ := e
  obtain ⟨-, batch, e2, e3⟩ := read_bitCheck e
  exact ⟨batch, by rw [Protocol.linkedBatch, Check.at_bind, e1]; exact e2, e3⟩

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {error : Errors} {total : ℝ≥0∞}

theorem linkedBatch_via {cc files linkFiles batch qs} (run : Check.Does h (protocol.linkedBatch links cc files linkFiles) batch qs) :
    ∃ later q, Check.Does h (protocol.checkVia links (linkFiles.1.isSome, linkFiles.2.isSome) cc files later) batch q ∧ Covers qs q := by
  unfold Protocol.linkedBatch Protocol.resolve Protocol.checkBatch at run
  simp only [bind_assoc, pure_bind] at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨f, k⟩, a, _, ra, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨g, k'⟩, b, _, rb, run, rfl⟩ := run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨model, a', _, ra', run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, b', t, rb', run, rfl⟩ := run
  obtain ⟨p, q, rp, rq, c1, c2⟩ := resolve_via ra ra'
  obtain ⟨p', q', rp', rq', c1', c2'⟩ : ∃ p' q', Check.Does h (match protocol.safeguard with
        | some part => part.before ((drawString protocol.randomString).evaluate h) cc.2 files.safeguardWeights linkFiles.2.isSome
        | none => pure ()) () p' ∧
      Check.Does h (match protocol.safeguard.map (·.via links.safeguard linkFiles.2.isSome) with
        | some part => part.check ((drawString protocol.randomString).evaluate h) cc.2 g files.safeguardNames none
        | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) }) guard q' ∧ Covers (b ++ b') (p' ++ q') := by
    cases es : protocol.safeguard with
    | none =>
      rw [es] at rb rb'
      exact ⟨[], b', Check.does_pure.2 ⟨rfl, rfl⟩, rb', by rw [(Check.does_pure.1 rb).2]; exact ⟨fun _ m => m, fun _ _ => rfl⟩⟩
    | some part =>
      rw [es] at rb rb'
      exact resolve_via rb rb'
  refine ⟨{ files with weights := f, safeguardWeights := g }, _, Check.lift_bind.2 ⟨_, Check.does_bind.2 ⟨_, _, _, rp, Check.does_bind.2 ⟨_, _, _, rp',
    Check.lift_bind.2 ⟨_, Check.does_bind.2 ⟨_, _, _, rq, Check.does_bind.2 ⟨guard, q', _, ?_, run, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, fun x m => ?_, fun w z => ?_⟩
  · cases es : protocol.safeguard <;> simpa only [Protocol.via, es, Option.map_some, Option.map_none] using rq'
  · have u := @c1 x
    have v := @c1' x
    simp only [List.mem_append] at m u v ⊢
    tauto
  · have u := c2 w z
    have v := c2' w z
    simp only [List.map_append, List.sum_append] at u v ⊢
    rw [z _ Protocol.RoundByRound.Regular.silent_string]
    calc _ = ((a.map w).sum + (a'.map w).sum) + ((b.map w).sum + (b'.map w).sum) + (t.map w).sum := by ring
      _ = _ := by rw [u, v]; ring

variable {goal : protocol.Goal} {S : protocol.RoundByRound extract extract' goal error} (W : S.WithLinks links total) (K : S.Regular)

theorem linkedBatch_sound (good : Game.Good (W.places K) H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    {c c' files linkFiles root outcome qs} (run : Check.Does h (protocol.linkedBatch links (c, c') files linkFiles) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map ((W.family K).weight (short (fn h)) H)).sum ≤ total ∧
      ((∀ τ, τ <:+ H → ¬ (W.family K).Bad (short (fn h)) τ) → K.Shows H c c' root outcome) := by
  obtain ⟨later, q, run, sub, same⟩ := linkedBatch_via run
  rw [same _ fun _ => (W.family K).weight_silent _ H]
  exact W.batch_sound K good of fine run fun y m => logged y (sub m)

include W K in
/-- The game at the linked check: the batch once, the client's rest at each prompt, and the bit check's file if there is one. -/
theorem linked_each {V : ℕ} {C γ State : Type} (one two : C → Commitment) (textOnly : Bool) (files : γ → ProofFiles) (linkFiles : γ → LinkFiles)
    (prompts : γ → List (List Token)) (output : γ → List Token) (file : γ → Option Bytes) {cq pq : ℕ} {committer : Alg (C × State)} {second : State → Alg γ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq)
    (hv : ∀ c v, (protocol.thenEach (protocol.linkedBatch links (one c, (files v).safeguardCommitment) (files v) (linkFiles v)) textOnly (prompts v) (output v)
      (files v) (file v)).asExperimentStep.QueryBound V) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v =>
      (protocol.thenEach (protocol.linkedBatch links (one a.1.1, (files v).safeguardCommitment) (files v) (linkFiles v))
        textOnly (prompts v) (output v) (files v) (file v)).asExperimentStep.bind fun r =>
      .done (∃ q, (q, true) ∈ r.1 ∧ ((file v).isSome → r.2.isSome) ∧ ¬ ∃ w ∈ protocol.model.extractor extract (one a.1.1) a.2, ∃ found,
        ((files v).safeguardCommitment = two a.1.1 → ∀ part ∈ protocol.safeguard, part.extractor extract' (two a.1.1) a.2 = found) ∧
        protocol.Got goal textOnly (number (((files v).client.drop 1).take 4)) r.2 w found q (output v))) {p | p} ≤
      ({ error with total } : Errors).compiled V (cq + pq) := by
  refine W.game K one two (E := {p | p})
    (third := fun c v => protocol.thenEach (protocol.linkedBatch links (one c, (files v).safeguardCommitment) (files v) (linkFiles v))
      textOnly (prompts v) (output v) (files v) (file v))
    (res := fun c log v r => ∃ q, (q, true) ∈ r.1 ∧ ((file v).isSome → r.2.isSome) ∧ ¬ ∃ w ∈ protocol.model.extractor extract (one c) log, ∃ found,
      ((files v).safeguardCommitment = two c → ∀ part ∈ protocol.safeguard, part.extractor extract' (two c) log = found) ∧
      protocol.Got goal textOnly (number (((files v).client.drop 1).take 4)) r.2 w found q (output v)) hc hp hv
    fun h c log v H good of logged fine first second ⟨q, mem, reads, no⟩ => ?_
  rcases eb : Check.at h (protocol.linkedBatch links (one c, (files v).safeguardCommitment) (files v) (linkFiles v)) with _ | ⟨root, outcome⟩
  · rw [thenEach_none eb] at mem
    cases mem
  obtain ⟨e1, e2⟩ := thenEach_at eb textOnly (prompts v) (output v) (files v) (file v)
  rw [e1] at mem reads no
  rw [e2] at logged ⊢
  obtain ⟨q', hq, e⟩ := List.mem_map.1 mem
  obtain ⟨rfl, pass⟩ := Prod.mk.inj e
  simp only [logged_append] at logged
  obtain ⟨cost, sound⟩ := linkedBatch_sound W K good of fine (Check.does_of_at eb) logged.1
  obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
  obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good (Check.does_of_at pass)
    fun y hy => logged.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
  have quiet : Silent ((prompts v).flatMap fun p => asks h (protocol.clientRest textOnly p (output v) (files v) (root, outcome)).run) := fun y hy => by
    obtain ⟨p, -, hy⟩ := List.mem_flatMap.1 hy
    exact rest_silent protocol textOnly p _ _ (root, outcome) h y hy
  have last : Silent ((file v).elim [] fun file => asks h (protocol.slotRead (root, outcome) file).run) ∧ ∀ slot u,
      ((file v).bind fun file => Check.at h (protocol.slotRead (root, outcome) file)) = some (slot, u) → ∀ {Fits} n e,
        SealedAt protocol.prompts Fits protocol.slots n H (Dig.ofBytes root) slot e → protocol.verdict outcome slot e.verdictMasks = some u := by
    cases ef : file v with
    | none => exact ⟨silent_nil, fun _ _ e => nomatch e⟩
    | some f =>
      rw [ef] at reads logged
      obtain ⟨⟨s, u⟩, e⟩ := Option.isSome_iff_exists.1 (reads rfl)
      exact ⟨((slot_read (Check.does_of_at e)).2 _ H good logged.2.2).1, fun _ _ e => ((slot_read (Check.does_of_at e)).2 _ H good logged.2.2).2⟩
  refine ⟨by rwa [List.map_append, List.sum_append, (W.family K).weight_silent _ H (silent_append.2 ⟨quiet, last.1⟩), add_zero], fun nb => ?_⟩
  obtain ⟨w, found, options, under, under', m', all⟩ := sound nb
  have s := sealed (words_sealed K holds)
  exact no ⟨w, first _ under, found, fun e part m => second part m _ (e ▸ under' part m), outcome, masks, reply, verdict, mask, all _ lt _ (m' ▸ s), holds, full,
    fun u e => last.2 _ u e _ _ s⟩

open Counted in
theorem thenEach_bound {check : Check (Bytes × protocol.Outcome)} {rest : Bytes × protocol.Outcome → Check Unit} {A n : ℕ}
    (few : (check >>= rest).run.asExperimentStep.QueryBound A) (small : protocol.slots ≤ 2 ^ 32) {textOnly prompts output files file}
    (wide : prompts.length ≤ n) :
    (protocol.thenEach check textOnly prompts output files file).asExperimentStep.QueryBound (A + (n * 35 + if file.isSome then 34 else 0)) := by
  have := Nat.clog_le_of_le_pow small
  have := Nat.mul_le_mul_right 35 wide
  rw [OptionT.run_bind, Option.elimM] at few
  refine bound_swap (fun batch m _ => ?_) _ _ few
  cases batch with
  | none => trivial
  | some batch =>
    refine FewAlg.queryBound (Q := Any) (few_le (step (m := DeterministicOracleAlgorithm) (a := prompts.length * 35)
      (n := prompts.length * 35 + if file.isSome then 34 else 0) (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun p _ =>
        step (show FewAlg _ _ _ from few_le (few_rest protocol textOnly p output files batch) (by omega)) (fun _ _ => done trivial) le_rfl)
      (fun _ _ => ?_) (by omega)) (by omega))
    cases file with
    | none => trivial
    | some file => exact step (m := DeterministicOracleAlgorithm) (a := 34) (show FewAlg _ _ _ from few_le (few_slotRead batch file) (by omega)) (fun _ _ => done trivial) (by simp)

end FlashProve.Compiler

namespace FlashProve.Compiler.Proof
open VerifiableInference HashCore HashCore.Game FlashProve.Proof

variable {Weights Safeguard Verdict : Type} {protocol : LinkedProtocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors} {total : ℝ≥0∞} {queries n : ℕ}

theorem check_split' (textOnly c p o) (π : protocol.Proof × LinkFiles) : protocol.check textOnly c p o π =
    protocol.linkedBatch protocol.links (c, (protocol.files π.1).safeguardCommitment) (protocol.files π.1) π.2 >>=
      protocol.clientRest textOnly p o (protocol.files π.1) := checkLinked_split ..

theorem check_at (h : Hash) (textOnly c p o) (π : protocol.Proof × LinkFiles) : Check.at h (protocol.check textOnly c p o π) =
    (Check.at h (protocol.linkedBatch protocol.links (c, (protocol.files π.1).safeguardCommitment) (protocol.files π.1) π.2)).bind fun batch =>
      Check.at h (protocol.clientRest textOnly p o (protocol.files π.1) batch) := by
  rw [LinkedProtocol.check, checkLinked_split, Check.at_bind]

theorem compileLinked_sound {claim nextToken sample prove} {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular)
    (W : S.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check false commitment prompt output proof).run.asExperimentStep.QueryBound queries) :
    SoundForWith (compileLinked protocol nextToken sample prove) (protocol.model.extractor extract) claim (({ error with total } : Errors).compiled queries) := by
  intro cq pq State committer hc prover hp
  refine le_trans ?_ (W.game K id id (second := prover) (third := fun c v => (protocol.check false c v.1 v.2.1 v.2.2).run)
    (res := fun c log v r => r.isSome ∧ ¬ ∃ weights, protocol.model.extractor extract c log = some weights ∧ claim weights v.1 v.2.1) (E := {p | p})
    hc hp (fun _ _ => few _ _ _ _) fun h c log v H good of logged fine first _ ⟨yes, no⟩ => ?_)
  · refine prob_two_stages committer.withQueryLog (fun x => prover x.1.2) _ _ _ _ (fun h x y => run_step h _ _) (fun h x y => run_step h _ _) _ _ ?_
    rintro h ⟨⟨c, st⟩, log⟩ ⟨p, o, proof⟩ ⟨yes, no⟩
    exact ⟨by simpa only [compileLinked, evaluate_bind, evaluate_pure] using yes, no⟩
  obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
  have run := Check.does_of_at yes
  generalize asks h _ = qs at run logged ⊢
  rw [LinkedProtocol.check, checkLinked_split, Check.does_bind] at run
  obtain ⟨⟨root, outcome⟩, q1, q2, r1, r2, rfl⟩ := run
  obtain ⟨l1, l2⟩ := logged_append.1 logged
  obtain ⟨cost, sound⟩ := linkedBatch_sound W K good of fine r1 l1
  obtain ⟨quiet, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good r2 l2
  refine ⟨by rwa [List.map_append, List.sum_append, (W.family K).weight_silent _ H quiet, add_zero], fun nb => ?_⟩
  obtain ⟨w, found, options, under, -, m, all⟩ := sound nb
  exact no ⟨w, first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩

theorem compileLinked_soundAtEach {claim nextToken sample prove} {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular)
    (W : S.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (wide : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith (compileLinked protocol nextToken sample prove) (protocol.model.extractor extract) claim variants
      (({ error with total } : Errors).compiled (queries + n * 35)) := by
  intro cq pq State committer hc prover hp
  refine le_trans ?_ (linked_each W K id id false (γ := _ × _ × protocol.Proof × LinkFiles) (fun v => protocol.files v.2.2.1) (fun v => v.2.2.2)
    (fun v => variants v.1) (fun v => v.2.1) (fun _ => none) hc hp fun c v => by
      have := few c v.1 v.2.1 v.2.2
      rw [check_split'] at this
      simpa only [Option.isSome_none, Bool.false_eq_true, if_false, add_zero, id] using thenEach_bound (file := none) this small (wide v.1))
  refine prob_two_stages committer.withQueryLog (fun x => prover x.1.2)
    (fun x y => ((compileLinked protocol nextToken sample prove).verifyEach x.1.1 ((variants y.1).map (·, y.2.1, y.2.2))).bind fun a =>
      .done (protocol.model.extractor extract x.1.1 x.2, a)) _ _ _
    (fun h x y => run_verifyEach_bind _ _ h _ _) (fun h x y => run_step h _ _) _ _ ?_
  rintro h ⟨⟨c, st⟩, log⟩ ⟨p, o, proof⟩ ⟨p', o', hm, no⟩
  simp only [List.map_map, List.mem_map, Function.comp, Prod.mk.injEq] at hm
  obtain ⟨q, hq, rfl, rfl, ha⟩ := hm
  have ha : (Check.at h (protocol.check false c q o proof)).isSome := by simpa only [compileLinked, ArgumentSystem.accepts, evaluate_bind, evaluate_pure, Check.at] using ha
  obtain ⟨⟨⟩, ha⟩ := Option.isSome_iff_exists.1 ha
  rw [check_at] at ha
  obtain ⟨batch, e1, e2⟩ := Option.bind_eq_some_iff.1 ha
  dsimp only [id]
  rw [(thenEach_at e1 ..).1]
  refine ⟨q, List.mem_map.2 ⟨q, hq, by rw [e2]; rfl⟩, fun e => (nomatch e), ?_⟩
  rintro ⟨w, ew, _, -, _, _, _, _, _, goal, holds, full, -⟩
  exact no ⟨w, ew, goal _ rfl (full rfl ▸ holds)⟩

theorem bitCheckLinked_soundTrying {textOnly IsRight} {S : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error} (K : S.Regular)
    (W : S.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check textOnly commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (wide : ∀ prompt, (variants prompt).length ≤ n)
    (bridge : ∀ w g prompt output r, ∀ v ∈ variants prompt, IsRight w g v output r → IsRight w g prompt output r) {part} (m : part ∈ protocol.safeguard) :
    VerdictsSound ((compileBitCheckLinked protocol textOnly).trying variants) (protocol.model.extractor extract) (part.extractor extract') IsRight
      (({ error with total } : Errors).compiled (queries + n * 35 + 34)) := by
  intro cq pq State committer hc prover hp
  let slot (proof : protocol.Proof) := number (((protocol.files proof).client.drop 1).take 4)
  have game := linked_each W K Prod.fst Prod.snd textOnly (γ := _ × _ × (protocol.Proof × LinkFiles) × List Bytes) (fun v => protocol.files v.2.2.1.1)
    (fun v => v.2.2.1.2) (fun v => variants v.1) (fun v => v.2.1) (fun v => some (fileFor v.2.2.2 (slot v.2.2.1.1))) hc hp fun c v =>
      thenEach_bound (by have := few c.1 v.1 v.2.1 v.2.2.1; rwa [check_split'] at this) small (wide _)
  rw [add_assoc]
  refine le_trans ?_ game
  refine prob_two_stages committer.withQueryLog (fun x => prover x.1.2) _ _ _ _
    (fun h x y => (run_step h _ _).trans (run_step h _ _)) (fun h x y => run_step h _ _) _ _ ?_
  rintro h ⟨⟨c, st⟩, log⟩ ⟨p, o, proof, evidence⟩ ⟨yes, u, told, no⟩
  simp only [BitCheck.trying, evaluate_anyAccepts, List.any_map, List.any_eq_true, Function.comp_apply] at yes told
  obtain ⟨v, vm, yes⟩ := yes
  simp only [compileBitCheckLinked, compileBitCheck, evaluate_bind, evaluate_pure, decide_eq_true_eq] at yes told
  obtain ⟨batch, e1, e3⟩ := read_bitCheckLinked told
  rw [linkedBatch_shared] at e1
  have e1 : Check.at h (protocol.linkedBatch protocol.links (c.1, (protocol.files proof.1).safeguardCommitment) (protocol.files proof.1) proof.2) =
    some batch := yes.2 ▸ e1
  obtain ⟨⟨⟩, e2⟩ := Option.isSome_iff_exists.1 yes.1
  have e2 : Check.at h _ = _ := e2
  rw [check_at, e1, Option.bind_some] at e2
  dsimp only
  rw [(thenEach_at e1 ..).1]
  refine ⟨v, List.mem_map.2 ⟨v, vm, by rw [e2]; rfl⟩, fun _ => Option.isSome_iff_exists.2 ⟨_, e3⟩, ?_⟩
  rintro ⟨w, ew, found, ef, _, _, _, _, mask, goal, holds, -, reads⟩
  obtain ⟨g, rfl, right⟩ := goal v mask rfl holds u (reads u e3)
  exact no ⟨w, ew, g, ef yes.2 part m, bridge w g _ _ _ v vm right⟩

end FlashProve.Compiler.Proof
