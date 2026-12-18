-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedReal.lean: the real side of the service. The world of programs with commitments (Hide/Twin2/SealedBatch), run with real hashing and salts drawn at the
commitments, lies under the service that keeps its release (Hide/Twin2/Kept), run on a table: step by step, so as experiments; so each event has at most its
probability in the real world. From Honest.Form (fresh salts, quiet draws, slots); bit checks need a safeguard.
-/
import Hide.Twin2.RealRuns
import Hide.Twin2.Counted
import Hide.Twin2.Cut
import Hide.Twin2.Packages
import Hide.Twin2.SealedKeys

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {α β γ : Type}

/-! ## 1. Small tools -/

theorem under_bind_left (p : PMF α) {f : α → PMF (Option β)} {g : α → PMF β} (hf : ∀ a ∈ p.support, Under (f a) (g a)) : Under (p.bind f) (p.bind g) := fun b => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h : p a = 0
  · simp [h]
  · exact mul_le_mul' le_rfl (hf a h b)

theorem under_pure {a b : α} (e : a = b) : Under (PMF.pure (some a)) (PMF.pure b) := e ▸ Under.pure a

theorem tabled_bind' (a : ROA α) (k : α → ROA β) (T : Table) : tabled (a >>= k) T = (tabled a T).bind fun z => tabled (k z.1) z.2 := tabled_bind k a T

theorem tabled_pure (a : α) (T : Table) : tabled (pure a : ROA α) T = PMF.pure (a, T) := rfl

theorem tabled_always {P : α → Prop} : ∀ (a : ROA α) (T : Table), a.Always P → ∀ z ∈ (tabled a T).support, P z.1
  | .done a, T, h, z, hz => by
    have : z = (a, T) := by simpa [tabled_done] using hz
    rw [this]; exact h
  | .query x k, T, h, z, hz => by
    rw [tabled_query] at hz
    obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    exact tabled_always (k w.1) w.2 (h _) z hw
  | .sample b k, T, h, z, hz => by
    obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    exact tabled_always (k w) T (h _) z hw

/-! ## 2. The states -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (asks : ℕ) (live : Bool) (secrets : Secrets) (batches slots : ℕ)

/-- What the service keeps, and the table. -/
abbrev RealState (T : ServiceTypes) (Report : Type) : Type := (Kept × T.Randomness × List (ProofFiles × List Bytes × List Report)) × Table

/-- The salt drawn at an index, if any. -/
def saltIn {ι : Type} (K : Env ι Salt) (i : Option ι) : Salt := (i.bind K).getD default

/-- The bit check's files of a batch, at the salts drawn. -/
def evidenceAt (K : Env (Ix batches slots) Salt) (batch : ℕ) (draft : Draft (OutcomeOf protocol)) (reports : List Report) : List Bytes :=
  (opened (tailer honest) (protocol honest.first).slots draft (fun slot => salt32 (saltIn K (ix batch slot 2))) reports).map (·.1)

/-- The bit checks that the service keeps; without bit checks their files are not compared. -/
def bitChecksOf (state : SealedState protocol Report) (K : Env (Ix batches slots) Salt) : List (ProofFiles × List Bytes × List Report) :=
  ((state.drafts.map (·.1)).zip state.reports).zipIdx.map fun entry =>
    (entry.1.1.files, if live then evidenceAt honest batches slots K entry.2 entry.1.1 entry.1.2 else [], entry.1.2)

def sealedSeen (s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans) : RealState T Report :=
  ((s.1.kept.1, s.1.kept.2, bitChecksOf honest live batches slots s.1 s.2.1), s.2.2)

def realSeen (t : RealState T Report) : RealState T Report :=
  ((t.1.1, t.1.2.1, t.1.2.2.map fun bitCheck => (bitCheck.1, if live then bitCheck.2.1 else [], bitCheck.2.2)), t.2)

/-- Room for the batches that remain; no salt of a later batch is drawn; with bit checks the salts of verdicts and names are drawn, and kept files are those at these salts. -/
structure RealInv (n : ℕ) (s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans) : Prop where
  room : s.1.drafts.length + n ≤ batches
  reports : s.1.reports.length = s.1.drafts.length
  later : ∀ i : Ix batches slots, s.1.drafts.length ≤ i.1.val → s.2.1 i = none
  drawn : live = true → ∀ batch draft, (s.1.drafts.map (·.1))[batch]? = some draft → ∀ slot < (protocol draft.outcome.1).slots, ∀ kind : Fin 4, kind = 1 ∨ kind = 2 →
    ∃ i salt, ix batch slot kind = some i ∧ s.2.1 i = some salt
  files : ∀ batch draft files reports, s.1.drafts[batch]? = some (draft, some files) → s.1.reports[batch]? = some reports →
    files = evidenceAt honest batches slots s.2.1 batch draft reports

variable (values : Table)

/-- The lower world. -/
abbrev sealedReal := ranWorld (sealedWorld honest asks live secrets batches slots) realRun (fun _ => none, values)

/-- The upper world. -/
abbrev keptLazy := (keptService honest secrets).world.lazy values

theorem real_query (s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans) (input : BitString) :
    ((sealedReal honest asks live secrets batches slots values).query s input).run = (askL s.2.2 input).map fun z => some (z.1, s.1, s.2.1, z.2) := by
  show ((askL s.2.2 input).bind fun z => PMF.pure _).map _ = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

theorem kept_query (t : RealState T Report) (input : BitString) :
    (keptLazy honest secrets values).query t input = (askL t.2 input).map fun z => (z.1, t.1, z.2) := by
  show (tabled (.query input fun answer => .done (answer, t.1)) t.2).map _ = _
  rw [tabled_query, PMF.map_bind]
  simp only [tabled_done, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

theorem each_known {ι : Type} {f : α → G ι Salt β} {g : α → β} {K : Env ι Salt} {T : Ans} : ∀ {l : List α}, (∀ a ∈ l, lrealK (f a) K T = PMF.pure (g a, K, T)) →
    lrealK (eachG f l) K T = PMF.pure (l.map g, K, T)
  | [], _ => rfl
  | a :: l, h => by
    simp only [eachG, lrealK_bind, h a List.mem_cons_self, PMF.pure_bind, each_known fun b m => h b (List.mem_cons_of_mem _ m), lrealK, List.map_cons]

theorem opn_known {ι : Type} {K : Env ι Salt} {o : Option ι} (h : ∃ i salt, o = some i ∧ K i = some salt) (x : Salt → BitString) (l : Digest) (T : Ans) :
    lrealK (opnAt o x l) K T = PMF.pure (saltIn K o, K, T) := by
  obtain ⟨i, salt, rfl, e⟩ := h
  rw [lrealK_opn e]
  simp [saltIn, e]

theorem getD_range_map {X : Type} (g : ℕ → X) {n slot : ℕ} (h : slot < n) (d : X) : ((List.range n).map g).getD slot d = g slot := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range h]

theorem map_fst_set {A B : Type} {l : List (A × B)} {i : ℕ} {a : A} {b : B} (h : l[i]? = some (a, b)) (b' : B) : (l.set i (a, b')).map (·.1) = l.map (·.1) := by
  rw [List.map_set]
  refine List.ext_getElem? fun j => ?_
  by_cases e : i = j
  · subst e
    obtain ⟨lt, h⟩ := List.getElem?_eq_some_iff.1 h
    simp [lt, h]
  · simp [e]

theorem bitChecksOf_get (state : SealedState protocol Report) (K : Env (Ix batches slots) Salt) (i : ℕ) :
    (bitChecksOf honest live batches slots state K)[i]? = (state.drafts[i]?.bind fun d => state.reports[i]?.map fun r =>
      (d.1.files, if live then evidenceAt honest batches slots K i d.1 r else [], r)) := by
  unfold bitChecksOf
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
  cases state.drafts[i]? <;> cases state.reports[i]? <;> simp

theorem real_part {n : ℕ} {s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans} (inv : RealInv honest true batches slots n s) (i : ℕ) :
    ∃ s', ((sealedReal honest asks true secrets batches slots values).part s i ()).run = PMF.pure (some ((bitChecksOf honest true batches slots s.1 s.2.1)[i]?, s')) ∧
      sealedSeen honest true batches slots s' = sealedSeen honest true batches slots s ∧ RealInv honest true batches slots n s' := by
  obtain ⟨state, K, U⟩ := s
  show ∃ s', (lrealK (sealedPart honest true batches slots state i).run K U).map _ = _ ∧ _
  rw [bitChecksOf_get]
  unfold sealedPart
  cases hr : state.reports[i]? with
  | none => exact ⟨(state, K, U), by cases state.drafts[i]? <;> exact PMF.pure_map _ _, rfl, inv⟩
  | some reports =>
    cases hd : state.drafts[i]? with
    | none => exact ⟨(state, K, U), PMF.pure_map _ _, rfl, inv⟩
    | some entry =>
      obtain ⟨draft, files⟩ := entry
      cases files with
      | some files =>
        refine ⟨(state, K, U), ?_, rfl, inv⟩
        rw [inv.files i draft files reports hd hr]
        exact PMF.pure_map _ _
      | none =>
        have lt : i < state.drafts.length := (List.getElem?_eq_some_iff.1 hd).1
        have e : (opened (tailer honest) (protocol honest.first).slots draft
            (fun slot => salt32 (((List.range (protocol draft.outcome.1).slots).map fun slot => saltIn K (ix i slot 2)).getD slot default)) reports).map (·.1) =
            evidenceAt honest batches slots K i draft reports := by
          unfold evidenceAt opened
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun slot m => by simp only [Function.comp_def, getD_range_map _ (show slot < (protocol draft.outcome.1).slots from List.mem_range.1 m)]
        refine ⟨({ state with drafts := state.drafts.set i (draft, some (evidenceAt honest batches slots K i draft reports)) }, K, U), ?_, ?_, ?_⟩
        · have drawn : ∀ slot < (protocol draft.outcome.1).slots, ∀ kind : Fin 4, kind = 1 ∨ kind = 2 →
              ∃ j salt, ix i slot kind = some j ∧ K j = some salt := inv.drawn rfl i draft (by simp only [List.getElem?_map, hd, Option.map_some])
          have h2 := fun (x : ℕ → Salt → BitString) (l : ℕ → Digest) => each_known (K := K) (T := U) (l := List.range (protocol draft.outcome.1).slots) (f := fun slot => opnAt (ix i slot 2) (x slot) (l slot))
            (g := fun slot => saltIn K (ix i slot 2)) fun slot m => opn_known (drawn slot (List.mem_range.1 m) 2 (.inr rfl)) _ _ _
          have h1 := fun (x : ℕ → Salt → BitString) (l : ℕ → Digest) => each_known (K := K) (T := U) (l := List.range (protocol draft.outcome.1).slots) (f := fun slot => opnAt (ix i slot 1) (x slot) (l slot))
            (g := fun slot => saltIn K (ix i slot 1)) fun slot m => opn_known (drawn slot (List.mem_range.1 m) 1 (.inl rfl)) _ _ _
          show (lrealK (G.bind _ _) K U).map _ = _
          simp only [lrealK_bind, h2, PMF.pure_bind, e]
          erw [lrealK_bind]
          simp only [h1, PMF.pure_bind, lrealK, PMF.pure_map]
          rfl
        · simp only [sealedSeen, bitChecksOf, map_fst_set hd]
        · refine ⟨by simpa using inv.room, by simpa using inv.reports, by simpa using inv.later, by simpa only [map_fst_set hd] using inv.drawn, ?_⟩
          intro j draft' files' reports' hd' hr'
          by_cases ij : i = j
          · subst ij
            simp only [List.getElem?_set_self lt, Option.some.injEq, Prod.mk.injEq] at hd'
            obtain ⟨rfl, rfl⟩ := hd'
            rw [hr] at hr'
            obtain rfl := Option.some.inj hr'
            rfl
          · rw [List.getElem?_set_ne ij] at hd'
            exact inv.files j draft' files' reports' hd' hr'

/-! ## 3. The real batch at drawn salts -/

section real
variable {Weights Safeguard Verdict : Type} (P : Protocol Weights Safeguard Verdict)

/-- The three seals that Protocol.seals gives. -/
def bytes3 (labels : Labels) : Bytes × Bytes × Bytes := (digestBytes (labels 0), digestBytes (labels 1), digestBytes (labels 2))

theorem digestBytes_default : digestBytes default = littleEndian 32 0 := by
  have : Nat.ofBits (default : Digest) = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_ofBits]; split <;> simp [show (default : Digest) = fun _ => false from rfl]
  rw [digestBytes, this]

theorem seals_step (seat : Seat) (s : Fin 4 → Salt) :
    (P.seals (resaltSeat seat s) (littleEndian 32 0)).asExperimentStep = (sealR P seat s).bind fun labels => .done (bytes3 labels) := by
  unfold Protocol.seals sealR
  cases P.safeguard.isSome
  · simp only [Bool.false_eq_true, if_false, RandomizedOracleAlgorithm.bind, bytes3, vec0, vec1, vec2, digestBytes_default]
    rfl
  · rfl

theorem seals_all {seat seat' : ℕ → Seat} {σ : ℕ → Fin 4 → Salt} : ∀ {l : List ℕ} (U : Table), (∀ slot ∈ l, seat' slot = resaltSeat (seat slot) (σ slot)) →
    tabled (l.mapM fun slot => P.seals (seat' slot) (littleEndian 32 0)).asExperimentStep U =
      (tabled (eachR (fun slot => sealR P (seat slot) (σ slot)) l) U).map fun z => (z.1.map bytes3, z.2)
  | [], U, _ => (PMF.pure_map (fun z : List Labels × Table => (z.1.map bytes3, z.2)) ([], U)).symm
  | a :: l, U, h => by
    have ih := fun U => seals_all (l := l) U fun b m => h b (List.mem_cons_of_mem _ m)
    rw [List.mapM_cons, step_bind, tabled_bind', h a List.mem_cons_self, seals_step]
    simp only [eachR, tabled_bind, step_bind, tabled_bind', ih, tabled_done, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
    rfl

theorem eachR_length {f : α → ROA β} : ∀ {l : List α} (U : Table), ∀ z ∈ (tabled (eachR f l) U).support, z.1.length = l.length
  | [], U, z, hz => by
    have : z = ([], U) := by simpa [eachR, tabled_done] using hz
    rw [this]; rfl
  | a :: l, U, z, hz => by
    simp only [eachR, tabled_bind, tabled_done, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨b, -, bs, hbs, rfl⟩ := hz
    simp [eachR_length _ bs hbs]

/-- The last line of Protocol.prove. -/
def provedFiles (prover : P.Prover) (seals : List (Bytes × Bytes × Bytes)) (written : Written P) : ℕ → ProofFiles × Bytes := fun slot =>
  let seat := prover.seat slot
  let (request, name, verdict) := seals.getD slot default
  let client := [0] ++ littleEndian 4 slot ++ name ++ verdict ++ seat.salt ++ seat.masks ++ seat.replySalt ++ seat.replyMask
  let evidence := littleEndian 4 slot ++ request ++ name ++ seat.verdictSalt ++ seat.verdictMasks
  ({ written.1 with client := client ++ neighbours written.2.1 [slot] }, evidence ++ neighbours written.2.1 [slot])

theorem proveFrom_eq (kept : Kept) (prover : P.Prover) (name : ℕ → Bytes) : proveFrom P kept prover name =
    ((List.range P.slots).mapM fun slot => P.seals (prover.seat slot) (name slot)) >>= fun seals =>
    writeBatchFrom P kept prover (seals.map fun (request, name, verdict) => request ++ name ++ verdict) true >>= fun written =>
    pure (provedFiles P prover seals written) := rfl

/-- The compiled prover at other salts, on a table: seals, tree of slots, statements, first attempt, and the second if the first is dropped. -/
theorem tabled_proveFrom (kept : Kept) (v : P.Prover × (ℕ → ℕ)) (σ : ℕ → Fin 4 → Salt) (U : Table) :
    tabled (proveFrom P kept (resaltOn (List.range P.slots) σ v).1 fun _ => littleEndian 32 0).asExperimentStep U =
      (tabled (eachR (fun slot => sealR P (v.1.seat slot) (σ slot)) (List.range P.slots)) U).bind fun labels =>
      (tabled (slotsOf (labels.1.map leafOf)).asExperimentStep labels.2).bind fun tree =>
      (tabled (statementsOf kept v.1.copy).asExperimentStep tree.2).bind fun statements =>
      (tabled (restFirst P v.1 kept tree.1 statements.1).asExperimentStep statements.2).bind fun first =>
      if first.1.2.2.2 then PMF.pure (provedFiles P (resaltOn (List.range P.slots) σ v).1 (labels.1.map bytes3) (restFiles P v.1 kept tree.1 first.1), first.2)
      else (tabled (restAttempt P v.1 kept tree.1 statements.1 true).asExperimentStep first.2).map fun second =>
        (provedFiles P (resaltOn (List.range P.slots) σ v).1 (labels.1.map bytes3) (restFiles P v.1 kept tree.1 second.1), second.2) := by
  rw [proveFrom_eq, step_bind, tabled_bind', seals_all P (seat := v.1.seat) (seat' := (resaltOn (List.range P.slots) σ v).1.seat) (σ := σ) U fun slot m => if_pos m, PMF.bind_map]
  refine congrArg _ (funext fun labels => ?_)
  simp only [Function.comp_def, writeBatchFrom, writeRest_true, step_bind, tabled_bind', PMF.bind_bind, List.map_map]
  refine congrArg₂ _ rfl (funext fun tree => congrArg₂ _ rfl (funext fun statements => congrArg₂ _ rfl (funext fun first => ?_)))
  by_cases kept : first.1.2.2.2
  · simp only [kept, if_true]
    exact PMF.pure_bind _ _
  · simp only [kept, Bool.false_eq_true, if_false, step_bind, tabled_bind', PMF.bind_bind]
    exact congrArg _ (funext fun second => PMF.pure_bind _ _)

end real

/-! ## 4. A batch in both worlds -/

section batch
variable (b : Batch T.Mode)

/-- What keptService shows and keeps, from the files and the slots of the requests. -/
def keptOut (state : Kept × T.Randomness × List (ProofFiles × List Bytes × List Report)) (slot : ℕ → ℕ) (files : ℕ → ProofFiles × Bytes) :
    Shown (proofsOnly T.Mode (List ProofFiles) Report) × Kept × T.Randomness × List (ProofFiles × List Bytes × List Report) :=
  let texts := (b.members.map (·.1)).map fun request => (request.prompt, request.output)
  let shared := { (files 0).1 with client := [] }
  let seals (slot : ℕ) := if slot < (protocol b.mode).slots then
    (digestIn (files slot).2 4, digestIn (files slot).2 36, digestIn (files slot).1.client 37) else default
  let own (i : ℕ) := (slot i, if ∃ text ∈ texts[i]?, honest.relation secrets b.mode text.1 text.2 then some (files (slot i)).1.client else none)
  let evidence := (List.range (protocol b.mode).slots).map fun slot => (files slot).2
  ((b.mode, (shared, (shared.batch.drop 2).take 32, seals), (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, own member.2)),
    state.1, state.2.1, state.2.2 ++ [(shared, evidence, honest.reports secrets b.mode (b.members.map (·.1)) slot)])

theorem tabled_quiet (a : ROA α) (h : a.QueryBound 0) (U : Table) : tabled a U = (lawOf a).map fun x => (x, U) := answeredBy_quiet _ _ a U h

theorem kept_batch (quiet : (honest.seededTape b.mode).QueryBound 0) (t : RealState T Report) :
    (keptLazy honest secrets values).batch t b = ((lawOf (honest.seededTape b.mode)).map (dealt honest secrets b t.1.2.1)).bind fun deal =>
      (tabled (proveFrom (protocol b.mode) t.1.1 deal.1 fun _ => littleEndian 32 0).asExperimentStep t.2).map fun z =>
        ((keptOut honest secrets b t.1 deal.2 z.1).1, (keptOut honest secrets b t.1 deal.2 z.1).2, z.2) := by
  obtain ⟨⟨kept, randomness, bitChecks⟩, U⟩ := t
  show (tabled (((keptService honest secrets).batch (kept, randomness, bitChecks) b.mode (b.members.map (·.1))) >>= _) U).map _ = _
  simp only [keptService, tabled_bind', tabled_quiet _ quiet, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def, tabled_pure, PMF.pure_bind]
  refine congrArg _ (funext fun tape => ?_)
  simp only [dealt, List.map_map, Function.comp_def]
  refine congrArg _ (funext fun z => ?_)
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  simp only [keptOut, List.map_map, Function.comp_def]
  rfl

/-- The indices of a batch that has room. -/
def atOf {batches slots : ℕ} {number : ℕ} (room : number < batches) (pos : 0 < slots) (slot : ℕ) (kind : Fin 4) : Ix batches slots :=
  (⟨number, room⟩, ⟨slot % slots, Nat.mod_lt _ pos⟩, kind)

theorem ix_atOf {batches slots : ℕ} {number : ℕ} (room : number < batches) (pos : 0 < slots) {slot : ℕ} (h : slot < slots) (kind : Fin 4) :
    ix number slot kind = some (atOf room pos slot kind) := by
  simp only [ix, room, h, and_self, dite_true, atOf, Nat.mod_eq_of_lt h]

theorem apart_atOf {batches slots : ℕ} {number : ℕ} (room : number < batches) (pos : 0 < slots) {count : ℕ} (le : count ≤ slots) :
    ApartOn (atOf room pos) (List.range count) := fun s m s' m' k k' e => by
  simp only [atOf, Prod.mk.injEq, Fin.mk.injEq, true_and] at e
  rw [Nat.mod_eq_of_lt ((List.mem_range.1 m).trans_le le), Nat.mod_eq_of_lt ((List.mem_range.1 m').trans_le le)] at e
  exact e

/-- What sealedBatch shows and keeps when it doesn't abort, at the salts σ. -/
def sealedOut (state : SealedState protocol Report) (tape : Tape b.mode) (labels : List Labels) (tree : List (List Bytes)) (made : Written (protocol b.mode))
    (σ : ℕ → Fin 4 → Salt) : Shown (proofsOnly T.Mode (List ProofFiles) Report) × SealedState protocol Report :=
  let count := (protocol b.mode).slots
  let prover := proverOf honest secrets state.kept.2 b tape
  let now := nowOf honest secrets state.kept.2 b tape
  let label (slot : ℕ) : Labels := labels.getD slot default
  let blank := draftOf b.mode made.1 tree made.2.2 label fun _ => ([], [])
  let salts := (List.range count).map fun slot =>
    if (((fitted (tailer honest) count b.mode b.corrupted now blank).lookup slot).join).isSome then
      (resalted (σ slot 0) (prover.seat slot).salt, resalted (σ slot 3) (prover.seat slot).replySalt) else ([], [])
  let shown := batchShown (tailer honest) count b.mode b.corrupted now (draftOf b.mode made.1 tree made.2.2 label fun slot => salts.getD slot default)
  ((b.mode, shown.1, b.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    { state with drafts := state.drafts ++ [(blank, none)], reports := state.reports ++ [(honest.told (beforeOf secrets state.kept.2 b) tape).2] })

theorem sealed_run (quiet : (honest.seededTape b.mode).QueryBound 0) (state : SealedState protocol Report) (K : Env (Ix batches slots) Salt) (U : Table)
    (room : state.drafts.length < batches) (pos : 0 < slots) (le : (protocol b.mode).slots ≤ slots)
    (later : ∀ i : Ix batches slots, state.drafts.length ≤ i.1.val → K i = none) :
    (lrealK (sealedBatch honest asks secrets batches slots state b).run K U).map (fun z => z.1.map fun r => (r.1, r.2, z.2)) =
      (lawOf (honest.seededTape b.mode)).bind fun tape => (draws draw4 (List.range (protocol b.mode).slots)).bind fun σ =>
      let prover := proverOf honest secrets state.kept.2 b tape
      (tabled (eachR (fun slot => sealR (protocol b.mode) (prover.seat slot) (σ slot)) (List.range (protocol b.mode).slots)) U).bind fun labels =>
      (tabled (slotsOf (labels.1.map leafOf)).asExperimentStep labels.2).bind fun tree =>
      (tabled (statementsOf state.kept.1 prover.copy).asExperimentStep tree.2).bind fun statements =>
      if ¬ (restFirst (protocol b.mode) prover state.kept.1 tree.1 statements.1).asExperimentStep.QueryBound asks then PMF.pure none else
      (tabled (restFirst (protocol b.mode) prover state.kept.1 tree.1 statements.1).asExperimentStep statements.2).bind fun first =>
      let made := restFiles (protocol b.mode) prover state.kept.1 tree.1 first.1
      if ¬ (first.1.1.length = 2 ∧ first.1.2.2.2 = true ∧ honest.MasksFollow (beforeOf secrets state.kept.2 b) tape made.2.2) then PMF.pure none else
      PMF.pure (some ((sealedOut honest secrets b state tape labels.1 tree.1 made σ).1, (sealedOut honest secrets b state tape labels.1 tree.1 made σ).2,
        fillAll (protocol b.mode).safeguard.isSome (atOf room pos) σ (List.range (protocol b.mode).slots) K, first.2)) := by
  have seals := fun seat => seals_run (protocol b.mode) (a := atOf room pos) seat (ixf := ix state.drafts.length) K U (apart_atOf room pos le) List.nodup_range
    (fun slot m => funext fun kind => ix_atOf room pos ((List.mem_range.1 m).trans_le le) kind) fun slot _ kind => later _ le_rfl
  unfold sealedBatch
  simp only [OptionT.run, OptionT.mk, lrealK_bind, lrealK_emb, tabled_quiet _ quiet, seals, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun σ => congrArg _ (funext fun labels => congrArg _ (funext fun tree => congrArg _ (funext fun statements => ?_)))))
  split
  · exact PMF.pure_map _ _
  · simp only [lrealK_bind, lrealK_emb, PMF.bind_map, PMF.map_bind, Function.comp_def]
    refine congrArg _ (funext fun first => ?_)
    split
    · exact PMF.pure_map _ _
    · have known : ∀ slot ∈ List.range (protocol b.mode).slots, ∀ kind : Fin 4, kind ≠ 2 → ∀ x l U', lrealK (opnAt (ix state.drafts.length slot kind) x l)
          (fillAll (protocol b.mode).safeguard.isSome (atOf room pos) σ (List.range (protocol b.mode).slots) K) U' = PMF.pure (σ slot kind, _, U') := fun slot m kind ne x l U' => by
        rw [ix_atOf room pos ((List.mem_range.1 m).trans_le le)]
        exact lrealK_opn (fillAll_at _ σ kind (fun e => (ne e).elim) K (apart_atOf room pos le) List.nodup_range m) x l U'
      rw [lrealK_bind, each_known fun slot m => ?_]
      · simp only [PMF.pure_bind, lrealK, PMF.pure_map]
        rfl
      · split
        · simp only [lrealK_bind, known slot m 3 (by decide), known slot m 0 (by decide), PMF.pure_bind, lrealK]
        · rfl

theorem getD_map_lt {A B : Type} (f : A → B) {l : List A} {i : ℕ} (h : i < l.length) (d : A) (d' : B) : (l.map f).getD i d' = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem provedFiles_at {Weights Safeguard Verdict : Type} (P : Protocol Weights Safeguard Verdict) (prover : P.Prover) {labels : List Labels} (made : Written P) {slot : ℕ}
    (h : slot < labels.length) : provedFiles P prover (labels.map bytes3) made slot =
      ({ made.1 with client := [0] ++ littleEndian 4 slot ++ digestBytes (labels.getD slot default 1) ++ digestBytes (labels.getD slot default 2) ++ (prover.seat slot).salt ++
          (prover.seat slot).masks ++ (prover.seat slot).replySalt ++ (prover.seat slot).replyMask ++ neighbours made.2.1 [slot] },
        littleEndian 4 slot ++ digestBytes (labels.getD slot default 0) ++ digestBytes (labels.getD slot default 1) ++ (prover.seat slot).verdictSalt ++
          (prover.seat slot).verdictMasks ++ neighbours made.2.1 [slot]) := by
  simp only [provedFiles, getD_map_lt bytes3 h default, bytes3]

theorem digestIn_of {file : Bytes} {offset : ℕ} (before after : Bytes) (digest : Digest) (e : file = before ++ digestBytes digest ++ after) (len : before.length = offset) :
    digestIn file offset = digest := by rw [e, ← len]; exact digestIn_at before after digest

variable {b} {state : SealedState protocol Report} {tape : Tape b.mode} {labels : List Labels} {tree : List (List Bytes)} {σ : ℕ → Fin 4 → Salt}
  {first : Bytes × Bytes × (protocol b.mode).Outcome × Bool}

theorem seat_resalted {slot : ℕ} (h : slot < (protocol b.mode).slots) :
    (resaltOn (List.range (protocol b.mode).slots) σ (dealt honest secrets b state.kept.2 tape)).1.seat slot =
      resaltSeat ((proverOf honest secrets state.kept.2 b tape).seat slot) (σ slot) := if_pos (List.mem_range.2 h)

/-- What both worlds show of a batch. -/
theorem shown_eq (bitChecks : List (ProofFiles × List Bytes × List Report)) (count : labels.length = (protocol b.mode).slots) (root : (top tree).length = 32)
    (options : first.1.length = 2)
    (follow : honest.MasksFollow (beforeOf secrets state.kept.2 b) tape (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first).2.2) :
    (sealedOut honest secrets b state tape labels tree (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first) σ).1 =
      (keptOut honest secrets b (state.kept.1, state.kept.2, bitChecks) (honest.slot tape)
        (provedFiles (protocol b.mode) (resaltOn (List.range (protocol b.mode).slots) σ (dealt honest secrets b state.kept.2 tape)).1 (labels.map bytes3)
          (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first))).1 := by
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ (funext fun slot => ?_))) ?_)
  · show top tree = ((first.1 ++ top tree ++ _ ++ _).drop 2).take 32
    rw [List.append_assoc, List.append_assoc, List.drop_left' options, List.take_left' root]
  · show (labels.getD slot default 0, labels.getD slot default 1, labels.getD slot default 2) = ite _ _ _
    split
    · next inside =>
      rw [provedFiles_at _ _ _ (count ▸ inside)]
      refine Prod.ext (digestIn_of (littleEndian 4 slot) _ _ (by simp only [List.append_assoc]; rfl) (by simp [littleEndian])).symm
        (Prod.ext (digestIn_of (littleEndian 4 slot ++ digestBytes (labels.getD slot default 0)) _ _ (by simp only [List.append_assoc]; rfl)
          (by simp [littleEndian, digestBytes])).symm
        (digestIn_of ([0] ++ littleEndian 4 slot ++ digestBytes (labels.getD slot default 1)) _ _ (by simp only [List.append_assoc]; rfl)
          (by simp [littleEndian, digestBytes])).symm)
    · next outside =>
      rw [List.getD_eq_default _ _ (by omega)]
      rfl
  · refine (shown_told follow rfl).trans (List.map_congr_left fun member mem => ?_)
    have mem' := mem_shown mem
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show ite _ _ _ = ite _ _ _
    by_cases passes : Passes honest secrets b member
    · have inside : honest.slot tape member.2 < (protocol b.mode).slots := (follow.1 member mem').1
      rw [if_pos passes, if_pos ((own_passes mem').2 passes), provedFiles_at _ _ _ (count ▸ inside), seat_resalted honest secrets inside]
      simp only [fitSeat, draftOf, getD_range_map _ inside]
      rw [if_pos ((isSome_told follow rfl _).2 ⟨member, mem, rfl, passes⟩)]
      rfl
    · rw [if_neg passes, if_neg fun h => passes ((own_passes mem').1 h)]

variable {batches slots} {K : Env (Ix batches slots) Salt} (room : state.drafts.length < batches) (pos : 0 < slots)

/-- The salts of other batches stay. -/
theorem filled_other (bitChecked : Bool) (l : List ℕ) {i : Ix batches slots} (other : i.1.val ≠ state.drafts.length) :
    fillAll bitChecked (atOf room pos) σ l K i = K i :=
  fillAll_other bitChecked _ σ l K fun _ _ _ e => other (by rw [e]; rfl)

theorem ix_batch {batch slot : ℕ} {kind : Fin 4} {i : Ix batches slots} (h : ix batch slot kind = some i) : i.1.val = batch := by
  unfold ix at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · exact absurd h (by simp)

theorem evidence_other (bitChecked : Bool) (l : List ℕ) {batch : ℕ} (other : batch ≠ state.drafts.length) (draft : Draft (OutcomeOf protocol)) (reports : List Report) :
    evidenceAt honest batches slots (fillAll bitChecked (atOf room pos) σ l K) batch draft reports = evidenceAt honest batches slots K batch draft reports := by
  unfold evidenceAt
  congr 2
  funext slot
  unfold saltIn
  cases h : (ix batch slot 2 : Option (Ix batches slots)) with
  | none => rfl
  | some i => simp only [Option.bind_some, filled_other room pos bitChecked l ((ix_batch h).trans_ne other)]

/-- What both worlds keep of a batch. -/
theorem seen_eq (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
    (le : (protocol b.mode).slots ≤ slots) (same : state.reports.length = state.drafts.length) (bitChecks : List (ProofFiles × List Bytes × List Report))
    (seen : bitChecksOf honest live batches slots state K = bitChecks.map fun bitCheck => (bitCheck.1, if live then bitCheck.2.1 else [], bitCheck.2.2))
    (count : labels.length = (protocol b.mode).slots)
    (follow : honest.MasksFollow (beforeOf secrets state.kept.2 b) tape (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first).2.2) (U : Table) :
    sealedSeen honest live batches slots
        ((sealedOut honest secrets b state tape labels tree (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first) σ).2,
          fillAll (protocol b.mode).safeguard.isSome (atOf room pos) σ (List.range (protocol b.mode).slots) K, U) =
      realSeen live ((keptOut honest secrets b (state.kept.1, state.kept.2, bitChecks) (honest.slot tape)
        (provedFiles (protocol b.mode) (resaltOn (List.range (protocol b.mode).slots) σ (dealt honest secrets b state.kept.2 tape)).1 (labels.map bytes3)
          (restFiles (protocol b.mode) (proverOf honest secrets state.kept.2 b tape) state.kept.1 tree first))).2, U) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  show bitChecksOf honest live batches slots _ _ = List.map _ (bitChecks ++ [_])
  rw [List.map_append, ← seen]
  simp only [bitChecksOf, sealedOut, List.map_append]
  rw [List.zip_append (by simp [same]), List.zipIdx_append, List.map_append]
  congr 1
  · refine List.map_congr_left fun entry mem => ?_
    have lt : entry.2 < state.drafts.length := by
      have := List.snd_lt_of_mem_zipIdx mem
      simp only [List.length_zip, List.length_map] at this
      omega
    rw [evidence_other honest room pos _ _ lt.ne]
  · simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.length_zip, List.length_map, same,
      min_self, Nat.zero_add, List.cons.injEq, and_true]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    cases hl : live with
    | false => rfl
    | true =>
      have bitChecked := aud hl b.mode
      simp only [if_true, evidenceAt, opened, List.map_map]
      refine List.map_congr_left fun slot (m : slot ∈ List.range (protocol b.mode).slots) => ?_
      have inside := List.mem_range.1 m
      simp only [Function.comp_def, Drafter.open]
      rw [provedFiles_at _ _ _ (count ▸ inside), seat_resalted honest secrets inside, open_seat follow rfl bitChecked inside, ix_atOf room pos (inside.trans_le le)]
      simp only [saltIn, Option.bind_some, fillAll_at _ σ 2 (fun _ => bitChecked) K (apart_atOf room pos le) List.nodup_range m]
      rfl

theorem inv_after {n : ℕ} {U U' : Table} (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
    (le : (protocol b.mode).slots ≤ slots) (inv : RealInv honest live batches slots (n + 1) (state, K, U)) (made : Written (protocol b.mode)) :
    RealInv honest live batches slots n ((sealedOut honest secrets b state tape labels tree made σ).2,
      fillAll (protocol b.mode).safeguard.isSome (atOf room pos) σ (List.range (protocol b.mode).slots) K, U') := by
  have r := inv.room
  have same := inv.reports
  refine ⟨?_, ?_, fun i h => ?_, fun hl batch draft hd slot inside kind which => ?_, fun batch draft files reports hd hr => ?_⟩
  · simp only [sealedOut, List.length_append, List.length_singleton] at r ⊢; omega
  · simp only [sealedOut, List.length_append, List.length_singleton] at same ⊢; omega
  · simp only [sealedOut, List.length_append, List.length_singleton] at h
    exact (filled_other room pos _ _ (by omega)).trans (inv.later i (by simp only; omega))
  · simp only [sealedOut, List.map_append, List.map_cons, List.map_nil] at hd
    have bitChecked := aud hl b.mode
    by_cases e : batch = state.drafts.length
    · subst e
      rw [← List.length_map (·.1), List.getElem?_concat_length] at hd
      obtain rfl := Option.some.inj hd
      replace inside : slot < (protocol b.mode).slots := inside
      exact ⟨_, σ slot kind, ix_atOf room pos (inside.trans_le le) kind,
        fillAll_at _ σ kind (fun _ => bitChecked) K (apart_atOf room pos le) List.nodup_range (List.mem_range.2 inside)⟩
    · have lt := (List.getElem?_eq_some_iff.1 hd).1
      simp only [List.length_append, List.length_map, List.length_singleton] at lt
      rw [List.getElem?_append_left (by rw [List.length_map]; omega)] at hd
      obtain ⟨i, salt, hi, hK⟩ := inv.drawn hl batch draft hd slot inside kind which
      exact ⟨i, salt, hi, (filled_other room pos _ _ ((ix_batch hi).trans_ne e)).trans hK⟩
  · simp only [sealedOut] at hd hr
    have lt : batch < state.drafts.length := by
      by_contra h
      rw [List.getElem?_append_right (by omega)] at hd
      have := List.mem_of_getElem? hd
      simp only [List.mem_singleton, Prod.mk.injEq] at this
      exact absurd this.2 (by simp)
    rw [List.getElem?_append_left lt] at hd
    rw [List.getElem?_append_left (by simp only at same; omega)] at hr
    exact (inv.files batch draft files reports hd hr).trans (evidence_other honest room pos _ _ lt.ne _ _).symm

end batch

theorem calm_top : ∀ (height : ℕ) (level : List Bytes), (∀ b ∈ level, b.length = 32) → Calm NoSalt (levelsAbove height level) fun r => r ≠ [] ∧ (top r).length = 32
  | 0, level, h => Calm.pure ⟨by simp, by
      cases level with
      | nil => simp [top, littleEndian]
      | cons a l => simpa [top] using h a List.mem_cons_self⟩
  | height + 1, level, h => by
    unfold levelsAbove
    refine (calm_levelAbove level h).bind fun above ha => (calm_top height above ha).bind fun rest hr => Calm.pure ⟨by simp, ?_⟩
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hr.1
    simpa [top] using hr.2

/-- The root of the tree of slots has 32 bytes. -/
theorem top_slotsOf (seals : List Bytes) (U : Table) : ∀ z ∈ (tabled (slotsOf seals).asExperimentStep U).support, (top z.1).length = 32 :=
  tabled_always _ U (((Calm.mapM (Q := fun d => d.length = 32) fun sealed _ => Calm.hash (sealKey_other (by decide) (by decide) sealed)).bind fun digests h =>
    (calm_top _ digests h).imp fun _ h => h.2 : Calm NoSalt (slotsOf seals) fun r => (top r).length = 32)).always

theorem under_maps_bind {β' : Type} (p : PMF α) {f : α → PMF (Option β)} {g : α → PMF β'} {φ : β → γ} {π : β' → γ}
    (hf : ∀ a ∈ p.support, Under ((f a).map (Option.map φ)) ((g a).map π)) : Under ((p.bind f).map (Option.map φ)) ((p.bind g).map π) := by
  rw [PMF.map_bind, PMF.map_bind]
  exact under_bind_left p hf

theorem under_maps_abort {β' : Type} (q : PMF β') {φ : β → γ} {π : β' → γ} : Under ((PMF.pure none).map (Option.map φ)) (q.map π) := by
  rw [PMF.pure_map]; exact Under.abort _

theorem under_maps_pure {β' : Type} {a : β} {b : β'} {φ : β → γ} {π : β' → γ} (e : φ a = π b) : Under ((PMF.pure (some a)).map (Option.map φ)) ((PMF.pure b).map π) := by
  rw [PMF.pure_map, PMF.pure_map]; exact under_pure e

/-! ## 5. Step by step, and the experiments -/

variable {asks live secrets batches slots values} {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes}

theorem real_batch_under (form : honest.Form admits sizes) (le : ∀ mode, (protocol mode).slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
    {n : ℕ} {s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans} {t : RealState T Report} (inv : RealInv honest live batches slots (n + 1) s)
    (seen : sealedSeen honest live batches slots s = realSeen live t) (b : Batch T.Mode) :
    Under (((sealedReal honest asks live secrets batches slots values).batch s b).run.map (Option.map fun x => (x.1, sealedSeen honest live batches slots x.2)))
      (((keptLazy honest secrets values).batch t b).map fun x => (x.1, realSeen live x.2)) := by
  obtain ⟨state, K, U⟩ := s
  obtain ⟨⟨kept, randomness, bitChecks⟩, U'⟩ := t
  simp only [sealedSeen, realSeen, Prod.mk.injEq] at seen
  obtain ⟨⟨rfl, rfl, seen⟩, rfl⟩ := seen
  have room : state.drafts.length < batches := by have := inv.room; simp only at this; omega
  have pos : 0 < slots := (form.slots b.mode).1.trans_le (le b.mode)
  have quiet := form.draws.2 b.mode
  rw [kept_batch honest secrets values b quiet]
  rw [show dealt honest secrets b state.kept.2 = sideOf honest b.mode secrets state.kept.2 (b.members.map fun member => (member.1.prompt, member.1.output)) from rfl,
    resalt_law honest form]
  refine Eq.subst (motive := fun p => Under (PMF.map _ p) _) (sealed_run honest asks secrets batches slots b quiet state K U room pos (le b.mode) inv.later).symm ?_
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine under_maps_bind _ fun tape _ => under_maps_bind _ fun σ _ => ?_
  rw [tabled_proveFrom]
  simp only [PMF.map_bind]
  refine under_maps_bind _ fun labels hl => under_maps_bind _ fun tree ht => under_maps_bind _ fun statements _ => ?_
  split
  · exact under_maps_abort _
  · refine under_maps_bind _ fun first _ => ?_
    split
    · exact under_maps_abort _
    · next cut =>
      obtain ⟨options, kept, follow⟩ := not_not.1 cut
      have count := (eachR_length _ labels hl).trans List.length_range
      simp only [kept, if_true, PMF.pure_map]
      exact under_maps_pure (Prod.ext (shown_eq honest secrets bitChecks count (top_slotsOf _ _ tree ht) options follow)
        (seen_eq honest live secrets room pos aud (le b.mode) inv.reports bitChecks seen count follow first.2))

theorem bind_ne_zero {p : PMF α} {f : α → PMF β} {b : β} (h : (p.bind f) b ≠ 0) : ∃ a, f a b ≠ 0 := by
  obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 h)
  exact ⟨a, m⟩

theorem pure_ne_zero {a b : α} (h : (PMF.pure a) b ≠ 0) : b = a := (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 h)

theorem real_batched (form : honest.Form admits sizes) (le : ∀ mode, (protocol mode).slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
    {n : ℕ} {s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans} (inv : RealInv honest live batches slots (n + 1) s) (b : Batch T.Mode) (x)
    (hx : ((sealedReal honest asks live secrets batches slots values).batch s b).run (some x) ≠ 0) : RealInv honest live batches slots n x.2 := by
  obtain ⟨state, K, U⟩ := s
  have room : state.drafts.length < batches := by have := inv.room; simp only at this; omega
  have pos : 0 < slots := (form.slots b.mode).1.trans_le (le b.mode)
  have mem := Eq.subst (motive := fun p : PMF (Option _) => p (some x) ≠ 0)
    (sealed_run honest asks secrets batches slots b (form.draws.2 b.mode) state K U room pos (le b.mode) inv.later) hx
  obtain ⟨tape, mem⟩ := bind_ne_zero mem
  obtain ⟨σ, mem⟩ := bind_ne_zero mem
  obtain ⟨labels, mem⟩ := bind_ne_zero mem
  obtain ⟨tree, mem⟩ := bind_ne_zero mem
  obtain ⟨statements, mem⟩ := bind_ne_zero mem
  split at mem
  · exact absurd (pure_ne_zero mem) (by simp)
  · obtain ⟨first, mem⟩ := bind_ne_zero mem
    dsimp only at mem
    split at mem
    · exact absurd (pure_ne_zero mem) (by simp)
    · obtain rfl := Option.some.inj (pure_ne_zero mem)
      exact inv_after honest live secrets room pos aud (le b.mode) inv _

theorem real_steps (form : honest.Form admits sizes) (le : ∀ mode, (protocol mode).slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) :
    StepsUnder (sealedReal honest asks live secrets batches slots values) (keptLazy honest secrets values) (sealedSeen honest live batches slots) (realSeen live)
      (RealInv honest live batches slots) (fun _ => True) (live = true) where
  draw bound := by
    rw [show (keptLazy honest secrets values).draw bound = PMF.uniformOfFintype (Fin (bound + 1)) from lazy_draw (draws_world _) values bound]
    exact Under.of_map _
  query n s t _ seen input := by
    rw [real_query, kept_query]
    obtain ⟨state, K, U⟩ := s
    obtain ⟨kept, U'⟩ := t
    obtain ⟨seen, rfl⟩ := Prod.mk.inj seen
    exact under_maps_bind _ fun z _ => under_maps_pure (Prod.ext rfl (Prod.ext seen rfl))
  queried n s inv input x hx := by
    rw [real_query] at hx
    obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hx)
    obtain rfl := Option.some.inj e
    exact ⟨inv.room, inv.reports, inv.later, inv.drawn, inv.files⟩
  batch n s t inv seen b _ := real_batch_under honest form le aud inv seen b
  batched n s inv b _ x hx := real_batched honest form le aud inv b x hx
  part hl n s t inv seen i ask := by
    subst hl
    obtain ⟨s', run, same, -⟩ := real_part honest asks secrets batches slots values inv i
    obtain ⟨⟨kept, randomness, bitChecks⟩, U⟩ := t
    have e : bitChecksOf honest true batches slots s.1 s.2.1 = bitChecks := by
      have := congrArg (·.1.2.2) seen
      simpa [sealedSeen, realSeen] using this
    refine Eq.subst (motive := fun p => Under (PMF.map _ p) _) run.symm ?_
    refine Eq.subst (motive := fun q => Under _ (PMF.map _ q)) (PMF.pure_map _ _).symm ?_
    exact under_maps_pure (Prod.ext (by rw [e]) (same.trans seen))
  parted hl n s inv i ask x hx := by
    subst hl
    obtain ⟨s', run, -, inv'⟩ := real_part honest asks secrets batches slots values inv i
    have mem := (PMF.mem_support_iff _ _).2 hx
    replace mem := Eq.subst (motive := fun p : PMF (Option _) => some x ∈ p.support) run mem
    obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 mem)
    exact inv'

theorem real_start : (sealedReal honest asks live secrets batches slots values).start.run =
    (tabled honest.sample values).bind fun randomness => (tabled (keepAt honest honest.first secrets randomness.1).asExperimentStep randomness.2).bind fun kept =>
      PMF.pure (some ((published (protocol honest.first).model.copies kept.1).1, (published (protocol honest.first).model.copies kept.1).2,
        (⟨(kept.1, randomness.1), [], []⟩ : SealedState protocol Report), (fun _ => none : Env (Ix batches slots) Salt), kept.2)) := by
  show (lrealK (G.bind _ _) (fun _ => none) values).map _ = _
  simp only [lrealK_bind, lrealK_emb, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg _ (funext fun randomness => ?_)
  erw [lrealK_bind]
  simp only [lrealK_emb, PMF.bind_map, PMF.map_bind, Function.comp_def]
  exact congrArg _ (funext fun kept => PMF.pure_map _ _)

theorem kept_start : (keptLazy honest secrets values).start =
    (tabled honest.sample values).bind fun randomness => (tabled (keepAt honest honest.first secrets randomness.1).asExperimentStep randomness.2).bind fun kept =>
      PMF.pure ((published (protocol honest.first).model.copies kept.1).1, (published (protocol honest.first).model.copies kept.1).2,
        ((kept.1, randomness.1, []), kept.2)) := by
  show (tabled (honest.sample >>= _) values).map _ = _
  simp only [tabled_bind', PMF.map_bind]
  refine congrArg _ (funext fun randomness => ?_)
  erw [tabled_bind', PMF.map_bind]
  exact congrArg _ (funext fun kept => PMF.pure_map _ _)

/-- **The real side.** Run with real hashing, the world of programs with commitments lies under the kept service on a table. -/
theorem real_under (limits : Limits T.Mode) (form : honest.Form limits.admits sizes) (few : limits.batches ≤ batches) (le : sizes.slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) (asked : 0 < limits.parts → live = true)
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) :
    Under ((sealedReal honest asks live secrets batches slots values).experiment run.scheduler run.adversary run.batchCount).run
      ((keptLazy honest secrets values).experiment run.scheduler run.adversary run.batchCount) := by
  refine (real_steps honest form (fun mode => (form.slots mode).2.trans le) aud).experiment (fun _ _ _ => trivial) run.adversary run.batchCount limits.queries limits.parts
    run.bounded asked ?_ fun x hx => ?_
  · rw [real_start, kept_start]
    exact under_maps_bind _ fun randomness _ => under_maps_bind _ fun kept _ => under_maps_pure rfl
  · rw [real_start] at hx
    obtain ⟨randomness, mem⟩ := bind_ne_zero hx
    obtain ⟨kept, mem⟩ := bind_ne_zero mem
    obtain rfl := Option.some.inj (pure_ne_zero mem)
    exact ⟨by simpa using run.few.trans few, rfl, fun _ _ => rfl, fun _ batch draft hd => by simp at hd, fun batch draft files reports hd => by simp at hd⟩

/-- **Each event has at most its probability in the real world.** -/
theorem real_le (limits : Limits T.Mode) (form : honest.Form limits.admits sizes) (few : limits.batches ≤ batches) (le : sizes.slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) (asked : 0 < limits.parts → live = true)
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) (event : Set (ServiceView (proofsOnly T.Mode (List ProofFiles) Report))) :
    massOn ((sealedReal honest asks live secrets batches slots values).experiment run.scheduler run.adversary run.batchCount).run event ≤
      ProbWithValues values ((honest.service secrets).world.experiment run.scheduler run.adversary run.batchCount) event := by
  rw [kept_probWithValues honest form.toSmall, real_values]
  show _ ≤ PMF.toOuterMeasure _ event
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun view => ?_
  by_cases h : view ∈ event
  · simpa [h] using real_under honest limits form few le aud asked run view
  · simp [h]

end FlashProve.Compiler.Twin2.Seals
