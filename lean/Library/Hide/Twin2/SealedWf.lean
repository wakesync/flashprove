-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedWf.lean: the experiment of the sealed world (Hide/Twin2/SealedBatch) is well formed in the sense of Hide/Twin2/Sealed: each seal is committed once, at
an input that holds its salt, opened as committed and at most once, and only the adversary's questions, the start's and the first attempts' are counted as questions that
may hold a salt. No probability.
-/
import Hide.Twin2.SealedKeys

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK FlashProve.Compiler.Twin

variable {ι S α β : Type} {key : BitString → Option S}

/-! ## 1. Loops and single steps -/

/-- A loop that keeps the questions left: Φ holds of the pairs done so far. -/
theorem wfp_each {f : α → G ι S β} {q : ℕ} (whole : List α) (Φ : List (α × β) → Coms ι S → Set ι → Prop)
    (step : ∀ done a rest C U, whole = done.map (·.1) ++ a :: rest → Φ done C U → WFP key (f a) C U q fun b C' U' q' => q' = q ∧ Φ (done ++ [(a, b)]) C' U') :
    ∀ (l : List α) (done : List (α × β)) (C : Coms ι S) (U : Set ι), whole = done.map (·.1) ++ l → Φ done C U →
      WFP key (eachG f l) C U q fun bs C' U' q' => q' = q ∧ bs.length = l.length ∧ Φ (done ++ l.zip bs) C' U'
  | [], done, C, U, _, h => ⟨rfl, rfl, by simpa using h⟩
  | a :: l, done, C, U, e, h => by
    refine (step done a l C U e h).bind fun b C' U' q' hb => ?_
    obtain ⟨rfl, hb⟩ := hb
    refine (wfp_each whole Φ step l (done ++ [(a, b)]) C' U' (by simp [e]) hb).bind fun bs C'' U'' q'' hbs => ?_
    obtain ⟨rfl, len, hbs⟩ := hbs
    exact ⟨rfl, by simp [len], by simpa using hbs⟩

theorem wfp_com_then {key : BitString → Option Salt} {j : ι} {x : Salt → BitString} {C : Coms ι Salt} {U : Set ι} {q : ℕ} {f : Digest → G ι Salt β}
    {R : β → Coms ι Salt → Set ι → ℕ → Prop} (free : C j = none) (keyed : ∀ s, key (x s) = some s)
    (k : ∀ d C', C' j = some (x, d) → (∀ i, i ≠ j → C' i = C i) → WFP key (f d) C' U q R) : WFP key ((comAt (some j) x).bind f) C U q R :=
  ⟨free, keyed, fun d => k d _ (Function.update_self ..) fun _ hi => Function.update_of_ne hi ..⟩

theorem wfp_opn_then {key : BitString → Option Salt} {j : ι} {x : Salt → BitString} {l : Digest} {C : Coms ι Salt} {U : Set ι} {q : ℕ} {f : Salt → G ι Salt β}
    {R : β → Coms ι Salt → Set ι → ℕ → Prop} (committed : C j = some (x, l)) (shut : j ∉ U) (k : ∀ s, WFP key (f s) C (insert j U) q R) :
    WFP key ((opnAt (some j) x l).bind f) C U q R :=
  ⟨committed, shut, k⟩

theorem always_true : ∀ a : RandomizedOracleAlgorithm α, a.Always fun _ => True
  | .done _ => trivial
  | .query _ next => fun d => always_true (next d)
  | .sample _ next => fun d => always_true (next d)

theorem Always.imp {P Q : α → Prop} (k : ∀ r, P r → Q r) : ∀ {a : RandomizedOracleAlgorithm α}, a.Always P → a.Always Q
  | .done _, h => k _ h
  | .query _ _, h => fun d => Always.imp k (h d)
  | .sample _ _, h => fun d => Always.imp k (h d)

/-- The results of a program that asks nothing are in the support of its law. -/
theorem always_support : ∀ a : RandomizedOracleAlgorithm α, a.QueryBound 0 → a.Always fun r => r ∈ (lawOf a).support
  | .done r, _ => by simp [lawOf, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.Always]
  | .query _ _, h => h.elim
  | .sample b next, h => fun d => Always.imp (fun r hr => (PMF.mem_support_bind_iff _ _ _).2 ⟨d, by simp, hr⟩) (always_support (next d) (h d))

/-! ## 2. Indices -/

variable {batches slots : ℕ}

theorem ix_some {batch slot : ℕ} (hb : batch < batches) (hs : slot < slots) (kind : Fin 4) :
    ix (batches := batches) (slots := slots) batch slot kind = some (⟨batch, hb⟩, ⟨slot, hs⟩, kind) := dif_pos ⟨hb, hs⟩

theorem ix_val {batch slot : ℕ} {kind : Fin 4} {j : Ix batches slots} (h : ix batch slot kind = some j) : j.1.val = batch ∧ j.2.1.val = slot ∧ j.2.2 = kind := by
  unfold ix at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-! ## 3. The seals of a batch -/

variable {Weights Safeguard Verdict : Type}

theorem sealInput_reply (protocol : Protocol Weights Safeguard Verdict) (seat : Seat) (reply reply' : Digest) {kind : Fin 4} (h : kind ≠ 0) :
    sealInput protocol seat reply kind = sealInput protocol seat reply' kind := by
  fin_cases kind
  · exact absurd rfl h
  all_goals rfl

/-- What the commitments hold of a batch once the slots of "done" are sealed. -/
structure SealedSo (protocol : Protocol Weights Safeguard Verdict) (seat : ℕ → Seat) (number : ℕ) (C₀ C : Coms (Ix batches slots) Salt)
    (done : List (ℕ × Labels)) : Prop where
  other : ∀ j : Ix batches slots, j.1.val ≠ number → C j = C₀ j
  free : ∀ j : Ix batches slots, j.1.val = number → (∀ e ∈ done, e.1 ≠ j.2.1.val) → C j = none
  made : ∀ e ∈ done, ∀ j : Ix batches slots, j.1.val = number → j.2.1.val = e.1 → (j.2.2 = 2 → protocol.safeguard.isSome) →
    C j = some (sealInput protocol (seat e.1) (e.2 3) j.2.2, e.2 j.2.2)

theorem wfp_sealG (protocol : Protocol Weights Safeguard Verdict) (seat : ℕ → Seat) {number slot : ℕ} (hb : number < batches) (hs : slot < slots)
    {C₀ C : Coms (Ix batches slots) Salt} {U : Set (Ix batches slots)} {q : ℕ} {done : List (ℕ × Labels)} (new : ∀ e ∈ done, e.1 ≠ slot)
    (so : SealedSo protocol seat number C₀ C done) :
    WFP sealKey (sealG protocol (ix number slot) (seat slot)) C U q fun labels C' U' q' =>
      q' = q ∧ U' = U ∧ SealedSo protocol seat number C₀ C' (done ++ [(slot, labels)]) := by
  have at_ : ∀ kind, ix (batches := batches) (slots := slots) number slot kind = some (⟨number, hb⟩, ⟨slot, hs⟩, kind) := ix_some hb hs
  have none_ : ∀ kind, C (⟨number, hb⟩, ⟨slot, hs⟩, kind) = none := fun kind => so.free _ rfl new
  have ne : ∀ {k k' : Fin 4}, k ≠ k' → ((⟨number, hb⟩, ⟨slot, hs⟩, k) : Ix batches slots) ≠ (⟨number, hb⟩, ⟨slot, hs⟩, k') := fun h e => h (congrArg (·.2.2) e)
  -- what holds at the end, from the values at the four indices
  have close : ∀ (C' : Coms (Ix batches slots) Salt) (labels : Labels), (∀ j : Ix batches slots, (j.1.val ≠ number ∨ j.2.1.val ≠ slot) → C' j = C j) →
      (∀ kind : Fin 4, (kind = 2 → protocol.safeguard.isSome) →
        C' (⟨number, hb⟩, ⟨slot, hs⟩, kind) = some (sealInput protocol (seat slot) (labels 3) kind, labels kind)) →
      SealedSo protocol seat number C₀ C' (done ++ [(slot, labels)]) := fun C' labels off on => by
    refine ⟨fun j h => (off j (.inl h)).trans (so.other j h), fun j h fresh => ?_, fun e me j h hs' aud => ?_⟩
    · have : j.2.1.val ≠ slot := fun e => fresh (slot, labels) (by simp) e.symm
      exact (off j (.inr this)).trans (so.free j h fun e me => fresh e (by simp [me]))
    · rcases List.mem_append.1 me with me | me
      · exact (off j (.inr (hs' ▸ new e me))).trans (so.made e me j h hs' aud)
      · obtain rfl : e = (slot, labels) := by simpa using me
        obtain ⟨⟨n, hn⟩, ⟨s, hs''⟩, kind⟩ := j
        obtain rfl : n = number := h
        obtain rfl : s = slot := hs'
        exact on kind aud
  have off : ∀ {j : Ix batches slots} (kind : Fin 4), (j.1.val ≠ number ∨ j.2.1.val ≠ slot) → j ≠ (⟨number, hb⟩, ⟨slot, hs⟩, kind) := fun kind h e => by
    subst e; rcases h with h | h <;> exact h rfl
  unfold sealG
  simp only [at_]
  refine wfp_com_then (none_ 3) (sealKey_input _ _ _ 3) fun reply C3 s3 o3 => ?_
  refine wfp_com_then (by rw [o3 _ (ne (by decide)), none_]) (sealKey_input _ _ _ 0) fun request C0 s0 o0 => ?_
  refine wfp_com_then (by rw [o0 _ (ne (by decide)), o3 _ (ne (by decide)), none_]) (sealKey_input _ _ _ 1) fun name C1 s1 o1 => ?_
  by_cases aud : protocol.safeguard.isSome
  · rw [if_pos aud]
    refine wfp_com_then (by rw [o1 _ (ne (by decide)), o0 _ (ne (by decide)), o3 _ (ne (by decide)), none_]) (sealKey_input _ _ _ 2) fun verdict C2 s2 o2 => ?_
    refine ⟨rfl, rfl, close _ _ (fun j h => ?_) fun kind _ => ?_⟩
    · rw [o2 _ (off 2 h), o1 _ (off 1 h), o0 _ (off 0 h), o3 _ (off 3 h)]
    · fin_cases kind
      · exact (o2 _ (ne (by decide))).trans ((o1 _ (ne (by decide))).trans s0)
      · exact (o2 _ (ne (by decide))).trans s1
      · exact s2
      · exact (o2 _ (ne (by decide))).trans ((o1 _ (ne (by decide))).trans ((o0 _ (ne (by decide))).trans s3))
  · rw [if_neg aud]
    refine ⟨rfl, rfl, close _ _ (fun j h => ?_) fun kind ok => ?_⟩
    · rw [o1 _ (off 1 h), o0 _ (off 0 h), o3 _ (off 3 h)]
    · fin_cases kind
      · exact (o1 _ (ne (by decide))).trans s0
      · exact s1
      · exact absurd (ok rfl) aud
      · exact (o1 _ (ne (by decide))).trans ((o0 _ (ne (by decide))).trans s3)

/-! ## 4. The invariant -/

theorem wfp_opnAt_then {key : BitString → Option Salt} {i : Option ι} {x : Salt → BitString} {l : Digest} {C : Coms ι Salt} {U : Set ι} {q : ℕ} {f : Salt → G ι Salt β}
    {R : β → Coms ι Salt → Set ι → ℕ → Prop} (h : ∀ j, i = some j → C j = some (x, l) ∧ j ∉ U)
    (k : ∀ s U', (∀ u ∈ U', u ∈ U ∨ some u = i) → WFP key (f s) C U' q R) : WFP key ((opnAt i x l).bind f) C U q R := by
  cases i with
  | none => exact k default U fun u hu => .inl hu
  | some j => exact wfp_opn_then (h j rfl).1 (h j rfl).2 fun s => k s _ fun u hu => (Set.mem_insert_iff.1 hu).elim (fun e => .inr (congrArg some e)) .inl

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The input of a verdict's seal as a bit check opens it. -/
def verdictInput (draft : Draft (OutcomeOf protocol)) (reports : List Report) (slot : ℕ) : Salt → BitString :=
  fun salt => bits (tagged 24 (salt32 salt ++ (tailer honest).verdictMasks draft.outcome slot (reports[slot]?.bind honest.verdictOf)))

def nameInput : Salt → BitString := fun salt => bits (tagged 26 (salt32 salt ++ littleEndian 32 0))

/-- What holds between the steps. -/
structure Inv (live : Bool) (state : SealedState protocol Report) (C : Coms (Ix batches slots) Salt) (U : Set (Ix batches slots)) : Prop where
  length : state.reports.length = state.drafts.length
  fresh : ∀ j : Ix batches slots, state.drafts.length ≤ j.1.val → C j = none ∧ j ∉ U
  bitCheck : live = true → ∀ n draft reports, state.drafts[n]? = some (draft, none) → state.reports[n]? = some reports →
    ∀ j : Ix batches slots, j.1.val = n → j.2.1.val < (protocol draft.outcome.1).slots →
      (j.2.2 = 2 → C j = some (verdictInput honest draft reports j.2.1.val, (draft.slot j.2.1.val).verdictSeal) ∧ j ∉ U) ∧
      (j.2.2 = 1 → C j = some (nameInput, (draft.slot j.2.1.val).nameSeal) ∧ j ∉ U)
  quiet : QuietKept state.kept.1

/-- A loop that opens one kind at each slot of a batch. -/
theorem wfp_openKind {number count : ℕ} (kind : Fin 4) (x : ℕ → Salt → BitString) (l : ℕ → Digest) {C : Coms (Ix batches slots) Salt} {U : Set (Ix batches slots)} {q : ℕ}
    (h : ∀ j : Ix batches slots, j.1.val = number → j.2.1.val < count → j.2.2 = kind → C j = some (x j.2.1.val, l j.2.1.val) ∧ j ∉ U) :
    WFP sealKey (eachG (fun slot => opnAt (ix number slot kind) (x slot) (l slot)) (List.range count)) C U q fun _ C' U' q' =>
      q' = q ∧ C' = C ∧ ∀ u ∈ U', u ∈ U ∨ (u.1.val = number ∧ u.2.2 = kind) := by
  refine (wfp_each (List.range count) (fun done C' U' => C' = C ∧ ∀ u ∈ U', u ∈ U ∨ (u.1.val = number ∧ u.2.2 = kind ∧ ∃ e ∈ done, e.1 = u.2.1.val))
    (fun done slot rest C' U' whole Φ => ?_) (List.range count) [] C U rfl ⟨rfl, fun u hu => .inl hu⟩).imp fun _ C' U' q' r =>
      ⟨r.1, r.2.2.1, fun u hu => (r.2.2.2 u hu).imp_right fun a => ⟨a.1, a.2.1⟩⟩
  obtain ⟨rfl, sub⟩ := Φ
  have nd : (done.map (·.1) ++ slot :: rest).Nodup := whole ▸ List.nodup_range
  have small : slot < count := List.mem_range.1 (whole ▸ by simp)
  have new : ∀ e ∈ done, e.1 ≠ slot := fun e me eq =>
    (List.nodup_append.1 nd).2.2 e.1 (List.mem_map_of_mem me) slot List.mem_cons_self eq
  rw [← gBind_done (opnAt _ _ _)]
  refine wfp_opnAt_then (fun j hj => ?_) fun s U'' sub' => ⟨rfl, rfl, fun u hu => ?_⟩
  · obtain ⟨a, b, c⟩ := ix_val hj
    have base := h j a (b ▸ small) c
    refine ⟨b ▸ base.1, fun mem => ?_⟩
    rcases sub j mem with m | ⟨-, -, e, me, eq⟩
    · exact base.2 m
    · exact new e me (eq.trans b)
  · rcases sub' u hu with m | m
    · exact (sub u m).imp_right fun a => ⟨a.1, a.2.1, a.2.2.imp fun e he => ⟨by simp [he.1], he.2⟩⟩
    · obtain ⟨a, b, c⟩ := ix_val m.symm
      exact .inr ⟨a, c, (slot, s), by simp, b.symm⟩

/-- A bit check keeps the invariant and asks nothing. -/
theorem wfp_part (live : Bool) {state : SealedState protocol Report} {C : Coms (Ix batches slots) Salt} {U : Set (Ix batches slots)} {q : ℕ}
    (inv : Inv honest live state C U) (batch : ℕ) :
    WFP sealKey (sealedPart honest live batches slots state batch).run C U q fun o C' U' q' =>
      q' = q ∧ ∀ x, o = some x → Inv honest live x.2 C' U' ∧ x.2.drafts.length = state.drafts.length := by
  have same : WFP sealKey (G.done (some ((none : Option (ProofFiles × List Bytes × List Report)), state)) : G (Ix batches slots) Salt _) C U q fun o C' U' q' =>
      q' = q ∧ ∀ x, o = some x → Inv honest live x.2 C' U' ∧ x.2.drafts.length = state.drafts.length :=
    ⟨rfl, fun x e => by cases e; exact ⟨inv, rfl⟩⟩
  unfold sealedPart
  show WFP sealKey (match live, state.reports[batch]?, state.drafts[batch]? with | true, some reports, some (draft, some files) => _ | true, some reports, some (draft, none) => _ | _, _, _ => _) _ _ _ _
  cases live with
  | false => exact same
  | true =>
    cases hr : state.reports[batch]? with
    | none => exact same
    | some reports =>
      cases hd : state.drafts[batch]? with
      | none => exact same
      | some entry =>
        obtain ⟨draft, files⟩ := entry
        cases files with
        | some files => exact ⟨rfl, fun x e => by cases e; exact ⟨inv, rfl⟩⟩
        | none =>
          have facts := inv.bitCheck rfl batch draft reports hd hr
          refine (wfp_openKind (number := batch) 2 (verdictInput honest draft reports) (fun slot => (draft.slot slot).verdictSeal)
            fun j a b c => (facts j a b).1 c).bind fun salts C' U' q' r => ?_
          obtain ⟨rfl, rfl, sub⟩ := r
          refine (wfp_openKind (number := batch) 1 (fun _ => nameInput) (fun slot => (draft.slot slot).nameSeal) fun j a b c =>
            ⟨((facts j a b).2 c).1, fun mem => (sub j mem).elim ((facts j a b).2 c).2 fun h => by rw [c] at h; exact absurd h.2 (by decide)⟩).bind
              fun _ C'' U'' q'' r' => ?_
          obtain ⟨rfl, rfl, sub'⟩ := r'
          have into : ∀ u ∈ U'', u ∈ U ∨ u.1.val = batch := fun u hu =>
            (sub' u hu).elim (fun m => (sub u m).imp_right (·.1)) fun h => .inr h.1
          have lt : batch < state.drafts.length := (List.getElem?_eq_some_iff.1 hd).1
          refine ⟨rfl, fun x e => ?_⟩
          cases e
          refine ⟨⟨by simpa using inv.length, fun j hj => ?_, fun _ n draft' reports' hd' hr' j a b => ?_, inv.quiet⟩, by simp⟩
          · have hj' : state.drafts.length ≤ j.1.val := by simpa using hj
            exact ⟨(inv.fresh j hj').1, fun mem => (into j mem).elim (inv.fresh j hj').2 fun e => by omega⟩
          · have ne : batch ≠ n := fun e => by
              subst e
              simp only [List.getElem?_set_self lt] at hd'
              cases hd'
            have hd'' : state.drafts[n]? = some (draft', none) := by rw [List.getElem?_set_ne ne] at hd'; exact hd'
            have old := inv.bitCheck rfl n draft' reports' hd'' hr' j a b
            exact ⟨fun c => ⟨(old.1 c).1, fun mem => (into j mem).elim (old.1 c).2 fun e => ne (e.symm.trans a)⟩,
              fun c => ⟨(old.2 c).1, fun mem => (into j mem).elim (old.2 c).2 fun e => ne (e.symm.trans a)⟩⟩

/-! ## 5. A batch -/

theorem wfp_quiet_then {key : BitString → Option S} {C : Coms ι S} {U : Set ι} {q : ℕ} {R : β → Coms ι S → Set ι → ℕ → Prop} (a : RandomizedOracleAlgorithm α)
    (h : a.AsksOnly (key · = none)) {f : α → G ι S β} (k : ∀ r, WFP key (f r) C U q R) : WFP key ((G.emb a).bind f) C U q R :=
  (WFP.quiet a h (always_true a) (Q := fun r C' U' q' => WFP key (f r) C' U' q' R) fun r _ => k r).bind fun _ _ _ _ h => h

theorem wfp_counted_then {key : BitString → Option S} {C : Coms ι S} {U : Set ι} {q : ℕ} {R : β → Coms ι S → Set ι → ℕ → Prop} {P : α → Prop}
    (a : RandomizedOracleAlgorithm α) (c : ℕ) (h : a.QueryBound c) (p : a.Always P) (le : c ≤ q) {f : α → G ι S β} (k : ∀ r, P r → ∀ q', q ≤ q' + c → WFP key (f r) C U q' R) :
    WFP key ((G.emb a).bind f) C U q R :=
  (WFP.emb a c q h p (Q := fun r C' U' q' => WFP key (f r) C' U' q' R) k le).bind fun _ _ _ _ h => h

theorem mem_zip_range {γ : Type} [Inhabited γ] {count slot : ℕ} {l : List γ} (len : l.length = count) (lt : slot < count) :
    (slot, l.getD slot default) ∈ (List.range count).zip l := by
  refine List.mem_iff_getElem.2 ⟨slot, by simp [len, lt], ?_⟩
  simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ lt)]

theorem wfp_batch (asks : ℕ) (live : Bool) (secrets : Secrets) (quietTape : ∀ mode, (honest.seededTape mode).QueryBound 0) (room : ∀ mode, (protocol mode).slots ≤ slots)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
    {state : SealedState protocol Report} {C : Coms (Ix batches slots) Salt} {U : Set (Ix batches slots)} {q : ℕ} (inv : Inv honest live state C U)
    (hb : state.drafts.length < batches) (le : asks ≤ q) (batch : Batch T.Mode) :
    WFP sealKey (sealedBatch honest asks secrets batches slots state batch).run C U q fun o C' U' q' =>
      q ≤ q' + asks ∧ ∀ x, o = some x → Inv honest live x.2 C' U' ∧ x.2.drafts.length = state.drafts.length + 1 := by
  dsimp only [sealedBatch, OptionT.run, OptionT.mk]
  refine wfp_quiet_then _ (asksOnly_of_quiet _ _ (quietTape _)) fun tape => ?_
  generalize hp : honest.strategy batch.mode secrets state.kept.2 tape (batch.members.map fun member => (member.1.prompt, member.1.output)) = prover
  refine (wfp_each (List.range (protocol batch.mode).slots) (fun done C' U' => U = U' ∧ SealedSo (protocol batch.mode) prover.seat state.drafts.length C C' done)
    (fun done slot rest C' U' whole Φ => ?_) (List.range (protocol batch.mode).slots) [] C U rfl
      ⟨rfl, fun _ _ => rfl, fun j h _ => (inv.fresh j h.ge).1, fun _ h => absurd h List.not_mem_nil⟩).bind fun labels C1 U1 q1 r => ?_
  · obtain ⟨rfl, so⟩ := Φ
    have nd : (done.map (·.1) ++ slot :: rest).Nodup := whole ▸ List.nodup_range
    have small : slot < (protocol batch.mode).slots := List.mem_range.1 (whole ▸ by simp)
    refine (wfp_sealG _ _ hb (small.trans_le (room _)) (fun e me eq =>
      (List.nodup_append.1 nd).2.2 e.1 (List.mem_map_of_mem me) slot List.mem_cons_self eq) so).imp fun _ _ _ _ r => ⟨r.1, r.2.1.symm, r.2.2⟩
  obtain ⟨rfl, len, rfl, so⟩ := r
  rw [List.nil_append] at so
  rw [List.length_range] at len
  refine wfp_quiet_then _ (calm_slotsOf _).asksOnly fun tree => wfp_quiet_then _ (inv.quiet _).asksOnly fun statements => ?_
  split
  · exact ⟨Nat.le_add_right _ _, nofun⟩
  rename_i bound
  refine wfp_counted_then _ asks (not_not.1 bound) (always_true _) le fun written _ q' hq => ?_
  split
  · exact ⟨hq, nofun⟩
  rename_i follows
  obtain ⟨-, -, follows⟩ := not_not.1 follows
  have at_ : ∀ slot < (protocol batch.mode).slots, ∀ j : Ix batches slots, j.1.val = state.drafts.length → j.2.1.val = slot →
      (j.2.2 = 2 → (protocol batch.mode).safeguard.isSome) →
      C1 j = some (sealInput (protocol batch.mode) (prover.seat slot) (labels.getD slot default 3) j.2.2, labels.getD slot default j.2.2) :=
    fun slot lt j a b c => so.made (slot, labels.getD slot default) (mem_zip_range len lt) j a b c
  refine (wfp_each (List.range (protocol batch.mode).slots) (fun done C' U' => C1 = C' ∧ ∀ u ∈ U', u ∈ U ∨
      (u.1.val = state.drafts.length ∧ (u.2.2 = 3 ∨ u.2.2 = 0) ∧ ∃ e ∈ done, e.1 = u.2.1.val))
    (fun done slot rest C' U' whole Φ => ?_) (List.range (protocol batch.mode).slots) [] C1 U rfl ⟨rfl, fun u hu => .inl hu⟩).bind fun salts C2 U2 q2 r => ?_
  · obtain ⟨rfl, sub⟩ := Φ
    have nd : (done.map (·.1) ++ slot :: rest).Nodup := whole ▸ List.nodup_range
    have small : slot < (protocol batch.mode).slots := List.mem_range.1 (whole ▸ by simp)
    have new : ∀ e ∈ done, e.1 ≠ slot := fun e me eq => (List.nodup_append.1 nd).2.2 e.1 (List.mem_map_of_mem me) slot List.mem_cons_self eq
    have shut : ∀ j : Ix batches slots, j.1.val = state.drafts.length → j.2.1.val = slot → j ∉ U' := fun j a b mem => by
      rcases sub j mem with m | ⟨-, -, e, me, eq⟩
      · exact (inv.fresh j a.ge).2 m
      · exact new e me (eq.trans b)
    have wider : ∀ (b : Bytes × Bytes), ∀ u ∈ U', u ∈ U ∨ (u.1.val = state.drafts.length ∧ (u.2.2 = 3 ∨ u.2.2 = 0) ∧ ∃ e ∈ done ++ [(slot, b)], e.1 = u.2.1.val) :=
      fun b u hu => (sub u hu).imp_right fun a => ⟨a.1, a.2.1, a.2.2.imp fun e he => ⟨by simp [he.1], he.2⟩⟩
    split
    · refine wfp_opnAt_then (fun j hj => ?_) fun reply U3 sub3 => wfp_opnAt_then (fun j hj => ?_) fun request U0 sub0 => ⟨rfl, rfl, fun u hu => ?_⟩
      · obtain ⟨a, b, c⟩ := ix_val hj
        refine ⟨?_, shut j a b⟩
        rw [at_ slot small j a b (by rw [c]; exact fun h => absurd h (by decide)), c, sealInput_reply _ _ _ default (by decide)]
      · obtain ⟨a, b, c⟩ := ix_val hj
        refine ⟨?_, fun mem => ?_⟩
        · rw [at_ slot small j a b (by rw [c]; exact fun h => absurd h (by decide)), c]
        · rcases sub3 j mem with m | m
          · exact shut j a b m
          · exact absurd (c.symm.trans (ix_val m.symm).2.2) (by decide)
      · rcases sub0 u hu with m | m
        · rcases sub3 u m with m | m
          · exact wider _ u m
          · obtain ⟨a, b, c⟩ := ix_val m.symm
            exact .inr ⟨a, .inl c, (slot, _), List.mem_append_right _ List.mem_cons_self, b.symm⟩
        · obtain ⟨a, b, c⟩ := ix_val m.symm
          exact .inr ⟨a, .inr c, (slot, _), List.mem_append_right _ List.mem_cons_self, b.symm⟩
    · exact ⟨rfl, rfl, wider _⟩
  obtain ⟨rfl, -, rfl, sub⟩ := r
  refine ⟨hq, fun x e => ?_⟩
  cases e
  have out : ∀ j : Ix batches slots, j.1.val ≠ state.drafts.length → j ∉ U → j ∉ U2 := fun j a b mem => (sub j mem).elim b fun h => a h.1
  refine ⟨⟨by simp [inv.length], fun j hj => ?_, fun hl n draft' reports' hd' hr' j a b => ?_, inv.quiet⟩, by simp⟩
  · have hj' : state.drafts.length + 1 ≤ j.1.val := by simpa using hj
    exact ⟨(so.other j (by omega)).trans (inv.fresh j (by omega)).1, out j (by omega) (inv.fresh j (by omega)).2⟩
  · by_cases old : n < state.drafts.length
    · rw [List.getElem?_append_left old] at hd'
      rw [List.getElem?_append_left (inv.length ▸ old)] at hr'
      have was := inv.bitCheck hl n draft' reports' hd' hr' j a b
      have ne : j.1.val ≠ state.drafts.length := by omega
      exact ⟨fun c => ⟨(so.other j ne).trans (was.1 c).1, out j ne (was.1 c).2⟩, fun c => ⟨(so.other j ne).trans (was.2 c).1, out j ne (was.2 c).2⟩⟩
    · have lt := (List.getElem?_eq_some_iff.1 hd').1
      obtain rfl : n = state.drafts.length := by simp at lt; omega
      rw [List.getElem?_concat_length] at hd'
      rw [← inv.length, List.getElem?_concat_length] at hr'
      cases hd'
      cases hr'
      have lt' : j.2.1.val < (protocol batch.mode).slots := b
      have shut : (j.2.2 = 2 ∨ j.2.2 = 1) → j ∉ U2 := fun c mem => (sub j mem).elim (inv.fresh j a.ge).2 fun h => by
        rcases c with c | c <;> rcases h.2.1 with d | d <;> exact absurd (c.symm.trans d) (by decide)
      refine ⟨fun c => ⟨?_, shut (.inl c)⟩, fun c => ⟨?_, shut (.inr c)⟩⟩
      · rw [at_ _ lt' j a rfl fun _ => (aud hl batch.mode), c]
        refine congrArg some (Prod.ext (funext fun salt => ?_) rfl)
        subst hp
        show bits (tagged 24 (salt32 salt ++ _)) = bits (tagged 24 (salt32 salt ++ _))
        exact congrArg (fun masks => bits (tagged 24 (salt32 salt ++ masks))) (follows.2 (aud hl batch.mode) _ lt')
      · rw [at_ _ lt' j a rfl (by rw [c]; exact fun h => absurd h (by decide)), c]
        rfl

/-! ## 6. The experiment -/

section experiment
variable (asks : ℕ) (live : Bool) (secrets : Secrets) (quietTape : ∀ mode, (honest.seededTape mode).QueryBound 0) (room : ∀ mode, (protocol mode).slots ≤ slots)
  (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
  (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))

include quietTape room aud in
theorem wfp_steps : ∀ (adversary : Adversary (proofsOnly T.Mode (List ProofFiles) Report)) (remaining : ℕ) (view : ServiceView (proofsOnly T.Mode (List ProofFiles) Report))
    (state : SealedState protocol Report) (C : Coms (Ix batches slots) Salt) (U : Set (Ix batches slots)) (q queries parts seen : ℕ),
    adversary.Bounded queries parts seen → (live = false → parts = 0) → Inv honest live state C U → state.drafts.length + remaining ≤ batches →
    queries + remaining * asks ≤ q →
    WFP sealKey ((sealedWorld honest asks live secrets batches slots).steps scheduler adversary remaining view state).run C U q fun _ _ _ _ => True := by
  intro adversary
  induction adversary with
  | stop => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | query input next ih =>
    intro remaining view state C U q queries parts seen bounded dead inv fit budget
    simp only [World.steps, runG_bind]
    exact .inr ⟨q - 1, by have := bounded.1; omega, fun d => ih d remaining _ state C U (q - 1) (queries - 1) parts seen (bounded.2 d) dead inv fit
      (by have := bounded.1; omega)⟩
  | sample bound next ih =>
    intro remaining view state C U q queries parts seen bounded dead inv fit budget
    simp only [World.steps, runG_bind]
    exact fun d => ih d remaining _ state C U q queries parts seen (bounded d) dead inv fit budget
  | nextBatch next ih =>
    intro remaining view state C U q queries parts seen bounded dead inv fit budget
    cases remaining with
    | zero => trivial
    | succ remaining =>
      simp only [World.steps]
      cases scheduler view with
      | none => trivial
      | some batch =>
        simp only [runG_bind]
        have budget' : queries + remaining * asks + asks ≤ q := by rw [Nat.succ_mul] at budget; omega
        refine (wfp_batch honest asks live secrets quietTape room aud inv (by omega) (by omega) batch).bind fun o C' U' q' r => ?_
        cases o with
        | none => trivial
        | some x =>
          obtain ⟨inv', len⟩ := r.2 x rfl
          exact ih _ remaining _ x.2 C' U' q' queries parts (seen + 1) (bounded _) dead inv' (by omega) (by have := r.1; omega)
  | askPart batch ask next ih =>
    intro remaining view state C U q queries parts seen bounded dead inv fit budget
    simp only [World.steps, runG_bind]
    refine (wfp_part honest live inv batch).bind fun o C' U' q' r => ?_
    obtain ⟨rfl, r⟩ := r
    cases o with
    | none => trivial
    | some x =>
      obtain ⟨inv', len⟩ := r x rfl
      exact ih _ remaining _ x.2 C' U' q' queries (parts - 1) seen (bounded.2.2 _) (fun h => by rw [dead h]) inv' (by omega) budget

end experiment

theorem emb_bind {γ δ : Type} (f : γ → RandomizedOracleAlgorithm δ) : ∀ a : RandomizedOracleAlgorithm γ,
    (G.emb (a.bind f) : G (Ix batches slots) Salt δ) = (G.emb a).bind fun x => G.emb (f x)
  | .done _ => rfl
  | .query _ _ => by simp only [RandomizedOracleAlgorithm.bind, G.emb, G.bind, emb_bind f]
  | .sample _ _ => by simp only [RandomizedOracleAlgorithm.bind, G.emb, G.bind, emb_bind f]

theorem queryBound_head {γ δ : Type} (f : γ → DeterministicOracleAlgorithm δ) : ∀ (p : DeterministicOracleAlgorithm γ) (c : ℕ),
    (p >>= f).asExperimentStep.QueryBound c → p.asExperimentStep.QueryBound c
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ next, c + 1, h => fun d => queryBound_head f (next d) c (h d)

theorem quiet_both {Weights : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) :
    Calm (fun _ => True) (protocol.release committers) fun both => QuietRelease both.1 ∧ QuietRelease both.2 := by
  unfold Protocol.release
  exact Calm.after _ fun string => (quiet_release _ _ _).bind fun model quiet => (quiet_pelim string _ _).bind fun safeguard quiet' => Calm.pure ⟨quiet, quiet'⟩

/-- What is kept: the release's questions are counted, the string's and the public files' hold no salt. -/
theorem wfp_keep {Weights γ : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) {C : Coms (Ix batches slots) Salt} {U : Set (Ix batches slots)}
    {q starts : ℕ} {R : γ → Coms (Ix batches slots) Salt → Set (Ix batches slots) → ℕ → Prop} (bound : (protocol.release committers).asExperimentStep.QueryBound starts)
    (le : starts ≤ q) {f : Kept → G (Ix batches slots) Salt γ} (k : ∀ kept, QuietKept kept → ∀ q', q ≤ q' + starts → WFP sealKey (f kept) C U q' R) :
    WFP sealKey ((G.emb (keep protocol committers).asExperimentStep).bind f) C U q R := by
  unfold keep
  rw [step_bind]
  show WFP sealKey ((G.emb (RandomizedOracleAlgorithm.bind _ _)).bind f) C U q R
  rw [emb_bind, gBind_assoc]
  refine wfp_counted_then _ starts bound (quiet_both protocol committers).always le fun both quiet q' hq => ?_
  have calm : Calm NoSalt (do
      let string ← drawString protocol.randomString
      let hashes ← protocol.model.fileHashes
      pure (⟨bare both.1, bare both.2, string, hashes⟩ : Kept)) QuietKept := by
    refine (Calm.mapM (Q := fun _ => True) fun piece _ => (Calm.hash (sealKey_other (by decide) (by decide) piece)).imp fun _ _ => trivial).bind fun string _ => ?_
    refine Calm.bind (Q := fun _ => True) ((Calm.mapM (Q := fun _ => True) fun file _ => (Calm.hash (sealKey_other (by decide) (by decide) file)).imp fun _ _ => trivial).bind
      fun _ _ => Calm.pure trivial) fun hashes _ => Calm.pure fun copy => ?_
    exact (quiet.1 copy).bind fun _ _ => (quiet.2 copy).bind fun _ _ => Calm.pure trivial
  exact (WFP.quiet _ calm.asksOnly calm.always (Q := fun r C' U' q'' => WFP sealKey (f r) C' U' q'' R) fun kept h => k kept h q' hq).bind fun _ _ _ _ h => h

/-- **The sealed world's experiment is well formed.** Counted as questions that may hold a salt: the adversary's, the start's, the first attempts'. -/
theorem wfp_experiment {sizes : ProverSizes} (limits : Limits T.Mode) (form : honest.Form limits.admits sizes) (live : Bool) (secrets : Secrets) (starts : ℕ)
    (start : ∀ randomness ∈ (lawOf honest.sample).support, (honest.release honest.first secrets randomness).asExperimentStep.QueryBound starts)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) (dead : live = false → limits.parts = 0)
    (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) :
    WFP sealKey ((sealedWorld honest sizes.batch live secrets limits.batches sizes.slots).experiment run.scheduler run.adversary run.batchCount).run (fun _ => none) ∅
      (limits.queries + starts + limits.batches * sizes.batch) fun _ _ _ _ => True := by
  simp only [World.experiment, runG_bind]
  show WFP sealKey (((G.emb honest.sample).bind _).bind _) _ _ _ _
  simp only [gBind_assoc]
  refine (WFP.quiet honest.sample (asksOnly_of_quiet _ _ form.draws.1) (always_support _ form.draws.1)
    (Q := fun randomness C U q => randomness ∈ (lawOf honest.sample).support ∧ C = (fun _ => none) ∧ U = ∅ ∧ q = limits.queries + starts + limits.batches * sizes.batch)
    fun r hr => ⟨hr, rfl, rfl, rfl⟩).bind ?_
  rintro randomness _ _ _ ⟨mem, rfl, rfl, rfl⟩
  show WFP sealKey (((G.emb _).bind _).bind _) _ _ _ _
  rw [gBind_assoc]
  refine wfp_keep _ _ (queryBound_head _ _ _ (start randomness mem)) (Nat.le_add_right_of_le (Nat.le_add_left _ _)) fun kept quiet q' hq => ?_
  refine wfp_steps honest sizes.batch live secrets form.draws.2 (fun mode => (form.slots mode).2) aud run.scheduler _ run.batchCount _ ⟨(kept, randomness), [], []⟩ _ _ q'
    limits.queries limits.parts 0 (run.bounded _ _) dead ⟨rfl, fun _ _ => ⟨rfl, fun h => h⟩, fun _ n _ _ h => by simp at h, quiet⟩ (by simpa using run.few) ?_
  have := Nat.mul_le_mul_right sizes.batch run.few
  generalize limits.batches * sizes.batch = X at hq this
  generalize run.batchCount * sizes.batch = Y at this ⊢
  omega

end FlashProve.Compiler.Twin2.Seals
