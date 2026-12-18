-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Packages.lean: what the drafted world's tail (fitted, batchShown, batchPoints of Hide/Twin2/Drafted) gives at what the service's tape tells, if the masks
follow (Honest.MasksFollow): each fitted file and its two points are those of the seat in the request's slot. Lists only: no law, no hash function.
-/
import Hide.Twin2.SealedBatch
import Hide.Twin2.Fresh

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference FlashProve.Compiler.Twin

/-! ## 1. Lists -/

section lists
variable {X Y Z : Type}

theorem map_fst_filter_zipIdx (p : X → Bool) : ∀ (l : List X) (n : ℕ), ((l.zipIdx n).filter fun e => p e.1).map (·.1) = l.filter p
  | [], _ => rfl
  | a :: l, n => by
    simp only [List.zipIdx_cons, List.filter_cons]
    by_cases h : p a <;> simp [h, map_fst_filter_zipIdx p l (n + 1)]

theorem pairwise_zipIdx : ∀ (l : List X) (n : ℕ), (l.zipIdx n).Pairwise fun a b => a.2 < b.2
  | [], _ => List.Pairwise.nil
  | a :: l, n => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun b hb => ?_) (pairwise_zipIdx l (n + 1))
    have := List.le_snd_of_mem_zipIdx hb
    show n < b.2
    omega

/-- Values looked up by a key that no two members share. -/
theorem lookup_join (c : X → ℕ) (r : X → Prop) (w : ℕ → Y) (k : ℕ) : ∀ (L : List X), L.Pairwise (fun a b => c a ≠ c b) →
    ((L.map fun m => (c m, if r m then some (w (c m)) else none)).lookup k).join = if ∃ m ∈ L, c m = k ∧ r m then some (w k) else none
  | [], _ => by simp
  | m :: L, h => by
    have h' := List.pairwise_cons.1 h
    rw [List.map_cons, List.lookup_cons]
    by_cases e : k = c m
    · subst e
      simp only [beq_self_eq_true]
      by_cases hr : r m
      · simp [hr]
      · have : ¬ ∃ m' ∈ m :: L, c m' = c m ∧ r m' := by
          rintro ⟨m', hm', e', r'⟩
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact hr r'
          · exact h'.1 m' hm' e'.symm
        rw [if_neg this, if_neg hr]; rfl
    · have ne : (k == c m) = false := by simpa using e
      simp only [ne]
      rw [lookup_join c r w k L h'.2]
      have : (∃ m' ∈ m :: L, c m' = k ∧ r m') ↔ ∃ m' ∈ L, c m' = k ∧ r m' := by
        constructor
        · rintro ⟨m', hm', e', r'⟩
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact absurd e'.symm e
          · exact ⟨m', hm', e', r'⟩
        · rintro ⟨m', hm', h⟩
          exact ⟨m', List.mem_cons_of_mem _ hm', h⟩
      simp only [this]

/-- By number, the members of one list beside what another list holds at that number. -/
theorem zipIdx_getD (a : X → Y) (g : X → Z) (d : Z) (L : List X) :
    (L.map a).zipIdx.map (fun e => (e.1, (L.map g).getD e.2 d)) = L.map fun m => (a m, g m) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < L.length := by simpa using h₂
  simp [List.getD_eq_getElem?_getD, hi]

end lists

/-! ## 2. The tail over any drafter -/

section tail
variable {X Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- What is fitted, if requests, bits and slots are read off one list. -/
theorem fitted_map (count : ℕ) (mode : Mode) (draft : Draft Outcome) (a : X → ClientRequest) (b : X → Bool) (c : X → ℕ) : ∀ (L : List X), (∀ m ∈ L, c m < count) →
    fitted drafter count mode (L.map a) (L.map b, inside count (L.map c)) draft =
      L.map fun m => (c m, if b m then drafter.fit mode draft (c m) (a m).prompt (a m).output else none)
  | [], _ => rfl
  | m :: L, h => by
    have hm := h m List.mem_cons_self
    have ih := fitted_map count mode draft a b c L fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [fitted, inside, List.map_cons, List.filterMap_cons, hm, dite_true, List.zip_cons_cons] at ih ⊢
    exact congrArg _ ih

end tail

/-! ## 3. At what the tape tells -/

variable {Weights Safeguard Verdict : Type}

/-- Drafter.fit's file and points with the masks, the prompt and the output of a seat. -/
def fitSeat (protocol : Protocol Weights Safeguard Verdict) (leaf : Slot) (seat : Seat) (slot : ℕ) : Bytes × List (Bytes × Digest) :=
  ([0] ++ littleEndian 4 slot ++ digestBytes leaf.nameSeal ++ digestBytes leaf.verdictSeal ++ leaf.salt ++ seat.masks ++
      leaf.replySalt ++ seat.replyMask ++ leaf.path,
    [(tagged 23 (leaf.replySalt ++ seat.replyMask), leaf.replySeal),
      (tagged 6 (leaf.salt ++ seat.masks ++ protocol.prompts.head seat.prompt ++ digestBytes leaf.replySeal ++
        wordBytes (protocol.prompts.text seat.prompt) ++ wordBytes seat.output), leaf.requestSeal)])

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (secrets : Secrets) (randomness : T.Randomness) (batch : Batch T.Mode) (tape : Tape batch.mode)

/-- The corrupted members, each with its number in the batch. -/
def shownMembers (batch : Batch T.Mode) : List ((ClientRequest × Bool) × ℕ) := batch.members.zipIdx.filter (·.1.2)

/-- The member's request is in the relation. -/
def Passes (member : (ClientRequest × Bool) × ℕ) : Prop := honest.relation secrets batch.mode member.1.1.prompt member.1.1.output

/-- The prover of the batch. -/
abbrev proverOf := honest.strategy batch.mode secrets randomness tape (batch.members.map fun member => (member.1.prompt, member.1.output))

/-- What the tape tells now, with the slots as the drafted world reads them. -/
abbrev nowOf : List Bool × List (Fin (protocol batch.mode).slots) :=
  ((honest.told (beforeOf secrets randomness batch) tape).1.1, inside (protocol batch.mode).slots (honest.told (beforeOf secrets randomness batch) tape).1.2)

theorem corrupted_eq : batch.corrupted = (shownMembers batch).map (·.1.1) := by
  have := map_fst_filter_zipIdx (fun e : ClientRequest × Bool => e.2) batch.members 0
  simp only [Batch.corrupted, shownMembers, ← this, List.map_map]
  rfl

theorem mem_shown {batch : Batch T.Mode} {member : (ClientRequest × Bool) × ℕ} (h : member ∈ shownMembers batch) : member ∈ batch.members.zipIdx :=
  (List.mem_filter.1 h).1

variable {honest secrets randomness batch tape} {outcome : (protocol batch.mode).Outcome}

theorem slots_apart (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) :
    (shownMembers batch).Pairwise fun a b => honest.slot tape a.2 ≠ honest.slot tape b.2 := by
  refine List.Pairwise.imp_of_mem (fun {a b} _ hb lt => ?_) ((pairwise_zipIdx batch.members 0).sublist List.filter_sublist)
  exact (follow.1 b (mem_shown hb)).2.1 a.2 lt

/-- The fit of a request in the relation is that of the seat in its slot. -/
theorem fit_seat (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) {member : (ClientRequest × Bool) × ℕ} (mem : member ∈ batch.members.zipIdx) (passes : Passes honest secrets batch member) :
    (tailer honest).fit batch.mode draft (honest.slot tape member.2) member.1.1.prompt member.1.1.output =
      some (fitSeat (protocol batch.mode) (draft.slot (honest.slot tape member.2)) ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2))
        (honest.slot tape member.2)) := by
  obtain ⟨prompt, output, masks⟩ := (follow.1 member mem).2.2 passes
  have masks' : (tailer honest).masks batch.mode draft.outcome (honest.slot tape member.2) member.1.1.prompt member.1.1.output =
      some (((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2)).masks,
        ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2)).replyMask) := by
    rw [at_]; exact masks
  have prompt' : ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2)).prompt = member.1.1.prompt := prompt
  have output' : ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2)).output = member.1.1.output := output
  simp only [Drafter.fit, masks', fitSeat, prompt', output']
  rfl

/-- What is fitted at what the tape tells. -/
theorem fitted_told (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) :
    fitted (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted (nowOf honest secrets randomness batch tape) draft =
      (shownMembers batch).map fun member => (honest.slot tape member.2, if Passes honest secrets batch member then
        some (fitSeat (protocol batch.mode) (draft.slot (honest.slot tape member.2)) ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2))
          (honest.slot tape member.2)) else none) := by
  rw [corrupted_eq]
  refine (fitted_map (tailer honest) _ batch.mode draft (·.1.1) (fun member => decide (Passes honest secrets batch member)) (fun member => honest.slot tape member.2)
    (shownMembers batch) fun member mem => (follow.1 member (mem_shown mem)).1).trans (List.map_congr_left fun member mem => ?_)
  by_cases passes : Passes honest secrets batch member
  · simp only [passes, decide_true, if_true]
    rw [fit_seat follow at_ (mem_shown mem) passes]
  · simp [passes]

variable (honest secrets batch tape) in
/-- A corrupted request in the relation sits in the slot. -/
def Fitted (slot : ℕ) : Prop := ∃ member ∈ shownMembers batch, honest.slot tape member.2 = slot ∧ Passes honest secrets batch member

/-- **F2a.** What is fitted to a slot. -/
theorem lookup_told (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) (slot : ℕ) :
    ((fitted (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted (nowOf honest secrets randomness batch tape) draft).lookup slot).join =
      if Fitted honest secrets batch tape slot then
        some (fitSeat (protocol batch.mode) (draft.slot slot) ((proverOf honest secrets randomness batch tape).seat slot) slot) else none := by
  rw [fitted_told follow at_]
  exact (lookup_join (fun member : (ClientRequest × Bool) × ℕ => honest.slot tape member.2) (Passes honest secrets batch)
    (fun k => fitSeat (protocol batch.mode) (draft.slot k) ((proverOf honest secrets randomness batch tape).seat k) k) slot _ (slots_apart follow)).trans
      (if_congr Iff.rfl rfl rfl)

/-- Whether a slot is fitted doesn't depend on the draft. -/
theorem isSome_told (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) (slot : ℕ) :
    ((fitted (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted (nowOf honest secrets randomness batch tape) draft).lookup slot).join.isSome = true ↔
      Fitted honest secrets batch tape slot := by
  rw [lookup_told follow at_]
  by_cases h : Fitted honest secrets batch tape slot <;> simp [h]

/-- **F2b.** The packages that the drafted world shows. -/
theorem shown_told (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) :
    (batch.corrupted.zipIdx.map fun member => (member.1,
      (batchShown (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted (nowOf honest secrets randomness batch tape) draft).2 member.2)) =
      (shownMembers batch).map fun member => (member.1.1, honest.slot tape member.2, if Passes honest secrets batch member then
        some (fitSeat (protocol batch.mode) (draft.slot (honest.slot tape member.2)) ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2))
          (honest.slot tape member.2)).1 else none) := by
  simp only [batchShown, fitted_told follow at_]
  rw [corrupted_eq]
  have := congrArg (List.map fun p : ClientRequest × ℕ × Option (Bytes × List (Bytes × Digest)) => (p.1, Prod.map id (Option.map Prod.fst) p.2))
    (zipIdx_getD (fun member : (ClientRequest × Bool) × ℕ => member.1.1) (fun member => (honest.slot tape member.2, if Passes honest secrets batch member then
        some (fitSeat (protocol batch.mode) (draft.slot (honest.slot tape member.2)) ((proverOf honest secrets randomness batch tape).seat (honest.slot tape member.2))
          (honest.slot tape member.2)) else none)) default (shownMembers batch))
  simp only [List.map_map] at this
  refine Eq.trans ?_ (this.trans (List.map_congr_left fun member _ => ?_))
  · rfl
  · by_cases passes : Passes honest secrets batch member <;> simp [passes]

/-- The points that the drafted world programs. -/
theorem points_told (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) :
    batchPoints (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted (nowOf honest secrets randomness batch tape) draft =
      (List.range (protocol batch.mode).slots).flatMap fun slot => if Fitted honest secrets batch tape slot then
        (fitSeat (protocol batch.mode) (draft.slot slot) ((proverOf honest secrets randomness batch tape).seat slot) slot).2 else [] := by
  unfold batchPoints
  refine congrArg List.flatten (List.map_congr_left fun slot _ => ?_)
  rw [lookup_told follow at_]
  by_cases h : Fitted honest secrets batch tape slot <;> simp [h]

/-- The service's own test of a member's request is the relation. -/
theorem own_passes {member : (ClientRequest × Bool) × ℕ} (mem : member ∈ batch.members.zipIdx) :
    (∃ text ∈ ((batch.members.map (·.1)).map fun request => (request.prompt, request.output))[member.2]?, honest.relation secrets batch.mode text.1 text.2) ↔
      Passes honest secrets batch member := by
  have at_ : batch.members[member.2]? = some member.1 := by
    have := List.mem_zipIdx_iff_getElem?.1 (show (member.1, member.2) ∈ batch.members.zipIdx from mem)
    simpa using this
  simp [at_, Passes]

/-- A bit check's file and point are those of the seat. -/
theorem open_seat (follow : honest.MasksFollow (beforeOf secrets randomness batch) tape outcome) {draft : Draft (OutcomeOf protocol)}
    (at_ : draft.outcome = ⟨batch.mode, outcome⟩) (bitChecked : (protocol batch.mode).safeguard.isSome) {slot : ℕ} (inside : slot < (protocol batch.mode).slots) :
    (tailer honest).verdictMasks draft.outcome slot ((honest.told (beforeOf secrets randomness batch) tape).2[slot]?.bind honest.verdictOf) =
      ((proverOf honest secrets randomness batch tape).seat slot).verdictMasks := by
  rw [at_]
  exact (follow.2 bitChecked slot inside).symm

/-! ## 4. Bytes -/

/-- The points of a seat's fit, at the seat's salts with other first 32 bytes, are the inputs of the seals of the reply and of the request, with their labels. -/
theorem fitSeat_entries (protocol : Protocol Weights Safeguard Verdict) (seat : Seat) (labels : Labels) (request reply : Salt) (path : Bytes) (slot : ℕ) :
    ((fitSeat protocol ⟨labels 0, labels 1, labels 2, labels 3, resalted request seat.salt, resalted reply seat.replySalt, path⟩ seat slot).2.map
      fun point => (bits point.1, point.2)) = [(sealInput protocol seat default 3 reply, labels 3), (sealInput protocol seat (labels 3) 0 request, labels 0)] := rfl

theorem digestIn_digestBytes (digest : Digest) : digestIn (digestBytes digest) 0 = digest := by
  have length : (digestBytes digest).length = 32 := by simp [digestBytes, littleEndian]
  have take : ((digestBytes digest).drop 0).take 32 = digestBytes digest := by rw [List.drop_zero, ← length, List.take_length]
  refine Proof.digestBytes_injective ?_
  show digestBytes (Proof.pieceDigest (((digestBytes digest).drop 0).take 32)) = _
  rw [take, Proof.digestBytes_pieceDigest length]

/-- A digest is read where it was written. -/
theorem digestIn_at (before after : Bytes) (digest : Digest) : digestIn (before ++ digestBytes digest ++ after) before.length = digest := by
  have length : (digestBytes digest).length = 32 := by simp [digestBytes, littleEndian]
  have : ((before ++ digestBytes digest ++ after).drop before.length).take 32 = ((digestBytes digest).drop 0).take 32 := by
    rw [List.append_assoc, List.drop_left, List.drop_zero, ← length, List.take_left, List.take_length]
  refine Eq.trans ?_ (digestIn_digestBytes digest)
  unfold digestIn
  rw [this]

/-! ## 5. Drawn bytes -/

section laws
open Prob HashCore HashCore.Hide.Twin2.Proof

theorem salt_lt (salt : Salt) : salt.val < 256 ^ 32 := by have := salt.isLt; omega

theorem salt32_length (salt : Salt) : (salt32 salt).length = 32 := by simp [salt32, littleEndian]

theorem salt32_injective : Function.Injective salt32 := fun a b e => Fin.ext (Twin.littleEndian_inj (salt_lt a) (salt_lt b) e)

/-- 32 drawn bytes. -/
theorem salt32_law : lawOf (drawBytes 32) = (unif Salt).map salt32 := rfl

/-- **A label read off 32 drawn bytes is uniform.** -/
theorem label_law : (lawOf (drawBytes 32)).map (fun drawn => digestIn drawn 0) = unif Digest := by
  have inj : Function.Injective fun salt : Salt => digestIn (salt32 salt) 0 := fun a b e => by
    refine salt32_injective ?_
    have read : ∀ s : Salt, digestBytes (digestIn (salt32 s) 0) = salt32 s := fun s => by
      show digestBytes (pieceDigest (((salt32 s).drop 0).take 32)) = _
      rw [List.drop_zero, ← salt32_length s, List.take_length, digestBytes_pieceDigest (salt32_length s)]
    rw [← read a, ← read b]
    exact congrArg digestBytes e
  have card : Fintype.card Salt = Fintype.card Digest := by
    simp only [Fintype.card_fin, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
    norm_num
  rw [salt32_law, PMF.map_comp]
  exact map_unif_equiv (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))

end laws

end FlashProve.Compiler.Twin2.Seals
