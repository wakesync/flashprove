-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedWfL.lean: the sealed world (Hide/Twin2/SealedBatch) with links (Hide/Twin2/WithLinks) is well formed. A link is any oracle algorithm that gives files and what is kept
from then on; of its questions at most "asks" hold a salt (Touches), at the kept values that "Good" allows, which it keeps.
-/
import Hide.Twin2.SealedWf
import Hide.Twin2.WithLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

variable {ι S α β : Type}

/-! ## 1. Questions that hold a salt, and what a program ends in -/

/-- On every path at most so many questions hold a salt. -/
def Touches : RandomizedOracleAlgorithm α → ℕ → Prop
  | .done _, _ => True
  | .query x next, c => (sealKey x = none ∧ ∀ d, Touches (next d) c) ∨ ∃ r, c = r + 1 ∧ ∀ d, Touches (next d) r
  | .sample _ next, c => ∀ d, Touches (next d) c

theorem Touches.mono : ∀ {a : RandomizedOracleAlgorithm α} {c c' : ℕ}, Touches a c → c ≤ c' → Touches a c'
  | .done _, _, _, _, _ => trivial
  | .query _ _, _, c', h, le => by
    rcases h with ⟨h, h'⟩ | ⟨r, rfl, h⟩
    · exact .inl ⟨h, fun d => (h' d).mono le⟩
    · exact .inr ⟨c' - 1, by omega, fun d => (h d).mono (by omega)⟩
  | .sample _ _, _, _, h, le => fun d => (h d).mono le

theorem Touches.of_queryBound : ∀ {a : RandomizedOracleAlgorithm α} {c : ℕ}, a.QueryBound c → Touches a c
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ _, c + 1, h => .inr ⟨c, rfl, fun d => Touches.of_queryBound (h d)⟩
  | .sample _ _, _, h => fun d => Touches.of_queryBound (h d)

theorem Touches.of_asksOnly : ∀ {a : RandomizedOracleAlgorithm α}, a.AsksOnly (sealKey · = none) → Touches a 0
  | .done _, _ => trivial
  | .query _ _, h => .inl ⟨h.1, fun d => Touches.of_asksOnly (h.2 d)⟩
  | .sample _ _, h => fun d => Touches.of_asksOnly (h d)

theorem Touches.bind {f : α → RandomizedOracleAlgorithm β} {P : α → Prop} {c' : ℕ} (hf : ∀ x, P x → Touches (f x) c') :
    ∀ {a : RandomizedOracleAlgorithm α} {c : ℕ}, Touches a c → a.Always P → Touches (a.bind f) (c + c')
  | .done x, _, _, p => (hf x p).mono (Nat.le_add_left _ _)
  | .query _ _, _, h, p => by
    rcases h with ⟨h, h'⟩ | ⟨r, rfl, h⟩
    · exact .inl ⟨h, fun d => Touches.bind hf (h' d) (p d)⟩
    · exact .inr ⟨r + c', by omega, fun d => Touches.bind hf (h d) (p d)⟩
  | .sample _ _, _, h, p => fun d => Touches.bind hf (h d) (p d)

theorem wfp_touch {Q : α → Coms ι Salt → Set ι → ℕ → Prop} {P : α → Prop} {C : Coms ι Salt} {U : Set ι} : ∀ (a : RandomizedOracleAlgorithm α) (c q : ℕ), Touches a c →
    a.Always P → (∀ r, P r → ∀ q', q ≤ q' + c → Q r C U q') → c ≤ q → WFP sealKey (G.emb a) C U q Q
  | .done r, c, q, _, p, h, _ => h r p q (Nat.le_add_right _ _)
  | .query x k, c, q, b, p, h, le => by
    rcases b with ⟨b, b'⟩ | ⟨r, rfl, b⟩
    · exact .inl ⟨b, fun d => wfp_touch (k d) c q (b' d) (p d) h le⟩
    · exact .inr ⟨q - 1, by omega, fun d => wfp_touch (k d) r (q - 1) (b d) (p d) (fun x px q' hq => h x px q' (by omega)) (by omega)⟩
  | .sample _ k, c, q, b, p, h, le => fun d => wfp_touch (k d) c q (b d) (p d) h le

/-- Every result has the property. -/
def EndsIn (P : α → Prop) : G ι S α → Prop
  | .done a => P a
  | .ask _ k => ∀ d, EndsIn P (k d)
  | .sample _ k => ∀ d, EndsIn P (k d)
  | .com _ _ k => ∀ d, EndsIn P (k d)
  | .opn _ _ _ k => ∀ s, EndsIn P (k s)
  | .set _ _ k => EndsIn P k

theorem endsIn_after {P : β → Prop} {f : α → G ι S β} (h : ∀ a, EndsIn P (f a)) : ∀ g : G ι S α, EndsIn P (g.bind f)
  | .done a => h a
  | .ask _ k => fun d => endsIn_after h (k d)
  | .sample _ k => fun d => endsIn_after h (k d)
  | .com _ _ k => fun d => endsIn_after h (k d)
  | .opn _ _ _ k => fun d => endsIn_after h (k d)
  | .set _ _ k => endsIn_after h k

theorem endsIn_emb {P : α → Prop} {R : β → Prop} {f : α → G ι S β} (h : ∀ a, P a → EndsIn R (f a)) : ∀ a : RandomizedOracleAlgorithm α, a.Always P → EndsIn R ((G.emb a).bind f)
  | .done a, p => h a p
  | .query _ k, p => fun d => endsIn_emb h (k d) (p d)
  | .sample _ k, p => fun d => endsIn_emb h (k d) (p d)

theorem wfp_and {key : BitString → Option S} {Q : α → Coms ι S → Set ι → ℕ → Prop} {P : α → Prop} : ∀ {g : G ι S α} {C : Coms ι S} {U : Set ι} {q : ℕ},
    WFP key g C U q Q → EndsIn P g → WFP key g C U q fun a C U q => Q a C U q ∧ P a
  | .done _, _, _, _, h, e => ⟨h, e⟩
  | .ask _ _, _, _, _, h, e => by
    rcases h with ⟨h, h'⟩ | ⟨r, s, h⟩
    · exact .inl ⟨h, fun d => wfp_and (h' d) (e d)⟩
    · exact .inr ⟨r, s, fun d => wfp_and (h d) (e d)⟩
  | .sample _ _, _, _, _, h, e => fun d => wfp_and (h d) (e d)
  | .com _ _ _, _, _, _, h, e => ⟨h.1, h.2.1, fun d => wfp_and (h.2.2 d) (e d)⟩
  | .opn _ _ _ _, _, _, _, h, e => ⟨h.1, h.2.1, fun d => wfp_and (h.2.2 d) (e d)⟩
  | .set _ _ _, _, _, _, h, e => by
    rcases h with ⟨h, h'⟩ | ⟨r, s, h⟩
    · exact .inl ⟨h, wfp_and h' e⟩
    · exact .inr ⟨r, s, wfp_and h e⟩

/-! ## 2. The sealed world with links -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report LinkFile : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) {batches slots : ℕ}

/-- A link: from what is kept and its number to its files and what is kept from now on. -/
abbrev LinkProgram (T : ServiceTypes) (LinkFile : Type) : Type := Kept × T.Randomness → ℕ → RandomizedOracleAlgorithm (LinkFile × (Kept × T.Randomness))

/-- A link in the sealed world: no commitment, no opening. -/
def sealedLink (link : LinkProgram T LinkFile) (state : SealedState protocol Report) (number : ℕ) :
    OptionT (G (Ix batches slots) Salt) (LinkFile × SealedState protocol Report) :=
  OptionT.mk ((G.emb (link state.kept number)).bind fun made => .done (some (made.1, { state with kept := made.2 })))

/-- What the hop on seals asks of the links numbered 1 to "links": at good kept values few questions hold a salt, and what is kept next is good and its statements hold no salt. -/
def LinksFit (link : LinkProgram T LinkFile) (Good : Kept × T.Randomness → Prop) (links asks : ℕ) : Prop :=
  ∀ kept number, Good kept → 1 ≤ number → number ≤ links → Touches (link kept number) asks ∧ (link kept number).Always fun made => QuietKept made.2.1 ∧ Good made.2

theorem batch_keeps (asks : ℕ) (secrets : Secrets) (state : SealedState protocol Report) (batch : Batch T.Mode) :
    EndsIn (fun o => ∀ x, o = some x → x.2.kept = state.kept) (sealedBatch honest asks secrets batches slots state batch).run := by
  dsimp only [sealedBatch, OptionT.run, OptionT.mk]
  refine endsIn_after (fun tape => endsIn_after (fun labels => endsIn_after (fun tree => endsIn_after (fun statements => ?_) _) _) _) _
  split_ifs
  · refine endsIn_after (fun written => ?_) _
    split_ifs
    · exact endsIn_after (fun salts x e => by cases e; rfl) _
    · exact fun x e => nomatch e
  · exact fun x e => nomatch e

theorem part_keeps (live : Bool) (state : SealedState protocol Report) (batch : ℕ) :
    EndsIn (fun o => ∀ x, o = some x → x.2.kept = state.kept) (sealedPart honest live batches slots state batch).run := by
  dsimp only [sealedPart, OptionT.run, OptionT.mk]
  split
  · exact fun x e => by cases e; rfl
  · exact endsIn_after (fun _ => endsIn_after (fun _ x e => by cases e; rfl) _) _
  · exact fun x e => by cases e; rfl

theorem wfp_then {γ δ : Type} {x : OptionT (G ι Salt) γ} {f : γ → δ} {C : Coms ι Salt} {U : Set ι} {q : ℕ} {Q : Option δ → Coms ι Salt → Set ι → ℕ → Prop}
    (h : WFP sealKey x.run C U q fun o C U q => Q (o.map f) C U q) : WFP sealKey (x >>= fun a => pure (f a)).run C U q Q := by
  rw [runG_bind]
  exact h.bind fun o _ _ _ r => by cases o <;> exact r

section steps
variable (asks linkAsks : ℕ) (live : Bool) (secrets : Secrets) (quietTape : ∀ mode, (honest.seededTape mode).QueryBound 0) (room : ∀ mode, (protocol mode).slots ≤ slots)
  (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome)
  (link : LinkProgram T LinkFile) (Good : Kept × T.Randomness → Prop) (budget : LinkBudget) (fit : LinksFit link Good budget.links linkAsks)
  (scheduler : ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile) → Option (Batch (Option T.Mode)))

include quietTape room aud fit in
theorem wfp_stepsL : ∀ (adversary : Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile)) (remaining : ℕ) (view)
    (turns : List Served) (state : SealedState protocol Report) (C : Coms (Ix batches slots) Salt) (U : Set (Ix batches slots)) (q queries parts seen left : ℕ),
    adversary.Bounded queries parts seen → (live = false → parts = 0) → Inv honest live state C U → Good state.kept → state.drafts.length + remaining ≤ batches →
    budget.links ≤ turns.count .link + left → queries + remaining * asks + left * linkAsks ≤ q →
    WFP sealKey (((sealedWorld honest asks live secrets batches slots).withLinks (sealedLink link) budget).steps scheduler adversary remaining view (turns, state)).run C U q
      fun _ _ _ _ => True := by
  intro adversary
  induction adversary with
  | stop => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | query input next ih =>
    intro remaining view turns state C U q queries parts seen left bounded dead inv good space few total
    simp only [World.steps, runG_bind]
    exact .inr ⟨q - 1, by have := bounded.1; omega, fun d => ih d remaining _ turns state C U (q - 1) (queries - 1) parts seen left (bounded.2 d) dead inv good space few
      (by have := bounded.1; omega)⟩
  | sample bound next ih =>
    intro remaining view turns state C U q queries parts seen left bounded dead inv good space few total
    simp only [World.steps, runG_bind]
    exact fun d => ih d remaining _ turns state C U q queries parts seen left (bounded d) dead inv good space few total
  | nextBatch next ih =>
    intro remaining view turns state C U q queries parts seen left bounded dead inv good space few total
    cases remaining with
    | zero => trivial
    | succ remaining =>
      simp only [World.steps]
      cases scheduler view with
      | none => trivial
      | some batch =>
        obtain ⟨move, members⟩ := batch
        simp only [runG_bind]
        have total' : queries + remaining * asks + asks + left * linkAsks ≤ q := by rw [Nat.succ_mul] at total; omega
        by_cases allowed : budget.Allows turns move
        · cases move with
          | none =>
            erw [withLinks_link (sealedWorld honest asks live secrets batches slots) (sealedLink link) budget (turns, state) members allowed]
            have lt : turns.count .link < budget.links := allowed
            obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by omega⟩
            rw [Nat.succ_mul left] at total'
            obtain ⟨touch, always⟩ := fit state.kept _ good (link_range allowed).1 (link_range allowed).2
            refine (wfp_then (Q := fun o C' U' q' => C' = C ∧ U' = U ∧ q ≤ q' + linkAsks ∧ ∀ x, o = some x → x.2.1 = turns ++ [.link] ∧
              ∃ kept, QuietKept kept.1 ∧ Good kept ∧ x.2.2 = { state with kept := kept }) ?_).bind fun o C' U' q' r => ?_
            · refine (wfp_touch _ linkAsks q touch always (Q := fun made C' U' q' => C' = C ∧ U' = U ∧ q ≤ q' + linkAsks ∧ QuietKept made.2.1 ∧ Good made.2)
                (fun made p q' hq => ⟨rfl, rfl, hq, p⟩) (by omega)).bind fun made C' U' q' r => ?_
              exact ⟨r.1, r.2.1, r.2.2.1, fun x e => by cases e; exact ⟨rfl, made.2, r.2.2.2.1, r.2.2.2.2, rfl⟩⟩
            · obtain ⟨rfl, rfl, hq, r⟩ := r
              cases o with
              | none => trivial
              | some x =>
                obtain ⟨shown, turns', state'⟩ := x
                obtain ⟨e, kept, quiet, good', e'⟩ := r _ rfl
                cases e; cases e'
                exact ih _ remaining _ _ _ C' U' q' queries parts (seen + 1) left (bounded _) dead ⟨inv.length, inv.fresh, inv.bitCheck, quiet⟩ good' (by simp only; omega)
                  (by simp; omega) (by omega)
          | some mode =>
            erw [withLinks_batch (sealedWorld honest asks live secrets batches slots) (sealedLink link) budget (turns, state) members allowed]
            refine (wfp_then (Q := fun o C' U' q' => q ≤ q' + asks ∧ ∀ x, o = some x → x.2.1 = turns ++ [.batch] ∧ Inv honest live x.2.2 C' U' ∧
              x.2.2.drafts.length = state.drafts.length + 1 ∧ x.2.2.kept = state.kept) ?_).bind fun o C' U' q' r => ?_
            · refine (wfp_and (wfp_batch honest asks live secrets quietTape room aud inv (by omega) (by omega) ⟨mode, members⟩)
                (batch_keeps honest asks secrets state ⟨mode, members⟩)).imp fun o C' U' q' r => ⟨r.1.1, fun x e => ?_⟩
              cases o with
              | none => cases e
              | some y => cases e; exact ⟨rfl, (r.1.2 y rfl).1, (r.1.2 y rfl).2, r.2 y rfl⟩
            · cases o with
              | none => trivial
              | some x =>
                obtain ⟨shown, turns', state'⟩ := x
                obtain ⟨e, inv', len, same⟩ := r.2 _ rfl
                cases e
                exact ih _ remaining _ _ state' C' U' q' queries parts (seen + 1) left (bounded _) dead inv' (same ▸ good) (by simp only at len; omega)
                  (by simp; omega) (by have := r.1; omega)
        · erw [withLinks_refused (sealedWorld honest asks live secrets batches slots) (sealedLink link) budget (turns, state) members allowed]
          exact ih _ remaining _ _ state C U q queries parts (seen + 1) left (bounded _) dead inv good (by omega) (by simp; omega) (by omega)
  | askPart turn ask next ih =>
    intro remaining view turns state C U q queries parts seen left bounded dead inv good space few total
    simp only [World.steps, runG_bind]
    cases c : batchAt turns turn with
    | none =>
      erw [withLinks_part_none (sealedWorld honest asks live secrets batches slots) (sealedLink link) budget (turns, state) c]
      exact ih _ remaining _ turns state C U q queries (parts - 1) seen left (bounded.2.2 _) (fun h => by rw [dead h]) inv good space few total
    | some batch =>
      erw [withLinks_part (sealedWorld honest asks live secrets batches slots) (sealedLink link) budget (turns, state) c]
      refine (wfp_then (Q := fun o C' U' q' => q' = q ∧ ∀ x, o = some x → x.2.1 = turns ∧ Inv honest live x.2.2 C' U' ∧
        x.2.2.drafts.length = state.drafts.length ∧ x.2.2.kept = state.kept) ?_).bind fun o C' U' q' r => ?_
      · refine (wfp_and (wfp_part honest live inv batch) (part_keeps honest live state batch)).imp fun o C' U' q' r => ⟨r.1.1, fun x e => ?_⟩
        cases o with
        | none => cases e
        | some y => cases e; exact ⟨rfl, (r.1.2 y rfl).1, (r.1.2 y rfl).2, r.2 y rfl⟩
      · obtain ⟨rfl, r⟩ := r
        cases o with
        | none => trivial
        | some x =>
          obtain ⟨part, turns', state'⟩ := x
          obtain ⟨e, inv', len, same⟩ := r _ rfl
          cases e
          exact ih _ remaining _ _ state' C' U' q' queries (parts - 1) seen left (bounded.2.2 _) (fun h => by rw [dead h]) inv' (same ▸ good) (by simp only at len; omega) few total

end steps

/-- **The experiment with links is well formed.** -/
theorem wfp_experimentL {sizes : ProverSizes} (limits : Limits T.Mode) (form : honest.Form limits.admits sizes) (live : Bool) (secrets : Secrets) (starts linkAsks : ℕ)
    (start : ∀ randomness ∈ (lawOf honest.sample).support, (honest.release honest.first secrets randomness).asExperimentStep.QueryBound starts)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) (dead : live = false → limits.parts = 0)
    (link : LinkProgram T LinkFile) (Good : Kept × T.Randomness → Prop) (budget : LinkBudget) (fit : LinksFit link Good budget.links linkAsks)
    (first : ∀ randomness ∈ (lawOf honest.sample).support, (keepAt honest honest.first secrets randomness).asExperimentStep.Always fun kept => Good (kept, randomness))
    (run : Run ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile) limits.withLinks) :
    WFP sealKey (((sealedWorld honest sizes.batch live secrets limits.batches sizes.slots).withLinks (sealedLink link) budget).experiment
      run.scheduler run.adversary run.batchCount).run (fun _ => none) ∅
      (limits.queries + starts + budget.links * linkAsks + limits.batches * sizes.batch) fun _ _ _ _ => True := by
  simp only [World.experiment, runG_bind]
  refine (wfp_then (Q := fun o C U q => C = (fun _ => none) ∧ U = ∅ ∧ limits.queries + starts + budget.links * linkAsks + limits.batches * sizes.batch ≤ q + starts ∧
    ∀ x, o = some x → x.2.2.1 = [] ∧ ∃ kept, QuietKept kept.1 ∧ Good kept ∧ x.2.2.2 = ⟨kept, [], []⟩) ?_).bind fun o C U q r => ?_
  · show WFP sealKey ((G.emb honest.sample).bind _) _ _ _ _
    refine (WFP.quiet honest.sample (asksOnly_of_quiet _ _ form.draws.1) (always_support _ form.draws.1)
      (Q := fun randomness C U q => randomness ∈ (lawOf honest.sample).support ∧ C = (fun _ => none) ∧ U = ∅ ∧
        q = limits.queries + starts + budget.links * linkAsks + limits.batches * sizes.batch) fun r hr => ⟨hr, rfl, rfl, rfl⟩).bind ?_
    rintro randomness _ _ _ ⟨mem, rfl, rfl, rfl⟩
    refine (wfp_and (P := fun o => ∀ x, o = some x → Good x.2.2.kept)
      (Q := fun o C U q => C = (fun _ => none) ∧ U = ∅ ∧ limits.queries + starts + budget.links * linkAsks + limits.batches * sizes.batch ≤ q + starts ∧
        ∀ x, o = some x → QuietKept x.2.2.kept.1 ∧ x.2.2 = ⟨x.2.2.kept, [], []⟩)
      (wfp_keep _ _ (f := fun kept => .done (some ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2,
        (⟨(kept, randomness), [], []⟩ : SealedState protocol Report)))) (queryBound_head _ _ _ (start randomness mem)) (by omega)
        fun kept quiet q' hq => ⟨rfl, rfl, hq, fun x e => by cases e; exact ⟨quiet, rfl⟩⟩)
      (endsIn_emb (fun kept good x e => by cases e; exact good) _ (first randomness mem))).imp fun o C U q r => ⟨r.1.1, r.1.2.1, r.1.2.2.1, fun x e => ?_⟩
    cases o with
    | none => cases e
    | some y => cases e; exact ⟨rfl, y.2.2.kept, (r.1.2.2.2 y rfl).1, r.2 y rfl, (r.1.2.2.2 y rfl).2⟩
  · obtain ⟨rfl, rfl, hq, r⟩ := r
    cases o with
    | none => trivial
    | some x =>
      obtain ⟨c, p, turns, state⟩ := x
      obtain ⟨e, kept, quiet, good, e'⟩ := r _ rfl
      cases e; cases e'
      refine wfp_stepsL honest sizes.batch linkAsks live secrets form.draws.2 (fun mode => (form.slots mode).2) aud link Good budget fit run.scheduler _ run.batchCount _ []
        ⟨kept, [], []⟩ _ _ q limits.queries limits.parts 0 budget.links (run.bounded _ _) dead ⟨rfl, fun _ _ => ⟨rfl, fun h => h⟩, fun _ n _ _ h => by simp at h, quiet⟩ good
        (by simpa using (show run.batchCount ≤ limits.batches from run.few)) (by simp) ?_
      have := Nat.mul_le_mul_right sizes.batch (show run.batchCount ≤ limits.batches from run.few)
      generalize limits.batches * sizes.batch = X at hq this
      generalize run.batchCount * sizes.batch = Y at this ⊢
      omega

end FlashProve.Compiler.Twin2.Seals
