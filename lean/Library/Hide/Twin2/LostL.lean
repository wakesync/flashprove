-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostL.lean: how often world I with links aborts when the links' draws are made ahead, over letters: the marked world's bounds at the maker that draws at the turn, what the start
ahead cuts more, and the two kinds of questions at the hidden inputs of the start and the links. About definitions, not programs.
-/
import Hide.Twin2.LaterAhead
import Hide.Twin2.CountsL
import Hide.Twin2.LostI
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {X LinkFile Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  {drafter : Drafter Mode Published Outcome Verdict Report verdictOf} {programmed : BitString → Prop} {maker : MakerI Mode Published Outcome Report} {table : Table}
  {slotsOf : Mode → ℕ} {slots : ℕ} {link : maker.Kept → ℕ → FileLaw (LinkFile × maker.Kept)} {budget : LinkBudget} {rowsOf : maker.Kept → Entries} {good : maker.Kept → Prop}
  {based : maker.Kept → Table → Prop} {ok : Batch Mode → Prop} {start pre entries most pre' entries' n₀ all : ℕ} {δ₀ δ ε δ' ε' : ℝ≥0∞}

/-- A link that fits keeps one answer for each input of the rows. -/
theorem link_functional (more : LinkSizes maker table link rowsOf good based budget.links pre' entries') {t s n x} (h : KnowsL maker rowsOf good based most t s)
    (functional : Functional (rowsOf s.2.1)) (one : 1 ≤ n) (le : n ≤ budget.links) (hx : markedLink drafter programmed maker table slotsOf slots link s n (some x) ≠ 0) :
    Functional (rowsOf x.1.2.2.1) := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ (markedLink drafter programmed maker table slotsOf slots link s n).support from hx)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split at e
    · cases e
    · next fit =>
      obtain rfl := Option.some.inj e
      obtain ⟨-, sub, -⟩ := more.rows _ n _ r h.2 one le ho
      have fits : Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf s.2.2)) := (not_not.1 fit).1
      have apart : ∀ y ∈ rowsOf s.2.1, ∀ y' ∈ r.1.now ++ r.1.shut, y.1 ≠ y'.1 := fun y hy y' hy' same => by
        have known := layer_ne.1 (h.1.2.1 y hy)
        refine absurd (fits.2 y' hy') (layer_ne.2 (same ▸ known.imp_left fun ne => ?_))
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 ne
        simp [(fileB_asked ho).1 _ _ hd]
      intro y hy y' hy' same
      rcases sub y hy with a | a <;> rcases sub y' hy' with b | b
      · exact functional y a y' b same
      · exact absurd same (apart y a y' b)
      · exact absurd same.symm (apart y' b y a)
      · exact congrArg (·.2) (List.inj_on_of_nodup_map fits.1 a b same)

/-- **Misfits and hits of batches' hidden inputs, links drawn at their turns.** -/
theorem later_late (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (rows : RowsOf drafter programmed maker rowsOf)
    (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) (more : LinkSizes maker table link rowsOf good based budget.links pre' entries') (few : Sparse n₀ table)
    (first : (markedI drafter programmed maker table slotsOf slots).start none ≤ δ₀)
    (abort : ∀ t s b, KnowsL maker rowsOf good based most t s → Functional (rowsOf s.2.1) → ok b → (markedI drafter programmed maker table slotsOf slots).batch s b none ≤ δ + t * ε)
    (guess : ∀ (s : (markedI drafter programmed maker table slotsOf slots).State) b, good s.2.1 → ok b → ∀ guess : Shown _ × (markedI drafter programmed maker table slotsOf slots).State → BitString,
      (∑' x, if guess x.1 ∈ x.2.2 then (markedI drafter programmed maker table slotsOf slots).batch s b (some x) else 0) ≤ ε)
    (linkAbort : ∀ t s n, KnowsL maker rowsOf good based most t s → Functional (rowsOf s.2.1) → 1 ≤ n → n ≤ budget.links →
      markedLink drafter programmed maker table slotsOf slots link s n none ≤ δ + δ' + t * ε')
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) {adversary : Commitment → Published → Adversary ((proofsOnly Mode Published Report).withLinks LinkFile)} {q parts n : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (room : n₀ + start + q + n * (pre + entries + 4 * most) + budget.links * (pre' + entries') ≤ all) :
    ((watchedL drafter programmed maker table slotsOf slots link budget laterW).experiment scheduler adversary n).run none ≤
      δ₀ + (n * δ + n * (all * ε) + budget.links * (δ' + all * ε')) := by
  have plain := counted_of (ε := ⊤) (δ := ⊤) rows sizes few first (fun _ _ _ _ _ _ => le_top.trans_eq (top_add _).symm) fun _ _ _ _ _ => le_top
  refine later_kinds salts (inv := fun t s => KnowsL maker rowsOf good based most t s ∧ Functional (rowsOf s.2.1)) (each := pre + entries) (grow := pre + entries + 4 * most)
    ⟨first, plain.dark, fun _ x hx => ⟨knowsL_start rows sizes more few hx, rows_functional rows hx⟩,
      fun k t s i x h step => ⟨knowsL_query more h.1 step, (plain.queried k t s i x ⟨h.1.1, h.2⟩ step).2⟩,
      fun k t s b a x h step => ⟨knowsL_part sizes more h.1 step, (plain.parted k t s b a x ⟨h.1.1, h.2⟩ step).2⟩,
      fun _ t s b h okb => ⟨abort t s b h.1 h.2 okb, guess s b h.1.1.1 okb, fun _ step => (knowsL_batch rows sizes more h.1 okb step).2⟩,
      fun k t s b h okb x step => ⟨(knowsL_batch rows sizes more h.1 okb step).1, (plain.batched k t s b ⟨h.1.1, h.2⟩ okb x step).2⟩, Nat.le_add_right _ _⟩
    (fun _ _ _ le h => ⟨h.1.mono le, h.2⟩) le_rfl (fun t s k h => linkAbort t s k h.1 h.2)
    (fun t s k x h one le hx => ⟨⟨(knowsL_link more h.1 one le hx).1, link_functional more h.1 h.2 one le hx⟩, (knowsL_link more h.1 one le hx).2⟩) fits bounded room

end FlashProve.Compiler.Twin2
