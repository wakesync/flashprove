-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
Hide/Twin2/GuessL.lean: the guesses at the shut inputs of the setup's and of each link's proofs among the honest views, and the bound on this kind of abort.
Shared with VCV-io (`avg_swap`, after Prob/Count.lean of FlashProve 0.16.0): CREDITS.md, section 4.
-/
import Hide.Twin2.ShutL
import Hide.Twin2.LinkBlind

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

theorem avg_swap {A B : Type} (p : PMF A) (q : PMF B) (f : A → B → ℝ≥0∞) : avg p (fun a => avg q (f a)) = avg q fun b => avg p (f · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..

theorem avg_redraw {K X : Type} [Inhabited X] (q : PMF X) {l : List K} {m : K} (mem : m ∈ l) (f : (K → X) → ℝ≥0∞) : avg (draws q l) f = avg (draws q l) fun σ => avg q fun x => f (Function.update σ m x) :=
  (draws_stable q mem f).trans (tsum_congr fun σ => congrArg _ (avg_map _ _ _))

section blind
variable {W Safeguard Verdict : Type} {P : Protocol W Safeguard Verdict} {o : List (Offline P.Name)} {ω ω' : At → Digest} {σ σ' : Salts2}

theorem render_blind (lab : ∀ a, shownBy trAddr (proofPub P o) (.inr a) → ω' a = ω a) (salt : ∀ κ, shownBy trAddr (proofPub P o) (.inl κ) → toSalts σ' κ = toSalts σ κ) (string hashes) :
    shelfOf ω' σ' (keptJ P string ω' σ' (cutAt (fun _ _ => ∅) o) hashes) = shelfOf ω σ (keptJ P string ω σ (cutAt (fun _ _ => ∅) o) hashes) ∧
      nowJ P ω' σ' (cutAt (fun _ _ => ∅) o) hashes = nowJ P ω σ (cutAt (fun _ _ => ∅) o) hashes := by
  have := start_blind string o hashes (ω := ω) (ω' := ω') (u := toSalts σ) (u' := toSalts σ') (fun a sh => lab a (shown_wider sh)) fun κ sh => salt κ (shown_wider sh)
  simp only [of_to] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem join_blind (lab : ∀ a, shownBy trAddr (proofPub P o) (.inr a) → ω' a = ω a) (w) : joinL linkOwn ω' w = joinL linkOwn ω w := funext fun a =>
  if_ctx_congr Iff.rfl (fun _ => rfl) fun other => lab a fun ⟨⟨_, t⟩, _, m, _, _, e, _⟩ => by
    obtain ⟨⟨k, rfl⟩, -⟩ := proofPub_mem.1 m
    exact other (e ▸ trivial)

theorem joinS_blind (salt : ∀ κ, shownBy trAddr (proofPub P o) (.inl κ) → toSalts σ' κ = toSalts σ κ) (w) : joinS linkOwnS σ' w = joinS linkOwnS σ w := by
  have one (s k) (other : ¬ linkOwnS k) : toSalts σ' ((s, (keyTr k).1), (keyTr k).2) = toSalts σ ((s, (keyTr k).1), (keyTr k).2) := salt _ fun y m => by
    obtain ⟨⟨j, e⟩, -⟩ := proofPub_mem.1 m
    cases k <;> first | exact (other trivial).elim | cases e
  exact Prod.ext (funext fun k => if_ctx_congr Iff.rfl (fun _ => rfl) fun other => by simpa [toSalts, trKey_keyTr, saltsFor] using one 0 k other)
    (funext fun k => if_ctx_congr Iff.rfl (fun _ => rfl) fun other => by simpa [toSalts, trKey_keyTr, saltsFor] using one 1 k other)

theorem shown_self (ω σ) : (∀ a, shownBy trAddr (proofPub P o) (.inr a) → showL P o ω a = ω a) ∧ ∀ κ, shownBy trAddr (proofPub P o) (.inl κ) → toSalts (ofSalts (showU P o σ)) κ = toSalts σ κ :=
  ⟨fun _ sh => if_pos sh, fun κ sh => by
    rw [to_of, showU, if_pos sh]
    exact (to_of (toSalts σ) κ).symm.trans (by rw [of_to])⟩

end blind

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {leak admits bounds} {hides : honest.Hides leak admits bounds} {budget : LinkBudget} {opens : ℕ}
  (linked : honest.HidesLinks later hides budget.links opens) {sizes} (form : honest.Form admits sizes) (formL : honest.FormLinks later budget.links admits sizes) {secrets : Secrets} {string}
  (starts : honest.Starts secrets string) {keys} (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (v : BitString → Option Digest) (S : Finset At) (S' : T.Mode → Finset Bd)
  (table : Table) (N : ℕ) {verdictOf : Report → Option Verdict} (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (slots : ℕ)

/-- One guess at the trees of two one-time proofs. -/
def shutError (bounds : HidingBounds) (sizes : ProverSizes) (N : ℕ) : ℝ≥0∞ := 2 * sizes.oracles / 2 ^ 256 + N / 2 ^ 512 + 6 * sizes.oracles * N * bounds.guess

local notation "frameL" => RenderL.frame (renderL honest later budget.links v string S S' keys (ProverSizes.oracles sizes) table) drafter slotsOf slots

variable (V : Twin.Lives (protocol := protocol) bounds) (told : Batch T.Mode → PMF (BatchLeak Report)) (scheduler adversary) (n all : ℕ)

theorem stays_all {F : FrameL honest (List ProofFiles)} : Stays F fun _ _ => True := ⟨fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩

variable (honest string) in
/-- The state after the start, from labels, salts, the one-time proofs and the answers to the first questions. -/
def startedJ (ω : At → Digest) (σ : Salts2) (o : Object honest) (r : (Bytes × Bytes) × Table) : Commitment × List ProofFiles × DraftedState Shelf (Σ mode, (protocol mode).Outcome) Report :=
  let shelf := shelfOf ω σ (keptJ (protocol honest.first) string ω σ (cutAt (fun _ _ => ∅) o) r.1)
  ((published (protocol honest.first).model.copies shelf.kept).1, (published (protocol honest.first).model.copies shelf.kept).2,
    (add r.2 (nowJ (protocol honest.first) ω σ (cutAt (fun _ _ => ∅) o) r.1), shelf, []), [])

include linked form starts covers in
theorem setup_hits : hitsL V frameL told budget scheduler adversary n (fun a => keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (coinsBy honest a.1.1 a.1.2)) id)
    (fun a => familyOf honest later budget.links secrets string (coinsBy honest a.1.1 a.1.2)) (·.1.1) all (fun y => setupShut honest secrets string keys S N y.1 y.2.1) ≤ all * shutError bounds sizes N := by
  let off (a : AheadL) (r : T.Randomness) := honest.offline honest.first secrets string (coinsAt honest a.1.1) r
  refine hits_setup (F := frameL) V told budget adversary n (·.1.1) all linked starts (fun a => coinsBy_same honest a.1.1 a.1.2) stays_all (fun y => setupShut honest secrets string keys S N y.1 y.2)
    (fun y => (y.2, y.1.1.1.2, y.1.1.2.2, off y.1.1 y.1.2, showL _ (off y.1.1 y.1.2) y.1.1.1.1, showU _ (off y.1.1 y.1.2) y.1.1.2.1)) (fun y y' _ _ e => ?_) fun g => ?_
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    rw [← e₄] at e₅ e₆
    obtain ⟨lab, salt⟩ := shown_fixes e₅ e₆
    refine ⟨e₁, funext fun life => ?_, e₄, fun s _ m _ _ o => ?_⟩
    · simp only [coinsBy, join_blind lab, e₂, coinsAt, coins_blind _ fun a sh => lab a (shown_wider sh)]
    · simp only [join_blind lab, joinS_blind salt, e₂, e₃]
  · have bound := fun (w : ℕ → At → Digest) (u : ℕ → Salts2) => shown_guess (protocol honest.first) (lawOf honest.sample) (fun r => honest.committers honest.first secrets r) string (own := fun _ => True)
      (ownS := fun _ => True) default default (fun _ _ _ => trivial) (fun _ _ => trivial) covers S (onTable ((preOf (protocol honest.first)).withValues v) table) N
      (fun r nz ω => fit_of honest string secrets form.toSmall starts nz _) (fun ω y g => (hides.leavesOffline secrets string _ starts).shut y g)
      fun z => g (startedJ honest string z.2.2.1 (ofSalts z.2.2.2) z.2.1 z.1, w, u, z.2.1, z.2.2.1, z.2.2.2)
    have whole (ω : At → Digest) : joinL (fun _ => True) default ω = ω := funext fun _ => if_pos trivial
    have whole' (σ : Salts2) : joinS (fun _ => True) default σ = σ := Prod.ext (funext fun _ => if_pos trivial) (funext fun _ => if_pos trivial)
    simp only [event_eq_avg, avg_bind, avg_map, Set.mem_setOf_eq, whole, whole'] at bound
    refine (massA_bind _ _ _).trans_le ?_
    simp only [aheadLawL, labelsLaw, both, avg_bind, avg_map]
    rw [avg_swap]
    refine avg_le _ fun w _ => ?_
    refine le_trans (avg_mono _ fun ω _ => (avg_swap _ _ _).le) ((avg_swap _ _ _).trans_le (avg_le _ fun u _ => le_trans (avg_mono _ fun ω _ => ?_) (bound w u)))
    rw [avg_swap]
    refine avg_mono _ fun σ _ => ?_
    rw [massA_obind, massA, keptLaw_sum]
    refine avg_mono _ fun r _ => ?_
    split_ifs
    swap
    · exact zero_le
    rw [massA_sure, startJL, PMF.map_comp, avg_map]
    refine avg_mono _ fun x _ => le_of_eq (@if_congr _ _ _ (_) (_) _ _ _ _ (iff_of_eq (congrArg (g · ∈ _) (Prod.ext ?_ rfl))) rfl rfl)
    obtain ⟨lab, salt⟩ := shown_self (P := protocol honest.first) (o := off ((ω, w), σ, u) r) ω σ
    obtain ⟨a, b⟩ := render_blind lab salt string x.1
    have e : startedJ (Report := Report) honest string (showL _ (off ((ω, w), σ, u) r) ω) (ofSalts (showU _ (off ((ω, w), σ, u) r) σ)) (off ((ω, w), σ, u) r) x =
        startedJ honest string ω σ (off ((ω, w), σ, u) r) x := by simp only [startedJ, a, b]
    exact e.symm

include linked formL starts covers in
theorem link_hits {m : ℕ} (inside : m ∈ Set.Icc 1 budget.links) :
    hitsL V frameL told budget scheduler adversary n (fun a => keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (coinsBy honest a.1.1 a.1.2)) id)
      (fun a => familyOf honest later budget.links secrets string (coinsBy honest a.1.1 a.1.2)) (·.1.1) all (fun y => linkShut honest later secrets string keys S N y.1 y.2 m) ≤ all * shutError bounds sizes N := by
  have mem : m ∈ List.range' 1 budget.links := List.mem_range'_1.2 ⟨inside.1, by have := inside.2; omega⟩
  have ne : m ≠ 0 := by have := inside.1; omega
  let family (a : AheadL) := familyOf honest later budget.links secrets string (coinsBy honest a.1.1 a.1.2)
  refine hits_fibre (F := frameL) V told budget adversary n (·.1.1) all stays_all _
    (fun y => (y.2, family y.1.1 y.1.2, y.1.1.1.1, y.1.1.2.1, Function.update y.1.1.1.2 m default, Function.update y.1.1.2.2 m default,
      showL (later.after honest.first) (family y.1.1 y.1.2 m) (joinL linkOwn y.1.1.1.1 (y.1.1.1.2 m)), showU (later.after honest.first) (family y.1.1 y.1.2 m) (joinS linkOwnS y.1.1.2.1 (y.1.1.2.2 m))))
    (fun y y' _ _ e => ?_) fun g => ?_
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
    refine ⟨e₁, e₂, fun s _ k _ _ => ?_⟩
    by_cases same : k = m
    · subst same
      rw [← e₂] at e₇ e₈
      obtain ⟨lab, salt⟩ := shown_fixes e₇ e₈
      refine congrArg (PMF.map _) (congrArg (PMF.map · _) (funext fun r => ?_))
      have a := (render_blind lab salt string r.1).1
      exact Prod.ext (Prod.ext (congrArg (fun s : Shelf => (published (protocol honest.first).model.copies s.kept).2) a) a) (congrArg (add r.2) (linkNowJ_blind _ _ e₇ e₈ r.1))
    · have a := congrFun e₅ k
      have b := congrFun e₆ k
      rw [Function.update_of_ne same, Function.update_of_ne same] at a b
      simp only [a, b, e₃, e₄]
  · refine (massA_bind _ _ _).trans_le ?_
    simp only [aheadLawL, labelsLaw, both, avg_bind, avg_map]
    refine avg_le _ fun ω₀ _ => ?_
    rw [avg_redraw _ mem]
    refine avg_le _ fun w _ => ?_
    rw [avg_swap]
    refine avg_le _ fun σ₀ _ => ?_
    refine le_trans (avg_mono _ fun ω _ => (avg_redraw _ mem _).le) ((avg_swap _ _ _).trans_le (avg_le _ fun u _ => ?_))
    let rest (r : T.Randomness) (f : ℕ → later.Fresh) (ω : At → Digest) (σ : Salts2) : ℝ≥0∞ := if honest.KeptOffline honest.first secrets string (coinsAt honest ω₀) r then
      avg (onTable ((preOf (protocol honest.first)).withValues v) table) fun x =>
        let a : AheadL := ((ω₀, Function.update w m ω), σ₀, Function.update u m σ)
        if g (startedJ honest string ω₀ σ₀ (honest.offline honest.first secrets string (coinsAt honest ω₀) r) x, family a (r, f), ω₀, σ₀, Function.update w m default, Function.update u m default,
          showL (later.after honest.first) (family a (r, f) m) (joinL linkOwn ω₀ ω), showU (later.after honest.first) (family a (r, f) m) (joinS linkOwnS σ₀ σ)) ∈
            linkShut honest later secrets string keys S N a (r, f) m then 1 else 0 else 0
    refine le_trans (avg_mono _ (g := fun ω => avg (saltsLaw keys) fun σ => avg (lawOf honest.sample) fun r => avg (draws (lawOf later.draw) (List.range' 1 budget.links)) fun f =>
      avg (lawOf later.draw) fun fresh => rest r (Function.update f m fresh) ω σ) fun ω _ => avg_mono _ fun σ _ => ?_) ?_
    · rw [massA_obind, massA, keptLaw_sum]
      refine (avg_bind _ _ _).trans_le (avg_mono _ fun r _ => ?_)
      rw [avg_map]
      refine le_trans (avg_mono _ fun f _ => ?_) (le_of_eq (by convert avg_redraw (lawOf later.draw) mem fun f => rest r f ω σ))
      split_ifs with kept
      swap
      · exact zero_le
      refine le_trans (le_of_eq ?_) (if_pos kept.1).ge
      rw [massA_sure, startJL, PMF.map_comp, avg_map]
      refine congrArg _ (funext fun x => @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl)
      have idem {X : Type} (i j : DecidableEq ℕ) (f : ℕ → X) (a b : X) : @Function.update _ _ i (@Function.update _ _ j f m a) m b = @Function.update _ _ i f m b := by
        cases Subsingleton.elim i j
        exact Function.update_idem ..
      simp only [Function.update_self, idem, Function.comp, familyOf, id, startedJ, show ∀ x, coinsBy honest ω₀ x 0 = coinsAt honest ω₀ from fun _ => if_pos rfl]
      convert Iff.rfl <;> rfl
    refine le_trans (avg_mono _ fun ω _ => (avg_swap _ _ _).le) ((avg_swap _ _ _).trans_le (avg_le _ fun r drawn => ?_))
    refine le_trans (avg_mono _ fun ω _ => (avg_swap _ _ _).le) ((avg_swap _ _ _).trans_le (avg_le _ fun f _ => ?_))
    by_cases kept : honest.KeptOffline honest.first secrets string (coinsAt honest ω₀) r
    swap
    · simp only [rest, if_neg kept, avg_const, zero_le]
    obtain ⟨fit, shut⟩ := link_premises linked formL inside starts drawn ω₀ kept
    have bound := shown_guess (later.after honest.first) (lawOf later.draw) (fun fresh => (honest.afterLink later m fresh).committers honest.first secrets r) string (own := linkOwn) (ownS := linkOwnS)
      ω₀ σ₀ (fun _ _ _ => trivial) (fun _ _ => trivial) covers S (onTable ((preOf (protocol honest.first)).withValues v) table) N fit shut
      fun z => g (startedJ honest string ω₀ σ₀ (honest.offline honest.first secrets string (coinsAt honest ω₀) r) z.1, Function.update (family ((ω₀, w), σ₀, u) (r, f)) m z.2.1, ω₀, σ₀,
        Function.update w m default, Function.update u m default, z.2.2.1, z.2.2.2)
    simp only [event_eq_avg, avg_bind, avg_map, Set.mem_setOf_eq, anchorShapes_via] at bound
    refine le_trans (avg_mono _ fun ω _ => (avg_swap _ _ _).trans_le (avg_mono _ fun fresh _ => avg_mono _ fun σ _ => le_of_eq ?_)) bound
    have here : family ((ω₀, Function.update w m ω), σ₀, Function.update u m σ) (r, Function.update f m fresh) m =
        (honest.afterLink later m fresh).offline honest.first secrets string (coinsAt honest (joinL linkOwn ω₀ ω)) r := by
      simp only [family, familyOf, Function.update_of_ne ne, objectsOf, if_pos mem, coinsBy, if_neg ne, Function.update_self]
    have whole : family ((ω₀, Function.update w m ω), σ₀, Function.update u m σ) (r, Function.update f m fresh) =
        Function.update (family ((ω₀, w), σ₀, u) (r, f)) m ((honest.afterLink later m fresh).offline honest.first secrets string (coinsAt honest (joinL linkOwn ω₀ ω)) r) := funext fun k => by
      by_cases e : k = m
      · rw [e, here, Function.update_self]
      · by_cases zero : k = 0
        · subst zero; simp [family, familyOf, coinsBy, e]
        · simp [family, familyOf, objectsOf, coinsBy, e, zero]
    simp only [rest, if_pos kept, whole, Function.update_self, linkShut]
    rfl

include linked form formL starts covers in
/-- **Hits on the proofs' shut inputs, with links** (h₂). -/
theorem shut_kindL (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
    (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
    (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])
    (under : ∀ coins x, keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string coins) id (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses,
      Under (seenL honest later string secrets members side.told coins x life b tosses) ((livesOf linked string).online told life (familyOf honest later budget.links secrets string coins x life) b tosses))
    (programmed) (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (Row : KeptS later × (ℕ → LinkDrawS later) → BitString → Prop)
    (tiedStart : ∀ r, fileB table (makerAS honest later budget.links v secrets string S S' side keys).start (some r) ≠ 0 → HiddenTied honest later budget.links secrets string keys S N Row (r.1.result.2.2, r.1.shut))
    (tiedLink : ∀ g k t r, GoodA honest later budget.links string secrets g.1 → HiddenTied honest later budget.links secrets string keys S N Row g → 1 ≤ k → k ≤ budget.links →
      fileB t (linkAhead (K := KeptS later) (linkAtS honest later v secrets string keys) g.1 k) (some r) ≠ 0 → HiddenTied honest later budget.links secrets string keys S N Row (r.1.result.2, g.2 ++ r.1.shut))
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) (adversary) {most : ℕ} (few : n ≤ most)
    (count : ∀ z, (tracedExperiment (looseL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table (fun mode => (protocol mode).slots) slots
      (linkAhead (K := KeptS later) (linkAtS honest later v secrets string keys)) budget) scheduler adversary n).run (some z) ≠ 0 → Sparse all z.2.2.1.table) :
    ((watchedL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table (fun mode => (protocol mode).slots) slots
        (linkAhead (K := KeptS later) (linkAtS honest later v secrets string keys)) budget (firstW fun g x => ¬ Row g.1 x)).experiment scheduler adversary n).run none ≤
      ((looseL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table (fun mode => (protocol mode).slots) slots
        (linkAhead (K := KeptS later) (linkAtS honest later v secrets string keys)) budget).experiment scheduler adversary n).run none +
      ((budget.links + 1 : ℕ) * (all * shutError bounds sizes N) + budget.links * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches)) := by
  refine (first_plain drafter programmed slots (makerViewsL v S S' table form formL starts covers side members texts ok may) salts
    (fun y => {x | ∃ life ≤ budget.links, x ∈ shutAt honest later secrets string keys S N life y}) _ _ tiedStart tiedLink (fun g x _ tied hidden other => (tied.2 x hidden).resolve_left other) fits adversary n count).trans
    (add_le_add_right ((plain_hits (F := RenderL.frame (renderL honest later budget.links v string S S' keys sizes.oracles table) drafter (fun mode => (protocol mode).slots) slots) (livesOf linked string) told budget adversary n (·.1.1) all fits (fun a => under (coinsBy honest a.1.1 a.1.2)) few
      fun y => {x | ∃ life ≤ budget.links, x ∈ shutAt honest later secrets string keys S N life y}).trans (add_le_add_left ?_ _)) _)
  refine (hits_split _ told budget adversary n _ all _ (shutAt honest later secrets string keys S N) (Finset.range (budget.links + 1)) fun a x inside =>
    inside.imp fun life both => ⟨Finset.mem_range.2 (Nat.lt_succ_of_le both.1), both.2⟩).trans ((Finset.sum_le_card_nsmul _ _ (all * shutError bounds sizes N) fun m mem => ?_).trans (by simp))
  by_cases zero : m = 0
  · subst zero
    exact setup_hits linked form starts covers v S S' table N drafter _ slots _ told scheduler adversary n all
  · have := link_hits linked formL starts covers v S S' table N drafter (fun mode => (protocol mode).slots) slots (livesOf linked string) told scheduler adversary n all
      (m := m) ⟨by omega, by have := Finset.mem_range.1 mem; omega⟩
    rwa [show shutAt honest later secrets string keys S N m = fun y => linkShut honest later secrets string keys S N y.1 y.2 m from funext fun y => if_neg zero]

end FlashProve.Compiler.Twin2
