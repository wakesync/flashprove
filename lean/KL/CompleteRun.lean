-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompleteRun.lean. -/
import KL.CompleteMind
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {cfg : Config} {data ω σ σ' : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {ρ ρ' : Coins (ZMod p)}
  {slots size : ℕ} {h h' fin : Mind} {owed : Props} {plan : Plan} {m : Move} {z z' : State} {a : Act} {as : List Act} {ms : List Move}
  {α β : Type} {result : Leaves (ZMod p) → Coins (ZMod p) → α} {Q Q' keeps keeps' : State → Leaves (ZMod p) → Coins (ZMod p) → Prop}

variable (cfg G ω rand Q) in
/-- Q holds wherever the prover ends. -/
def CpEnds : List Act → List Move → State → Leaves (ZMod p) → Coins (ZMod p) → Prop
  | [], _, z, σ, ρ => Q z σ ρ
  | .own id how :: as, ms, z, σ, ρ => CpEnds as ms z (update σ id (how.val ω rand σ ρ)) ρ
  | .next src _ :: as, m :: ms, z, σ, ρ => ∀ coins, CpEnds as ms ((step cfg z m).getD z) (cpAfter G σ ρ src z.now coins m).1 (cpAfter G σ ρ src z.now coins m).2
  | _ :: as, ms, z, σ, ρ => CpEnds as ms z σ ρ
theorem CpEnds.mono (e : CpEnds G cfg ω rand Q as ms z σ ρ) (imp : ∀ z σ ρ, Q z σ ρ → Q' z σ ρ) : CpEnds G cfg ω rand Q' as ms z σ ρ := by
  induction as generalizing ms z σ ρ with
  | nil => exact imp _ _ _ e
  | cons a as ih =>
    cases a
    case next => cases ms; exacts [ih e, fun c => ih (e c)]
    all_goals exact ih e
theorem CpEnds.dropped (e : CpEnds G cfg ω rand (fun z σ ρ => keeps z σ ρ → keeps' z σ ρ) as ms z σ ρ) :
    (prover cfg G ω rand result keeps' as ms z σ ρ).dropped ≤ (prover cfg G ω rand result keeps as ms z σ ρ).dropped := by
  induction as generalizing ms z σ ρ with
  | nil =>
    simp only [prover, Iop.Prover.dropped, decide_eq_true_eq]
    by_cases k : keeps z σ ρ
    · simp [k, e k]
    · by_cases k' : keeps' z σ ρ <;> simp [k, k']
  | cons a as ih =>
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩
      · exact ih e
      · cases m
        case draw => exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ih (e _)) _
        all_goals exact ih (e [])
    all_goals exact ih e
theorem cp_dropped_zero (e : ∀ z σ ρ, keeps z σ ρ) : (prover cfg G ω rand result keeps as ms z σ ρ).dropped = 0 := by
  induction as generalizing ms z σ ρ with
  | nil => simp [prover, Iop.Prover.dropped, e]
  | cons a as ih =>
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩
      · exact ih
      · cases m
        case draw => simp [prover, Iop.Prover.dropped, Compiler.mean, ih]
        all_goals exact ih
    all_goals exact ih
theorem CpEnds.play (e : CpEnds G cfg ω rand Q as ms z σ ρ) (tosses given moves sent) : let play := (prover cfg G ω rand result keeps as ms z σ ρ).play tosses given moves sent
    ∃ z σ ρ, Q z σ ρ ∧ play.result = result (visible z σ) ρ ∧ (play.kept ↔ keeps z σ ρ) := by
  induction as generalizing ms z σ ρ moves sent with
  | nil => exact ⟨z, σ, ρ, e, rfl, by simp [prover, Iop.Prover.play]⟩
  | cons a as ih =>
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩
      · exact ih e _ _
      · cases m
        case draw => exact ih (e _) _ _
        all_goals exact ih (e []) _ _
    all_goals exact ih e _ _

theorem Mind.cp_step_same (s : h.step cfg owed plan slots size a = some h') (n : ∀ src vs, a ≠ .next src vs) : h'.z = h.z ∧ h'.left = h.left := by
  cases a
  case next => exact absurd rfl (n _ _)
  all_goals simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  case own => obtain ⟨d, -, -, rfl⟩ := s; exact ⟨rfl, rfl⟩
  case know => obtain ⟨P, -, -, rfl⟩ := s; split <;> exact ⟨rfl, rfl⟩
  case hope => obtain ⟨g, rfl⟩ := s; exact ⟨rfl, rfl⟩
  case drop => subst s; exact ⟨rfl, rfl⟩
theorem cp_ends_cons (s : h.step cfg owed plan slots size a = some h') : CpEnds G cfg ω rand Q (a :: as) h.left h.z σ ρ ↔
    ∀ coins, CpEnds G cfg ω rand Q as h'.left h'.z (a.cpAfter G ω σ rand ρ h coins).1 (a.cpAfter G ω σ rand ρ h coins).2 := by
  cases a
  case next =>
    obtain ⟨m, e, s, -⟩ := Mind.cp_next_cases s
    simp only [e, CpEnds, s, Act.cpAfter, List.head?_cons, Option.elim, Option.getD_some]
  all_goals rw [(Mind.cp_step_same s nofun).1, (Mind.cp_step_same s nofun).2]; exact ⟨fun e _ => e, fun e => e []⟩
/-- The invariant at the end of a plan. -/
theorem CpCore.ends (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data) (s : as.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin)
    (sub : as ⊆ plan.acts) (t : CpTruth G cfg ω σ ρ h fin owed plan) : CpEnds G cfg ω rand (fun z σ' ρ' => z = fin.z ∧ (∀ i ∈ h.ids, σ' i = σ i) ∧
      CpCore G cfg data ω σ' rand ρ' slots size fin ∧ CpTruth G cfg ω σ' ρ' fin fin owed plan) as h.left h.z σ ρ := by
  induction as generalizing h σ ρ with
  | nil => obtain rfl : h = fin := by simpa using s
           exact ⟨rfl, fun _ _ => rfl, c, t⟩
  | cons a as ih =>
    have b := (Mind.cp_run_below s).1
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
    obtain ⟨h', s, r⟩ := s
    refine (cp_ends_cons s).2 fun coins => ?_
    obtain ⟨old, c', t'⟩ := c.step (fin := fin) one s coins
    exact (ih c' r (fun _ x => sub (List.mem_cons_of_mem _ x)) (t' (sub List.mem_cons_self) b t)).mono fun _ _ _ =>
      .imp_right (.imp_left fun e i hi => (e i ((Mind.cp_step_below s).1.ids hi)).trans (old i hi))

theorem cp_visible_congr (e : z'.shown = z.shown) (hσ : ∀ i ∈ z.shown, σ' i = σ i) : visible z' σ' = visible z σ := funext fun i => by
  unfold visible; rw [e]; split <;> simp_all
theorem cp_visible_update {id} (e : z'.shown = id :: z.shown) (x) : visible z' (update σ id x) = update (visible z σ) id x := funext fun i => by
  by_cases g : i = id <;> simp [visible, e, g]
theorem cp_visible_make {made : List (ℕ × ℕ × Made)} (e : z'.shown = made.map (·.1) ++ z.shown) (raw) : visible z' (make G raw made σ) = make G raw made (visible z σ) := funext fun i => by
  cases g : made.lookup i with
  | some q => rw [visible, if_pos (e ▸ List.mem_append_left _ (made_id g)), make_lookup g, make_lookup g]
  | none =>
    have : i ∉ made.map (·.1) := fun e => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 e; simpa using List.lookup_eq_none_iff.1 g q hq
    simp only [visible, make_old this, e, List.mem_append, this, false_or]
theorem cp_visible_sees : Sees z.shown σ (visible z σ) := fun _ h => if_pos h

variable (z σ) in
/-- The words that were sent are the columns of the oracles' leaves. -/
def CpWords (words : Iop.Words ℕ) : Prop := ∀ f ∈ z.oracles, ∀ n r, (f, [n, r]) ∈ z.fixed →
  ∃ g, @List.lookup _ _ instBEqOfDecidableEq f words = some (⟨n + 1, width f * (r + 1)⟩, columnAt (width f) (r + 1) g) ∧ σ f = clip [n, r] g ∧ Fit f g
theorem CpWords.steps {words} (w : CpWords σ z words) (t : Tidy cfg z) (s : Steps cfg z m z') (hσ : ∀ i ∈ z.ids, σ' i = σ i) :
    ∀ f ∈ z.oracles, ∀ n r, (f, [n, r]) ∈ z'.fixed → ∃ g, @List.lookup _ _ instBEqOfDecidableEq f words = some (⟨n + 1, width f * (r + 1)⟩, columnAt (width f) (r + 1) g) ∧ σ' f = clip [n, r] g ∧ Fit f g :=
  fun f hf n r e => hσ f (t.oracles f hf).1 ▸ w f hf n r ((s.fixed _ e).resolve_right fun x => x (t.oracles f hf).1)

/-- The verifier follows the prover with the visible leaves. -/
theorem CpCore.accepts {out : Leaves (ZMod p) → Coins (ZMod p) → β} {mayDrop : Prop} {agree : α → β → Prop} {words}
    (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data) (s : as.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin)
    (done : fin.left = []) (final : fin.z.final cfg) (w : CpWords σ h.z words)
    (e : CpEnds G cfg ω rand (fun z σ ρ => mayDrop ∧ ¬keeps z σ ρ ∨ allPass cfg z σ ρ ∧ agree (result (visible z σ) ρ) (out (visible z σ) ρ)) as h.left h.z σ ρ) :
    (verifier cfg G out h.left h.z (visible h.z σ) ρ).Accepts mayDrop agree (prover cfg G ω rand result keeps as h.left h.z σ ρ) words := by
  induction as generalizing h σ ρ words with
  | nil =>
    obtain rfl : h = fin := by simpa using s
    rw [done, prover, Iop.Verifier.Accepts]
    exact Or.imp (.imp_right fun k => by simpa [Iop.Prover.Drops] using k) (fun k => ⟨_, if_pos ⟨final, k.1⟩, k.2⟩) e
  | cons a as ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
    obtain ⟨h', s, r⟩ := s
    have key coins words w := ih (words := words) (c.step (fin := fin) one s coins).2.1 r w ((cp_ends_cons s).1 e coins)
    have old coins i (hi : i ∈ h.z.ids) := (c.step (fin := fin) one s coins).1 i (List.mem_append_left _ hi)
    have t := c.sure.toTidy
    cases a
    case next src vs =>
      obtain ⟨m, e, s, -, -, rest⟩ := Mind.cp_next_cases s
      have fit : Takes h'.z src σ m := fun q hq => by
        rcases rest with ⟨rfl, x, -⟩ | ⟨-, -, u, hu, how, x, y⟩
        · simp [x q hq]
        · obtain rfl := Option.some.inj (hu.symm.trans hq)
          exact ⟨fun s e => c.clipped x (And.left (b := width u.1 = 16 ∨ how.short) (by simpa [show u.2 = _ from e] using y)), fun e _ => by simpa [e] using y⟩
      have plain : ∀ q ∈ m.takes, q.2 ≠ none → Fit q.1 (σ q.1) := fun q hq sent => by
        rcases rest with ⟨rfl, x, -⟩ | ⟨-, -, u, hu, how, x, y⟩
        · exact absurd (x q hq) sent
        · obtain rfl := Option.some.inj (hu.symm.trans hq)
          exact (if_neg sent ▸ y :).2.imp_right fun a l => (c.made _ x).2.2.2 ▸ How.short_val a ..
      clear rest
      simp only [Act.cpAfter, e, List.head?_cons, Option.elim] at key old
      have st := step_cases s
      have ws coins := w.steps t st (old coins)
      have quiet (x : h'.z.shown = h.z.shown) := cp_visible_congr x fun i hi => old [] i (t.shown i hi).1
      rw [e]
      generalize h'.z = z' at *
      cases st <;> simp only [verifier, prover, s, Option.getD_some]
      case draw => rw [Iop.Verifier.Accepts]; exact .inr ⟨_, rfl, fun coins _ => by have := key coins _ (ws coins); rwa [cpAfter, cp_visible_make rfl] at this⟩
      case send id shape _ =>
        rw [Iop.Verifier.Accepts]
        refine .inr ⟨_, by rw [writeAt_length], ?_⟩
        simp only [readAt_writeAt (id := id) (plain _ rfl nofun)]
        rw [(fit _ rfl).1 _ rfl, ← cp_visible_update (z' := { h.z with fixed := (id, shape) :: h.z.fixed, shown := id :: h.z.shown }) rfl, update_eq_self]
        exact key [] _ (ws [])
      case commit id n rows new hn _ hr =>
        have wide : Fit id (σ id) := plain _ rfl nofun
        rw [Iop.Verifier.Accepts]
        refine .inr ⟨_, rfl, quiet rfl ▸ key [] _ fun f hf n' r' x => ?_⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · obtain ⟨rfl, rfl⟩ : n' = n - 1 ∧ r' = rows - 1 := by
            simpa using (List.mem_cons.1 x).resolve_right fun y => new (List.mem_map_of_mem (f := (·.1)) y)
          exact ⟨σ f, by simp [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr], ((fit _ rfl).1 _ rfl).symm, wide⟩
        · have : f ≠ id := ne_of_mem_of_not_mem (t.oracles f hf).1 new
          obtain ⟨g, y⟩ := ws [] f hf n' r' x
          exact ⟨g, by rw [List.lookup_cons, show (@BEq.beq _ instBEqOfDecidableEq f id) = false by simpa using this]; exact y.1, y.2⟩
      case query id f M s i r new hf shape hM _ _ =>
        obtain ⟨g, x, y, wide⟩ := w f hf _ _ (mem_of_lookup shape)
        rw [Iop.Verifier.Accepts, cp_visible_sees M hM]
        refine .inr ⟨_, [_], rfl, congrArg (· :: []) x, List.forall_mem_singleton.2 fun j hj => ⟨placesOf_lt i.top.succ_pos j hj, columnAt_length r.top.succ_pos _ _⟩, ?_⟩
        simp only [List.map_singleton, List.headD_cons, columnsLeaf_map, columnAt, Nat.add_sub_cancel, fun a => readAt_writeAt (x := fun l => g (a :: l)) (wide.imp_right fun x _ => x _)]
        have := key [] _ (ws [])
        simp only [cpAfter, act] at this ⊢
        rw [cp_visible_update rfl] at this
        convert this using 3
        refine clip_congr fun l hl => ?_
        obtain ⟨u, hu, v, hv, rfl⟩ := hl.two
        rw [y]
        exact (clip_in _ (In.single hv)).trans (clip_in _ (In.pair (Nat.le_of_lt_succ (placeOf_lt i.top.succ_pos _)) hv)).symm
      case define id params body new _ closed _ =>
        have := key [] _ (ws [])
        simp only [cpAfter] at this
        convert this using 2
        split <;> rename_i x
        · obtain rfl : src = false := by_contra fun a => (fit _ rfl).2 rfl (by simpa using a) (by simp [x])
          rw [bodyVal_congr closed (fun i hi => cp_visible_sees i (x hi)) (.refl _ ρ)]; exact (cp_visible_update rfl _).symm
        · exact (cp_visible_congr rfl fun i hi => old [] i (t.shown i hi).1).symm
      case ghost f q hq new _ =>
        have := key [] _ (ws [])
        simp only [cpAfter] at this
        convert this using 2
        cases x : f.told (· ⊆ h.z.shown) with
        | none => exact (cp_visible_congr rfl fun i hi => old [] i (t.shown i hi).1).symm
        | some u =>
          obtain rfl : src = false := by_contra fun a => (fit (q.1, none) (by simp [Move.takes, hq])).2 rfl (by simpa using a) (by simp [x])
          obtain ⟨rfl, -, -, a⟩ := Fact.told_is x
          cases hq; simp only [Option.elim, u.2.congr fun i hi => cp_visible_sees i (of_decide_eq_true a hi)]; exact (cp_visible_update rfl _).symm
      all_goals exact quiet rfl ▸ key [] _ (ws [])
    all_goals rw [(Mind.cp_step_same s nofun).1, (Mind.cp_step_same s nofun).2] at key
    case own => exact cp_visible_congr rfl (fun i hi => old [] i (t.shown i hi).1) ▸ key [] _ fun f hf n r x => old [] f (t.oracles f hf).1 ▸ w f hf n r x
    all_goals exact key [] _ w
end KL
