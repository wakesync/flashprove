-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Kernel

/-! The page's steps beside the implementation's, with and without a key. -/

noncomputable section
namespace Proofs.Iop
open Statements _root_.Check Function KL.Public
open HashCore.F128 (p128)
open FlashProve.Iop (Layout)
variable {G : KL.Ground p128} {R : Schedule} {L : Layout}

variable (G R L) in
/-- Step by step the same, from toss t, oracle i and toss j of the layout. -/
inductive Beside : List Step → ℕ → ℕ → ℕ → KL.Ops → Prop
  | check {t i j cs} : (∀ σ κ, (∀ q ∈ R.equations, Held.Solves (σ, κ) q) ↔ cs.all (·.check σ κ)) → Beside [] t i j (.check cs)
  | reject {t i j} : (∀ σ κ, ¬∀ q ∈ R.equations, Held.Solves (σ, κ) q) → Beside [] t i j .reject
  | draw {l t i j o counts made} : Beside l (t + 1) i (j + 1) o → Beside (.draw (L.work j) counts made (matricesFor made G.gen) :: l) t i j (.draw t counts made o)
  | send {l t i j o id shape} : Beside l t i j o → Beside (.message id shape :: l) t i j (.send id shape o)
  | commit {l t i j o id n rows rule} : L.tree i = treeRule rule → Beside l t (i + 1) j o → Beside (.oracle id n rows rule :: l) t i j (.commit id n rows o)
  | query {l t i j o id f M a b c} : Beside l t i j o → Beside (.query id f M a b c :: l) t i j (.query id f M a b c o)
  | define {l t i j o id ps ts} : Beside l t i j o → Beside (.define id ps ts :: l) t i j (.define id ps ts o)
  | ghost {l t i j o id g} : g.plain → Beside l t i j o → Beside (.compute id g :: l) t i j (.ghost id g o)

theorem beside_moves {cfg rule last} (tree : ∀ i, L.tree i = treeRule (rule i))
    (hR : ∀ σ κ, (∀ q ∈ R.equations, Held.Solves (σ, κ) q) ↔ last.final cfg ∧ (last.checks.filter (·.shared cfg)).all (·.check σ κ)) (ms : List KL.Move) :
    ∀ z i j, KL.run cfg ms z = some last → (∀ n, L.work (j + n) = ((KL.tosses cfg ms z).map (·.1)).getD n 0) →
      Beside G R L (Before.stepsOf cfg G.gen rule ms z i) z.now i j (KL.opsOf cfg ms z) := by
  induction ms with
  | nil =>
    rintro z i j ⟨⟩ -
    rw [KL.opsOf]; split
    exacts [.check fun σ κ => (hR σ κ).trans (and_iff_right ‹_›), .reject fun σ κ k => ‹¬_› ((hR σ κ).1 k).1]
  | cons m ms ih =>
    intro z i j h₀ work
    obtain ⟨z', s, h⟩ := Option.bind_eq_some_iff.1 (show (KL.step cfg z m).bind (KL.run cfg ms) = some last from h₀)
    clear h₀
    have n := now_eq s
    replace ih := fun i j => ih z' i j h
    cases m <;> simp only [Nat.add_zero] at n <;> rw [n] at ih <;>
      simp only [Before.stepsOf, KL.opsOf, KL.Move.ops, KL.tosses, s, List.nil_append, Option.getD_none, Option.getD_some, id] at work ⊢ <;> try exact ih _ _ work
    case draw w _ _ _ => exact (show L.work j = w from work 0) ▸ .draw (ih _ _ fun n => by rw [Nat.add_right_comm]; exact work (n + 1))
    case send => exact .send (ih _ _ work)
    case commit => exact .commit (tree i) (ih _ _ work)
    case query => exact .query (ih _ _ work)
    case define => simp only [decide_eq_true_eq]; split; exacts [.define (ih _ _ work), ih _ _ work]
    case ghost f =>
      cases t : f.told (fun x => decide (x ⊆ z.shown))
      exacts [ih _ _ work, .ghost (plain_of t) (ih _ _ work)]

namespace Beside
variable {l : List Step} {t i j : ℕ} {o o' : KL.Ops} (B : Beside G R L l t i j o)
include B

theorem erased {β : Type} (out : _ → _ → β) : ∀ σ κ, erase (fun h : Held => out h.1 h.2) (R.run l t (σ, κ)) = o.verifier G out σ κ ∧ Laid L (R.run l t (σ, κ)) i j := by
  induction B <;> intro σ κ <;> simp only [Schedule.run, KL.Ops.verifier, erase, Laid]
  case check k => 
    by_cases y : ∀ q ∈ R.equations, Held.Solves (σ, κ) q
    · rw [if_pos y]; exact ⟨(if_pos ((k σ κ).1 y)).symm, trivial⟩
    · rw [if_neg y]; exact ⟨(if_neg (mt (k σ κ).2 y)).symm, trivial⟩
  case reject k => rw [if_neg (k σ κ)]; exact ⟨rfl, trivial⟩
  case draw ih => simp only [next_draw G]; exact ⟨congrArg _ (funext fun _ => (ih ..).1), trivial, fun _ => (ih ..).2⟩
  case send ih => simp only [next_message]; exact ⟨congrArg _ (funext fun _ => (ih ..).1), fun _ => (ih ..).2⟩
  case commit e _ ih => exact ⟨congrArg _ (ih ..).1, e, (ih ..).2⟩
  case query ih => simp only [next_query]; exact ⟨congrArg _ (funext fun _ => (ih ..).1), fun _ => (ih ..).2⟩
  case define ih => simp only [Step.next, defined_id]; exact ih ..
  case ghost k _ ih => simp only [Step.next, computed_eq σ _ k]; exact ih ..

theorem later {n rows} : ∀ {hot clear o'}, later n rows o hot clear = some o' → Beside G R L (l.map (·.opening)) t i j o' := by
  induction B <;> intro hot clear o' e <;> simp only [KL.Public.later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case check k => exact e ▸ .check k
  case reject k => exact e ▸ .reject k
  case define id ps ts _ ih =>
    obtain ⟨-, e⟩ := e
    split at e; swap
    · rename_i ne
      replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e
      have : (Step.define id ps ts).opening = .define id ps ts := by
        unfold Step.opening; split
        · rename_i q; cases q; exact if_neg ne
        · rfl
      rw [List.map_cons, this]; exact .define (ih e)
    subst id
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact .query (ih e)
  all_goals
    rename_i ih
    obtain ⟨-, _, e, rfl⟩ := e
    first | exact .draw (ih e) | exact .send (ih e) | exact .commit ‹_› (ih e) | exact .query (ih e) | exact .ghost ‹_› (ih e)

theorem front : indexSteps l = (front o).map fun d => .define d.1 d.2.1 d.2.2 := by
  induction B <;> try rfl
  rename_i ih
  simp only [indexSteps, KL.Public.front, List.map_cons, ih]
  rw [apply_ite (List.map _)]; rfl

omit B in
theorem after (D : KL.Defined) : ∀ σ, Held.after (σ, 0) (D.map fun d => .define d.1 d.2.1 d.2.2) = (lay (p := p128) 0 D σ, 0) := by
  induction D with
  | nil => exact fun _ => rfl
  | cons d D ih => intro σ; simp only [Held.after, List.map_cons, List.foldl_cons, Step.next, defined_id] at ih ⊢; exact ih _

theorem keyed {n rows ans β} (out : _ → _ → β) : ∀ {o' σ}, keyed n rows ans o = some o' → ∃ u, Beside G R L ((l.drop (indexSteps l).length).map (·.opening)) t i j u ∧
    o'.verifier G out σ 0 = u.verifier G out (update (lay 0 (KL.Public.front o) σ) KL.indexAns
      (KL.clip (((KL.Public.front o).getLast?.map (KL.tops ·.2.1)).getD []) fun l => (ans (l.headD 0) (l.getD 1 0) : ZMod p128))) 0 := by
  induction B <;> intro o' σ e <;> simp only [KL.Public.keyed, reduceCtorEq] at e
  rename_i id ps ts b ih
  split at e
  · subst id
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨ne, u, e, rfl⟩ := e
    exact ⟨u, b.later e, by simp only [KL.Ops.verifier, spelled_val ne, KL.Public.front, if_true, lay, update_idem]; rfl⟩
  · rename_i ne
    replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e
    obtain ⟨u, a, c⟩ := ih (σ := update σ id (KL.bodyVal σ 0 ps [] ts)) e
    refine ⟨u, by rw [indexSteps, if_neg (show ¬id = 2 ^ 24 + 3 from ne)]; exact a, c.trans ?_⟩
    rw [KL.Public.front, if_neg ne]
    cases b <;> first | cases e | rfl
end Beside
end Proofs.Iop
