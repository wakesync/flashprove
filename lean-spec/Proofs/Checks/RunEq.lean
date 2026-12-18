-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.Before
import Proofs.Checks.ComputedEq
import Proofs.Standard.Basic
open Statements
noncomputable section
namespace Check
variable [KL.Big modulus]
/-- Our verifier without its work and leaf rules, which the implementation keeps in a layout. -/
def erase {α β : Type} (out : α → β) : Verifier α → FlashProve.Iop.Verifier ℕ β
  | .accept r => .accept (out r)
  | .reject => .reject
  | .message n next => .message n fun b => erase out (next b)
  | .oracle name f next => .oracle name ⟨f.symbols, f.symbolLength⟩ (erase out next)
  | .toss _ n next => .toss n fun c => erase out (next c)
  | .query name places next => .query [name] places fun found => erase out (next (found.headD []))
theorem solves_eq (σ : Arrays Scalar) (κ) (c : KL.Claim) : Held.Solves (σ, κ) c.terms ↔ c.check σ κ := by
  have t := terms_eq (RingHom.id Scalar) σ κ c.terms
  simp only [RingHom.id_apply] at t
  simp only [Held.Solves, t, KL.Claim.check, List.all_eq_true, decide_eq_true_eq, KL.mem_box]
  generalize hf : (c.terms.flatMap KL.Term.free).dedup = free
  constructor
  · intro h l m
    refine h (fun v => KL.envAt free l ⟨v.top, v.name⟩) fun v => ?_
    clear hf
    generalize hw : (⟨v.top, v.name⟩ : KL.Var) = w
    rw [show v.top = w.top by rw [← hw]]
    clear hw
    induction free generalizing l with
    | nil => cases m; exact Nat.zero_le _
    | cons a free ih =>
      obtain _ | ⟨le, m⟩ := m
      by_cases k : a = w
      · subst k; simpa [KL.envAt] using le
      · simpa [KL.envAt, List.idxOf_cons_ne _ k] using ih _ m
  · intro h e ok
    refine Eq.trans (KL.sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t mt v mv => ?_) (h (free.map e) ?_)
    · have m : v ∈ free := hf ▸ List.mem_dedup.2 (List.mem_flatMap.2 ⟨t, mt, mv⟩)
      simp [KL.envAt, List.getElem?_idxOf m]
    · simp only [KL.In, KL.tops, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun v _ => ok v
theorem now_eq {cfg z z' m} (h : KL.step cfg z m = some z') : z'.now = z.now + match m with | .draw .. => 1 | _ => 0 := by
  have fx : ∀ {i s b y}, z.fix i s b = some y → y.now = z.now := fun h => by unfold KL.State.fix at h; split at h <;> cases h; rfl
  have on : ∀ {d f y}, z.onSide d f = some y → y.now = z.now := fun h => by
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h; rfl
  cases m <;> simp only [KL.step] at h <;> dsimp only <;>
    repeat' first
      | exact fx h
      | exact on h
      | (cases h; done)
      | (cases h; rfl)
      | (obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 h; exact fx (y := y) k)
      | (replace h := (Option.bind_eq_some_iff.1 h); obtain ⟨_, -, h⟩ := h)
      | split at h
theorem plain_of {f : KL.Fact} {s q} (h : f.told s = some q) : q.2.plain := by
  unfold KL.Fact.told at h
  split at h
  · obtain ⟨k, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; exact k.1
  · cases h
private theorem number_src : number = FlashProve.Compiler.number := funext fun _ => by
  simp only [number, Standard.ofDigits_eq, List.foldr_map]; rfl
private theorem numbers_src : numbersOf = KL.rawOf := by unfold numbersOf; rw [number_src]; rfl
theorem drawn_for {made : List (ℕ × ℕ × KL.Made)} {q} (m : q ∈ made) (gen x) : drawnArray (matricesFor made gen) x q.2.2 = q.2.2.val gen x := by
  rw [drawn_eq]
  obtain ⟨_, _, kind⟩ := q
  cases kind <;> try rfl
  simp only [KL.Made.val, matricesFor]
  rw [if_pos ⟨_, m, _, _, rfl⟩]
theorem next_draw (G : KL.Ground modulus) (work counts made t σ κ c) : (Step.draw work counts made (matricesFor made G.gen)).next t (σ, κ) c =
    (KL.make G (KL.rawOf counts c) made σ, KL.drawAt κ t (KL.coinsOf modulus (KL.rawOf counts c))) := by
  simp only [Step.next, numbers_src]
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [KL.make]
  cases e : made.lookup j with
  | none => rfl
  | some q => exact drawn_for (q := (j, q)) (by obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp) ..
theorem next_message (id shape t σ κ c) : (Step.message id shape).next t (σ, κ) [c] = (Function.update σ id (KL.readAt (KL.width id) shape c), κ) :=
  congrArg (Function.update σ id ·, κ) (within_clip fun l _ => by rw [flat_eq, List.flatten_singleton, number_src]; rfl)
theorem next_query (id f M a b c t σ κ found) : (Step.query id f M a b c).next t (σ, κ) found =
    (Function.update σ id (KL.columnsLeaf (KL.width f) (σ M) (a + 1) (b + 1) (c + 1) found), κ) :=
  congrArg (Function.update σ id ·, κ) (within_clip fun l _ => congrFun (within_clip fun l _ => by rw [flat_eq, number_src]; rfl) _)
theorem steps_eq {β : Type} (cfg) (G : KL.Ground modulus) (rule) (out : _ → _ → β) (R : Schedule) (last : KL.State)
    (hR : ∀ σ κ, (∀ q ∈ R.equations, Held.Solves (σ, κ) q) ↔ last.final cfg ∧ (last.checks.filter (·.shared cfg)).all (·.check σ κ))
    (ms : List KL.Move) : ∀ z i σ κ, KL.run cfg ms z = some last →
      erase (fun h : Held => out h.1 h.2) (R.run (Statements.Before.stepsOf cfg G.gen rule ms z i) z.now (σ, κ)) = KL.verifier cfg G out ms z σ κ := by
  induction ms with
  | nil =>
    intro z i σ κ h; cases h
    simp only [Statements.Before.stepsOf, Schedule.run, KL.verifier, hR]
    split_ifs <;> rfl
  | cons m ms ih =>
    intro z i σ κ h₀
    obtain ⟨z', s, h⟩ := Option.bind_eq_some_iff.1 (show (KL.step cfg z m).bind (KL.run cfg ms) = some last from h₀)
    clear h₀
    have n := now_eq s
    replace ih := fun i σ κ => ih z' i σ κ h
    cases m <;> simp only [Nat.add_zero] at n <;> rw [n] at ih <;> simp only [Statements.Before.stepsOf, KL.verifier, s] <;> try exact ih ..
    case draw work counts made watch =>
      simp only [Schedule.run, erase, next_draw]
      exact congrArg _ (funext fun c => ih ..)
    case send id shape =>
      simp only [Schedule.run, erase, Step.next]
      refine congrArg _ (funext fun c => (ih ..).trans ?_)
      congr 2
      exact within_clip fun l _ => by rw [flat_eq, List.flatten_singleton, number_src]; rfl
    case commit id n rows => simp only [Schedule.run, erase]; exact congrArg _ (ih ..)
    case query id f M a b c =>
      simp only [Schedule.run, erase, Step.next]
      refine congrArg _ (funext fun c => (ih ..).trans ?_)
      congr 2
      exact within_clip fun l _ => congrFun (within_clip fun l _ => by rw [flat_eq, number_src]; rfl) _
    case define id vs ts =>
      split_ifs
      · simp only [Schedule.run, Step.next]
        exact (ih ..).trans (by congr 2; exact defined_id σ κ vs ts)
      · exact ih ..
    case ghost f =>
      cases t : f.told (fun x => decide (x ⊆ z.shown)) with
      | none => exact ih ..
      | some q =>
        simp only [Schedule.run, Step.next, Option.elim_some, computed_eq σ q.2 (plain_of t)]
        exact ih ..
/-- **The verifier of our schedule is the implementation's verifier of the moves.** -/
theorem run_eq {β : Type} (cfg) (G : KL.Ground modulus) (rule) (out : _ → _ → β) (ms z σ κ) (h : (KL.run cfg ms z).isSome) :
    let R := Statements.Before.scheduleOf cfg G.gen rule ms z
    erase (fun h : Held => out h.1 h.2) (R.run R.steps z.now (σ, κ)) = KL.verifier cfg G out ms z σ κ := by
  obtain ⟨last, h⟩ := Option.isSome_iff_exists.1 h
  simp only [Statements.Before.scheduleOf, h, List.partition_eq_filter_filter]
  refine steps_eq cfg G rule out _ last (fun σ κ => ?_) ms z 0 σ κ h
  by_cases f : last.final cfg
  · simp only [f, if_true, List.forall_mem_map, solves_eq, true_and, List.all_eq_true]
  · simp only [f, if_false, false_and, iff_false, List.forall_mem_singleton]
    intro k
    simpa [valueOfTerms, sumOver] using k 0 fun _ => Nat.zero_le _
/-- **The bit checks' equations are the implementation's.** -/
theorem readers_eq (cfg gen rule ms z last) (σ : Arrays Scalar) (κ) (h : KL.run cfg ms z = some last) :
    (∀ q ∈ (Statements.Before.scheduleOf cfg gen rule ms z).unveilEquations, Held.Solves (σ, κ) q) ↔ (last.checks.filter (!·.shared cfg)).all (·.check σ κ) := by
  simp only [Statements.Before.scheduleOf, h, List.partition_eq_filter_filter, List.forall_mem_map, solves_eq, List.all_eq_true]; rfl
end Check
