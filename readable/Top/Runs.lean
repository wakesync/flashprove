-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the comparison of two programs to their schedules. -/
import Top.Iop
import Top.Same
import Conform.Whole
import Proofs.Checks.RunEq
import Proofs.Checks.ReadingEq
noncomputable section
open scoped Classical Proofs
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements _root_.Check
open Conform hiding Held
variable {α β γ δ : Type} {gen : ℕ → (ℕ → ℕ) → List ℕ → Scalar} {R : Schedule}

theorem erase_run (G : KL.Ground modulus) (h : R.equations = []) (l : List Step) : ∀ ts t σ κ, Side.sane ⟨l, ts, [], [], fun _ => .zero⟩ →
    erase id (R.run (stepsOf G.gen l ts) t (σ, κ)) = (opsFrom [] l ts t).verifier G (·, ·) σ κ := by
  induction l with
  | nil => intros; simp [stepsOf, Schedule.run, h, erase, opsFrom, KL.Ops.verifier]
  | cons x l ih =>
    intro ts t σ κ s
    simp only [Side.sane, decide_eq_true_eq, List.all_cons, Bool.and_eq_true, List.countP_cons] at s ih
    cases x
    case draw =>
      obtain _ | ⟨a, ts⟩ := ts; · simp at s
      simp only [stepsOf, Schedule.run, erase, next_draw, opsFrom, KL.Ops.verifier]
      exact congrArg _ (funext fun c => ih _ _ _ _ ⟨by simpa using s.1, s.2.2⟩)
    all_goals replace ih := fun σ => ih ts t σ κ ⟨by simpa using s.1, s.2.2⟩
    all_goals simp only [stepsOf, Schedule.run, erase, next_message, next_query, opsFrom, KL.Ops.verifier, ih]
    case define => exact (ih _).trans (by congr 2; exact defined_id ..)
    case ghost => exact (ih _).trans (by congr 2; exact computed_eq _ _ s.2.1)
    all_goals rfl
def Laid : Verifier α → List ℕ → List LeafRule → Prop
  | .accept _, _, _ | .reject, _, _ => True
  | .message _ next, w, r | .query _ _ next, w, r => ∀ x, Laid (next x) w r
  | .oracle _ f next, w, r => r.head? = some f.rule ∧ Laid next w r.tail
  | .toss work _ next, w, r => w.head? = some work ∧ ∀ x, Laid (next x) w.tail r
theorem laid_run (l : List Step) : ∀ ts t h, Laid (R.run (stepsOf gen l ts) t h) (ts.map (·.work))
    ((Side.rules ⟨l, [], [], [], fun _ => .zero⟩).map leafRuleOf) := by
  have last t h w r : Laid (R.run [] t h) w r := by unfold Schedule.run; split <;> trivial
  induction l with
  | nil => exact fun _ _ _ => last ..
  | cons x l ih =>
    intro ts t h
    cases x
    case draw => cases ts; exacts [last .., ⟨rfl, fun _ => ih ..⟩]
    case commit => exact ⟨rfl, ih ..⟩
    case send | query => exact fun _ => ih ..
    all_goals exact ih ..
theorem same_of {Q : α → β → Prop} (u : Verifier α) : ∀ {N v w r}, Alike Q N (erase id u) (erase id v) → Laid u w r → Laid v w r → Same Q N u v := by
  induction u with
  | oracle _ f _ ih =>
    rintro N (_ | _ | _ | ⟨_, g, _⟩ | _ | _) w r h a b <;> try cases h
    cases f; cases g; simp only [erase] at h; cases h; cases a.1.symm.trans b.1; exact .oracle (ih ‹_› a.2 b.2)
  | accept => rintro N (_ | _ | _ | _ | _ | _) w r h a b <;> cases h; exact .accept ‹_›
  | reject => rintro N (_ | _ | _ | _ | _ | _) w r h a b <;> cases h; exact .reject
  | message _ _ ih => rintro N (_ | _ | _ | _ | _ | _) w r h a b <;> cases h; rename_i k; exact .message fun x => ih x (k x) (a x) (b x)
  | toss _ _ _ ih =>
    rintro N (_ | _ | _ | _ | _ | _) w r h a b <;> cases h
    rename_i k; cases a.1.symm.trans b.1; exact .toss fun x => ih x (k x) (a.2 x) (b.2 x)
  | query _ _ _ ih => rintro N (_ | _ | _ | _ | _ | _) w r h a b <;> cases h; rename_i e k; exact .query e fun x => ih x (k [x]) (a x) (b x)

def only (p : α → Prop) : Verifier α → Verifier α
  | .accept a => if p a then .accept a else .reject
  | .reject => .reject
  | .message n next => .message n fun x => only p (next x)
  | .oracle a f next => .oracle a f (only p next)
  | .toss w n next => .toss w n fun x => only p (next x)
  | .query a l next => .query a l fun x => only p (next x)
theorem run_only (l) : ∀ t h, R.run l t h = only (fun h => ∀ q ∈ R.equations, h.Solves q) ({ R with equations := [] }.run l t h) := by
  induction l with
  | nil => intros; simp [Schedule.run, only]
  | cons x l ih => intros; cases x <;> simp only [Schedule.run, only, ih]
variable {Q : α → β → Prop} {N u v}
theorem Same.only (h : Same Q N u v) {p q} (e : ∀ a b, Q a b → (p a ↔ q b)) : Same Q N (only p u) (only q v) := by
  induction h
  case accept r => simp only [Top.only, e _ _ r]; split; exacts [.accept r, .reject]
  all_goals constructor <;> assumption
theorem Same.map (h : Same Q N u v) {Q' : γ → δ → Prop} {f g} (e : ∀ a b, Q a b → Q' (f a) (g b)) : Same Q' N (u.map f) (v.map g) := by
  induction h
  case accept r => exact .accept (e _ _ r)
  all_goals constructor <;> assumption
theorem Same.mono (h : Same Q N u v) {Q' : α → β → Prop} (e : ∀ a b, Q a b → Q' a b) : Same Q' N u v := by
  induction h
  case accept r => exact .accept (e _ _ r)
  all_goals constructor <;> assumption
theorem Same.reach (h : Same Q N u v) {b} (r : Reaches b v) : ∃ a, Reaches a u ∧ Q a b := by
  induction h <;> cases r
  case accept => exact ⟨_, .accept, ‹_›⟩
  case oracle ih r => exact (ih r).imp fun _ => .imp_left .oracle
  case message ih x r => exact (ih x r).imp fun _ => .imp_left (.message x)
  case toss ih x r => exact (ih x r).imp fun _ => .imp_left (.toss x)
  case query ih x r => exact (ih x r).imp fun _ => .imp_left (.query x)
theorem kept {a i} (l : List Step) : ∀ ts t h, i ∉ Side.written ⟨l, ts, [], [], fun _ => .zero⟩ →
    Reaches a (R.run (stepsOf gen l ts) t h) → a.1 i = h.1 i := by
  have last t h (r : Reaches a (R.run [] t h)) : a.1 i = h.1 i := by unfold Schedule.run at r; split at r <;> cases r; rfl
  induction l with
  | nil => exact fun _ _ _ _ => last _ _
  | cons x l ih =>
    intro ts t h new r
    simp only [Side.written, List.mem_append, not_or] at new ih
    cases x
    case draw =>
      obtain _ | ⟨y, ts⟩ := ts; · exact last _ _ r
      cases r
      rw [List.flatMap_cons, List.mem_append, not_or] at new
      refine (ih _ _ _ ⟨new.1.2, new.2⟩ ‹_›).trans ?_
      have : y.made.toList.lookup i = none := List.lookup_eq_none_iff.2 fun q m => bne_iff_ne.2 fun e => new.1.1 (e ▸ List.mem_map_of_mem m)
      simp only [Statements.Step.next, this]
    case commit => cases r; exact ih _ _ _ new ‹_›
    all_goals simp only [List.filterMap_cons, List.mem_cons, not_or] at new
    case send | query => cases r; exact (ih _ _ _ ⟨new.1, new.2.2⟩ ‹_›).trans (Function.update_of_ne new.2.1 ..)
    all_goals exact (ih _ _ _ ⟨new.1, new.2.2⟩ r).trans (Function.update_of_ne new.2.1 ..)

def _root_.Readable.Conform.Side.schedule (s : Side) (gen : ℕ → (ℕ → ℕ) → List ℕ → Scalar) : Schedule :=
  ⟨stepsOf gen s.steps s.tosses, (split s.brought s.checks).1.map (·.terms), (split s.brought s.checks).2.map (·.terms)⟩
theorem index_steps (ts) : ∀ l, indexSteps (stepsOf gen l ts) = stepsOf gen (indexPart l) []
  | [] | .send .. :: _ | .commit .. :: _ | .query .. :: _ | .ghost .. :: _ => rfl
  | .draw :: _ => by cases ts <;> rfl
  | .define .. :: l => by simp only [stepsOf, indexSteps, indexPart, index_steps ts l]; split <;> rfl
theorem index_drop (ts) : ∀ l, (stepsOf gen l ts).drop (stepsOf gen (indexPart l) []).length = stepsOf gen (l.drop (indexPart l).length) ts
  | [] | .send .. :: _ | .commit .. :: _ | .query .. :: _ | .ghost .. :: _ | .draw :: _ => rfl
  | .define .. :: l => by simp only [stepsOf, indexPart, List.length_cons, List.drop_succ_cons]; split; exacts [rfl, index_drop ts l]
theorem index_run (more ts) : ∀ l h, R.run (stepsOf gen (indexPart l ++ more) ts) 0 h =
    R.run (stepsOf gen more ts) 0 ((h.after (stepsOf gen (indexPart l) [])).1, h.2)
  | [], _ | .send .. :: _, _ | .commit .. :: _, _ | .query .. :: _, _ | .ghost .. :: _, _ | .draw :: _, _ => rfl
  | .define .. :: l, h => by simp only [indexPart]; split; exacts [rfl, index_run more ts l _]
theorem opened (l : List Step) : ∀ ts, stepsOf gen (l.map opening) ts = (stepsOf gen l ts).map (·.opening) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro ts
    rw [List.map_cons]; generalize l.map opening = m at ih; unfold opening; split
    · split <;> simp only [stepsOf, List.map_cons, Statements.Step.opening, *, if_true, if_false]
    · cases x
      case draw => cases ts <;> simp only [stepsOf, ih, List.map_cons, Statements.Step.opening, List.map_nil]
      case define k => simp only [stepsOf, ih, List.map_cons]; rw [Statements.Step.opening]; rintro _ _ _ _ _ _ _ _ ⟨⟩; exact k _ _ _ _ _ _ _ _ rfl
      all_goals simp only [stepsOf, ih, List.map_cons, Statements.Step.opening]
theorem sizes_eq (s : Side) (e f) : Schedule.indexSizes ⟨stepsOf gen s.steps s.tosses, e, f⟩ = sizes s.steps := by
  let out : Step → Statements.Step | .define i v t => .define i v t | _ => .message 0 []
  have key l : stepsOf gen (indexPart l) [] = (indexPart l).map out := by fun_induction indexPart l <;> [split; skip] <;> simp_all [stepsOf, out]
  simp only [Schedule.indexSizes, sizes, index_steps, key, ← List.map_reverse]
  generalize (indexPart s.steps).reverse = l
  rcases l with _ | ⟨_, _ | ⟨x, _ | ⟨y, _⟩⟩⟩ <;> (try rfl) <;> cases x <;> (try rfl) <;> rename_i v _ <;> rcases v with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> (try rfl)
  cases y <;> (try rfl); rename_i v _; rcases v with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

def bare (R : Schedule) : Schedule := { R with equations := [] }
def verifier (R : Schedule) (keyed : Bool) (σ : Arrays Scalar) (sample : Bytes) : Verifier Held :=
  if keyed then R.runUnderKey (σ, 0) sample else R.run R.steps 0 (σ, 0)
theorem under_run (s : Side) (σ) : let R := bare (s.schedule gen); ∃ n next, R.run (stepsOf gen (s.under true).steps (s.under true).tosses) 0 (σ, 0) = .message n next ∧
    ∀ sample : Bytes, next (sample.drop 32) = R.runUnderKey (σ, 0) sample := by
  refine ⟨_, _, index_run .., fun sample => ?_⟩
  simp only [Schedule.runUnderKey, bare, Side.schedule, sizes_eq, index_steps, index_drop, opened, Statements.Step.next, List.flatten_singleton]
  rfl
theorem unread {l e u u' start sample} : Schedule.runUnderKey ⟨l, e, u⟩ start sample = Schedule.runUnderKey ⟨l, e, u'⟩ start sample := by
  have run m : ∀ t h, Schedule.run ⟨l, e, u⟩ m t h = Schedule.run ⟨l, e, u'⟩ m t h := by
    induction m with
    | nil => exact fun _ _ => rfl
    | cons x m ih => intros; cases x <;> simp only [Schedule.run, ih]
  exact run ..
def ground (gen : ℕ → (ℕ → ℕ) → List ℕ → Scalar) : KL.Ground HashCore.F128.p128 := ⟨KL.Word.point, KL.Word.point_distinct, gen, fun _ => True⟩
theorem job_same {l r : Side} {fixed laid N e f} (fits : fit l r) (h : (job l r fixed laid N e f).Done) {σ τ : Arrays Scalar}
    (start : ∀ i j, (job l r fixed laid N e f).given i j → σ i = τ j) (R R' : Schedule) :
    Same (job l r fixed laid N e f).Ends N ((bare R).run (stepsOf gen l.steps l.tosses) 0 (σ, 0)) ((bare R').run (stepsOf gen r.steps r.tosses) 0 (τ, 0)) := by
  obtain ⟨⟨a, b⟩, ⟨c, d, -⟩, -⟩ := of_decide_eq_true fits
  refine same_of _ ?_ (laid_run ..) (by rw [c]; erw [d]; exact laid_run ..)
  erw [erase_run (ground gen) rfl _ _ _ _ _ a, erase_run (ground gen) rfl _ _ _ _ _ b]
  exact h _ _ _ start
theorem under_same {l r : Side} {keyed fixed N e f} (fits : fit (l.under keyed) (r.under keyed))
    (h : (job (l.under keyed) (r.under keyed) fixed true N e f).Done) {σ τ : Arrays Scalar}
    (start : ∀ i j, (job l r fixed true N e f).given i j → σ i = τ j) (sample) :
    Same (fun a b => (job l r fixed true N e f).Ends a b ∧ ∀ i ∉ (l.under keyed).written, a.1 i = σ i) N
      (verifier (bare (l.schedule gen)) keyed σ sample) (verifier (bare (r.schedule gen)) keyed τ sample) := by
  have more {Q : Held → Held → Prop} {N u v} (h : Same Q N u v) : Same (fun a b => Q a b ∧ Reaches a u) N u v := by
    induction h
    case accept r => exact .accept ⟨r, .accept⟩
    case reject => exact .reject
    case oracle ih => exact .oracle (ih.mono fun _ _ => .imp_right .oracle)
    case message ih => exact .message fun x => (ih x).mono fun _ _ => .imp_right (.message x)
    case toss ih => exact .toss fun x => (ih x).mono fun _ _ => .imp_right (.toss x)
    case query e _ ih => exact .query e fun x => (ih x).mono fun _ _ => .imp_right (.query x)
  have k := (more (job_same (gen := gen) fits h (σ := σ) (τ := τ) (by cases keyed <;> exact start) (l.schedule gen) (r.schedule gen))).mono
    (Q' := fun a b => (job l r fixed true N e f).Ends a b ∧ ∀ i ∉ (l.under keyed).written, a.1 i = σ i)
    fun a b q => ⟨by cases keyed <;> exact { q.1 with }, fun i new => kept _ _ _ _ new q.2⟩
  cases keyed; · exact k
  obtain ⟨_, _, a, a'⟩ := under_run (gen := gen) l σ; obtain ⟨_, _, b, b'⟩ := under_run (gen := gen) r τ
  rw [a, b] at k; cases k with | message k => simp only [verifier, if_true, ← a', ← b']; exact k _
theorem verifier_only (keyed σ sample) : verifier R keyed σ sample = only (fun h => ∀ q ∈ R.equations, h.Solves q) (verifier (bare R) keyed σ sample) := by
  cases keyed <;> exact run_only ..
theorem index_same {l r : Side} (same : sizes l.steps = sizes r.steps) (h : (job l.index r.index [0] false [] [(KL.indexRows, KL.indexRows)] []).Done)
    {σ τ : List Bytes → Arrays Scalar} (start : ∀ s i j, l.origin i = r.origin j → !(l.origin i matches .placed ..) → σ s i = τ s j) (label) :
    (r.schedule gen).publicIndex label τ = (l.schedule gen).publicIndex label σ := by
  have sane (s : Side) : s.index.sane ∧ s.index.rules = [] := by
    simp only [Side.sane, Side.index, Side.rules, decide_eq_true_eq]; generalize s.steps = l; fun_induction indexPart l <;> [split; skip] <;> simp_all
  have rows s : (Held.after (withDomain (τ s), 0) (stepsOf gen (indexPart r.steps) [])).1 (2 ^ 24 + 1) =
      (Held.after (withDomain (σ s), 0) (stepsOf gen (indexPart l.steps) [])).1 (2 ^ 24 + 1) := by
    have k := job_same (gen := gen) (by simp [fit, sane]; simp [Side.index]) h (σ := withDomain (σ s)) (τ := withDomain (τ s)) (fun i j g => by
      simp only [job, List.mem_singleton] at g; split at g
      · cases of_decide_eq_true g; obtain rfl : i = 0 := by omega
        simp [withDomain]
      · rw [withDomain, withDomain, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact start _ _ _ (of_decide_eq_true g).1 ((of_decide_eq_true g).2.resolve_left nofun)) ⟨[], [], []⟩ ⟨[], [], []⟩
    simp only [Side.index] at k
    rw [← List.append_nil (indexPart l.steps), ← List.append_nil (indexPart r.steps), index_run, index_run] at k
    simp only [stepsOf, Schedule.run, bare, List.not_mem_nil, false_imp_iff, implies_true, if_true] at k
    cases k with | accept k => exact (k.equal _ (.head _)).symm
  simp only [Schedule.publicIndex, Side.schedule, sizes_eq, same, index_steps, rows]
end Readable.Top
