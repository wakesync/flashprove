-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Runs that succeed, part by part. -/
import Run.Control
namespace Readable.Kernel
open Control
/-- Monads whose actions take a state to a value and a state, or stop; some stops are allowed. -/
class Stacked (m : Type → Type) [Monad m] (σ : outParam Type) where
  on {α : Type} : m α → σ → Option (α × σ)
  stops {α : Type} : m α → σ → Prop
  fail {α : Type} : m α
  on_fail {α z} : on (fail (α := α)) z = none ∧ ¬stops (fail (α := α)) z
  on_pure {α} (a : α) (z) : on (pure a) z = some (a, z)
  on_bind {α β} (x : m α) (f : α → m β) (z) : on (x >>= f) z = (on x z).bind fun y => on (f y.1) y.2
  stops_pure {α} (a : α) (z) : ¬stops (pure a) z
  stops_bind {α β} (x : m α) (f : α → m β) (z) : stops (x >>= f) z ↔ stops x z ∨ ∃ y, on x z = some y ∧ stops (f y.1) y.2
open Stacked
@[reducible] def stopping {ε σ : Type} [Inhabited ε] (allowed : List ε) (h : default ∉ allowed) : Stacked (EStateM ε σ) σ where
  on x z := match x z with | .ok a t => some (a, t) | .error .. => none
  stops x z := ∃ e ∈ allowed, ∃ t, x z = .error e t
  fail := throw default
  on_fail := ⟨rfl, fun ⟨_, m, _, e⟩ => by cases e; exact h m⟩
  on_pure _ _ := rfl
  on_bind x f z := by simp only [bind, EStateM.bind]; cases x z <;> rfl
  stops_pure := nofun
  stops_bind x f z := by simp only [bind, EStateM.bind]; cases x z <;> simp
instance {ε σ : Type} [Inhabited ε] : Stacked (EStateM ε σ) σ := stopping [] nofun
variable {m : Type → Type} [Monad m] {σ τ α β ε : Type} [Stacked m σ]
instance : Stacked (StateT τ m) (τ × σ) where
  on x z := (on (x z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)
  stops x z := stops (x z.1) z.2
  fail _ := fail
  on_fail := by simp [on_fail]
  on_pure a z := by simp [pure, StateT.pure, on_pure]
  on_bind x f z := by simp only [bind, StateT.bind, on_bind]; cases on (x z.1) z.2 <;> rfl
  stops_pure _ _ := stops_pure _ _
  stops_bind x f z := by simp only [bind, StateT.bind, stops_bind]; cases on (x z.1) z.2 <;> simp
def Runs (x : m α) (z : σ) (Q : α × σ → Prop) : Prop := stops x z ∨ ∃ y, on x z = some y ∧ Q y
def attempt (x : m α) (z : σ) := on x z
namespace Runs
variable {x : m α} {z : σ}
theorem of {Q} (h : ∃ y, attempt x z = some y ∧ Q y) : Runs x z Q := .inr h
theorem mono {Q Q'} (h : Runs x z Q) (g : ∀ y, Q y → Q' y) : Runs x z Q' := h.imp_right (.imp fun y => .imp_right (g y))
theorem bind_iff {f : α → m β} {Q} : Runs (x >>= f) z Q ↔ Runs x z fun y => Runs (f y.1) y.2 Q := by
  simp only [Runs, stops_bind, on_bind]; cases on x z <;> simp [or_assoc]
theorem pure_iff {a : α} {Q} : Runs (Pure.pure a : m α) z Q ↔ Q (a, z) := by simp [Runs, stops_pure, on_pure]
theorem bind {f : α → m β} {Q} (h : Runs x z fun y => Runs (f y.1) y.2 Q) : Runs (x >>= f) z Q := bind_iff.2 h
theorem pure {a : α} {Q} (h : Q (a, z)) : Runs (Pure.pure a : m α) z Q := pure_iff.2 h
def both (x : m α) (f : α → m β) : m (α × β) := x >>= fun a => f a >>= fun b => Pure.pure (a, b)
theorem merge {f : α → m β} {g : α → β → m ε} {Q} (h : Runs (both x f >>= fun y => g y.1 y.2) z Q) : Runs (x >>= fun a => f a >>= g a) z Q := by
  simpa only [both, bind_iff, pure_iff] using h
theorem layer {x : StateT τ m α} {z Q} : Runs x z Q ↔ Runs (x z.1) z.2 fun y => Q (y.1.1, y.1.2, y.2) := by
  simp only [Runs, on, stops]; cases on (x z.1) z.2 <;> simp
theorem lift {z : τ × σ} {Q} (h : Runs x z.2 fun y => Q (y.1, z.1, y.2)) : Runs (StateT.lift x) z Q := layer.2 (bind (h.mono fun _ q => pure q))
theorem map [LawfulMonad m] {f : α → β} {Q} (h : Runs x z fun y => Q (f y.1, y.2)) : Runs (f <$> x) z Q := by
  rw [map_eq_pure_bind]; exact bind (h.mono fun _ => pure)
theorem run' [LawfulMonad m] {x : StateT τ m α} {t Q} (h : Runs x (t, z) fun y => Q (y.1, y.2.2)) : Runs (x.run' t) z Q := map (layer.1 h)
theorem run {x : StateT τ m α} {t Q} (h : Runs x (t, z) fun y => Q ((y.1, y.2.1), y.2.2)) : Runs (x.run t) z Q := layer.1 h
theorem enter {x : StateT τ m α} {z : τ × σ} {Q} (h : Runs (x z.1) z.2 fun y => Q (y.1.1, y.1.2, y.2)) : Runs x z Q := layer.2 h
theorem left [LawfulMonad m] {f : Unit → m β} {Q} (h : Runs (x >>= fun a => f () >>= fun _ => Pure.pure a) z Q) : Runs (SeqLeft.seqLeft x f) z Q := by
  have : SeqLeft.seqLeft x f = _ := seqLeft_eq_bind x (f ()); rwa [this]
def tie (x : m Leaf) : m TiedLeaf := x >>= fun a => Pure.pure ⟨a⟩
theorem tied {x : m Leaf} {Q} (h : Runs (tie x) z fun y => Q (y.1.toLeaf, y.2)) : Runs x z Q := by simpa only [tie, bind_iff, pure_iff] using h
/-- A value that holds steps is named by the run that gives it. -/
theorem kept [Inhabited α] {Q} (h : ∃ t, (on x z).map (·.2) = some t ∧ Q (((on x z).map (·.1)).getD default, t)) : Runs x z Q := by
  obtain ⟨_, a, b⟩ := h; obtain ⟨y, c, rfl⟩ := Option.map_eq_some_iff.1 a; exact .inr ⟨y, c, by simpa [c] using b⟩
theorem foldlM [LawfulMonad m] {f : β → α → m β} {b l Q} (h : Runs (forIn l b fun a b => .yield <$> f b a) z Q) : Runs (List.foldlM f b l) z Q := by
  simpa using h
theorem flatMapM [LawfulMonad m] {f : α → m (List β)} {l Q} (h : Runs (List.foldlM (fun b a => (b ++ ·) <$> f a) [] l) z Q) : Runs (l.flatMapM f) z Q := by
  suffices ∀ b, List.foldlM (fun b a => (b ++ ·) <$> f a) b l = (b ++ ·) <$> l.flatMapM f by simpa [this] using h
  clear h; induction l <;> simp [*]
theorem mapM [LawfulMonad m] {f : α → m β} {l : List α} {Q} (h : Runs (forIn l [] fun a b => .yield <$> (b ++ [·]) <$> f a) z Q) : Runs (l.mapM f) z Q := by
  suffices ∀ b, List.foldlM (fun b a => (b ++ [·]) <$> f a) b l = (b ++ ·) <$> l.mapM f by simpa [this] using foldlM h
  clear h; induction l <;> simp [*]
theorem forM [LawfulMonad m] {f : α → m Unit} {l : List α} {Q} (h : Runs (forIn l () fun a _ => .yield <$> f a) z Q) : Runs (l.forM f) z Q := by
  suffices forIn l () (fun a _ => .yield <$> f a) = l.forM f from this ▸ h
  clear h; induction l <;> simp [*, -List.forIn_yield_eq_foldlM]
/-- A test that may fail. -/
theorem test {allowed h b why} {z : Transcript} {Q} (m : decide (why ∈ allowed) = true) (k : Q ((), z)) :
    @Runs _ _ _ _ (stopping allowed h) (require b why) z Q := by
  cases b; exacts [.inl ⟨_, of_decide_eq_true m, _, rfl⟩, .inr ⟨_, rfl, k⟩]
theorem get [Inhabited ε] {allowed h} {z : σ} {Q} (k : Q (z, z)) : @Runs _ _ _ _ (stopping (ε := ε) allowed h) EStateM.get z Q := .inr ⟨_, rfl, k⟩
theorem either {allowed h} {z : Transcript} {Q} (k : Q ({ z.toParameters with direct := false }, z) ∧ Q ({ z.toParameters with direct := true }, z)) :
    @Runs _ _ _ _ (stopping allowed h) parameters z Q := .inr ⟨_, rfl, by cases e : z.direct; exacts [by simpa only [← e] using k.1, by simpa only [← e] using k.2]⟩
theorem branch {c} [Decidable c] {x' Q} (h : ∃ b, some (decide c) = some b ∧ Runs (cond b x x') z Q) : Runs (ite c x x') z Q := by
  by_cases c <;> simpa [*] using h
def pieces (n : ℕ) : ℕ → List α → List (List α) | 0, l => [l] | k + 1, l => l.take n :: pieces n k (l.drop n)
def along (f : β → α → m β) := List.foldlM f
theorem inPieces [LawfulMonad m] {f : β → α → m β} {n b l Q} (h : Runs (forIn (pieces n ((l.length - 1) / n) l) b fun a b => .yield <$> along f b a) z Q) : Runs (List.foldlM f b l) z Q := by
  have e : ∀ k l b, List.foldlM (List.foldlM f) b (pieces n k l) = List.foldlM f b l := fun k => by
    clear h; induction k <;> intro l b <;> simp [pieces, *, ← List.foldlM_append]
  exact e .. ▸ foldlM h
theorem done {b : β} {f : α → β → m (ForInStep β)} {Q} (h : Q (b, z)) : Runs (forIn [] b f) z Q := pure h
def after (l : List α) (f : α → β → m (ForInStep β)) : ForInStep β → m β | .done b => Pure.pure b | .yield b => forIn l b f
theorem unroll {a : α} {l} {b : β} {f : α → β → m (ForInStep β)} {Q} (h : Runs (f a b >>= after l f) z Q) : Runs (forIn (a :: l) b f) z Q := by
  rw [List.forIn_cons]; convert h using 2; funext s; cases s <;> rfl
def Resumed (p : Prop) := p
theorem resume {Q} (h : Runs x z fun y => Resumed (Q y)) : Runs x z Q := h
def onward : ForInStep β → m β | .yield b => Pure.pure b | .done _ => fail
variable [Control α] {l : List α} {f : α → β → m (ForInStep β)} {b : β} {Q : β × σ → Prop}
theorem nil (h : strip l = []) (k : Q (b, z)) : Runs (forIn l b f) z Q := by
  cases l; exacts [pure k, nomatch h]
theorem cons {t ts} (h : strip l = t :: ts)
    (k : ∀ a, strip a = t → ∀ l : List α, strip l = ts → Runs (f a b >>= onward) z fun y => Runs (forIn l y.1 f) y.2 Q) : Runs (forIn l b f) z Q := by
  obtain _ | ⟨a, l⟩ := l; · nomatch h
  rw [List.forIn_cons]
  refine bind ((bind_iff.1 (k a (List.cons.inj h).1 l (List.cons.inj h).2)).mono ?_)
  rintro ⟨_ | c, s⟩ u
  · simp [onward, Runs, on_fail] at u
  · exact pure_iff.1 u
theorem isNil (P : List α → Prop) (h : strip l = []) (k : P []) : P l := by cases l; exacts [k, nomatch h]
theorem isCons (P : List α → Prop) {t ts} (h : strip l = t :: ts) (k : ∀ a, strip a = t → ∀ l : List α, strip l = ts → P (a :: l)) : P l := by
  obtain _ | ⟨a, l⟩ := l; exacts [(nomatch h), k a (List.cons.inj h).1 l (List.cons.inj h).2]
omit [Control α] in
theorem listed (P : Option α → Prop) {o} (k : P o.toList.head?) : P o := by cases o <;> exact k
omit [Control α] in
theorem array {l : Array α} (h : Runs (forIn l.toList b f) z Q) : Runs (forIn l b f) z Q := by rwa [Array.forIn_toList] at h
end Runs
variable [Control α] [Control β]
def leads (f : α → Option β) (t x : α) : Option β := (f (fill t x)).map strip
/-- The kernel evaluates g at a value of which it knows nothing, chosen where the equation fails if it fails at all. -/
def Checked (g : α → α → Option β) (t : α) (u : β) : Prop := g t (@Classical.epsilon _ ⟨t⟩ fun x => g t x ≠ some u) = some u
theorem Checked.use [Right α] {f : α → Option β} {g t u x} (same : leads f = g) (h : Checked g t u) (e : strip x = t) {Q : β → Prop}
    (k : ∀ y, strip y = u → Q y) : ∃ y, f x = some y ∧ Q y := by
  subst same e
  have : leads f (strip x) x = some u := by_contra fun n => Classical.epsilon_spec (p := fun y => leads f (strip x) y ≠ some u) ⟨x, n⟩ h
  rw [leads, Right.ok] at this; obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 this; exact ⟨y, a, k y b⟩
omit [Control α] in
theorem known {x : α} {Q : α → Prop} (h : ∃ y, some x = some y ∧ Q y) : Q x := let ⟨_, rfl, q⟩ := h; q
theorem strip_pair {a t : α} {b u : β} (h : strip a = t) (k : strip b = u) : strip (a, b) = (t, u) := h ▸ k ▸ rfl
def Ends (p : Program) (direct advice : Bool) (y : Program × Parameters) : Prop := strip y.1 = p ∧ y.2.direct = direct ∧ y.2.advice = advice
theorem Ends.of {y u : Program × Parameters} (h : strip y = u) : Ends u.1 u.2.direct u.2.advice y := h ▸ ⟨rfl, rfl, rfl⟩
def outcome (x : Text) (choices : Choices) (direct : Bool) : Option Program := (on x.run { x.parameters with choices, direct }).map (·.1)
/-- With or without its circuit, the text runs to a program of this form. -/
def Gives (x : Text) (choices : Choices) (p : Program) : Prop := ∀ direct,
  Runs x.run { x.parameters with choices, direct } fun y => Ends p direct x.parameters.advice (y.1, y.2.toParameters)
noncomputable def doubtful (A : Bool → Prop) : Bool := Classical.epsilon (¬A ·)
theorem forBoth {A : Bool → Prop} (h : A (doubtful A)) (d) : A d := by_contra fun n => Classical.epsilon_spec (p := (¬A ·)) ⟨d, n⟩ h
theorem Gives.ran {x : Text} {c p} (h : Gives x c p) : ∃ P s, x.run { x.parameters with choices := c } = .ok P s ∧ strip P = p ∧ s.lazy = x.parameters.lazy := by
  obtain ⟨_, ⟨⟩, _⟩ | ⟨y, h, e, a, b⟩ := h x.parameters.direct; revert h; simp only [on]; split <;> rintro ⟨⟩
  exact ⟨_, _, ‹_›, e, congrArg₂ (· && !·) b a⟩
theorem Gives.plain {x : Text} {c p} (h : Gives x c p) (eager : x.parameters.lazy = false := by rfl) : ∃ P, x.expand c = .ok P ∧ strip P = p := by
  obtain ⟨P, s, a, b, l⟩ := h.ran; exact ⟨P, by simp only [Text.expand, EStateM.run, a, Transcript.clean, l, eager]; rfl, b⟩
theorem Gives.expands {x : Text} {c p} (h : Gives x c p) (eager : x.parameters.lazy = false := by rfl) : (x.expand c).isOk := let ⟨_, a, _⟩ := h.plain eager; a ▸ rfl
theorem Gives.checked {x : Text} {c p} (h : Gives x c p) (fast : (x.expand c).isOk) (passes) : ∃ P, x.expandChecked c passes = .ok P ∧ strip P = p := by
  obtain ⟨P, s, a, b, -⟩ := h.ran
  have : x.expand c = .ok P := by simp only [Text.expand, EStateM.run, a] at fast ⊢; split at fast; exacts [if_pos ‹_›, nomatch fast]
  rw [Text.expandChecked, this]; show ∃ Q, ite .. = _ ∧ _; split; exacts [⟨_, rfl, b⟩, Gives.plain (x := x.direct) h (Bool.and_false _)]
/-- The same with a form for each case, unless it stops at one of these tests. -/
def GivesOr (tests : List String) (h : default ∉ tests) (x : Text) (choices : Choices) (p q : Program) : Prop :=
  ∀ direct, @Runs _ _ _ _ (stopping tests h) x.run { x.parameters with choices, direct } fun y =>
    Ends p direct false (y.1, y.2.toParameters) ∨ Ends q direct false (y.1, y.2.toParameters)
theorem GivesOr.plain {tests h} {x : Text} {c p q} (g : GivesOr tests h x c p q) (passes : ∀ e, x.expand c = .error e → e ∉ tests) :
    ∃ P, x.expand c = .ok P ∧ (strip P = p ∨ strip P = q) := by
  have := g x.parameters.direct; revert this passes
  simp only [Runs, on, stops, Text.expand, EStateM.run, Ends]
  rcases x.run _ with ⟨P, s⟩ | _ <;> simp +contextual [throw, throwThe, MonadExceptOf.throw, Transcript.clean, Parameters.lazy, Pure.pure, Except.pure, or_imp]
end Readable.Kernel
