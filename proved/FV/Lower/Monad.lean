-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The monad that writes a program, and its logic.

   Fix the values ν of the finished program's registers. Then writing an instruction is just learning its equation, so the logic has no
   state: m.Post ν Q says that whatever m returns has Q. Any m has Post ν (fun _ => True), a partial def included. -/
import FV.Prog
namespace FV.Low

/-- The program so far. seen finds an equal instruction, and marks say where each part of the code comes from. -/
structure Draft where
  inputs : ℕ
  code : Array Instr := #[]
  seen : Std.HashMap Instr ℕ := {}
  marks : Array (ℕ × String) := #[]
def Draft.Sat (s : Draft) (ν : Values) : Prop := ∀ k i, s.code[k]? = some i → ν (s.inputs + k) = i.eval ν

/-- What has been written stays, after an error too. -/
inductive Outcome (s : Draft) (α : Type)
  | ok (a : α) (t : Draft) (grown : ∀ ν, t.Sat ν → s.Sat ν)
  | error (e : String) (t : Draft) (grown : ∀ ν, t.Sat ν → s.Sat ν)
def M (α : Type) := (s : Draft) → Outcome s α

variable {α β : Type}
@[always_inline, inline] def Outcome.back {s t : Draft} (h : ∀ ν, t.Sat ν → s.Sat ν) : Outcome t α → Outcome s α
  | .ok a u g => .ok a u fun ν x => h ν (g ν x) | .error e u g => .error e u fun ν x => h ν (g ν x)
/-- What follows an outcome, by its kind. -/
@[always_inline, inline] def Outcome.next {s : Draft} (good : α → M β) (bad : String → M β) : Outcome s α → Outcome s β
  | .ok a t grown => .back grown (good a t) | .error e t grown => .back grown (bad e t)
@[always_inline, inline] def M.gives (a : α) : M α := (.ok a · fun _ => id)
@[always_inline, inline] def M.fails (e : String) : M α := (.error e · fun _ => id)
@[always_inline] instance : Monad M where
  pure := .gives
  bind m f s := (m s).next f .fails
@[always_inline] instance : MonadExceptOf String M where
  throw := .fails
  tryCatch m f s := (m s).next .gives f
instance : Inhabited (M α) := ⟨throw "default"⟩
instance : LawfulMonad M := .mk' M
  (id_map := fun m => funext fun s => by show (m s).next _ _ = _; cases m s <;> rfl)
  (pure_bind := fun a f => funext fun s => by show Outcome.back (fun _ h => h) (f a s) = _; cases f a s <;> rfl)
  (bind_assoc := fun m f g => funext fun s => by
    show ((m s).next f .fails).next g .fails = (m s).next (fun a t => (f a t).next g .fails) .fails
    rcases m s with ⟨a, t, h⟩ | _; swap; rfl
    dsimp only [Outcome.next]
    rcases f a t with ⟨b, u, k⟩ | _; swap; rfl
    simp only [Outcome.back]; cases g b u <;> rfl)

/-- Fails unless c holds. The message is made only then. -/
@[macro_inline] def need (c : Prop) [Decidable c] (why : String) : M Unit := if c then pure () else throw why
@[macro_inline] def found (x : Option α) (why : String) : M α := match x with | some a => pure a | none => throw why
/-- Names the code that follows, for profiles and for errors. -/
def mark (name : String) : M Unit := fun ⟨inputs, code, seen, marks⟩ => .ok () ⟨inputs, code, seen, marks.push (code.size, name)⟩ fun _ h => h
/-- The register of this instruction, which is written unless it is there already. -/
def emit (group : OpGroup) (op : ℕ) (args : List Reg) (words : List ℕ) : M Reg := fun ⟨inputs, code, seen, marks⟩ =>
  let i : Instr := ⟨group, op, args, words⟩
  let n := code.size
  let k := seen.getD i n
  if code[k]? = some i then .ok (inputs + k) ⟨inputs, code, seen, marks⟩ fun _ h => h
  else .ok (inputs + n) ⟨inputs, code.push i, seen.insert i n, marks⟩ fun _ h k j e => h k j (by
    have := (Array.getElem?_eq_some_iff.1 e).1
    simpa only [Array.getElem?_push, if_neg this.ne] using e)

/-! ## The logic -/

/-- m can return a while it writes a program whose registers have the values ν. -/
def M.Returns (m : M α) (ν : Values) (a : α) : Prop := ∃ s t h, m s = .ok a t h ∧ t.Sat ν
structure M.Post (m : M α) (ν : Values) (Q : α → Prop) : Prop where
  out : ∀ {a}, m.Returns ν a → Q a

namespace M.Post
variable {ν : Values} {m : M α} {P Q : α → Prop} {R : β → Prop}
/-- Keeps all that is known, for a spec whose premises come later. -/
theorem self : m.Post ν (m.Returns ν) := ⟨id⟩
theorem any : m.Post ν fun _ => True := ⟨fun _ => trivial⟩
theorem mono (h : m.Post ν P) (g : ∀ a, P a → Q a) : m.Post ν Q := ⟨fun r => g _ (h.out r)⟩
protected theorem and (h : m.Post ν P) (g : m.Post ν Q) : m.Post ν fun a => P a ∧ Q a := ⟨fun r => ⟨h.out r, g.out r⟩⟩
/-- Moves a variable or a premise into the postcondition. -/
theorem all {ι : Sort*} {Q : ι → α → Prop} (h : ∀ i, m.Post ν (Q i)) : m.Post ν fun a => ∀ i, Q i a := ⟨fun r i => (h i).out r⟩
protected theorem pure {a : α} (h : Q a) : (pure a : M α).Post ν Q := ⟨fun ⟨_, _, _, e, _⟩ => by cases e; exact h⟩
protected theorem throw {e : String} : (throw e : M α).Post ν Q := ⟨fun ⟨_, _, _, e, _⟩ => by cases e⟩
theorem next {f : α → M β} {k : String → M β} (h : m.Post ν P) (good : ∀ a, P a → (f a).Post ν R) (bad : ∀ e, (k e).Post ν R) :
    M.Post (fun s => (m s).next f k) ν R := by
  refine ⟨fun ⟨s, u, _, e, sat⟩ => ?_⟩
  rcases e₁ : m s with ⟨a, t, _⟩ | ⟨a, t, _⟩ <;> simp only [e₁, Outcome.next] at e
  · cases e₂ : f a t <;> rw [e₂] at e <;> cases e
    exact (good a (h.out ⟨_, _, _, e₁, ‹∀ ν, u.Sat ν → t.Sat ν› ν sat⟩)).out ⟨_, _, _, e₂, sat⟩
  · cases e₂ : k a t <;> rw [e₂] at e <;> cases e
    exact (bad a).out ⟨_, _, _, e₂, sat⟩
protected theorem bind {f : α → M β} (h : m.Post ν P) (g : ∀ a, P a → (f a).Post ν R) : (m >>= f).Post ν R := h.next g fun _ => .throw
protected theorem map {f : α → β} (h : m.Post ν fun a => R (f a)) : (f <$> m).Post ν R := h.bind fun _ => .pure
protected theorem tryCatch {f : String → M α} (h : m.Post ν Q) (g : ∀ e, (f e).Post ν Q) : (tryCatch m f).Post ν Q := h.next (fun _ => .pure) g
protected theorem ite {c : Prop} [Decidable c] {n : M α} (h : c → m.Post ν Q) (g : ¬c → n.Post ν Q) : (if c then m else n).Post ν Q := by
  split; exacts [h ‹_›, g ‹_›]
protected theorem mapM {f : α → M β} {R : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, (f a).Post ν (R a)) → (l.mapM f).Post ν (List.Forall₂ R l)
  | [], _ => by rw [List.mapM_nil]; exact .pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ x => (Post.mapM fun b hb => h b (by simp [hb])).bind fun _ y => .pure (.cons x y)
/-- The invariant speaks of the entries that are done. -/
protected theorem foldlM {f : β → α → M β} (I : List α → β → Prop) {l : List α} {b : β} (first : I [] b)
    (next : ∀ done a b, a ∈ l → I done b → (f b a).Post ν (I (done ++ [a]))) : (l.foldlM f b).Post ν (I l) := by
  induction l using List.reverseRecOn with
  | nil => exact .pure first
  | append_singleton l a ih =>
    simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact (ih fun d a b h => next d a b (by simp [h])).bind fun b => next l a b (by simp)
end M.Post

variable {ν : Values}
theorem need_ok {c : Prop} [Decidable c] {why} : (need c why).Post ν fun _ => c := .ite (fun h => .pure h) fun _ => .throw
theorem found_ok {x : Option α} {why} : (found x why).Post ν (x = some ·) := by cases x; exacts [.throw, .pure rfl]
theorem emit_ok {group op args words} : (emit group op args words).Post ν fun r => ν r = group.eval op (args.map ν) words := by
  refine ⟨fun ⟨s, t, _, e, sat⟩ => ?_⟩
  obtain ⟨inputs, code, seen, marks⟩ := s
  simp only [emit] at e
  split at e <;> cases e
  · exact sat _ _ ‹_›
  · exact sat code.size ⟨group, op, args, words⟩ (by simp)

/-- One step through a do block: `mb foo_ok => x hx`. -/
macro "mb " t:term " => " x:rcasesPat h:rcasesPat : tactic => `(tactic| (refine M.Post.bind $t ?_; rintro $x $h))
end FV.Low
