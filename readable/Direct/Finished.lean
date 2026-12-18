-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A sound tree that a run plays makes the finished program sound. -/
import Direct.FinishTidy
import Direct.Played
import Direct.Enforces
noncomputable section
namespace Readable
open KL List Direct
theorem Program.whole_arranged (P : Program) (orders) :
    (P.arranged orders).whole = P.whole.map (·.renamed (moving (placesOf orders))) := by
  rw [arranged_eq, whole, whole, map_append]
  rcases P.index with _ | ⟨n, l⟩; · rfl
  simp only [Option.map, Option.elim, indexSizes_renamed, map_append]; rfl
variable {B : Start} {P : Program}
/-- No definition reads itself. -/
theorem Program.Tidy.unread (y : P.Tidy B) (old : ∀ i ∈ B.shown, ¬Numbered i) {pre post id vs body}
    (e : P.steps = pre ++ [.define id vs body] ++ post) : id ∉ ids body := fun m => by
  have walk := y.walk; have new := y.new
  rw [e, walk_append, walk_append] at walk
  have seen := walk.1.2.1.1 m
  have number : Numbered id := new.2 _ (by simp [written, e, Step.writes])
  simp only [written, e, flatMap_append, flatMap_singleton, Step.writes, nodup_append, mem_append, mem_singleton] at new
  simp only [seenBy, found, base, mem_append, nil_append] at seen
  obtain ((((s | s | s) | s) | s) | s) := seen
  · exact old _ s number
  · exact new.1.1.2.2 _ s _ (.inr (.inl (.inr rfl))) rfl
  · obtain ⟨q, s', rfl⟩ := mem_map.1 s; have := y.listed.2 q s'; unfold IsListed at this; unfold Numbered at number; omega
  · obtain ⟨_, -, rfl⟩ := mem_map.1 s; revert number; unfold Numbered; decide
  · obtain ⟨x, a, b⟩ := mem_flatMap.1 s
    refine new.1.1.2.1.2.1.1.2.2 _ (mem_flatMap.2 ⟨x, a, ?_⟩) _ rfl rfl
    unfold Step.shows at b; split at b <;> first | exact b | cases b
  · refine new.1.2.2 _ (.inr (.inr (.inl (.inr rfl)))) _ (map_subset _ (madeBy_le ?_) s) rfl
    rw [← y.tossed.1, e]; simp [draws]
/-- Q runs the same steps, and may name more arrays of the fixed string. -/
structure Program.Within (P Q : Program) : Prop where
  (steps : Q.steps = P.steps) (tosses : Q.tosses = P.tosses) (checks : Q.checks = P.checks) (data : Q.data = P.data)
  (index : Q.index = P.index) (circuit : Q.circuit = P.circuit) (kinds : Q.kinds = P.kinds) (covers : Q.covers = P.covers)
  (notes : Q.notes = P.notes) (revealed : Q.revealed = P.revealed) (record : Q.record = P.record) (drawn : P.drawn ⊆ Q.drawn)
theorem Program.Within.trans {Q R} (h : P.Within Q) (g : Q.Within R) : P.Within R :=
  ⟨g.1.trans h.1, g.2.trans h.2, g.3.trans h.3, g.4.trans h.4, g.5.trans h.5, g.6.trans h.6, g.7.trans h.7, g.8.trans h.8,
    g.9.trans h.9, g.10.trans h.10, g.11.trans h.11, Subset.trans h.12 g.12⟩
namespace Transcript
variable {s : Transcript} {fed : Array (ℕ × Leaf)} {orders : Array (List ℕ)}
/-- The definition of the inputs. -/
def inputs (s : Transcript) (fed : Array (ℕ × Leaf)) (orders : Array (List ℕ)) : List Var × List KL.Term := s.delegated.elim default fun q =>
  let j : Var := ⟨q.2.cards * q.2.fed - 1, 0⟩
  ([j], inputTerms (firstInputs ++ pieces (fun r => s.tosses[r]!.padded.inputs r orders[r]!) (s.steps.toList.take q.1) 1 0 fed.toList) j)
theorem head_eq (l : List ℕ) : l.head! = l[0]! := List.head!_eq_getElem!
theorem steps_eq {q} (m : q ∈ s.delegated) : (s.program fed orders).steps =
    s.steps.toList.take q.1 ++ [.define q.2.inputs[0]! (s.inputs fed orders).1 (s.inputs fed orders).2] ++ s.steps.toList.drop q.1 := by
  simp only [program, inputs, splitAt_eq, show s.delegated = some q from m, Option.toList, map, Option.elim]
variable (y : P.Tidy B) (within : ((s.program fed orders).arranged orders).Within P)
include y within
theorem lines_eq : s.script.lines (s.inputs fed orders) = (s.program fed orders).whole := by
  refine congrArg₂ (· ++ ·) ?_ ?_
  · have := y.index
    rw [within.index, Program.arranged_eq] at this
    simp only [program, Script.front, script] at this ⊢
    split_ifs at this ⊢ with e
    · simp [Array.isEmpty_iff.1 e]
    · obtain ⟨-, -, ⟨_, _, _, last⟩, -⟩ := this _ rfl
      replace last := Option.map_eq_some_iff.1 (getLast?_map ▸ last); obtain ⟨x, last, e⟩ := last
      cases x <;> cases e
      simp only [Option.elim, indexSizes, show s.indexSteps.toList.getLast? = _ from last]; rfl
  · show (match s.delegated with | none => _ | some (n, X) => _) = _
    split
    · simp [program, script, *]
    · rw [steps_eq ‹_›, head_eq, append_assoc]; rfl
/-- What adequacy asks of the program in the order of the text. -/
theorem right [Setting] (h : (s.program fed orders).Orders orders) (old : ∀ i ∈ B.shown, ¬Numbered i)
    (future : ∀ k, ∀ x ∈ s.foretold[k]?, Setting.future k = x) (kinds : Generates P.kinds) (rows : Setting.rows = P.indexShape.2)
    (law : ∀ x ∈ P.circuit, Setting.parameters.direct ∨ x.compiles (P.handed x) P.data (Setting.files x.file)) :
    Right s.script (s.program fed orders).tosses (s.inputs fed orders) := by
  refine ⟨fun t lt => ⟨s.tosses[t]!.padded, by simp [program, show t < s.tosses.size from lt], ?_⟩, future, ⟨(within.kinds ▸ kinds :), fun a r b e => ?_⟩, fun q m =>
    ⟨?_, (law q.2 (within.circuit ▸ Option.mem_map_of_mem _ m)).imp_right fun c τ ρ a b => ?_⟩⟩
  · unfold Toss.padded; split <;> simp [script, Toss.counts]
  · have ne : s.indexSteps ≠ #[] := fun u => by simp [script, u] at e
    rw [rows, Program.indexShape, within.index, Program.arranged_eq]
    simp only [program, Array.isEmpty_iff, ne, if_false, Option.map, Option.elim, indexSizes_renamed]
    rw [indexSizes, show s.indexSteps.toList.getLast? = _ from (Array.getLast?_toList ..).trans e]
  · rw [head_eq, ← ids_renamed]
    exact y.unread old (by rw [within.steps, Program.arranged_eq, steps_eq m, map_append, map_append]; rfl)
  · rw [Circuit.Holds]; simp only [map_map]
    rw [head_eq] at b; rw [Program.handed, within.steps, within.data] at c
    have := h.law (files := Setting.files) (layout := Setting.layout) (τ := τ) (ρ := ρ) (steps_eq m) c
      (fun q m => a q (Array.mem_toList_iff.1 m)) b
    exact this
end Transcript
variable [Setting] {s s' : Transcript}
/-- A text that ends in finish. -/
theorem expand_ok {α} {m : Readable.P α} {g : α → Program → Program} {choices}
    (e : Text.expand ⟨Setting.parameters, m >>= fun a => finish >>= fun Q => pure (g a Q)⟩ choices = .ok P) :
    ∃ a s Q, m (opening choices) = .ok a s ∧ finish s = .ok Q s ∧ P = g a Q := by
  simp only [Text.expand, EStateM.run, bind, EStateM.bind] at e
  cases a : m (opening choices) <;> erw [a] at e <;> dsimp only at e; swap; · cases e
  cases b : finish _ <;> rw [b] at e; swap; · cases e
  cases (finish_ok b).1; dsimp only [pure, EStateM.pure] at e; split at e <;> cases e; exact ⟨_, _, _, rfl, b, rfl⟩
theorem expand_clean {α} {m : Readable.P α} {g : α → Program → Program} {choices a}
    (e : Text.expand ⟨Setting.parameters, m >>= fun a => finish >>= fun Q => pure (g a Q)⟩ choices = .ok P) (run : m (opening choices) = .ok a s) : s.clean := by
  obtain ⟨_, _, _, b, c, -⟩ := expand_ok e; cases run.symm.trans b
  simp only [Text.expand, EStateM.run, bind, EStateM.bind] at e
  erw [run] at e; dsimp only at e; rw [c] at e; dsimp only [pure, EStateM.pure] at e; by_contra n; rw [if_neg n] at e; cases e
/-- What a run notes ahead. -/
def Text.future (x : Text) (choices : Choices) (key : List ℕ) : List ℕ := match x.run { x.parameters with choices } with
  | .ok _ s => s.foretold[key]?.getD [] | .error .. => []
/-- **A text whose twin is sound expands to a sound program.** -/
theorem Text.enforced {α β} [Sem α β] {m : Readable.P α} {v : V β} {g : α → Program → Program} {choices P' result out goal} :
    let x : Text := ⟨Setting.parameters, m >>= fun a => finish >>= fun Q => pure (g a Q)⟩
    x.expand choices = .ok P → (∀ a (Q : Program), Q.Within (g a Q)) → P.Within P' → den .bare m v → (∀ a Q, P = g a Q → NamesResult a result out) → Tame result →
    (v.tree out).Sound goal → P'.Tidy B → (∀ i ∈ B.shown, ¬Numbered i) → Setting.future = x.future choices → Generates P'.kinds →
    Setting.rows = P'.indexShape.2 →
    (∀ c ∈ P'.circuit, Setting.parameters.direct ∨ c.compiles (P'.handed c) P'.data (Setting.files c.file)) →
    P'.Enforces result goal := by
  intro x e keeps more h names held sound y old future kinds rows law D σ ρ start
  obtain ⟨a, s, Q, run, fin, rfl⟩ := expand_ok e
  have ran : x.run (opening choices) = .ok (g a Q) s := by simp only [x, bind, EStateM.bind, run, fin]; rfl
  have clean := run_clean h run (expand_clean e run)
  obtain ⟨-, -, fed, orders, -, o, rfl⟩ := finish_ok fin
  have w := (keeps a _).trans more
  have right := Transcript.right y w o old (fun k l u => by rw [future, Text.future]; erw [ran]; exact congrArg (·.getD []) u) kinds rows law
  rw [Program.whole, w.index, w.steps, w.tosses, ← Program.whole, Program.whole_arranged, ← Transcript.lines_eq y w]
  convert (Direct.enforced h run (names _ _ rfl) ⟨clean, held⟩ sound right ⟨start.own, fun i u => start.start i (u.imp_right (.imp_right (.imp_left fun n => ?_))),
    fun q u => start.data q ⟨show q ∈ P'.data from w.data ▸ u.1⟩, fun q u => start.drawn q ⟨w.drawn u.1⟩⟩).moved o.moved using 3 with σ ρ
  · have : Direct.Passing P'.script σ ρ = Direct.Passing s.script σ (ρ ∘ moving (placesOf orders)) := by
      funext mine; simp [Direct.Passing, Program.script, w.checks, Program.arranged_eq, check_renamed, Transcript.program, Transcript.script]
    simp only [Reached, this]
  · simp [Program.script, w.index, Program.arranged_eq, Transcript.program, show s.indexSteps ≠ #[] from n]
end Readable
